"""Serial, source-only rebuild and optional Lean kernel replay.

Run within a Lean v4.36.0 / Mathlib v4.36.0 environment.
    lake env python rebuild.py --replay
No precompiled theorem files or paths are needed. The build is isolated from
other copies of the Sun modules, and all inputs are copied into a fresh folder.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

MODULES = ('SunCore', 'SunBinom', 'SunEndpoint', 'SunSum', 'SunEdge', 'CompactCore', 'CompactHom', 'CompactL', 'CompactM', 'CompactA', 'CompactB', 'CompactC', 'CompactAlt', 'SunPositive', 'Sun', 'SunInteger')
ROOT = Path(__file__).resolve().parent
PARSER = argparse.ArgumentParser(description=__doc__)
PARSER.add_argument("--replay", action="store_true", help="recheck each built file with leanchecker")
PARSER.add_argument("--keep", action="store_true", help="keep temporary build folder")
PARSER.add_argument("--log", type=Path, help="write a plain UTF-8 audit log")
OPTIONS = PARSER.parse_args()

def log(msg):
    print(msg, flush=True)
    if OPTIONS.log:
        with OPTIONS.log.open("a", encoding="utf-8") as f:
            print(msg, file=f)

def run(argv, path, env):
    proc = subprocess.run(argv, cwd=path, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if proc.stdout.strip():
        log(proc.stdout.strip())
    log("exit {} | {}".format(proc.returncode, " ".join(argv)))
    proc.check_returncode()
    return proc.stdout

def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    base = Path(tempfile.mkdtemp(prefix="audit_", dir=ROOT))
    if OPTIONS.log:
        OPTIONS.log.write_text("",encoding="utf-8")
    try:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(
            [str(base)] + [str(Path(p).resolve()) for p in env.get("LEAN_PATH","").split(os.pathsep)
                           if p and Path(p).resolve() != ROOT])
        log("Serial Lean audit. Empty source directory at start.")
        if "4.36.0" not in run(["lean", "--version"], base, env):
            raise RuntimeError("This proof is pinned to Lean 4.36.0")
        if not shutil.which("leanchecker") and OPTIONS.replay:
            raise RuntimeError("leanchecker executable required for --replay")
        for mod in MODULES:
            src = ROOT / (mod+".lean")
            content = src.read_bytes()
            clean = content.decode("utf-8").replace("\r\n", "\n")
            if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|extern)\b", clean):
                raise RuntimeError("Unexpected proof shortcut in "+src.name)
            (base / src.name).write_bytes(content)
            log("SHA256 " + hashlib.sha256(content).hexdigest() + " " + src.name)
        for mod in MODULES:
            stdout = run(["lean", "-j", "2", "-s", "65536", "-M", "3100", "-o", mod+".olean", mod+".lean"],
                         base, env)
            if "sorryAx" in stdout or "warning:" in stdout:
                raise RuntimeError("Compiler reported an unexpected warning in "+mod)
            if mod == "SunInteger":
                for name in ("sun_cubic", "sun_cubic_strict", "sun_cubic_zero"):
                    expected = "'SunCubic."+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]"
                    if expected not in stdout:
                        raise RuntimeError("Check theorem and axiom output: "+name)
            if OPTIONS.replay:
                details = run(["leanchecker", "--verbose", mod], base, env)
                if "replaying "+mod not in details:
                    raise RuntimeError("Did not see replay of "+mod)
        log("PASS: 16 Lean modules built from sources. All 3 final integer theorems checked.")
        if OPTIONS.replay:
            log("PASS: all 16 modules replayed by leanchecker.")
    finally:
        if OPTIONS.keep:
            print("Build directory:",base)
        elif base.resolve().parent == ROOT and base.name.startswith("audit_"):
            shutil.rmtree(base)

if __name__ == "__main__":
    main()
