"""Verify the archived proof with the six executables from Lean 4.36.0."""
import argparse, hashlib, json, os, shutil, subprocess, sys, tempfile, zipfile
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EXPECTED = "1bf57bb7d978010c90641ea270c0a58003bdf0cb3b199b6009608fdb04cb4eeb"
TARGETS = {"SunCubic.sun_cubic","SunCubic.sun_cubic_strict","SunCubic.sun_cubic_zero",
           "sun_cubic_explicit","Paper.main","Sharpness.above_cubic","Paper.greatest"}
AXIOMS = {"propext","Classical.choice","Quot.sound"}

def audit(p, require_release_hash):
    digest = hashlib.sha256()
    names, found, axioms = {0:""}, set(), []
    counts = Counter()
    rows = 0
    with p.open("rb") as src:
        for row in src:
            rows += 1
            digest.update(row)
            obj = json.loads(row)
            if "ie" in obj or "il" in obj:
                continue
            if "in" in obj:
                part = obj.get("str",obj.get("num"))
                names[obj["in"]] = (names[part["pre"]]+"."+str(part.get("str",part.get("num")))).strip(".")
                continue
            if "meta" in obj:
                print("Metadata",obj["meta"])
                continue
            for tag, info in obj.items():
                if tag not in {"inductive","def","quot","thm","axiom","opaque"}:
                    raise ValueError("Unexpected record type "+tag)
                counts[tag] += 1
                if tag=="thm" and names[info["name"]] in TARGETS:
                    found.add(names[info["name"]])
                if tag=="axiom":
                    axioms.append(names[info["name"]])
    print("SHA256",digest.hexdigest(),"bytes",p.stat().st_size,"lines",rows)
    if require_release_hash and digest.hexdigest() != EXPECTED:
        raise ValueError("Wrong packaged proof digest")
    if found != TARGETS or sorted(axioms) != sorted(AXIOMS):
        raise ValueError(("Unexpected axioms or missing theorem",axioms,TARGETS-found))
    print("Declarations",dict(counts))
    print("Requested targets",sorted(found))
    print("Axioms",sorted(axioms))
    print("PASS: seven target names and exactly three expected axioms.",flush=True)

def check(p, work):
    cfg=work/"nanoda.json"
    cfg.write_text(json.dumps(dict(use_stdin=False,export_file_path=str(p),
        permitted_axioms=sorted(AXIOMS),unpermitted_axiom_hard_error=True,
        num_threads=3,nat_extension=True,string_extension=True)),encoding="utf-8")
    commands=[["leanchecker","--from-export",str(p)],
        ["leanchecker-paranoid","--from-export",str(p)],
        ["con-ron",str(p)],["con-leche",str(p)],["nanoda_bin",str(cfg)],
        ["lean4lean","--import",str(p)]]
    missing=[cmd[0] for cmd in commands if not shutil.which(cmd[0])]
    if missing: raise SystemExit("Missing executables on PATH: "+", ".join(missing))
    for cmd in commands:
        print("Running",cmd[0],flush=True)
        proc=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                            encoding="utf-8",errors="replace",timeout=7200)
        if proc.stdout.strip():
            print(proc.stdout.strip().replace(str(work),"<temp>").replace(str(p),"<proof>"))
        print(cmd[0],"exit",proc.returncode,flush=True)
        proc.check_returncode()
    print("PASS: six checker runs on one seven-target export.")

def main():
    if hasattr(sys.stdout,"reconfigure"): sys.stdout.reconfigure(encoding="utf-8")
    cmd=argparse.ArgumentParser(description=__doc__)
    cmd.add_argument("--audit-only",action="store_true",help="Only check metadata, names, axioms and archive digest")
    cmd.add_argument("--file",type=Path,help="Check your own regenerated NDJSON, without pinning the archive digest")
    opt=cmd.parse_args()
    with tempfile.TemporaryDirectory(prefix="cubic_") as loc:
        work=Path(loc)
        if opt.file:
            p=opt.file.resolve(strict=True)
        else:
            p=work/"terms.ndjson"
            with zipfile.ZipFile(ROOT/"artifacts"/"Sun_cubic_export.zip") as z:
                if z.namelist() != ["terms.ndjson"] or z.getinfo("terms.ndjson").file_size != 241702455:
                    raise ValueError("Unexpected ZIP members or uncompressed size")
                with z.open("terms.ndjson") as source, p.open("xb") as out:
                    shutil.copyfileobj(source,out)
        audit(p,not opt.file)
        if not opt.audit_only:
            check(p,work)

if __name__ == "__main__":
    main()
