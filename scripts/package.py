"""Build or verify a public release from an explicit file list.

Run 'python -B scripts/package.py --verify' in either distribution.
Use '--build' in the full project to refresh the review ZIP and checksums.
Use '--full <new path>' after a build to archive the exact full distribution.
"""
import argparse
import hashlib
from pathlib import Path
import re
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
SUMS = "SHA256SUMS.txt"
LIGHT = "artifacts/proof-source.zip"
PROOF = "artifacts/Sun_cubic_export.zip"
FILES = {
    "README.md", "NOTICE.md", "LICENSE", "COUNTEREXAMPLES.md", "scripts/counterexamples.py",
    "exploration/sun_q_notes.md", "exploration/sun_q_cubic.py", ".gitattributes", ".gitignore",
    "docs/REPRODUCIBILITY.md", "docs/SOURCES.md", "docs/REVIEW.md", "docs/dependencies.json",
    "docs/third-party/Lean.txt", "docs/third-party/Mathlib.txt",
    "docs/third-party/Packages.txt", "docs/third-party/Cli.txt",
    "scripts/package.py", "scripts/check.py", "scripts/check_terms.py",
    "manuscript/sun-cubic.pdf", "manuscript/sun-cubic.tex", "manuscript/zh/sun-cubic-zh.typ",
    "manuscript/zh/sun-cubic-zh.pdf", "manuscript/zh/short_check.py",
    "proof/requirements-optional.txt", "proof/lean-toolchain", "proof/lakefile.toml",
}
FILES |= {"records/"+stem+".txt" for stem in
          ("compact-replay","direct-replay","lean-replay","export-replay","python-check")}
FILES |= {"proof/"+stem+".py" for stem in
          ("verify","compact","digits","example","generate","generate_compact","grouped",
           "motivation","recheck","sharpness","short_check","single_file","sympy_check")}
FILES |= {"proof/"+stem+".csv" for stem in ("near","far","edge","linear","quadratic","rest")}
FILES |= {"proof/"+stem+".lean" for stem in ("Bridge","Statement","SunCubic","Sharpness","Results")}
SHARED = {"Sun","SunBinom","SunCore","SunEdge","SunEndpoint","SunInteger","SunPositive","SunSum"}
for folder, extra in [
    ("compact_lean", {"Compact"+i for i in ("A","Alt","B","C","Core","Hom","L","M")}),
    ("direct_lean", {"SunNear","SunFar"}),
]:
    FILES |= {"proof/"+folder+"/"+name+".lean" for name in SHARED|extra}
    FILES |= {"proof/"+folder+"/"+name for name in ("lean-toolchain","lakefile.toml","rebuild.py")}
COMPLETE = FILES|{LIGHT,PROOF}


def data(name):
    p = ROOT/name
    if p.is_symlink() or not p.resolve().is_relative_to(ROOT) or not p.is_file():
        raise ValueError("Missing or unsafe release input "+name)
    return p.read_bytes()


def digest(content):
    return hashlib.sha256(content).hexdigest()


def manifest(names):
    return "".join(digest(data(name))+"  "+name+"\n" for name in sorted(names)).encode("ascii")


def write_zip(path, names, sums):
    if path.exists():
        raise FileExistsError("Choose a new output file")
    with zipfile.ZipFile(path, "x") as z:
        for name in sorted(names|{SUMS}):
            content = sums if name == SUMS else data(name)
            member = zipfile.ZipInfo(name, (2026,12,18,0,0,0))
            member.create_system = 3
            member.external_attr = 0o100644 << 16
            mode = zipfile.ZIP_STORED if name.endswith((".pdf",".zip")) else zipfile.ZIP_DEFLATED
            z.writestr(member, content, compress_type=mode, compresslevel=9 if mode else None)
    with zipfile.ZipFile(path) as z:
        if z.testzip() or z.namelist() != sorted(names|{SUMS}):
            raise ValueError("Bad ZIP contents")
        for name in names:
            if z.read(name) != data(name):
                raise ValueError("Changed ZIP member "+name)
        if z.read(SUMS) != sums:
            raise ValueError("Bad ZIP manifest")


def verify():
    saved = data(SUMS)
    actual = set()
    for line in saved.decode("ascii").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        if not match or match[2] not in COMPLETE or match[2] in actual:
            raise ValueError("Malformed manifest or unexpected file")
        actual.add(match[2])
        if digest(data(match[2])) != match[1]:
            raise ValueError("Digest mismatch for "+match[2])
    if actual not in (FILES, COMPLETE):
        raise ValueError("Incorrect set of manifest entries")
    if actual == COMPLETE:
        with zipfile.ZipFile(ROOT/LIGHT) as z:
            if z.namelist() != sorted(FILES|{SUMS}) or z.read(SUMS) != manifest(FILES):
                raise ValueError("Light package membership or checksums")
            for name in FILES:
                if z.read(name) != data(name):
                    raise ValueError("Light package member "+name)
    print("PASS:",len(actual),"listed files verified.",
          "Full project." if actual == COMPLETE else "Light package.")
    return actual


def build():
    for name in [LIGHT, SUMS]:
        if (ROOT/name).is_symlink() or not (ROOT/name).resolve().is_relative_to(ROOT):
            raise ValueError("Unsafe destination "+name)
    # Ensure the heavy input exists first. Do not generate or replace it.
    data(PROOF)
    with tempfile.TemporaryDirectory(dir=ROOT/"artifacts") as loc:
        tmp = Path(loc)
        write_zip(tmp/"source.zip", FILES, manifest(FILES))
        (tmp/"source.zip").replace(ROOT/LIGHT)
        (tmp/SUMS).write_bytes(manifest(COMPLETE))
        (tmp/SUMS).replace(ROOT/SUMS)
    print("Light ZIP",digest(data(LIGHT)),len(data(LIGHT)),"bytes")
    verify()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    commands = p.add_mutually_exclusive_group(required=True)
    commands.add_argument("--verify",action="store_true")
    commands.add_argument("--build",action="store_true")
    commands.add_argument("--full",type=Path,metavar="OUTPUT.zip")
    args = p.parse_args()
    if args.verify:
        verify()
    elif args.build:
        build()
    else:
        if verify() != COMPLETE:
            raise ValueError("Full release requires the proof-object ZIP")
        out = args.full.resolve()
        if out.suffix.lower() != ".zip" or out.is_relative_to(ROOT):
            raise ValueError("Choose a new ZIP file outside the project root")
        write_zip(out, COMPLETE, data(SUMS))
        print("Full ZIP", digest(out.read_bytes()),out.stat().st_size,"bytes")


if __name__ == "__main__":
    main()
