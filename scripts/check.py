"""Offline checks for the anonymous paper and its mathematical certificates.

Usage: python -B scripts/check.py [--regenerate] [--sympy]
The default path imports only shipped Python modules and the standard library.
The Lean proof is checked separately. No input in the release is overwritten.
"""
import argparse
import csv
from fractions import Fraction
from hashlib import sha256
from math import comb
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

if not __debug__:
    raise RuntimeError("Do not disable assertions via -O, -OO or PYTHONOPTIMIZE.")
sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
PROOF = ROOT / "proof"
sys.path.insert(0, str(PROOF))
import compact
import digits
import grouped
import sharpness
import verify


def need(ok, message):
    if not ok:
        raise ArithmeticError(message)


def run(folder, *args):
    print("$ python -B", *args, flush=True)
    subprocess.run([sys.executable, "-B", *args], cwd=folder, check=True)


def text(p):
    return p.read_text(encoding="utf-8")


def table(name, header):
    with (PROOF/(name+".csv")).open(encoding="utf-8", newline="") as src:
        reader = csv.reader(src)
        need(next(reader) == header.split(","), "CSV header in "+name)
        rows = [tuple(map(int, row)) for row in reader]
    need(all(len(row) == len(header.split(",")) for row in rows), "CSV width in "+name)
    return rows


def manuscript():
    tex = text(ROOT/"manuscript/sun-cubic.tex")
    listing = tex.split(r"\begin{Verbatim}")[1].split("\n", 1)[1].split(r"\end{Verbatim}")[0]
    body = text(PROOF/"digits.py").split('"""')[2]
    need(listing.strip() == body.strip(), "English listing differs from digits.py")
    need(text(ROOT/"manuscript/zh/short_check.py") == text(PROOF/"short_check.py"),
         "Chinese listing differs from short_check.py")
    print("PASS: English and Chinese code listings agree with the executable source files.")


def degrees_and_bounds():
    X, Y, Z = verify.X, verify.Y, verify.Z
    E, S = verify.interior(X, Y, Z)
    G = verify.edge(X, Y)
    Q = (E-S).divmon(4, 0, 0, 2)
    B = G.divmon(8, 3, 2, 0)
    need((len(Q), len(B)) == (157, 82), "Quotient term counts")
    for p, limit in [(E,17), (S,17), (G,20), (Q,15), (B,15)]:
        need(max(sum(e) for e in p) <= limit, "Degree bound")
    def K(w):
        return 37*w*(96+32+18*(w*w+1))
    for p, bound in [(E-S, 96*5456+432*K(3)+4*2**7*37*16),
                     (G, 27*(96*(216+1024)+8*K(5))+96*36**3)]:
        need(sum(map(abs, p.values())) <= bound < 2**25, "Coefficient norm")
    need(2**15*6**15*2**25 < 2**79 < digits.B//2, "Carry bound")
    print("PASS: exact divisions, degree bounds and the signed-digit coefficient bounds.")


def signs():
    expected = {"near": (14, 112, 288768, 9820764, 14379592963212),
                "far": (15, 768, 393216, 90593427456, 406305643900207104),
                "edge": (15, 125, 77856768, 0, 1842872669962240)}
    polys = verify.certificates()
    need(set(polys) == set(expected), "Certificate names")
    for name, packed in zip(("near", "far", "edge"), (digits.p, digits.q, digits.r)):
        p = polys[name]
        decoded = {(i % 16, i//16 % 16, i//256): v for i, v in packed.items()}
        need(p == decoded, "Packed vs sparse polynomial in "+name)
        need(table(name, "X,Y,Z,coefficient") == [(*e, p[e]) for e in sorted(p)],
             "CSV coefficients in "+name)
        row = (max(map(sum, p)), len(p), min(p.values()), p.get((0,0,0), 0), sum(p.values()))
        need(row == expected[name], "Paper statistics in "+name)
        print(name, "degree, count, minimum, constant, sum =", row)
    need((digits.r[3], digits.r[48]) == (268959744, 77856768), "Boundary witnesses")
    print("PASS: sparse multiplication, signed digits and CSV agree at all 1005 terms.")


def auxiliary():
    compact.check_compact()
    q, _, H, p = compact.terms()
    data = [(len(p[i]), min(p[i].values())) for i in "LMABCUV"]
    need(data == [(88,198), (88,198), (101,5046), (91,18), (101,192), (16,222), (4,5520)],
         "Appendix A coefficient statistics")
    need(p["L"][(0,0,0)] == 523046, "L constant")
    X, Y, Z = verify.X, verify.Y, verify.Z
    need(compact.subst(q, Z*(X+1), Z*(X+Y+2), Z)
         == Z**11 * sum(h*Z**i for i, h in enumerate(H)), "Homogeneous identity")
    linears, quadratics = grouped.evidence()
    need(linears == table("linear", "i,j,k,b,c,c-2b") and len(linears) == 9, "Linear blocks")
    need(quadratics == table("quadratic", "i,j,k,a,b,c,4ac-b^2") and len(quadratics) == 20,
         "Quadratic blocks")
    need(min(q[-1] for q in quadratics) == 6192, "Quadratic discriminants")
    left = compact.subst(q, X+Z, X+Y+2*Z, Z)
    for i,j,k,b,c,_ in linears:
        need(left.pop((i,j,k)) == -b and left.pop((i,j,k+1)) == c, "Linear entries")
    for i,j,k,a,b,c,_ in quadratics:
        need((left.pop((i,j,k-1)), left.pop((i,j,k)), left.pop((i,j,k+1))) == (a,-b,c),
             "Quadratic entries")
    need(len(left) == 399 and min(left.values()) > 0 and
         table("rest", "i,j,k,coefficient") == [(*e,left[e]) for e in sorted(left)],
         "Unpaired positive terms")
    print("PASS: both supplementary decompositions and the three grouping tables.")


def ratios():
    def row(n, q):
        return sum(comb(n+k, k)**3 * q**k for k in range(n+1))
    need([row(n,1) for n in range(4)] == [1,9,244,9065], "Initial values")
    for r in map(Fraction, ("1/10","1/4","49/100","1/2","51/100","1","2")):
        q = r**3
        limit = (1-r)**(-3) if r < Fraction(1,2) else 64*q
        previous = Fraction(0)
        for n in range(21):
            ratio = row(n+1,q)/row(n,q)
            need(previous < ratio < limit, ("Ratio test", q, n))
            previous = ratio
    print("PASS: 147 rational examples for Corollary 5. These are finite regression tests.")


def logs():
    for folder, name, count in [(PROOF,"lean",5), (PROOF/"compact_lean","compact",16),
                                (PROOF/"direct_lean","direct",10)]:
        log = text(ROOT/"records"/(name+"-replay.txt"))
        pairs = re.findall(r"^SHA256 ([0-9a-f]{64}) (\w+\.lean)$", log, re.M)
        files = {p.name for p in folder.glob("*.lean")}
        need(len(pairs) == len(files) == count and files == {f for _,f in pairs},
             "Logged source list in "+name)
        for digest, file in pairs:
            need(sha256((folder/file).read_bytes()).hexdigest() == digest, "Source hash "+file)
            need("replaying "+Path(file).stem in log.splitlines(), "Missing replay "+file)
        need("PASS:" in log and "sorryAx" not in log, "Incomplete log "+name)
    print("PASS: all 31 Lean source digests match recorded replays. This does not invoke Lean.")


def regenerate():
    # Copy only the necessary python and hand-written inputs. All generated
    # outputs compared below start absent, even in a previously built tree.
    shared = {"SunCore","SunBinom","SunEndpoint","SunSum","Sun","SunInteger"}
    with tempfile.TemporaryDirectory(prefix="sun_regen_") as td:
        work = Path(td)
        for script in PROOF.glob("*.py"):
            shutil.copyfile(script, work/script.name)
        for name in ["direct_lean", "compact_lean"]:
            (work/name).mkdir()
            for mod in shared:
                src = PROOF/"direct_lean"/(mod+".lean")
                shutil.copyfile(src, work/name/src.name)
        shutil.copyfile(PROOF/"direct_lean/SunPositive.lean", work/"direct_lean/SunPositive.lean")
        run(work, "verify.py", "--csv")
        run(work, "grouped.py", "--csv")
        run(work, "generate.py")
        shutil.copyfile(work/"direct_lean/SunEdge.lean", work/"compact_lean/SunEdge.lean")
        run(work, "generate_compact.py")
        run(work, "single_file.py")
        paths = list(PROOF.glob("*.csv")) + [PROOF/"SunCubic.lean"]
        paths += list(PROOF.glob("*_lean/*.lean"))
        need(len(paths) == 33, "Regeneration file count")
        for src in paths:
            need(text(src) == text(work/src.relative_to(PROOF)), "Reconstruction "+src.name)
        print("PASS: 6 CSVs and 27 Lean sources matched after newline normalization.")
        print("Includes hand-written modules copied as inputs and shared by the two developments.")


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
    cmd = argparse.ArgumentParser(description=__doc__)
    cmd.add_argument("--sympy", action="store_true", help="also run SymPy checks")
    cmd.add_argument("--regenerate", action="store_true", help="rebuild tables and Lean expressions")
    opt = cmd.parse_args()
    print("Python", sys.version.split()[0])
    manuscript()
    degrees_and_bounds()
    signs()
    auxiliary()
    sharpness.check()
    ratios()
    run(PROOF, "example.py", "30")
    logs()
    if opt.regenerate:
        regenerate()
    if opt.sympy:
        run(PROOF, "short_check.py")
        run(PROOF, "sympy_check.py", "--csv")
        run(PROOF, "motivation.py")
    print("PASS: all requested Python checks.")


if __name__ == "__main__":
    main()
