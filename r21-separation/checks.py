"""Independent finite and source checks for the R21 comparison. Python 3.12, standard library."""
from pathlib import Path
import re, hashlib, subprocess
ROOT=Path(__file__).resolve().parent
import argparse

# Lines from the four definitions in Formal Conjectures at f606af160664c5a10952e9a957b100a1cd45bbeb.
DEFS = [
    "2c42085ff6484bc6f6de2e7584bbc333a439bd36de123e5abf89a4cb314a1531",
    "dc07b10177551ddb70c5c5c4866f3086e0edd382b2c0f6a0297b37b812b5a91f",
    "4bfdb12b9cdd20c4740958224ba60ffdec5589d5dc59241185322cdf75859bb2",
    "18b2b8f98c55b3175d0c3024b1e1d43ce1d363c45282445f3e411c1c6c2b63a8",
]
# open-math-agents bbb6516520f25cab040f7d79443838f3ec29202c, premise H2.
EXPECTED = "∀ k : ℕ, 4 ≤ k → ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, (r k N : ℝ) ≤ c * (r 3 N : ℝ)"
LEAN = ROOT / "lean"

def h2(raw):
    head = "def H2 : Prop :=" + chr(10)
    need(raw.count(head) == 1, "H2 header")
    return raw.split(head)[1].split(chr(10)*2)[0].strip()

def controls():
    raw = (LEAN / "Extremum.lean").read_text("utf8")
    defs = re.findall(r"^(?:noncomputable )?def Set.IsAPOfLength[^\n]*\n  [^\n]+", raw, re.M)
    need([sha(s.encode()) for s in defs] == DEFS, "definition drift")
    raw = (LEAN / "Reduction.lean").read_text("utf8")
    need(h2(raw) == EXPECTED, "H2 drift")
    need("noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard" in raw, "alias drift")
    for mutant in ("∃ c : ℕ","∀ c : ℝ","∃ c : ℚ"):
        need(h2(raw.replace("∃ c : ℝ",mutant)) != EXPECTED, mutant)
    need(h2(raw.replace("∀ᶠ N : ℕ in atTop","∀ N : ℕ")) != EXPECTED, "eventual")
    print("Four definition digests, H2 text, extremum alias and four negative controls passed.")

def external(r3, rankin, fc, oma):
    need(sha(fc.read_bytes())=="7ed339a865dc0d03894b67915c8215c2a02286221f2f5eac79e43ad7d6b22de5", "FC #142")
    need("Set.IsAPOfLengthFree.maxCard" in fc.read_text(encoding="utf8"), "FC alias")
    need(h2(oma.read_text(encoding="utf8")) == EXPECTED, "external H2")
    need(git(rankin.parent,"hash-object",str(rankin.resolve()))=="d1f9f1415d7f39b2104e57fb5a0bb5986879ddd4", "Atlas theorem")
    need(git(r3,"rev-parse","HEAD")=="cc026e0360d8784eb2946418d7cdb51074fe3eab","R3 commit")
    need(git(r3/".lake/packages/mathlib","rev-parse","HEAD")=="d13f23b723b8a846827a245b89c10fc7d3f11612","mathlib commit")
    files = [r3/"R3.lean", *(r3/"R3").rglob("*.lean"), *[r3/f for f in
        ("checks/Claims.lean","verify.py","lean-toolchain","lakefile.toml","lake-manifest.json")]]
    for f in files:
        tracked = subprocess.check_output(["git","-C",str(r3),"show","HEAD:"+f.relative_to(r3).as_posix()])
        need(f.read_bytes() == tracked, f)
    print("External files match pinned sources. This is a source check only.")

def need(x,what):
    if not x: raise RuntimeError(what)
def sha(b):return hashlib.sha256(b).hexdigest()
def git(folder,*args):return subprocess.check_output(['git','--no-optional-locks','-C',str(folder),*args],text=True).strip()
def small():
    counts=0;maxima={}
    for n in range(12):
        for k in range(2,19):
            polys=[sum(1<<(a+i*d) for i in range(k)) for a in range(n) for d in range(1,n) if a+(k-1)*d<n]
            mx=0
            for mask in range(1<<n):
                points={i+1 for i in range(n) if mask>>i&1}
                hit=any((mask&p)==p for p in polys)
                # Alternative search uses pairs of endpoints, one-based sites, and divisibility.
                positive=any(all(a+j*((b-a)//(k-1)) in points for j in range(1,k-1))
                    for a in points for b in points if a<b and (b-a)%(k-1)==0)
                need(hit==positive and len(points)==mask.bit_count(),(n,k,mask))
                if not hit:mx=max(mx,len(points))
                counts+=1
            maxima[k,n]=mx
            if k>2:need(maxima[k-1,n]<=mx,'monotonicity')
            if k>n:need(mx==n,'short interval')
    need((maxima[3,3],maxima[4,3])==(2,3),'finite refutation')
    need(maxima[3,0]==maxima[17,0]==0,'zero interval')
    # Verify the integer threshold selection on either side of fifth-power boundaries.
    for u in range(7,81):
        for offset in [-1,0,1]:
            level=u**5+offset
            lower=max(i for i in range(u+2) if i**5<=level)
            need(lower==(u-1 if offset<0 else u) and lower**5<=level<(lower+1)**5,'scale floor')
    return dict(cases=counts,interval_lengths=[0,11],progression_lengths=[2,18],finite_witness={'r3(3)':2,'r4(3)':3},boundary_checks=222)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--external", nargs=4, type=Path, metavar=("ROTH","RANKIN","FC142","R21"))
    args = parser.parse_args()
    controls()
    print(small())
    if args.external:
        external(*args.external)
    else:
        print("Offline checks only. External source comparison was not requested.")
