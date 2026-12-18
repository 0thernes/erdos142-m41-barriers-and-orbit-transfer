"""Independent finite and source checks for the R21 comparison. Python 3.12, standard library."""
from pathlib import Path
import json, re, hashlib, subprocess, datetime, math
ROOT=Path(__file__).resolve().parent
BASE=ROOT.parents[1]
D=BASE/'MANIFESTS/2026-12-17/ExtendedDiscovery'
R3=BASE/'04_Research_Campaigns/12_Dec14_Beyond_Frontier_1of1/06_External_Replays/roth-subquarter'
AT=BASE/'01_Canonical_Repos/erdos-142-atlas'
RK=AT/'lab/subquarter_bridges/RankinK17Ghost16.lean'
FILES=['Extremum','Separation','Reduction','Scales']
def need(x,what):
    if not x: raise RuntimeError(what)
def sha(b):return hashlib.sha256(b).hexdigest()
def git(folder,*args):return subprocess.check_output(['git','--no-optional-locks','-C',str(folder),*args],text=True).strip()
def get(path):return json.loads(path.read_bytes())
def source():
    raw=(ROOT/'Extremum.lean').read_text('utf8')
    defs=re.findall(r'^(?:noncomputable )?def Set.IsAPOfLength[^\n]*\n  [^\n]+',raw,re.M)
    hashes=[sha(s.encode()) for s in defs]
    need(len(defs)==4 and hashes==get(D/'definitions.json')['excerpts'],'changed definition')
    fc=BASE/'08_Archive_and_Legacy_Checkouts/Cross_Repo_Snapshots/formal-conjectures/142.lean'
    need(sha(fc.read_bytes())=='7ed339a865dc0d03894b67915c8215c2a02286221f2f5eac79e43ad7d6b22de5','FC #142')
    need(re.search(r'\br\b[^\n]*:= Set.IsAPOfLengthFree.maxCard',fc.read_text('utf8')),'alias r')
    snapshot=get(D/'oma-142.json')
    refs={'8':'4765b6980127ad0b2015822d5a884088d7e2418f','20':'30a7cd70fe7bb88f49c28bec7d62263ecc0ffe72','21':'4e24eea1ba6dee19f37074343c63e91b17a1e5dc'}
    need(all(snapshot['readbacks'][key]['blob']==h for key,h in refs.items()),'OMA blob')
    def h2(s):return s.split('def H2 : Prop :=\n')[1].split('\n\n')[0].strip()
    r=(ROOT/'Reduction.lean').read_text(encoding='utf8')
    need(h2(r)==snapshot['readbacks']['21']['statement'],'wrong H2 statement')
    need('noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard' in r,'r alias')
    for mutant in ('∃ c : ℕ','∀ c : ℝ','∃ c : ℚ'):
        need(h2(r.replace('∃ c : ℝ',mutant))!=snapshot['readbacks']['21']['statement'],mutant)
    need(h2(r.replace('∀ᶠ N : ℕ in atTop','∀ N : ℕ'))!=snapshot['readbacks']['21']['statement'],'eventual')
    need(git(AT,'hash-object',str(RK))=='d1f9f1415d7f39b2104e57fb5a0bb5986879ddd4','Atlas theorem')
    need(git(R3,'rev-parse','HEAD')=='cc026e0360d8784eb2946418d7cdb51074fe3eab','R3 commit')
    need(git(R3/'.lake/packages/mathlib','rev-parse','HEAD')=='d13f23b723b8a846827a245b89c10fc7d3f11612','mathlib commit')
    inputs=[R3/'R3.lean',*(R3/'R3').rglob('*.lean'),*[R3/f for f in ['checks/Claims.lean','verify.py','lean-toolchain','lakefile.toml','lake-manifest.json']]]
    project=sha(''.join(f'{sha(p.read_bytes())}  {p.relative_to(R3).as_posix()}\n' for p in sorted(inputs)).encode())
    need(project==get(R3/'independent_replay_receipt.json')['proof_inputs_sha256']=='e53d312889050da77e2ffe8cf1c8c4d11664049422349d365afc1f785e5bf8ac','R3 inputs')
    files={}
    for path in [RK,*[ROOT/(s+'.lean') for s in FILES]]:
        s=path.read_text('utf8')
        # A conservative source check. The compiler's dependency report is authoritative.
        code=re.sub(r'/-.*?-/|--[^\n]*','',s,flags=re.S)
        need(not re.search(r'\b(?:sorry|admit|axiom|native_decide|implemented_by|unsafe)\b',code),path)
        files[path.name]=sha(path.read_bytes())
    return dict(definitions=hashes,R3_inputs=project,modules=files,OMA_blobs=refs)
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
if __name__=='__main__':
    tests=small();print(tests,flush=True)
    data=dict(utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),finite=tests,source=source())
    (ROOT/'checks.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
    print('definitions, theorem pins, quantifiers, negative controls and source files verified')
