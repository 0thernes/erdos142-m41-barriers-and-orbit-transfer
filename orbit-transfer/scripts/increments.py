def dfs(a,S,b):
 global best,word
 n=len(a)
 if n==b:
  if S<best:best=S;word=a
  return
 for d in range(best-S-(b-n-1)//2):
  u=(*a,d)
  if any(sum(u[-i:])==sum(u[-i*2:-i]) for i in range(1,len(u)//2+1)):continue
  dfs(u,S+d,b)
for b in range(2,26):
 best=b+2;word=None
 dfs((),0,b)
 print(b,best,''.join(map(str,word or [])),flush=True)
