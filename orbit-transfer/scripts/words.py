from collections import Counter
def valid(a):return not any(sum(a[-k:])==sum(a[-2*k:-k]) for k in range(1,len(a)//2+1))
def found(a,t):
 nodes[len(a)]+=1
 if len(a)==b:
  out.append(a)
  return
 for d in range(t+1):
  if valid((*a,d)):found((*a,d),t-d)
for b in (8,11,15,17,19,20):
 nodes=Counter();out=[]
 found((),b)
 print(b,len(out),sum(nodes.values()),min(map(sum,out)),out[:4],flush=True)
 p=[a+c for a in out for c in out if all(valid((a+c)[:j]) for j in range(b+1,2*b+1))]
 print('pairs',len(p),min(map(sum,p),default='none'),flush=True)
