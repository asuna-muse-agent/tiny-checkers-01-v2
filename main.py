import json,os,urllib.request as U
K=130;N=16000;D=16;M=10**5
R=[i//4 for i in range(32)];F=[i%4*2+R[i]%2 for i in range(32)]
S=[chr(97+F[i])+chr(49+R[i]) for i in range(32)]
I={(F[i],R[i]):i for i in range(32)}
T=[[(I.get((F[i]+a,R[i]+b),-1),I.get((F[i]+2*a,R[i]+2*b),-1))for a,b in((1,1),(-1,1),(1,-1),(-1,-1))]for i in range(32)]
PM=[-1,8,4,8,0,0,0,-1,1,5,5,2,4,7,7,3,6,10,10,7,11,14,14,10,15,16,16,16,0,0,0,-1]
PW=[PM[31-i]for i in range(32)]
PK=[-6,0,3,-3,0,6,3,-3,0,6,9,3,6,12,9,3,3,9,12,6,3,9,6,0,-3,3,6,0,-3,3,0,-6]
def g(b,s):
 c=[];e=(3-2*s,4-2*s);d=range(2*s,2*s+2);pc=(1+2*s,2+2*s)
 for i in range(32):
  p=b[i]
  if p not in pc:continue
  st=[(i,b,(i,),0)]
  while st:
   q,cb,ph,tk=st.pop();mv=False
   for x in(range(4)if cb[q] in(2,4)else d):
    m,l=T[q][x]
    if m>=0 and cb[m] in e and l>=0 and cb[l]==0 and not tk>>m&1:
     mv=True
     if cb[q]&1 and R[l]==7-7*s:c.append(ph+(l,))
     else:
      nb=cb[:];nb[l]=cb[q];nb[q]=0;nb[m]=0;st.append((l,nb,ph+(l,),tk|1<<m))
   if not mv and len(ph)>1:c.append(ph)
 if c:return c
 o=[]
 for i in range(32):
  p=b[i]
  if p not in pc:continue
  for x in(range(4)if p in(2,4)else d):
   m=T[i][x][0]
   if m>=0 and b[m]==0:o.append((i,m))
 return o
def a(b,p):
 n=b[:];q=n[p[0]];n[p[0]]=0
 for x,y in zip(p,p[1:]):
  if abs(R[y]-R[x])==2:n[I[(F[x]+F[y])//2,(R[x]+R[y])//2]]=0
 l=p[-1]
 if q==1 and R[l]==7:q=2
 if q==3 and R[l]==0:q=4
 n[l]=q;return n
def cp(p):return len(p)>2 or abs(R[p[1]]-R[p[0]])==2
def v(b):
 s=0;m=0;n=0
 for i,p in enumerate(b):
  if p==1:m+=100;s+=PM[i];n+=1
  elif p==2:m+=K;s+=PK[i];n+=1
  elif p==3:m-=100;s-=PW[i];n+=1
  elif p==4:m-=K;s-=PK[i];n+=1
 return m+s+int(m*(24-n)/96)
class A(Exception):pass
TT={};KL={};HI={}
def ab(b,s,dp,al,be,pl,qu,nd):
 nd[0]+=1
 if nd[0]>N:raise A
 if qu>=40:return 0
 k=(bytes(b),s);en=TT.get(k)
 if en and en[0]>=dp:
  _,fl,vl,_=en
  if fl==0:return vl
  if fl==1 and vl>=be:return vl
  if fl==2 and vl<=al:return vl
 mv=g(b,s)
 if not mv:return -M+pl
 if dp==0:
  if cp(mv[0]):
   bs=-M
   for m in mv:
    sc=-ab(a(b,m),1-s,0,-be,-al,pl+1,0,nd)
    if sc>bs:bs=sc
    if bs>al:al=bs
    if al>=be:break
   return bs
  return(1 if s==0 else-1)*v(b)
 tm=en[3] if en else None
 kl=KL.get(pl,[])
 mv.sort(key=lambda m:(-(len(m)-1 if cp(m)else 0),-(1 if b[m[0]]&1 and R[m[-1]]==7-7*s else 0),0 if m in kl else 1,-HI.get((s,m[0],m[-1]),0)))
 if tm and tm in mv:mv.remove(tm);mv.insert(0,tm)
 bs=-M;bm=mv[0];ao=al
 for j,m in enumerate(mv):
  c=cp(m);nq=0 if c else qu+1
  if j==0:sc=-ab(a(b,m),1-s,dp-1,-be,-al,pl+1,nq,nd)
  else:
   rd=1 if not c and j>=3 and dp>=3 and m not in kl else 0
   sc=-ab(a(b,m),1-s,dp-1-rd,-al-1,-al,pl+1,nq,nd)
   if sc>al:sc=-ab(a(b,m),1-s,dp-1,-be,-al,pl+1,nq,nd)
  if sc>bs:bs=sc;bm=m
  if bs>al:al=bs
  if al>=be:
   if not c:
    ks=KL.setdefault(pl,[])
    if m not in ks:ks.insert(0,m);del ks[2:]
    hk=(s,m[0],m[-1]);HI[hk]=HI.get(hk,0)+dp*dp
   break
 if len(TT)>200000:TT.clear()
 TT[k]=(dp,2 if bs<=ao else(1 if bs>=be else 0),bs,bm)
 return bs
def pp(z):
 b=[0]*32;f=z.split()
 for i,ch in enumerate(f[0]):b[i]="bBwW".find(ch)+1
 return b,0 if f[1]=="b" else 1,int(f[2])
def pm(m):return tuple(I[(ord(m[j])-97,int(m[j+1])-1)]for j in range(0,len(m),2))
def ch(b,s,lg,qu):
 nd=[0];ps=[pm(m)for m in lg]
 ps.sort(key=lambda m:(-(len(m)-1 if cp(m)else 0),m))
 bs=ps[0]
 try:
  for dp in range(1,D+1):
   cb=bs;cs=-M;al=-M;dc={}
   for m in ps:
    sc=-ab(a(b,m),1-s,dp-1,-M,-al,1,0 if cp(m)else qu+1,nd)
    dc[m]=sc
    if sc>cs:cs=sc;cb=m
    if sc>al:al=sc
   bs=cb;ps.sort(key=lambda m:-dc[m])
 except A:pass
 return "".join(S[i]for i in bs)
V=os.getenv("MAKEFUN_ENV_URL")
def pt(p,bo):
 q=U.Request(V+p,json.dumps(bo).encode())
 try:
  with U.urlopen(q)as r:return json.load(r)
 except Exception:raise RuntimeError(f"{p}: HTTP error")
while True:
 G=pt("/game",{})
 if G["status"]=="done":break
 while G["status"]=="your_move":
  try:
   b,s,qu=pp(G["position"]);mv=ch(b,s,G["legal_moves"],qu)
   G=pt("/move",{"game":G["game"],"move":mv})
  except Exception:
   G=pt("/move",{"game":G["game"],"move":G["legal_moves"][0]})
