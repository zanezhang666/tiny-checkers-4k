import os,json,urllib.request as R
U=os.environ['MAKEFUN_ENV_URL']
def fr(i):
 r=i//4+1;return 2*(i%4)+(r+1)%2,r
SH=[[0]*32 for _ in range(4)]
for i in range(32):
 f,r=fr(i)
 for k,(a,b) in enumerate(((1,1),(-1,1),(1,-1),(-1,-1))):
  x,y=f+a,r+b
  if 0<=x<8 and 1<=y<=8:SH[k][i]=1<<((y-1)*4+(x//2 if y%2 else (x-1)//2))
PR=(0xF0000000,15);WR=[15<<4*i for i in range(8)];CN=0x666600
def sq(s):
 f=ord(s[0])-97;r=int(s[1]);return (r-1)*4+(f//2 if r%2 else (f-1)//2)
def mb(a,c):
 x,y=fr(a);u,v=fr(c);m=(x+u)//2;n=(y+v)//2;return 1<<((n-1)*4+(m//2 if n%2 else (m-1)//2))
def pt(m):
 p=[sq(m[i:i+2])for i in range(0,len(m),2)];c=0
 for a,b in zip(p,p[1:]):
  if abs(a//4-b//4)==2:c|=mb(a,b)
 return(1<<p[0],1<<p[-1],c,0)
def dfs(x,em,ek,oc,D,fr_,cp,out,wk,pr):
 f=0
 for k in D:
  md=SH[k][x.bit_length()-1]
  if md&(em|ek):
   ld=SH[k][md.bit_length()-1]
   if ld and not(ld&oc):
    if not wk and ld&pr:out.append((fr_,ld,cp|md,wk))
    elif not dfs(ld,em&~md,ek&~md,(oc&~md&~x)|ld,D,fr_,cp|md,out,wk,pr):out.append((fr_,ld,cp|md,wk))
    f=1
 return f
def gn(b,s):
 bm,bk,wm,wk=b
 om,ok=(bm,bk)if s==0 else(wm,wk)
 em,ek=(wm,wk)if s==0 else(bm,bk)
 oc=bm|bk|wm|wk;C=[];Q=[];p=om|ok
 while p:
  x=p&-p;p^=x;mn=not(x&ok)
  D=(0,1)if s==0 and mn else(2,3)if mn else(0,1,2,3)
  dfs(x,em,ek,oc,D,x,0,C,0 if mn else 1,PR[s])
  if not C:
   for k in D:
    ld=SH[k][x.bit_length()-1]
    if ld and not(ld&oc):Q.append((x,ld,0,0 if mn else 1))
 return C or Q
def ap(b,s,mv):
 f,t,c,wk=mv;B=list(b);o=s*2;e=(1-s)*2
 B[e]&=~c;B[e+1]&=~c;B[o+wk]&=~f
 if wk or not(t&PR[s]):B[o+wk]|=t
 else:B[o+1]|=t
 return tuple(B)
def ev(b,s):
 bm,bk,wm,wk=b
 t=(bm.bit_count()-wm.bit_count())*100+(bk.bit_count()-wk.bit_count())*200
 a=0
 for i in range(8):a+=i*(bm&WR[i]).bit_count()-(7-i)*(wm&WR[i]).bit_count()
 t+=a*6+(bm&15).bit_count()*6-(wm&0xF0000000).bit_count()*6
 t+=(bk&CN).bit_count()*8-(wk&CN).bit_count()*8
 return t if s==0 else -t
def ky(b,s,mv):
 f,t,c,wk=mv;bm,bk,wm,ww=b
 em,ek=(wm,ww)if s==0 else(bm,bk)
 return(-((c&em).bit_count()*100+(c&ek).bit_count()*200),-(1 if not wk and t&PR[s] else 0))
T={};C0=[0];LM=30000
class A(Exception):pass
def qs(b,s,a,be,pl):
 C0[0]+=1
 if C0[0]>LM:raise A
 st=ev(b,s)
 if st>=be:return be
 if pl>40:return st
 if st>a:a=st
 for m in gn(b,s):
  if not m[2]:continue
  v=-qs(ap(b,s,m),1-s,-be,-a,pl+1)
  if v>a:a=v
  if a>=be:return be
 return a
def sr(b,s,d,a,be,pl):
 C0[0]+=1
 if C0[0]>LM:raise A
 ms=gn(b,s)
 if not ms:return -99999+pl
 if d<=0:return qs(b,s,a,be,pl)
 k=(b[0],b[1],b[2],b[3],s);e=T.get(k);a0=a
 if e and e[0]>=d:
  if e[2]==0:return e[1]
  if e[2]==1:a=max(a,e[1])
  elif e[2]==2:be=min(be,e[1])
  if a>=be:return e[1]
 ms.sort(key=lambda m:ky(b,s,m))
 if e and e[3] in ms:ms.remove(e[3]);ms.insert(0,e[3])
 bs=-10**9;bm=ms[0]
 for i,m in enumerate(ms):
  nb=ap(b,s,m)
  if i==0:v=-sr(nb,1-s,d-1,-be,-a,pl+1)
  else:
   v=-sr(nb,1-s,d-1,-a-1,-a,pl+1)
   if a<v<be:v=-sr(nb,1-s,d-1,-be,-a,pl+1)
  if v>bs:bs=v;bm=m
  if v>a:a=v
  if a>=be:break
 T[k]=(d,bs,0 if bs>a0 and bs<be else 1 if bs>=be else 2,bm)
 return bs
def ch(b,s,legal):
 if len(legal)==1:return legal[0]
 ok=b[1]if s==0 else b[3]
 ps=[]
 for m in legal:
  f,t,c,w=pt(m);ps.append((m,(f,t,c,1 if f&ok else 0)))
 ps.sort(key=lambda z:z[1][2]==0)
 C0[0]=0;best=legal[0]
 for d in range(1,40):
  try:
   sc=[-sr(ap(b,s,p),1-s,d-1,-10**9,10**9,1)for m,p in ps]
  except A:break
  o=sorted(range(len(ps)),key=lambda i:-sc[i])
  ps=[ps[i]for i in o];best=ps[0][0]
 return best
def post(p,o):
 q=R.Request(U+p,data=json.dumps(o).encode(),headers={'Content-Type':'application/json'})
 with R.urlopen(q,timeout=120)as r:return json.load(r)
def main():
 g=post('/game',{})
 while g.get('status')!='done':
  if g.get('status')=='your_move':
   z=g['position'].split();bm=bk=wm=wk=0
   for i,c in enumerate(z[0]):
    if c!='.':
     q=1<<i
     if c=='b':bm|=q
     elif c=='B':bk|=q
     elif c=='w':wm|=q
     else:wk|=q
   g=post('/move',{'game':g['game'],'move':ch((bm,bk,wm,wk),0 if z[1]=='b' else 1,g['legal_moves'])})
  else:g=post('/game',{})
if __name__=='__main__':main()
