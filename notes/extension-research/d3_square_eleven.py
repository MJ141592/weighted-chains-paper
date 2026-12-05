"""Integer replay of a reflection-symmetric, labelled (121,11) clique certificate.

No optimizing libraries are needed. Full local path laws use the normalized
matching property of a product of chains. Each explicit triple and full trace
is checked in a common labelled eleven-dimensional face.
"""
from collections import deque
from itertools import product
from math import comb, factorial, lcm, prod
from pathlib import Path
import gzip
import json
import sys

N,K=121,11
M=3*K+1
C=(3*N//2)%M

def types(n):
    for a in range(n+1):
        for b in range(n-a+1):
            for c in range(n-a-b+1):
                yield a,b,c,n-a-b-c

def rank(t):
    return t[1]+2*t[2]+3*t[3]

def mult(t):
    return factorial(sum(t))//prod(factorial(x) for x in t)

def require(condition,message):
    if not condition:
        raise ValueError(message)

def counts(t):
    return t[0], t[0]+t[1], -t[3]

def oriented_triple(types3):
    a,b,c=types3
    for bb,cc in product((b,b[::-1]),(c,c[::-1])):
        if a==bb or a==cc or bb==cc:continue
        if {rank(bb)%M,rank(cc)%M}!={C,C+1}:continue
        if sum(map(min,zip(a,bb,cc)))<N-K:continue
        path=sorted((a,bb,cc),key=rank)
        x,y,z=map(counts,path)
        if all(i>=j>=k for i,j,k in zip(x,y,z)):
            return path
    return None

def complete(centers,deficits,receive=None):
    left={t:i for i,t in enumerate(centers)}
    right={t[::-1]:len(left)+i for t,i in left.items()}
    source=2*len(left);sink=source+1
    adj=[[] for _ in range(sink+1)]
    def add(i,j,a):
        adj[i].append([j,len(adj[j]),a])
        adj[j].append([i,len(adj[i])-1,0])
    ll=list(deficits);rr=list(deficits)
    target=sum(deficits)
    entries=[]
    for t,i in left.items():
        for a,d in enumerate((1,1,1,K)):
            if t[a]<d:continue
            u=list(t);u[a]-=d;u[(a+1)%4]+=d
            j=right[tuple(u)]
            entries.append((t,tuple(u),i,len(adj[i])))
            add(i,j,target);ll[i]-=1;rr[j-len(left)]-=1
    require(min(ll+rr)>=0,'insufficient central slack for a positive edge reservation')
    for i in range(len(left)):
        add(source,i,ll[i]);add(len(left)+i,sink,rr[i])
    target=sum(ll)
    require(target==sum(rr),'unequal central demands')
    sys.setrecursionlimit(max(sys.getrecursionlimit(),sink+100))
    value=0
    while value<target:
        level=[-1]*len(adj);level[source]=0
        queue=deque((source,))
        while queue:
            i=queue.popleft()
            for j,_,a in adj[i]:
                if a and level[j]==-1:
                    level[j]=level[i]+1;queue.append(j)
        require(level[sink]>=0,f'central flow short by {target-value} units')
        current=[0]*len(adj)
        def send(i,amount):
            if i==sink:return amount
            while current[i]<len(adj[i]):
                e=adj[i][current[i]];j,rev,cap=e
                if cap and level[j]==level[i]+1:
                    sent=send(j,min(amount,cap))
                    if sent:
                        e[2]-=sent;adj[j][rev][2]+=sent;return sent
                current[i]+=1
            return 0
        while value<target:
            v=send(source,target-value)
            if v==0:break
            value+=v
    if receive is not None:
        for t,u,i,slot in entries:
            j,rev,_=adj[i][slot]
            receive([t,u],1+adj[j][rev][2])
    return len(entries)

def verify(path,receive=None):
    with gzip.open(path,'rt') as stream:
        data=json.load(stream)
    D=data['denominator'];nums=data['face']
    require(type(D)==int and D>0,'invalid denominator')
    require(all(type(x)==int and x>=0 for x in nums),'invalid face multipliers')
    zlist=[z for z in types(N-K) if z<=z[::-1]]
    ts=[t for t in types(N) if t<t[::-1]]
    require(len(ts)*2==comb(N+3,3),'incomplete reflected type list')
    ids={u:i for i,t in enumerate(ts) for u in (t,t[::-1])}
    widths=[0]*M
    U=list(types(K))
    for u in U:widths[rank(u)]+=mult(u)
    common=lcm(*widths);scale=2*common*D
    exterior={}
    for z,num in zip(zlist,nums,strict=True):
        r=rank(z);v=num*mult(z)*(widths[(C-r)%M]+widths[(C+1-r)%M])
        exterior[z]=v;exterior[z[::-1]]=v
    local=[(*u,mult(u)*(common//widths[rank(u)])) for u in U]
    mass=[0]*len(ts)
    for i,(a,b,c,d) in enumerate(ts):
        mass[i]=sum(q*exterior[a-h,b-j,c-l,d-m]
                    for h,j,l,m,q in local if h<=a and j<=b and l<=c and m<=d)
    print('face masses accumulated',flush=True)
    for i,l,h,v in data['triples']:
        require(all(type(q)==int and 0<=q<len(ts) for q in (i,l,h)),'invalid triple index')
        require(type(v)==int and v>0,'invalid triple price')
        triple=oriented_triple((ts[i],ts[l],ts[h]))
        require(rank(ts[i])%M not in (C,C+1) and triple,'invalid triple')
        delta=2*common*v
        for u in (i,l,h):mass[u]+=delta
        if receive is not None:
            receive(triple,delta)
            receive([t[::-1] for t in triple],delta)
    for zi,moves,v in data['paths']:
        require(type(v)==int and v>0,'invalid path price')
        require(type(zi)==int and 0<=zi<len(zlist),'invalid exterior orbit')
        require(len(moves)==M-1 and all(s in '012' for s in moves),'invalid trace length or moves')
        u=[K,0,0,0];z=zlist[zi]
        delta=2*common*v
        row=[]
        for s in ['']+list(moves):
            if s:
                a=int(s)
                require(u[a]>0,'trace increases a missing digit')
                u[a]-=1;u[a+1]+=1
            t=tuple(zj+uj for zj,uj in zip(z,u))
            mass[ids[t]]+=delta
            row.append(t)
        if receive is not None:
            receive(row,delta)
            receive([t[::-1] for t in row],delta)
    centers=[];deficits=[];worst=(None,None);bad=0
    for i,t in enumerate(ts):
        threshold=scale*mult(t)
        if rank(t)%M in (C,C+1):
            centers.append(t if rank(t)%M==C else t[::-1]);deficits.append(threshold-mass[i])
        else:
            v=mass[i]-threshold
            if v<=0:bad+=1
            if worst[0] is None or v*worst[1]<worst[0]*threshold:worst=(v,threshold)
    print('least outside excess',worst[0]/worst[1],'failed outside',bad,flush=True)
    require(bad==0,'outside prices fail strict coverage')
    require(min(deficits)>0,'overpriced central orbit')
    e=complete(centers,deficits,receive)
    require(rank(centers[0])%M==C,'incorrect reference phase')
    print('Verified',2*len(ts),'labelled word types;',len(centers)*2,'central types and',e,'positive central orbit edges.',flush=True)

if __name__=='__main__':
    verify(Path(sys.argv[1]))
