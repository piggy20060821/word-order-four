"""Regression tests only. In the six-order case compute the exact minimum for
each multiset by exhaustive search. For 24 orders test the two reference
placements, the measured deficit, the range bound and the distance estimate.
The checks of the full coefficient tables are in outer.cpp and triples.py.
"""
from itertools import permutations,product
from collections import Counter
import random
random.seed(65834)
for n,A,B,P,Q,nu,dd,aa,bb,cap in [(6,2,3,9,5,10,11,1,3,14),(24,49,66,72,23,49,4,1,6,1960)]:
 if n==6:
  points=list(range(6))
  ref=[0,1,5,2,4,3]
  d=[[min(abs(x-y),6-abs(x-y)) for y in points] for x in points]
 else:
  vs=list(permutations([1,2,3,4]));points=list(range(n))
  ref=[vs.index(tuple(map(int,s))) for s in "1234 1324 2134 3124 1243 1342 1423 2314 2341 2143 3214 2431 3241 1432 4132 4123 3142 2413 4213 4312 3412 4231 3421 4321".split()]
  def dist(u,v):
   a=[(i,u[i]) for i in range(4)]
   order=[v[i] for i,x in sorted(a,key=lambda p:p[1])]
   return sum(z>t for k,z in enumerate(order) for t in order[k+1:])
  d=[[dist(x,y) for y in vs] for x in vs]
 def D(p):return 2*Q*sum(p[x]*p[y]*d[x][y] for x in points for y in range(x))
 def assign(r):return tuple(r[ref.index(z)] for z in points)
 Dmin={} ; stat=Counter()
 if n==6:
  choices=list(product(range(5), repeat=6))
  for p in choices:
   s=tuple(sorted(p,reverse=True));v=D(p)
   Dmin[s]=min(Dmin.get(s,v),v)
 else:
  choices=[tuple(random.choices(range(random.randint(2,20)),k=n)) for _ in range(5400)]
  for x in range(n):
   for y in range(x):
    for a,b in [(0,0),(0,1),(1,3),(3,4),(2,1)]:
     choices.append(tuple((a if i==x else b if i==y else 2) for i in range(n)))
 for p in choices:
  idx=sorted(points,key=lambda x:-p[x]);s=tuple(p[x] for x in idx)
  L=D(assign(s));L2=D(assign(s[::-1]));Lhat=L+L2
  if n==6:assert L==L2==Dmin[s]
  R=P*(sum(p)**2-sum(x*x for x in p)); w=s[0]-s[-1]
  H=D(p)
  assert R-H<=cap*w*w and R-L<=cap*w*w and R-L2<=cap*w*w
  l=2 if d[idx[0]][idx[1]]==bb else 1
  r=2 if d[idx[-1]][idx[-2]]==bb else 1
  t=s[0]-s[l];z=s[-r-1]-s[-1]
  delta=w-max(t,z)
  fin=2*((A+B)*R-A*H)-B*Lhat
  assert fin>=0 and fin*w*dd>=nu*(2*R-Lhat)*delta
  if n==6:
   assert (R==L)==(max(Counter(p).values())>=5)
   assert (fin==0)==(delta==0)
  assert (fin!=0 or delta==0)
  stat['tested']+=1
  stat['saturated']+=int(fin==0)
 print(n,stat)
