import Std
/-! Actual incidences of a closed cubical two-sphere (the boundary
of a cube, each square face subdivided into n by n small squares).
Coordinate flags record whether a vertex is at either endpoint in
each of the three grid directions. On a fixed surface face, each
remaining coordinate has one adjacent square interval at an endpoint
and two otherwise. Thus precisely the eight genuine corners carry
a quarter-turn angular deficit; inserting or removing grid lines
does not create curvature. Edge x edge product hinges have four
orthants and zero deficit. -/
namespace LQG.Continuum.ProductRegge
structure V3 where
 x:Nat
 y:Nat
 z:Nat
 deriving DecidableEq
structure F3 where
 x:Bool
 y:Bool
 z:Bool
 deriving DecidableEq
def endpoint (n k:Nat):Bool:=decide (k=0 ∨ k=n)
def flags (n:Nat)(v:V3):F3:=⟨endpoint n v.x,endpoint n v.y,endpoint n v.z⟩
def adjacentIntervals (n k:Nat):List Nat:=
 if k=0 then [0] else if k=n then [n-1] else [k-1,k]
def sides (b:Bool):Nat:=if b then 1 else 2
theorem actual_interval_count (n k:Nat)(hn:0<n)(hk:k ≤ n):
 (adjacentIntervals n k).length=sides (endpoint n k):=by
 have nz:n≠0:=by omega
 by_cases k0:k=0 <;> by_cases kn:k=n <;> simp [adjacentIntervals,endpoint,sides,k0,kn,nz]
/-- List actual possible fixed-face normals and their independent
tangent intervals; opposite faces of the same normal cannot both
be incident when n>0. -/
def faceContribution (b:Bool)(T U:List Nat):Nat:=if b then T.length*U.length else 0
def gridValence (n:Nat)(v:V3):Nat:=
 let ix:=adjacentIntervals n v.x;let iy:=adjacentIntervals n v.y;let iz:=adjacentIntervals n v.z
 faceContribution (endpoint n v.x) iy iz + faceContribution (endpoint n v.y) ix iz +
 faceContribution (endpoint n v.z) ix iy
def val (f:F3):Nat:=(if f.x then sides f.y*sides f.z else 0)+
 (if f.y then sides f.x*sides f.z else 0)+(if f.z then sides f.x*sides f.y else 0)
def surface (f:F3):Bool:=f.x || f.y || f.z
def corner (f:F3):Bool:=f.x && f.y && f.z
theorem valence (n:Nat)(v:V3)(hn:0<n)(hx:v.x ≤ n)(hy:v.y ≤ n)(hz:v.z ≤ n):
 gridValence n v=val (flags n v):=by
 simp only [gridValence,faceContribution,actual_interval_count n v.x hn hx,
  actual_interval_count n v.y hn hy,actual_interval_count n v.z hn hz,flags,val] <;> split <;> split <;> split <;> grind

theorem angular_deficit (f:F3)(onS:surface f=true):
 (4:Int)-(val f:Int)=if corner f then 1 else 0:=by
 revert onS;obtain ⟨x,y,z⟩:=f;cases x <;> cases y <;> cases z <;> decide +kernel
def choose (n:Nat)(b:Bool):Nat:=if b then n else 0
def cornerVertex (n:Nat)(q:F3):V3:=⟨choose n q.x,choose n q.y,choose n q.z⟩
theorem corner_iff (n:Nat)(v:V3)(hn:0<n):
 corner (flags n v)=true ↔ ∃q:F3,v=cornerVertex n q:=by
 constructor
 · intro h
   have h':(v.x=0 ∨ v.x=n) ∧ (v.y=0 ∨ v.y=n) ∧ (v.z=0 ∨ v.z=n):=by
     simpa [corner,flags,endpoint,and_assoc] using h
   refine ⟨⟨decide (v.x=n),decide (v.y=n),decide (v.z=n)⟩,?_⟩
   cases v;unfold cornerVertex choose;grind
 · rintro ⟨⟨x,y,z⟩,rfl⟩;cases x <;> cases y <;> cases z <;> simp [cornerVertex,choose,flags,endpoint,corner]
def cornerList:List F3:=[⟨false,false,false⟩,⟨true,false,false⟩,⟨false,true,false⟩,⟨true,true,false⟩,
 ⟨false,false,true⟩,⟨true,false,true⟩,⟨false,true,true⟩,⟨true,true,true⟩]
theorem corner_order (n:Nat)(hn:0<n):
 (cornerList.map (cornerVertex n)).length=8 ∧ (cornerList.map (cornerVertex n)).Nodup ∧
 ∀v,corner (flags n v)=true ↔ v∈cornerList.map (cornerVertex n):=by
 constructor
 · rfl
 constructor
 · have n0:n≠0:=by omega
   have z0:0≠n:=by omega
   simp [cornerList,cornerVertex,choose,V3.mk.injEq,n0,z0]
 · intro v;rw [corner_iff n v hn,List.mem_map]
   constructor
   · rintro ⟨⟨x,y,z⟩,rfl⟩
     exact ⟨⟨x,y,z⟩,by cases x <;> cases y <;> cases z <;> decide,rfl⟩
   · rintro ⟨q,_,hq⟩;exact ⟨q,hq.symm⟩
/-- An edge running along the third axis with two fixed transverse
coordinates: count its two adjacent surface squares, including edges
lying on genuine cube ridges. -/
def edgeVal (b c:Bool):Nat:=(if b then sides c else 0)+(if c then sides b else 0)
theorem edge_pair (x y:Bool)(s:(x||y)=true):edgeVal x y=2:=by
 revert s;cases x <;> cases y <;> decide +kernel
theorem mixed_product_hinge (x y u v:Bool)(s:(x||y)=true)(t:(u||v)=true):
 edgeVal x y*edgeVal u v=4:=by rw [edge_pair _ _ s,edge_pair _ _ t]
def faceTiles (n:Nat):Nat:=6*n*n
def hingeUnits (n m:Nat):Nat:=cornerList.length*faceTiles n+cornerList.length*faceTiles m
theorem total_quarter_turns (n m:Nat):hingeUnits n m=8*(6*n*n)+8*(6*m*m):=rfl
#print axioms angular_deficit
#print axioms corner_order
#print axioms mixed_product_hinge
end LQG.Continuum.ProductRegge
