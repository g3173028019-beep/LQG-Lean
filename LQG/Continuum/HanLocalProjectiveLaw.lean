import Std
/-! Nonabelian finite patch estimate for the physical projective law.
Moving an axis step across an ordered tail bounds the HOLONOMY defect
by the measured elementary face distances, not edge independence.
For G=SU(2)/{±I} and its bi-invariant chordal distance the left side
is the error of the actual compact edge from the tree pure gauge. -/
namespace LQG.Continuum.LocalProjective
open Lean.Grind Std
structure Ops (G : Type) where
 unit : G
 mul : G → G → G
 inv : G → G
 assoc : ∀ a b c, mul (mul a b) c=mul a (mul b c)
 left : ∀ a, mul unit a=a
 right : ∀ a, mul a unit=a
 invL : ∀ a, mul (inv a) a=unit
 invR : ∀ a, mul a (inv a)=unit
structure Dist (O : Ops G) (R : Type) [CommRing R] [LE R] where
 d : G → G → R
 refl : ∀ a, d a a=0
 left : ∀ a b c, d (O.mul a b) (O.mul a c)=d b c
 right : ∀ a b c, d (O.mul b a) (O.mul c a)=d b c
 tri : ∀ a b c, d a c ≤ d a b+d b c
variable {G X I R : Type} (O : Ops G) [CommRing R] [LE R] [LT R]
 [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] (B : Dist O R)
structure Grid (X I G : Type) where
 step : X → I → X
 square : ∀ x i j, step (step x i) j=step (step x j) i
 edge : X → I → G
variable (A:Grid X I G)
def finish (x:X) : List I → X
 | []=>x
 | j::s=>finish (A.step x j) s
def path (x:X) : List I → G
 | []=>O.unit
 | j::s=>O.mul (A.edge x j) (path (A.step x j) s)
theorem face_metric (u v:G) : B.d u v=B.d (O.mul u (O.inv v)) O.unit:=by
 have H:=B.right (O.inv v) u v
 rw [O.invR] at H;exact H.symm
def face (x:X)(i j:I):R:=
 B.d (O.mul (A.edge x j) (A.edge (A.step x j) i))
     (O.mul (A.edge x i) (A.edge (A.step x i) j))
def strip (x:X)(i:I):List I → R
 | []=>0
 | j::s=>face O B A x i j+strip (A.step x j) i s
/-- Cost of moving one step before a tail, with exact moving endpoints
and hence the correct parallel transports on a curved lattice. -/
theorem strip_estimate (x:X)(i:I)(s:List I):
 B.d (O.mul (path O A x s) (A.edge (finish A x s) i))
     (O.mul (A.edge x i) (path O A (A.step x i) s)) ≤ strip O B A x i s:=by
 induction s generalizing x with
 | nil=>simp [path,finish,strip,O.left,O.right,B.refl]
 | cons j s ih=>
   let xj:=A.step x j
   let xi:=A.step x i
   let y:=A.step xj i
   let tail:=path O A y s
   let a:=O.mul (path O A x (j::s)) (A.edge (finish A x (j::s)) i)
   let mid:=O.mul (O.mul (A.edge x j) (A.edge xj i)) tail
   let z:=O.mul (A.edge x i) (path O A xi (j::s))
   have E:B.d a mid≤strip O B A xj i s:=by
     dsimp [a,mid,path,finish,tail,y,xj]
     simp only [O.assoc,B.left];exact ih (A.step x j)
   have F:B.d mid z=face O B A x i j:=by
     dsimp [mid,z,path,face,tail,y,xi,xj]
     rw [←O.assoc (A.edge x i), A.square x j i,B.right]
   have Q:=B.tri a mid z
   change B.d a z ≤ face O B A x i j+strip O B A xj i s
   grind
/-- Pull the two root-to-vertex paths back to a single physical chord.
In particular zero face cost forces the actual flat projective edge. -/
theorem pure_chord_metric (h₀ h₁ u:G):
 B.d u (O.mul (O.inv h₀) h₁)=B.d (O.mul h₀ u) h₁:=by
 have Q:=B.left h₀ u (O.mul (O.inv h₀) h₁)
 rw [←O.assoc,O.invR,O.left] at Q;exact Q.symm
#print axioms strip_estimate
#print axioms pure_chord_metric
end LQG.Continuum.LocalProjective
