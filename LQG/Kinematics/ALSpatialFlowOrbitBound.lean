import Std.Tactic
/-! Finite Bessel bound on the genuinely translated AL spin-network
orbit.  It is needed even for non-cylindrical vectors: infinitely
many arbitrarily close orthogonal translates exclude a nonzero
coefficient in any norm-continuous vector.  Realification handles
the real and imaginary overlaps of complex spin networks separately. -/
namespace LQG.Kinematics.SpatialOrbitBound
open Lean.Grind
variable {R:Type}[CommRing R] {X:Type}
structure Coordinates (R X:Type) [CommRing R] where
 ip:X→X→R
 sub:X→X→X
 mul:R→X→X
 sym:∀ x y,ip x y=ip y x
 subL:∀ x y z,ip (sub x y) z=ip x z-ip y z
 mulL:∀ c x y,ip (mul c x) y=c*ip x y
def cut (H:Coordinates R X)(v x:X):X:=H.sub v (H.mul (H.ip v x) x)
def ortho (H:Coordinates R X) : List X→Prop
 | []=>True
 | x::xs=>H.ip x x=1 ∧ (∀y∈xs,H.ip x y=0) ∧ ortho H xs
def score (H:Coordinates R X)(v:X) : List X→R
 | []=>0
 | x::xs=>(H.ip v x)^2+score H v xs
theorem cut_overlap (H:Coordinates R X)(v x y:X):
 H.ip (cut H v x) y=H.ip v y-H.ip v x*H.ip x y:=by
 simp only [cut,H.subL,H.mulL]
theorem cut_norm (H:Coordinates R X)(v x:X)(hx:H.ip x x=1):
 H.ip (cut H v x) (cut H v x)=H.ip v v-(H.ip v x)^2:=by
 rw [cut_overlap,H.sym v (cut H v x),H.sym x (cut H v x),cut_overlap,cut_overlap,hx,
     H.sym x v]
 grind
theorem score_eq (H:Coordinates R X)(v w:X)(xs:List X)(h:∀y∈xs,H.ip v y=H.ip w y):
 score H v xs=score H w xs:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>
   have hx:=h x (by simp);have ht:=ih (fun y hy=>h y (by simp [hy]))
   simp only [score,hx,ht]
def residual (H:Coordinates R X)(v:X):List X→X
 | []=>v
 | x::xs=>residual H (cut H v x) xs
theorem exact_pythagoras (H:Coordinates R X)(xs:List X)(v:X)(o:ortho H xs):
 H.ip (residual H v xs) (residual H v xs)+score H v xs=H.ip v v:=by
 induction xs generalizing v with
 | nil=>dsimp [residual,score];grind
 | cons x xs ih=>
   obtain ⟨hx,hperp,ht⟩:=o
   have h_rest:=ih (cut H v x) ht
   have hs:score H (cut H v x) xs=score H v xs:=by
     apply score_eq;intro y hy;rw [cut_overlap,hperp y hy];grind
   rw [hs,cut_norm H v x hx] at h_rest
   dsimp [residual,score];grind
section
variable [LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
theorem finite_orbit_bound (H:Coordinates R X)(nonneg:∀x,0≤H.ip x x)
 (v:X)(xs:List X)(o:ortho H xs):score H v xs≤H.ip v v:=by
 have h:=exact_pythagoras H xs v o
 have p:=nonneg (residual H v xs);grind
end
#print axioms cut_norm
#print axioms exact_pythagoras
#print axioms finite_orbit_bound
end LQG.Kinematics.SpatialOrbitBound

