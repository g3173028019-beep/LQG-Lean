import LQG.Kinematics.WilsonGraphFrame
/-! Actual trace identities and strata of the SU(2) two-petal character
body. The Fricke defect simultaneously measures the squared cross
product of the noncentral axes and the drop of the commutator trace
from its maximum value two. Thus its vanishing detects precisely the
commuting orbit boundary. -/
namespace LQG.Kinematics.PetalOrientation.Fricke
universe u
variable {R:Type u} [Lean.Grind.CommRing R]
def defect (x y z:R):R:=4-x*x-y*y-z*z+x*y*z
def coordD (p q:Q R):R:=defect p.tr q.tr (p.prod q).tr
def normCross (p q:Q R):R:=(p.v.cross q.v).dot (p.v.cross q.v)
theorem true_defect (p q:Q R) (hp:p.norm=1) (hq:q.norm=1):coordD p q=4*normCross p q:=by
  have h:=V.cross_gram p.v q.v p.v q.v
  rw [V.dot_comm q.v p.v] at h
  dsimp only [Q.norm] at hp hq
  dsimp only [coordD,defect,Q.tr,Q.prod,normCross]
  grind
theorem distance (a b:Q R) (ha:a.norm=1) (hb:b.norm=1):
    2-(a.prod b.bar).tr=(a.s-b.s)*(a.s-b.s)+(a.v.minus b.v).dot (a.v.minus b.v):=by
  dsimp [Q.norm,Q.prod,Q.bar,Q.tr,V.dot,V.minus,V.neg] at *;grind
theorem swap_vector (p q:Q R):(p.prod q).v.minus (q.prod p).v=V.scale 2 (p.v.cross q.v):=by
  apply V.ext <;> dsimp [Q.prod,V.minus,V.scale,V.plus,V.cross] <;> grind
theorem swap_scalar (p q:Q R):(p.prod q).s=(q.prod p).s:=by dsimp [Q.prod];rw [V.dot_comm];grind
def commutator (p q:Q R):Q R:=((p.prod q).prod p.bar).prod q.bar
theorem actual_commutator (p q:Q R) (hp:p.norm=1) (hq:q.norm=1):
    (commutator p q).tr=2-coordD p q:=by
  have e:commutator p q=(p.prod q).prod (q.prod p).bar:=by rw [Q.bar_prod,←Q.prod_assoc];rfl
  have n:(p.prod q).norm=1:=by rw [Q.norm_prod,hp,hq];grind
  have m:(q.prod p).norm=1:=by rw [Q.norm_prod,hq,hp];grind
  have h:=distance (p.prod q) (q.prod p) n m
  rw [swap_vector,swap_scalar,V.dot_scale,V.dot_scaleR] at h
  rw [e,true_defect _ _ hp hq];unfold normCross;grind
theorem commute_of_cross (p q:Q R) (h:p.v.cross q.v=V.zero):p.prod q=q.prod p:=by
  have v: (p.prod q).v=(q.prod p).v:=by
    apply (V.minus_zero_iff _ _).mp
    rw [swap_vector,h];apply V.ext <;> dsimp [V.scale,V.zero] <;> grind
  exact Q.ext (swap_scalar ..) (congrArg V.x v) (congrArg V.y v) (congrArg V.z v)
theorem boundary_iff [Euclidean R] (cinj:∀a b:R,2*a=2*b→a=b) (p q:Q R) (hp:p.norm=1) (hq:q.norm=1):
    coordD p q=0 ↔ p.prod q=q.prod p:=by
  constructor
  · intro d
    rw [true_defect _ _ hp hq] at d
    have dbl:2*normCross p q=0:=cinj _ _ (by grind)
    have n:normCross p q=0:=cinj _ _ (by grind)
    exact commute_of_cross _ _ (V.norm_null _ n)
  · intro e
    have h:=swap_vector p q
    rw [e] at h
    have z:=((V.minus_zero_iff _ _).mpr (rfl:(q.prod p).v=(q.prod p).v)).symm.trans h
    have x:=congrArg V.x z;have y:=congrArg V.y z;have t:=congrArg V.z z
    dsimp only [V.scale,V.zero] at x y t
    have cross:p.v.cross q.v=V.zero:=V.ext (cinj _ _ (by dsimp [V.zero];grind))
      (cinj _ _ (by dsimp [V.zero];grind)) (cinj _ _ (by dsimp [V.zero];grind))
    rw [true_defect _ _ hp hq,normCross,cross,V.dot_zero];grind
/-- For any formal base, the noncentral cross-section is an affine
disk: put the first internal vector on the x axis. The determinant-like
coordinate degeneracy is its vanishing radius, not an eigenvalue
ordering convention. -/
theorem disk_fiber (a b s u v:R) (ha:a*a+s*s=1) (hb:b*b+u*u+v*v=1):
    defect (2*a) (2*b) (2*(a*b-s*u))=4*s*s*v*v:=by
  let p:Q R:=⟨a,⟨s,0,0⟩⟩;let q:Q R:=⟨b,⟨u,v,0⟩⟩
  have hp:p.norm=1:=by dsimp [p,Q.norm,V.dot];grind
  have hq:q.norm=1:=by dsimp [q,Q.norm,V.dot];grind
  have k:=true_defect p q hp hq
  dsimp [p,q,coordD,Q.tr,Q.prod,normCross,V.cross,V.dot,defect] at k ⊢
  grind
#print axioms true_defect
#print axioms actual_commutator
#print axioms boundary_iff
#print axioms disk_fiber
end LQG.Kinematics.PetalOrientation.Fricke
