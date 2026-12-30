import LQG.Geometry.TetraShapePolarization
/-! Complete shape tomography of the K=2 singlet sector of four j=1/2
faces. Three pair-singlet weights alone leave an orientation ambiguity.
One oriented grasp resolves the missing imaginary coherence. For arbitrary
mixtures the attainable readouts obey an ellipsoid inequality whose
nonnegative slack is an explicit sum of complex 2-by-2 minors. -/
namespace LQG.Geometry.TetraShapeTomography
open Lean.Grind Std
open LQG.Geometry.TetraShapeMagnetic LQG.Geometry.TetraShapePolarization
variable {R:Type} [CommRing R]
attribute [local instance] Ring.intCast Semiring.natCast

def realSum (O:Ob) (s:List (State R)) := sumF s (realRead O)
def imagSum (O:Ob) (s:List (State R)) := sumF s (imagRead O)
def H (s:List (State R)) := realSum .identity s
/-- Twice the actual unnormalized pair-singlet probability. -/
def B1 (s:List (State R)) := realSum (.pair 0 1) s
def B2 (s:List (State R)) := realSum (.pair 1 2) s
def B3 (s:List (State R)) := realSum (.pair 0 2) s
/-- Four times the actual unnormalized oriented triple. -/
def Q4 (s:List (State R)) := -imagSum .orient s

theorem mixture_readings (s:List (State R)) :
    H s=4*sumF s X+12*sumF s Y ∧ B1 s=8*sumF s X ∧
    B2 s=2*sumF s X-12*sumF s C+18*sumF s Y ∧
    B3 s=2*sumF s X+12*sumF s C+18*sumF s Y ∧ Q4 s=24*sumF s D := by
  induction s with
  | nil=>simp [H,B1,B2,B3,Q4,realSum,imagSum,sumF];grind
  | cons z s ih=>
    have hz:=all_readings z
    simp only [H,B1,B2,B3,Q4,realSum,imagSum,sumF,List.map_cons,List.sum_cons] at ih ⊢
    grind

def reMinor (v w:State R) := v.x*w.y-v.xi*w.yi-w.x*v.y+w.xi*v.yi
def imMinor (v w:State R) := v.x*w.yi+v.xi*w.y-w.x*v.yi-w.xi*v.y
def minorNorm (v w:State R) := (reMinor v w)^2+(imMinor v w)^2
def spread : List (State R)→R
  | []=>0 | v::s=>sumF s (minorNorm v)+spread s

theorem minor_id (v w:State R) :
   X v*Y w+Y v*X w-2*C v*C w-2*D v*D w=minorNorm v w := by
  unfold X Y C D minorNorm reMinor imMinor;grind
theorem single_id (v:State R) : X v*Y v=(C v)^2+(D v)^2 := by
  unfold X Y C D;grind
theorem cross_sum (v:State R) (s:List (State R)) :
    sumF s (minorNorm v)=X v*sumF s Y+Y v*sumF s X-2*C v*sumF s C-2*D v*sumF s D := by
  induction s with
  | nil=>simp [sumF];grind
  | cons w s ih=>simp only [sumF,List.map_cons,List.sum_cons] at ih ⊢;rw [←minor_id];grind

theorem lagrange (s:List (State R)) :
    sumF s X*sumF s Y-(sumF s C)^2-(sumF s D)^2=spread s := by
  induction s with
  | nil=>simp [sumF,spread];grind
  | cons v s ih=>
    have h:=single_id v;have hw:=cross_sum v s
    simp only [spread,sumF,List.map_cons,List.sum_cons] at ih hw ⊢;grind

/-- Normalized form: sum_i(2p_i−1)^2+8⟨Q⟩² ≤ 3/2. The exact slack
is 288 spread/H². Equality for every pure singlet. -/
theorem exact_ellipsoid (s:List (State R)) :
    3*(H s)^2-2*((B1 s-H s)^2+(B2 s-H s)^2+(B3 s-H s)^2)-(Q4 s)^2=576*spread s := by
  have h:=mixture_readings s;have hh:=lagrange s
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,←hh];grind

theorem reconstruct (s:List (State R)) :
    B1 s=8*sumF s X ∧ 2*H s-B1 s=24*sumF s Y ∧
    B3 s-B2 s=24*sumF s C ∧ Q4 s=24*sumF s D ∧ B1 s+B2 s+B3 s=3*H s := by
  have h:=mixture_readings s;grind

/-- Complex conjugation leaves all three scalar readings fixed and
reverses orientation. The pair-only ambiguity is physically realized. -/
def conj (v:State R) : State R := ⟨v.x,-v.xi,v.y,-v.yi⟩
theorem conjugates (s:List (State R)) :
    H (s.map conj)=H s ∧ B1 (s.map conj)=B1 s ∧ B2 (s.map conj)=B2 s ∧
    B3 (s.map conj)=B3 s ∧ Q4 (s.map conj)= -Q4 s := by
  have p:sumF (s.map conj) X=sumF s X ∧ sumF (s.map conj) Y=sumF s Y ∧
    sumF (s.map conj) C=sumF s C ∧ sumF (s.map conj) D= -sumF s D := by
    induction s with
    | nil=>simp [sumF];grind
    | cons x xs ih=>
      have hx:X (conj x)=X x ∧ Y (conj x)=Y x ∧ C (conj x)=C x ∧ D (conj x)= -D x := by
        unfold X Y C D conj;dsimp only;grind
      simp only [List.map_cons,sumF,List.sum_cons,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2] at ih ⊢;grind
  have h:=mixture_readings s;have h':=mixture_readings (s.map conj)
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem nonnegative (s:List (State R)) : 0≤spread s := by
  have pos (u v:State R) : 0≤minorNorm u v := by
    have sq (x:R) : 0≤x^2 := by
      by_cases h:0≤x
      · have hh:=OrderedRing.mul_nonneg h h;grind
      · have hh:=OrderedRing.mul_nonneg_of_nonpos_of_nonpos (show x≤0 by grind) (show x≤0 by grind);grind
    have h:=sq (reMinor u v);have h':=sq (imMinor u v);unfold minorNorm;grind
  induction s with
  | nil=>exact le_refl _
  | cons u s ih=>
    have h:=CoherentGaussSupport.sum_pos s (minorNorm u) (fun v _=>pos u v)
    change 0≤((s.map (minorNorm u)).sum)+spread s;grind

theorem mixed_bound (s:List (State R)) :
    2*((B1 s-H s)^2+(B2 s-H s)^2+(B3 s-H s)^2)+(Q4 s)^2≤3*(H s)^2 := by
  have h:=exact_ellipsoid s;have hz:=nonnegative s;grind

#print axioms exact_ellipsoid
#print axioms reconstruct
#print axioms mixed_bound
end LQG.Geometry.TetraShapeTomography
