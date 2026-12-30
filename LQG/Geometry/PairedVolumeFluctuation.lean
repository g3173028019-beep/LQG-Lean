import LQG.Geometry.PairedVolumeTrace
import LQG.Geometry.FourFaceMeanSquareVolume
/-! Exact completely-mixed volume noise with unequal face pairs.
At fixed smaller spin, the answer is affine in the larger face
Casimir. This is a full-space trace, not a single coherent-seed fit. -/
namespace LQG.Geometry.PairedVolumeFluctuation
open Lean.Grind LQG.Geometry.PairedVolumeTrace LQG.Geometry.FourFaceVolumeTrace
open LQG.Geometry.FourFaceFiniteTransform LQG.Geometry.LegendreSchwingerChart
set_option maxHeartbeats 2100000

def numerator (a b x:Rat) :=
 let h:=x*(x+1)
 h*(35*a^2*b^2*(h+1)-7*(a^2+b^2)*(3*h^2+h+1)+15*h^3-6*h^2+3*h+3)
def primitive (a b:Rat) (k:Nat) := numerator a b k/(210*wt k)
def result (a b:Rat) := (a^2-1)*(4*a^2-1)*(a^2+3)+7*(b^2-a^2)*(a^4-1)
theorem p_rule (a b:Rat) (k:Nat) : 210*wt k*primitive a b k=numerator a b k :=
 divide _ _ (productNz _ _ (by decide) (wtPos k))
theorem jump (m p k:Nat) :
 let a:Rat:=m+1;let b:Rat:=(m:Rat)+p+1
 primitive a b (k+1)-primitive a b k=ell m p (k+1) := by
 let a:Rat:=(m:Rat)+1;let b:=a+(p:Rat)
 have yy:(m:Rat)+p+1=b:=by dsimp [a,b];grind
 change primitive ((m:Rat)+1) _ (k+1)-primitive _ _ k=_
 rw [yy];change primitive a b (k+1)-primitive a b k=_
 have nz:210*wt k*wt (k+1)≠0:=productNz _ _ (OrderedRing.mul_pos (by decide) (wtPos k)) (wtPos _)
 apply cancel _ _ _ nz
 calc _ = wt k*(210*wt (k+1)*primitive a b (k+1))-wt (k+1)*(210*wt k*primitive a b k) := by grind
      _ = wt k*numerator a b (k+1)-wt (k+1)*numerator a b k := by rw [p_rule,p_rule];simp only [Semiring.natCast_succ]
      _ = 210*(wt k*wt (k+1)*ell m p (k+1)) := by
         rw [weight_product];simp only [wt,numerator,a,b,Semiring.natCast_succ,Semiring.natCast_add];grind
      _ = _ := by grind

theorem telescoped (m p k:Nat) :
 sums (k+1) (ell m p)=primitive ((m:Rat)+1) ((m:Rat)+p+1) k := by
 induction k with
 | zero=>simp [sums,ell,primitive,numerator,Field.div_eq_mul_inv] <;> grind
 | succ k ih=>rw [sums,ih];have h:=jump m p k;grind

theorem exact_variance (m p:Nat) : 1680*Q2 m p=result ((m:Rat)+1) ((m:Rat)+p+1) := by
 let a:Rat:=(m:Rat)+1;let b:Rat:=(m:Rat)+p+1
 have hp:=p_rule a b m
 have rn:=OrderedRing.natCast_nonneg (R:=Rat) (a:=m)
 have pos:0<16*a:=by dsimp [a];grind
 have eq:=divide (sums (m+1) (diag m p)) (16*a) (by grind)
 change 16*a*Q2 m p=_ at eq;rw [trace_twice,telescoped] at eq
 have nz:210*wt m*(16*a)≠0:=productNz _ _ (OrderedRing.mul_pos (by decide) (wtPos m)) pos
 apply cancel _ _ _ nz
 calc _ = 1680*(210*wt m)*(16*a*Q2 m p) := by grind
      _ = 3360*(210*wt m*primitive a b m) := by rw [eq];dsimp [a,b];grind
      _ = _ := by rw [hp];unfold wt numerator result;dsimp [a,b];grind

/-- Mixed variance enhancement relative to all four at the smaller
spin; p is the excess doubled spin of each larger leg. -/
theorem excess (m p:Nat) :
 240*(Q2 m p-LQG.Geometry.FourFaceVolumeTrace.meanQ2 m)=
 ((((m:Rat)+p+1)^2-((m:Rat)+1)^2)*(((m:Rat)+1)^4-1)) := by
 have h:=exact_variance m p;have u:=LQG.Geometry.FourFaceMeanSquareVolume.mean_formula m
 unfold result at h;unfold LQG.Geometry.FourFaceMeanSquareVolume.result at u;grind
theorem half_pair (p:Nat) : 16*Q2 1 p=((p:Rat)+2)^2-1 := by
 have z:=exact_variance 1 p;unfold result at z;grind
#print axioms exact_variance
#print axioms excess
end LQG.Geometry.PairedVolumeFluctuation
