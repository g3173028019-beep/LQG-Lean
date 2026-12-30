import LQG.Geometry.DipoleBalancedStep
/-! Actual balanced projected-spin survival has a Gaussian-in-spin Euler
profile. An exact nonasymptotic envelope is sufficient for the full
diffusive window (t proportional to the square root of bundle size).
Only standard real Euler convergence is needed to translate the rational
profile into an exponential law; no real analysis is imported here. -/
namespace LQG.Geometry.DipoleDiffusionProfile
open Lean.Grind Std
open LQG.Geometry.DipoleSpinSurvival LQG.Geometry.DipoleFluxTailBounds
open LQG.Geometry.DipoleBalancedStep LQG.Geometry.DipoleGeometricLimit

def base (a b:Nat) : Rat := (1-p a)*(1-p b)
def scaleErr (a b:Nat) : Rat := (p a)^2+(p b)^2

theorem contract (w z E:Rat) (hw0:0≤w) (hw1:w≤1) (he:0≤E) (hz:-E≤z ∧ z≤E) :
    -E≤w*z ∧ w*z≤E := by
  have lo:=OrderedRing.mul_le_mul_of_nonneg_left hz.1 hw0
  have hi:=OrderedRing.mul_le_mul_of_nonneg_left hz.2 hw0
  have eb:=OrderedRing.mul_le_mul_of_nonneg_right hw1 he
  constructor <;> grind

theorem product_error (x y z w E F:Rat) (hy0:0≤y) (hy1:y≤1) (hz0:0≤z) (hz1:z≤1)
    (hE:0≤E) (hF:0≤F) (h1:-E≤x-z ∧ x-z≤E) (h2:-F≤y-w ∧ y-w≤F) :
    -(E+F)≤x*y-z*w ∧ x*y-z*w≤E+F := by
  have h3:=contract y (x-z) E hy0 hy1 hE h1
  have h4:=contract z (y-w) F hz0 hz1 hF h2
  constructor <;> grind

theorem sq_nn (x:Rat) : 0≤x^2 := by
  by_cases h:0≤x
  · have z:=OrderedRing.mul_nonneg h h;grind
  · have z:=OrderedRing.mul_nonneg_of_nonpos_of_nonpos (show x≤0 by grind) (show x≤0 by grind);grind

theorem base_props (a b:Nat) : 0≤base a b ∧ base a b≤1 ∧ 0≤scaleErr a b := by
  have ha:=p_unit a;have hb:=p_unit b
  have he:=OrderedRing.mul_nonneg (show 0≤1-p a by grind) (show 0≤1-p b by grind)
  have hf:=OrderedRing.mul_le_mul_of_nonneg_left (show 1-p b≤1 by grind) (show 0≤1-p a by grind)
  have s:=sq_nn (p a);have s':=sq_nn (p b)
  unfold base scaleErr;constructor <;> grind

theorem step (a b t:Nat) (ht:t≤min a b) :
    let r:=rate a t*rate b t
    let l:=2*t+1
    let E:=(2*(t:Rat)+1)^2*scaleErr a b;
    -E≤r-(base a b)^l ∧ r-(base a b)^l≤E := by
  let l:=2*t+1
  let L:=2*(t:Rat)+1
  have x:=error_step a t (by omega);have y:=error_step b t (by omega)
  have hR:=ratio_linear b t (by omega)
  have x0:=p_unit a
  have hP:=pow_unit (1-p a) (by grind) (by grind) l
  have zx:=OrderedRing.mul_nonneg (sq_nn L) (sq_nn (p a))
  have zy:=OrderedRing.mul_nonneg (sq_nn L) (sq_nn (p b))
  have hr:=product_error (rate a t) (rate b t) ((1-p a)^l) ((1-p b)^l) _ _
    hR.1 hR.2.1 hP.1 hP.2 zx zy x y
  simp only [base,CommSemiring.mul_pow,scaleErr];dsimp only [l,L] at hr;constructor <;> grind

theorem cut_step (a b t:Nat) : surv a b 0 (t+1)=surv a b 0 t*(rate a t*rate b t) := by
  simp only [surv,rate,Nat.add_zero,Field.div_eq_mul_inv,Field.inv_mul];grind

/-- For t≤min(a,b)+1,
  |Pr(j≥t) - [(1−1/(a+1))(1−1/(b+1))]^(t²)|
    ≤ 4 t³ ((a+1)^−2+(b+1)^−2).
In particular for a,b~n and t~sqrt(n) the explicit absolute error
goes to zero like n^(-1/2), not just an uncontrolled leading ansatz. -/
theorem diffusive_profile (a b t:Nat) (ht:t≤min a b+1) :
    let E:=4*(t:Rat)^3*scaleErr a b;
    -E≤surv a b 0 t-(base a b)^(t*t) ∧ surv a b 0 t-(base a b)^(t*t)≤E := by
  induction t with
  | zero=>simp only [Nat.zero_mul,surv,Semiring.pow_zero,Semiring.natCast_zero];constructor <;> grind
  | succ t ih=>
    have hI:=ih (by omega)
    have hg:=step a b t (by omega)
    have ba:=base_props a b
    have pa:=pow_unit (base a b) ba.1 ba.2.1 (t*t)
    have hb:=ratio_linear b t (by omega)
    have ha:=ratio_linear a t (by omega)
    have pg:=OrderedRing.mul_nonneg ha.1 hb.1
    have ug:=OrderedRing.mul_le_mul_of_nonneg_left hb.2.1 ha.1
    have t0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=t)
    have s0:=sq_nn (t:Rat)
    have t3:=OrderedRing.mul_nonneg t0 s0
    have epos:=OrderedRing.mul_nonneg (show 0≤4*(t:Rat)^3 by grind) ba.2.2
    have fpos:=OrderedRing.mul_nonneg (sq_nn (2*(t:Rat)+1)) ba.2.2
    have he:=product_error (surv a b 0 t) (rate a t*rate b t) ((base a b)^(t*t))
      ((base a b)^(2*t+1)) _ _ pg (by grind) pa.1 pa.2 epos fpos hI hg
    have exp:(t+1)*(t+1)=t*t+(2*t+1):=by grind
    rw [cut_step,exp,Semiring.pow_add]
    have uu:0≤8*(t:Rat)^2+8*(t:Rat)+3:=by grind
    have hu:=OrderedRing.mul_nonneg uu ba.2.2
    simp only [Semiring.natCast_succ];constructor <;> grind

#print axioms step
#print axioms diffusive_profile
end LQG.Geometry.DipoleDiffusionProfile
