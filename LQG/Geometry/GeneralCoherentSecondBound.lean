import LQG.Geometry.GeneralCoherentSecondInsertions
import LQG.Geometry.GeneralCoherentCoefficientBound
namespace LQG.Geometry.GeneralCoherentSecondBound
noncomputable section
open Matrix Finset Complex
open LQG.Kinematics.Graph
open LQG.Kinematics.Graph.SpinDiff (half)
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.SpinParity (index)
open LQG.Geometry.CoherentFundamentalBounds (column_unit transition_bound product_entry half_entry)
open LQG.Geometry.GeneralCoherentEnvelope (overlap base)
open LQG.Geometry.CoherentSaddlePhase (radius radius_nonneg)
open LQG.Geometry.GeneralCoherentInsertions (factor T coeff)
open LQG.Geometry.GeneralCoherentCoefficientBound
open LQG.Geometry.GeneralCoherentLocalBounds (O_bound T_bound O_cont T_cont transition_cont)
open LQG.Geometry.GeneralCoherentSecondInsertions
variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem U_bound (u:ι→SU2) (g:SU2) (i:ι) (a b:Axis) : ‖U u g i a b‖≤8 := by
  simpa only [U,show (4:ℝ)*2=8 by norm_num] using transition_bound _ _ (half (index a)*half (index b)) 2 (by norm_num) (column_unit (u i)) (column_unit (g*u i)) (product_entry (half_entry _) (half_entry _))

theorem factored_bound (u:ι→SU2) (g:SU2) (i:ι) (a b:Option Axis) :
    ‖factor u g i a*factor u g i b‖≤16 := by
  rw [norm_mul]
  exact (mul_le_mul (factor_bound u g i a) (factor_bound u g i b) (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem exchange (n:ℕ) (u:ι→SU2) (g:SU2) (i:ι) (a b:Option Axis) :
    ‖orderedFactor n u g i a b-factor u g i a*factor u g i b‖≤24/(n+2:ℝ) := by
  cases a with
  | none => cases b <;> simp only [orderedFactor,sub_self,norm_zero] <;> positivity
  | some a =>
    cases b with
    | none => simp only [orderedFactor,sub_self,norm_zero]; positivity
    | some b =>
      have hU : ‖U u g i a b*overlap u g i‖≤8 := by
        rw [norm_mul]
        exact (mul_le_mul (U_bound u g i a b) (O_bound u g i) (norm_nonneg _) (by norm_num)).trans (by norm_num)
      have hT : ‖T u g i a*T u g i b‖≤16 := factored_bound u g i (some a) (some b)
      have hn : (n+2:ℂ)=((n+2:ℝ):ℂ) := by push_cast;rfl
      simp only [orderedFactor,factor,add_sub_cancel_left]
      rw [norm_div,hn,Complex.norm_of_nonneg (by positivity)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (norm_sub_le _ _).trans (by linarith only [hU,hT])

theorem ordered_bound (n:ℕ) (u:ι→SU2) (g:SU2) (i:ι) (a b:Option Axis) :
    ‖orderedFactor n u g i a b‖≤40 := by
  have hd : 24/(n+2:ℝ)≤24 := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [show (0:ℝ)≤n by positivity])
  have h:=norm_add_le (orderedFactor n u g i a b-factor u g i a*factor u g i b) (factor u g i a*factor u g i b)
  rw [sub_add_cancel] at h
  linarith only [h,exchange n u g i a b,hd,factored_bound u g i a b]

def targetFactor (u:ι→SU2) (g:SU2) (i:ι) (a:Option Axis) := classicalFactor u i a*overlap u g i

theorem target_bound (u:ι→SU2) (g:SU2) (i:ι) (a:Option Axis) :
    ‖targetFactor u g i a‖≤1 := by
  rw [targetFactor,norm_mul]
  exact (mul_le_mul (classicalFactor_bound u i a) (O_bound u g i) (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem relative (n:ℕ) (u:ι→SU2) (g:SU2) (i:ι) (a b:Option Axis) :
    ‖orderedFactor n u g i a b-targetFactor u g i a*targetFactor u g i b‖≤
      24/(n+2:ℝ)+20*radius g := by
  let x:=factor u g i a;let y:=factor u g i b
  let x':=targetFactor u g i a;let y':=targetFactor u g i b
  have h1:‖(x-x')*y‖≤(4*radius g)*4 := by
    rw [norm_mul]
    exact mul_le_mul (factor_relative u g i a) (factor_bound u g i b) (norm_nonneg _) (by positivity [radius_nonneg g])
  have h2:‖x'*(y-y')‖≤1*(4*radius g) := by
    rw [norm_mul]
    exact mul_le_mul (target_bound u g i a) (factor_relative u g i b) (norm_nonneg _) (by norm_num)
  have h3:x*y-x'*y'=(x-x')*y+x'*(y-y') := by ring
  have he:‖x*y-x'*y'‖≤20*radius g := by rw [h3];exact (norm_add_le _ _).trans (by linarith only [h1,h2])
  change ‖orderedFactor n u g i a b-x'*y'‖≤_
  rw [←sub_add_sub_cancel (orderedFactor n u g i a b) (x*y) (x'*y')]
  exact (norm_add_le _ _).trans (add_le_add (exchange n u g i a b) he)

def cardCap (ι:Type) [Fintype ι] : ℝ := (Fintype.card ι:ℝ)*40^(Fintype.card ι)
theorem cardCap_nonneg (ι:Type) [Fintype ι] : 0≤cardCap ι := by unfold cardCap;positivity

theorem pair_error (n:ℕ) (u:ι→SU2) (a b:ι→Option Axis) (g:SU2) :
    ‖pairCoeff n u a b g-classicalCoeff u a*classicalCoeff u b*(base u g)^2‖≤
      (24*cardCap ι)/(n+2:ℝ)+(20*cardCap ι)*radius g := by
  have ht(i:ι):‖targetFactor u g i (a i)*targetFactor u g i (b i)‖≤40 := by
    rw [norm_mul];exact (mul_le_mul (target_bound u g i _) (target_bound u g i _) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have h:=product_diff (univ:Finset ι) (fun i=>orderedFactor n u g i (a i) (b i))
    (fun i=>targetFactor u g i (a i)*targetFactor u g i (b i)) (M:=40)
    (E:=24/(n+2:ℝ)+20*radius g) (by norm_num) (by positivity [radius_nonneg g])
    (fun i=>ordered_bound n u g i _ _) ht (fun i=>relative n u g i _ _)
  simp only [Finset.card_univ,targetFactor,Finset.prod_mul_distrib] at h
  have he : (∏i,classicalFactor u i (a i))*(∏i,overlap u g i)*
      ((∏i,classicalFactor u i (b i))*(∏i,overlap u g i))=
      classicalCoeff u a*classicalCoeff u b*(base u g)^2 := by unfold classicalCoeff base;ring
  rw [he] at h
  calc
    _≤(Fintype.card ι:ℝ)*40^(Fintype.card ι)*(24/(n+2:ℝ)+20*radius g) := h
    _=_ := by unfold cardCap;ring

theorem pair_cont (n:ℕ) (u:ι→SU2) (a b:ι→Option Axis) : Continuous (pairCoeff n u a b) := by
  unfold pairCoeff
  apply continuous_finsetProd
  intro i _
  cases ha:a i with
  | none =>
    cases hb:b i <;> simp only [ha,hb,orderedFactor,factor]
    · exact (O_cont u i).mul (O_cont u i)
    · exact (O_cont u i).mul (T_cont u i _)
  | some p =>
    cases hb:b i with
    | none => simp only [ha,hb,orderedFactor,factor];exact (T_cont u i p).mul (O_cont u i)
    | some q =>
      simp only [ha,hb,orderedFactor]
      exact ((T_cont u i p).mul (T_cont u i q)).add
        ((((transition_cont _ (half (index p)*half (index q)) (u i)).mul (O_cont u i)).sub ((T_cont u i p).mul (T_cont u i q))).div_const _)
#print axioms exchange
#print axioms pair_error
#print axioms pair_cont
end
end LQG.Geometry.GeneralCoherentSecondBound
