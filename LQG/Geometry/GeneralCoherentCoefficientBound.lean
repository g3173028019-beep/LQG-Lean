import LQG.Geometry.GeneralCoherentLocalBounds
namespace LQG.Geometry.GeneralCoherentCoefficientBound
noncomputable section
open Matrix Finset Complex
open LQG.Kinematics.Graph
open LQG.Geometry.GeneralCoherentEnvelope (base overlap)
open LQG.Geometry.GeneralCoherentInsertions (factor coeff)
open LQG.Geometry.GeneralCoherentLocalBounds
open LQG.Geometry.CoherentSaddlePhase (radius radius_nonneg)
open LQG.Geometry.PauliGrasp (Axis)

theorem product_bound {α:Type} (s:Finset α) (f:α→ℂ) {M:ℝ} (hM:0 ≤ M) (hf:∀i,‖f i‖ ≤ M) : ‖∏i∈s,f i‖ ≤ M^s.card := by
  rw [norm_prod]
  calc
    _ ≤ ∏i∈s,M := Finset.prod_le_prod₀ (s:=s) (f:=fun i=>‖f i‖) (g:=fun _=>M) (fun i _=>norm_nonneg _) (fun i _=>hf i)
    _ = _ := by simp

theorem product_diff {α:Type} [DecidableEq α] (s:Finset α) (f g:α→ℂ) {M E:ℝ} (hM:1 ≤ M) (hE:0 ≤ E)
    (hf:∀i,‖f i‖ ≤ M) (hg:∀i,‖g i‖ ≤ M) (hd:∀i,‖f i-g i‖ ≤ E) : ‖(∏i∈s,f i)-(∏i∈s,g i)‖ ≤ (s.card:ℝ)*M^s.card*E := by
  have hm:0 ≤ M:=by linarith
  induction s using Finset.induction_on with
  | empty=>simp
  | insert i s hi ih=>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi]
    have h : f i*(∏l∈s,f l)-g i*(∏l∈s,g l)=(f i-g i)*(∏l∈s,f l)+g i*((∏l∈s,f l)-(∏l∈s,g l)) := by ring
    rw [h]
    calc
      _ ≤ ‖(f i-g i)*(∏l∈s,f l)‖+‖g i*((∏l∈s,f l)-(∏l∈s,g l))‖ := norm_add_le _ _
      _ ≤ E*M^s.card+M*((s.card:ℝ)*M^s.card*E) := by
        simp only [norm_mul]
        exact add_le_add (mul_le_mul (hd i) (product_bound s f hm hf) (norm_nonneg _) hE) (mul_le_mul (hg i) ih (norm_nonneg _) hm)
      _ ≤ M*(E*M^s.card)+M*((s.card:ℝ)*M^s.card*E) := by
        apply add_le_add_left
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hM (show 0 ≤ E*M^s.card by positivity)
      _ = _ := by rw [Nat.cast_succ,pow_succ];ring

variable {ι:Type} [Fintype ι] [DecidableEq ι]
def classicalFactor (u:ι→SU2) (i:ι) : Option Axis→ℂ
  | none=>1
  | some a=>(μ u i a:ℂ)
def classicalCoeff (u:ι→SU2) (axes:ι→Option Axis) := ∏i,classicalFactor u i (axes i)
def firstConstant (ι:Type) [Fintype ι] : ℝ := 4*(Fintype.card ι:ℝ)*4^(Fintype.card ι)

theorem firstConstant_nonneg (ι:Type) [Fintype ι] : 0 ≤ firstConstant ι := by unfold firstConstant;positivity

theorem classicalFactor_bound (u:ι→SU2) (i:ι) (a:Option Axis) : ‖classicalFactor u i a‖ ≤ 1 := by
  cases a with
  | none=>simp [classicalFactor]
  | some a=>simpa only [classicalFactor,Complex.norm_real,Real.norm_eq_abs] using μ_abs u i a

theorem factor_bound (u:ι→SU2) (g:SU2) (i:ι) (a:Option Axis) : ‖factor u g i a‖ ≤ 4 := by
  cases a with
  | none=>exact (O_bound u g i).trans (by norm_num)
  | some a=>exact T_bound u g i a

theorem factor_relative (u:ι→SU2) (g:SU2) (i:ι) (a:Option Axis) : ‖factor u g i a-classicalFactor u i a*overlap u g i‖ ≤ 4*radius g := by
  cases a with
  | none=>simp only [factor,classicalFactor,one_mul,sub_self,norm_zero];positivity [radius_nonneg g]
  | some a=>exact T_relative u g i a

theorem coeff_bound (u:ι→SU2) (a:ι→Option Axis) (g:SU2) : ‖coeff u a g-classicalCoeff u a*base u g‖ ≤ firstConstant ι*radius g := by
  have hB(i:ι):‖classicalFactor u i (a i)*overlap u g i‖ ≤ 4 := by
    rw [norm_mul]
    exact (mul_le_mul (classicalFactor_bound u i (a i)) (O_bound u g i) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have h:=product_diff (univ:Finset ι) (fun i=>factor u g i (a i)) (fun i=>classicalFactor u i (a i)*overlap u g i) (M:=4) (E:=4*radius g) (by norm_num) (by positivity [radius_nonneg g]) (fun i=>factor_bound u g i (a i)) hB (fun i=>factor_relative u g i (a i))
  rw [Finset.prod_mul_distrib,Finset.card_univ] at h
  unfold coeff classicalCoeff base firstConstant
  calc
    _ ≤ (Fintype.card ι:ℝ)*4^(Fintype.card ι)*(4*radius g) := h
    _ = _ := by ring

theorem coeff_cont (u:ι→SU2) (a:ι→Option Axis) : Continuous (coeff u a) := by
  unfold coeff
  apply continuous_finsetProd
  intro i _
  cases h:a i with
  | none=>simpa only [h,factor] using O_cont u i
  | some a=>simpa only [h,factor] using T_cont u i a
#print axioms product_diff
#print axioms coeff_bound
#print axioms coeff_cont
end
end LQG.Geometry.GeneralCoherentCoefficientBound
