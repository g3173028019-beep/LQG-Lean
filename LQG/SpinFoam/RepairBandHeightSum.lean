import LQG.SpinFoam.RepairBandDyadic
namespace LQG.SpinFoam.RepairBandPressure
open Finset Real
noncomputable section
set_option maxHeartbeats 200000
set_option maxRecDepth 10000
attribute [local irreducible] actualShells envelopeBox physicalHeight
variable {E:Type*} [NormedAddCommGroup E]

def heightOperator (a:ℕ → Shell → E)(l s c:ℕ):E :=
  ∑f∈actualShells l s c,a l f

lemma count_norm_bound {α:Type*} (S:Finset α)(a:α → E)(l s c B:ℕ)(C δ q:ℝ)
    (hC:0≤C)(hq0:0≤q)
    (hcard:S.card≤(l+s+c+1)^86)
    (hbound:∀ f∈S,
      ‖a f‖≤C*exp (δ*l)*((l:ℝ)+s+1)^B*(q*q)^s):
    ‖∑f∈S,a f‖≤
      (C*((c:ℝ)+1)^86)*exp (δ*l)*((l:ℝ)+s+1)^(B+86)*(q*q)^s := by
  let B₀:ℝ:=C*exp (δ*l)*((l:ℝ)+s+1)^B*(q*q)^s
  have hn:0≤B₀:=by dsimp [B₀];positivity
  have hc:((S.card:ℕ):ℝ)≤((l:ℝ)+s+c+1)^86:=by
    have h:((S.card:ℕ):ℝ)≤(((l+s+c+1)^86:ℕ):ℝ) := Nat.cast_le.mpr hcard
    simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_one] using h
  have hp:((l:ℝ)+s+c+1)^86≤(((c:ℝ)+1)*((l:ℝ)+s+1))^86:=by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (Nat.cast_nonneg (α:=ℝ) l),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (Nat.cast_nonneg (α:=ℝ) s)]
  calc
    _≤∑f∈S,‖a f‖:=norm_sum_le S _
    _≤∑f∈S,B₀:=sum_le_sum hbound
    _=(S.card:ℝ)*B₀:=by rw [sum_const,nsmul_eq_mul]
    _≤(((c:ℝ)+1)*((l:ℝ)+s+1))^86*B₀:=
      mul_le_mul_of_nonneg_right (hc.trans hp) hn
    _=_:=by
      unfold B₀
      rw [pow_add,mul_pow]
      generalize (q*q)^s=Q
      generalize ((l:ℝ)+s+1)^86=R
      generalize ((l:ℝ)+s+1)^B=P
      generalize ((c:ℝ)+1)^86=L
      ring

lemma actual_height_sum_bound (a:ℕ → Shell → E)(l s c B:ℕ)(C δ q:ℝ)
    (hC:0≤C)(hq0:0≤q)
    (hbound:∀ f∈actualShells l s c,
      ‖a l f‖≤C*exp (δ*l)*((l:ℝ)+s+1)^B*(q*q)^s):
    ‖heightOperator a l s c‖≤
      (C*((c:ℝ)+1)^86)*exp (δ*l)*((l:ℝ)+s+1)^(B+86)*(q*q)^s :=
  count_norm_bound (actualShells l s c) (a l) l s c B C δ q hC hq0
    (actual_shell_count l s c) hbound

#print axioms actual_height_sum_bound
end
end LQG.SpinFoam.RepairBandPressure
