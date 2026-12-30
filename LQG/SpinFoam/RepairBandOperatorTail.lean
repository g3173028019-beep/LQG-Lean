import LQG.SpinFoam.RepairBandHeightSum
namespace LQG.SpinFoam.RepairBandPressure
open Finset Real Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 200000
set_option maxRecDepth 10000
attribute [local irreducible] actualShells envelopeBox physicalHeight

variable {E:Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- From the original physical per-shell bound (the explicit local
map estimates plus arbitrary D-loss), derive the full actual omitted
norm tail on the original grouping, not on a fixed radial window. -/
theorem normalized_actual_band_tail (a:ℕ → Shell → E)(B c:ℕ)(C δ q:ℝ)
    (hC:0≤C)(hδ:0≤δ)(hq0:0<q)(hq1:q<1)
    (hbound:∀l s f,f∈actualShells l s c → 
      ‖a l f‖≤C*exp (δ*l)*((l:ℝ)+s+1)^B*(q*q)^s):
    ∃ K:ℝ,0≤K∧∀l k:ℕ,
      Summable (fun s:ℕ=>if k≤s then ‖heightOperator a l s c‖ else 0) ∧
      (∑'s:ℕ,if k≤s then ‖heightOperator a l s c‖ else 0)≤
        K*exp (δ*l)*((l:ℝ)+1)^(B+86)*q^k := by
  obtain ⟨C',hC',hTail⟩:=dyadic_height_tail (B+86) q hq0 hq1
  let A:ℝ:=C*((c:ℝ)+1)^86
  have hA:0≤A:=by unfold A;positivity
  refine ⟨A*C',mul_nonneg hA hC',?_⟩
  intro l k
  have he(s:ℕ):‖heightOperator a l s c‖≤
      A*exp (δ*l)*((l:ℝ)+s+1)^(B+86)*(q*q)^s :=
    actual_height_sum_bound a l s c B C δ q hC hq0.le (hbound l s)
  have hpos(s:ℕ):0≤(if k≤s then ‖heightOperator a l s c‖ else 0):=by
    split_ifs <;> positivity
  have hce(s:ℕ):(if k≤s then ‖heightOperator a l s c‖ else 0)≤
      (A*exp (δ*l))*(if k≤s then ((l:ℝ)+s+1)^(B+86)*(q*q)^s else 0):=by
    split_ifs with hs
    · simpa only [mul_assoc] using he s
    · simp
  have hsum:=((hTail l k).1).mul_left (A*exp (δ*l))
  have hS:=Summable.of_nonneg_of_le hpos hce hsum
  refine ⟨hS,?_⟩
  calc
    _≤∑'s:ℕ,(A*exp (δ*l))*(if k≤s then ((l:ℝ)+s+1)^(B+86)*(q*q)^s else 0):=
      hS.tsum_le_tsum hce hsum
    _=(A*exp (δ*l))*(∑'s:ℕ,if k≤s then ((l:ℝ)+s+1)^(B+86)*(q*q)^s else 0):=
      tsum_mul_left
    _≤(A*exp (δ*l))*(C'*((l:ℝ)+1)^(B+86)*q^k):=
      mul_le_mul_of_nonneg_left (hTail l k).2 (mul_nonneg hA (exp_pos _).le)
    _=_:=by
      generalize A=A'
      generalize ((l:ℝ)+1)^(B+86)=P
      generalize q^k=Q
      ring

/-- Actual height tail is a norm-convergent omitted series, with an
explicit exponential suppression at any positive linear log-scale
window. In particular it applies to operator-valued signed shells. -/
theorem normalized_actual_band_power_window (a:ℕ → Shell → E)(B c:ℕ)(C δ κ lam:ℝ)
    (hC:0≤C)(hδ:0≤δ)(hκ:0<κ)(hLam:0<lam)(hgap:δ<κ*lam)
    (hbound:∀l s f,f∈actualShells l s c → 
      ‖a l f‖≤C*exp (δ*l)*((l:ℝ)+s+1)^B*(exp (-κ)*exp (-κ))^s):
    ∃ K:ℝ,0≤K∧∀l k:ℕ,lam*l≤k → 
      Summable (fun s:ℕ=>if k≤s then heightOperator a l s c else 0) ∧
      ‖∑'s:ℕ,if k≤s then heightOperator a l s c else 0‖≤
      K*((l:ℝ)+1)^(B+86)*exp (-(κ*lam-δ)*l) := by
  obtain ⟨K,hK,hT⟩:=normalized_actual_band_tail a B c C δ (exp (-κ)) hC hδ
    (exp_pos _) (exp_lt_one_iff.mpr (neg_neg_of_pos hκ)) hbound
  refine ⟨K,hK,?_⟩
  intro l k hkl
  have he(s:ℕ):‖if k≤s then heightOperator a l s c else 0‖=
      (if k≤s then ‖heightOperator a l s c‖ else 0):=by
    split_ifs <;> simp
  have hs:Summable (fun s:ℕ=>‖if k≤s then heightOperator a l s c else 0‖):=by
    simpa only [he] using (hT l k).1
  refine ⟨hs.of_norm,?_⟩
  calc
    _≤∑'s:ℕ,‖if k≤s then heightOperator a l s c else 0‖:=norm_tsum_le_tsum_norm hs
    _≤K*exp (δ*l)*((l:ℝ)+1)^(B+86)*(exp (-κ))^k:=by
      simpa only [he] using (hT l k).2
    _=K*((l:ℝ)+1)^(B+86)*exp (δ*l-κ*k):=by
      rw [←exp_nat_mul]
      rw [show (k:ℝ)*(-κ)= -(κ*k) by ring, sub_eq_add_neg,exp_add]
      generalize ((l:ℝ)+1)^(B+86)=P
      ring
    _≤_:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left hkl hκ.le]

#print axioms normalized_actual_band_tail
#print axioms normalized_actual_band_power_window
end
end LQG.SpinFoam.RepairBandPressure
