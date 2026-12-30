import LQG.SpinFoam.MelonReducedControl
import LQG.SpinFoam.MelonReducedResolvent
import LQG.SpinFoam.MelonAbelStateSum
/-! Uncut Lorentzian self-energy, with all coherent resolutions performed:
six independent, geometrically coupled internal spin sums become six
quartic return resolvents under the remaining physical integral. -/
namespace LQG.SpinFoam.Melon
open Complex Filter MeasureTheory Finset
noncomputable section
def regulated3(q γ:ℝ)(b:External→ℕ)(A B:Boundary)(ca cb:ℕ)(n:Spins)(t:XY):ℂ:=
  reducedPre γ b ca cb*reducedBase γ b A B t*∏i:Internal,((n i:ℂ)+1)^3*((q:ℂ)*returnPhase γ t i)^n i
def integrated3(q γ:ℝ)(b:External→ℕ)(A B:Boundary)(ca cb:ℕ)(t:XY):ℂ:=
  reducedPre γ b ca cb*reducedBase γ b A B t*∏i:Internal,kernel ((q:ℂ)*returnPhase γ t i)
lemma product_bound3(q:ℝ)(q0:0≤q)(z:Internal→ℂ)(h:∀i,‖z i‖≤1)(n:Spins):
    ‖∏i:Internal,((n i:ℂ)+1)^3*((q:ℂ)*z i)^n i‖≤ major q n:=by
  rw [norm_prod];unfold major;apply prod_le_prod₀ (fun _ _=>norm_nonneg _);intro i _
  have d:‖(n i:ℂ)+1‖=dim (n i):=by unfold dim;rw [←ofReal_natCast,←ofReal_one,←ofReal_add,norm_real,Real.norm_of_nonneg (by positivity)]
  rw [norm_mul,norm_pow,d,norm_pow,norm_mul,norm_real,Real.norm_of_nonneg q0]
  have one_d:1≤dim (n i):=by unfold dim;linarith [Nat.cast_nonneg (α:=ℝ) (n i)]
  exact mul_le_mul (pow_le_pow_right₀ one_d (by norm_num : 3≤5))
    (pow_le_pow_left₀ (mul_nonneg q0 (norm_nonneg _)) (mul_le_of_le_one_right q0 (h i)) _) (by positivity) (by positivity)
attribute [local irreducible] reducedPre reducedBase pairVolume returnPhase
lemma reg3_bound(q γ:ℝ)(q0:0≤q)(b:External→ℕ)(A B:Boundary)(ca cb:ℕ)(n:Spins)(t:XY):
    ‖regulated3 q γ b A B ca cb n t‖≤(‖reducedPre γ b ca cb‖*pairVolume t)*major q n:=by
  rw [regulated3,norm_mul,norm_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (reduced_bound γ b A B t) (norm_nonneg _))
    (product_bound3 q q0 (returnPhase γ t) (return_contraction γ t) n) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (volume_pos t).le)
lemma reg3_meas(q γ:ℝ)(b:External→ℕ)(A B:Boundary)(ca cb:ℕ)(n:Spins):Measurable (regulated3 q γ b A B ca cb n):=by
  unfold regulated3
  exact (measurable_const.mul (reduced_meas γ b A B)).mul (Finset.measurable_prod univ (fun i _=>measurable_const.mul ((measurable_const.mul (returned_meas γ i)).pow_const _)))
lemma reg3_point(q γ:ℝ)(q0:0≤q)(q1:q<1)(b:External→ℕ)(A B:Boundary)(ca cb:ℕ)(t:XY):
    HasSum (fun n:Spins=>regulated3 q γ b A B ca cb n t) (integrated3 q γ b A B ca cb t):=by
  let z:=fun i:Internal=>(q:ℂ)*returnPhase γ t i
  have N(i:Internal):‖z i‖<1:=by unfold z;rw [norm_mul,norm_real,Real.norm_of_nonneg q0];exact (mul_le_of_le_one_right q0 (return_contraction γ t i)).trans_lt q1
  exact (cube_family z N).mul_left (reducedPre γ b ca cb*reducedBase γ b A B t)
lemma damped_reduced(q γ:ℝ)(b:External→ℕ)(A B:Boundary)(ca cb:ℕ)(n:Spins):
    damp q n*pairTerm γ b A B ca cb n=∫t,regulated3 q γ b A B ca cb n t ∂V:=by
  rw [reduced_moment,←integral_const_mul];apply integral_congr_ae;apply ae_of_all;intro t
  simp only [damp,regulated3,mul_pow,prod_mul_distrib];ring
lemma reduced_exchange {a:Spins→XY→ℂ}{f:XY→ℂ}{bound:Spins→ℝ}{env:XY→ℝ}
    (M:∀n,Measurable (a n))(D:∀n t,‖a n t‖≤env t*bound n)(B:Summable bound)(E:Integrable env V)
    (P:∀t,HasSum (fun n=>a n t) (f t)):
    HasSum (fun n=>∫t,a n t ∂V) (∫t,f t ∂V):=by
  apply hasSum_integral_of_dominated_convergence (fun n t=>env t*bound n) (fun n=>(M n).aestronglyMeasurable) (fun n=>ae_of_all _ (D n)) (ae_of_all _ (fun t=>B.mul_left (env t))) _ (ae_of_all _ P)
  simp_rw [tsum_mul_left];exact E.mul_const _
attribute [local irreducible] regulated3 integrated3 pairTerm damp major
theorem reduced_abel(q γ:ℝ)(q0:0≤q)(q1:q<1)(b:External→ℕ)(A B:Boundary)(ca cb:ℕ):
    HasSum (fun n:Spins=>damp q n*pairTerm γ b A B ca cb n) (∫t,integrated3 q γ b A B ca cb t ∂V):=by
  have g:=reduced_exchange (a:=regulated3 q γ b A B ca cb) (f:=integrated3 q γ b A B ca cb) (bound:=major q) (env:=fun t=>‖reducedPre γ b ca cb‖*pairVolume t) (reg3_meas q γ b A B ca cb) (reg3_bound q γ q0 b A B ca cb) (major_sum q q0 q1) (volume_L1.const_mul _) (reg3_point q γ q0 q1 b A B ca cb)
  simpa only [damped_reduced] using g
#print axioms reduced_abel
end
end LQG.SpinFoam.Melon
