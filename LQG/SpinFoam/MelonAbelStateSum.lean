import LQG.SpinFoam.MelonPhysicalMoment
import LQG.SpinFoam.MelonFaceResolvent
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Exact full-foam equality, not just six algebraic generating functions:
the six independent spin sums with radial Abel fugacity are interchanged
with the *uncut* joint gauge, projective and coherent-resolution integrals
by a summable L¹-spin-majorant. No unregulated extrapolation is used. -/
namespace LQG.SpinFoam.Melon
open Complex Filter MeasureTheory Finset
noncomputable section
def damp(q:ℝ)(n:Spins):ℂ:=∏i:Internal,(q:ℂ)^n i
def major(q:ℝ)(n:Spins):ℝ:=∏i:Internal,dim (n i)^5*q^n i
lemma major_sum(q:ℝ)(q0:0≤q)(q1:q<1):Summable (major q):=by
  have n:‖(q:ℂ)‖<1:=by rwa [norm_real,Real.norm_of_nonneg q0]
  have K:=(count_integral (fun _:Internal=>(q:ℂ)) (fun _=>n)).summable.norm
  have f(n:Spins):‖∏i:Internal,((n i:ℂ)+1)^5*(q:ℂ)^n i‖=major q n:=by
    simp only [major,dim,norm_prod,norm_mul,norm_pow,show ∀k:ℕ,‖(k:ℂ)+1‖=(k:ℝ)+1 by intro k;rw [←ofReal_natCast,←ofReal_one,←ofReal_add,norm_real,Real.norm_of_nonneg (by positivity)],norm_real,Real.norm_of_nonneg q0]
  simpa only [f] using K
def regulated(q γ:ℝ)(b:External→ℕ)(A B:Boundary)(ca cb:ℕ)(n:Spins)(t:Sample):ℂ:=
  pre γ b ca cb*extFactor γ A B b t*∏i:Internal,((n i:ℂ)+1)^5*((q:ℂ)*cycle γ A B t i)^n i
def integrated(q γ:ℝ)(b:External→ℕ)(A B:Boundary)(ca cb:ℕ)(t:Sample):ℂ:=
  pre γ b ca cb*extFactor γ A B b t*∏i:Internal,resolvent ((q:ℂ)*cycle γ A B t i)
lemma locality(q γ:ℝ)(b:External→ℕ)(A B:Boundary)(ca cb:ℕ)(n:Spins)(t:Sample):
    damp q n*moment γ b A B ca cb n t=regulated q γ b A B ca cb n t:=by
  simp only [damp,moment,regulated,mul_pow,prod_mul_distrib];ring
lemma product_bound(q:ℝ)(q0:0≤q)(z:Internal→ℂ)(h:∀i,‖z i‖≤1)(n:Spins):
    ‖∏i:Internal,((n i:ℂ)+1)^5*((q:ℂ)*z i)^n i‖≤ major q n:=by
  rw [norm_prod];unfold major;apply Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _);intro i _
  have d:‖(n i:ℂ)+1‖=dim (n i):=by unfold dim;rw [←ofReal_natCast,←ofReal_one,←ofReal_add,norm_real,Real.norm_of_nonneg (by positivity)]
  rw [norm_mul,norm_pow,d,norm_pow,norm_mul,norm_real,Real.norm_of_nonneg q0]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (dim_pos _).le 5)
  exact pow_le_pow_left₀ (mul_nonneg q0 (norm_nonneg _)) (mul_le_of_le_one_right q0 (h i)) _
attribute [local irreducible] cycle pairMass₀ extFactor pre
lemma absolute_bound(q γ:ℝ)(q0:0≤q)(b:External→ℕ)(A B:Boundary)(ca cb:ℕ)(n:Spins)(t:Sample):
    ‖regulated q γ b A B ca cb n t‖≤(‖pre γ b ca cb‖*pairMass₀ t)*major q n:=by
  rw [regulated,norm_mul,norm_mul]
  apply mul_le_mul (mul_le_mul_of_nonneg_left (ext_bound γ A B b t) (norm_nonneg _))
    (product_bound q q0 (fun i:Internal=>cycle γ A B t i) (fun i=>cycle_le γ A B t i) n) (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (pairMass_pos t).le)
lemma regulated_meas(q γ:ℝ)(b:External→ℕ)(A B:Boundary)(ca cb:ℕ)(n:Spins):Measurable (regulated q γ b A B ca cb n):=by
  unfold regulated
  exact (measurable_const.mul (ext_meas γ A B b)).mul (Finset.measurable_prod univ (fun i _=>measurable_const.mul ((measurable_const.mul (cycle_meas γ A B i)).pow_const _)))
lemma pointwise(q γ:ℝ)(q0:0≤q)(q1:q<1)(b:External→ℕ)(A B:Boundary)(ca cb:ℕ)(t:Sample):
    HasSum (fun n:Spins=>regulated q γ b A B ca cb n t) (integrated q γ b A B ca cb t):=by
  let z:=fun i:Internal=>(q:ℂ)*cycle γ A B t i
  have N(i:Internal):‖z i‖<1:=by unfold z;rw [norm_mul,norm_real,Real.norm_of_nonneg q0];exact (mul_le_of_le_one_right q0 (cycle_le γ A B t i)).trans_lt q1
  unfold regulated integrated
  exact (count_integral z N).mul_left (pre γ b ca cb*extFactor γ A B b t)
lemma exchange_sum {a:Spins→Sample→ℂ}{f:Sample→ℂ}{bound:Spins→ℝ}{env:Sample→ℝ}
    (M:∀n,Measurable (a n))(D:∀n t,‖a n t‖≤env t*bound n)(B:Summable bound)(E:Integrable env μ)
    (P:∀t,HasSum (fun n=>a n t) (f t)):
    HasSum (fun n=>∫t,a n t ∂μ) (∫t,f t ∂μ):=by
  apply hasSum_integral_of_dominated_convergence (fun n t=>env t*bound n) (fun n=>(M n).aestronglyMeasurable) (fun n=>ae_of_all _ (D n)) (ae_of_all _ (fun t=>B.mul_left (env t))) _ (ae_of_all _ P)
  simp_rw [tsum_mul_left];exact E.mul_const _
lemma damped_finite(q γ:ℝ)(b:External→ℕ)(A B:Boundary)(ca cb:ℕ)(n:Spins):
    damp q n*pairTerm γ b A B ca cb n=∫t,regulated q γ b A B ca cb n t ∂μ:=by
  rw [true_moment,←integral_const_mul];exact integral_congr_ae (ae_of_all _ (locality q γ b A B ca cb n))
attribute [local irreducible] regulated integrated damp pairTerm major
theorem abel_state_sum(q γ:ℝ)(q0:0≤q)(q1:q<1)(b:External→ℕ)(A B:Boundary)(ca cb:ℕ):
    HasSum (fun n:Spins=>damp q n*pairTerm γ b A B ca cb n) (∫t,integrated q γ b A B ca cb t ∂μ):=by
  have g:=exchange_sum (a:=regulated q γ b A B ca cb) (f:=integrated q γ b A B ca cb) (bound:=major q) (env:=fun t=>‖pre γ b ca cb‖*pairMass₀ t) (regulated_meas q γ b A B ca cb) (absolute_bound q γ q0 b A B ca cb) (major_sum q q0 q1) (pairMass_L1.const_mul _) (pointwise q γ q0 q1 b A B ca cb)
  simpa only [damped_finite] using g
#print axioms abel_state_sum
end
end LQG.SpinFoam.Melon
