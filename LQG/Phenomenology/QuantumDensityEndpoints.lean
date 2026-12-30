import LQG.Phenomenology.QuantumDensityNorm
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # A spectral endpoint is not a normalizable bounce state
The critical density belongs to the spectrum, but saturation in an
actual nonzero ℓ² state would force the alternating edge sum to vanish.
Its boundary recursion annihilates that state. Likewise the zero endpoint
cannot be an eigenvalue on the nonzero-volume sector. This distinction
matters for interpreting 'maximum density' in a quantum bounce.
-/
namespace LQG.Phenomenology.QuantumDensity
open LQG.Phenomenology.FlatFLRW Real Finset Filter
open scoped BigOperators Topology InnerProductSpace
noncomputable section

theorem mag_eq_zero (a:ℂ):mag a=0 ↔ a=0:=by simp only [mag_norm,sq_eq_zero_iff,norm_eq_zero]

theorem tail_state_zero (f:Hilb) (h:∀n,fromScaled (amp f) n=0):f=0:=by
  apply lp.ext;funext j
  have H:=h (j+1)
  change f j/(sqrt ((j+1:ℕ):ℝ):ℂ)=0 at H
  have hs:(sqrt ((j+1:ℕ):ℝ):ℂ)≠0:=by exact_mod_cast (sqrt_pos.mpr (by positivity : 0<((j+1:ℕ):ℝ))).ne'
  exact (div_eq_zero_iff.mp H).resolve_right hs

theorem positive_edges (f:Hilb) (hf:f≠0):
    0<∑'n:ℕ,low (amp f) n ∧ 0<∑'n:ℕ,high (amp f) n:=by
  obtain ⟨hs,ht,_⟩:=split_hilbert (amp f) rfl (amp_summable f)
  have hl (n):0≤low (amp f) n:=mul_nonneg (edge_pos _).le (mag_nonneg _)
  have hr (n):0≤high (amp f) n:=mul_nonneg (edge_pos _).le (mag_nonneg _)
  constructor
  · by_contra! hn
    apply hf;apply tail_state_zero
    intro n;induction n with
    | zero=>simp [fromScaled,amp]
    | succ n ih=>
      have h0:=le_antisymm ((hs.le_tsum n (fun i _=>hl i)).trans hn) (hl n)
      have hz:fromScaled (amp f) (n+1)-fromScaled (amp f) n=0:=
        (mag_eq_zero _).mp ((mul_eq_zero.mp h0).resolve_left (edge_pos n).ne')
      exact (sub_eq_zero.mp hz).trans ih
  · by_contra! hn
    apply hf;apply tail_state_zero
    intro n;induction n with
    | zero=>simp [fromScaled,amp]
    | succ n ih=>
      have h0:=le_antisymm ((ht.le_tsum n (fun i _=>hr i)).trans hn) (hr n)
      have hz:fromScaled (amp f) (n+1)+fromScaled (amp f) n=0:=
        (mag_eq_zero _).mp ((mul_eq_zero.mp h0).resolve_left (edge_pos n).ne')
      rwa [ih,add_zero] at hz

theorem strict_density (f:Hilb) (hf:f≠0):
    0<(inner ℂ f (dimensionlessDensity f)).re ∧ (inner ℂ f (dimensionlessDensity f)).re<‖f‖^2:=by
  obtain ⟨h₁,h₂⟩:=positive_edges f hf
  obtain ⟨_,_,he⟩:=split_hilbert (amp f) rfl (amp_summable f)
  rw [amp_mass] at he
  rw [actual_expectation]
  constructor <;> linarith

theorem no_endpoint_eigenvector (f:Hilb) (hf:f≠0):dimensionlessDensity f≠0 ∧ dimensionlessDensity f≠f:=by
  have hh:=strict_density f hf
  constructor
  · intro he;rw [he,inner_zero_right] at hh;simp at hh
  · intro he;rw [he] at hh
    have hi:=inner_self_eq_norm_sq (𝕜:=ℂ) f
    change (inner ℂ f f).re=‖f‖^2 at hi
    linarith [hh.2]

theorem critical_in_spectrum : (1:ℝ)∈spectrum ℝ dimensionlessDensity:=by
  letI : Nontrivial (Hilb→L[ℂ]Hilb):=⟨⟨dimensionlessDensity,0,fun h=>by
    have he:=density_norm_exact;rw [h,norm_zero] at he;norm_num at he⟩⟩
  rw [←density_norm_exact]
  have hp : dimensionlessDensity.IsPositive:=ContinuousLinearMap.isPositive_adjoint_comp_self diffusionOp
  exact CStarAlgebra.norm_mem_spectrum_of_nonneg dimensionlessDensity hp.nonneg

end
end LQG.Phenomenology.QuantumDensity

#print axioms LQG.Phenomenology.QuantumDensity.critical_in_spectrum
#print axioms LQG.Phenomenology.QuantumDensity.no_endpoint_eigenvector
