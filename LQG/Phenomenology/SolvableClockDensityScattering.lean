import LQG.Phenomenology.SolvableClockEnergyTransport
import Mathlib.Analysis.Normed.Group.Tannery

/-! # The bounded density dilutes in both time directions, despite infinite volume moments
Pointwise escape from a finite volume detector alone does not imply
strong dilution of this noncompact bounded density operator. Its true
Jacobi commutator estimate supplies a time-uniform square-summable
bound for every initially sharp volume. -/
namespace LQG.Phenomenology.ClockReturn.Dilution
open LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.QuantumDensity
open Complex Real Filter
open scoped Topology ComplexConjugate
noncomputable section

theorem individual_decay (i j:ℕ):
    Tendsto (transition i j) atTop (𝓝 0) ∧ Tendsto (transition i j) atBot (𝓝 0):=by
  have hi:Tendsto (fun s:ℝ=>(s:ℂ)⁻¹) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have h:Tendsto (transition i j) atTop (𝓝 0):=by
    have H:=((hi.pow 3).mul (mode_tail i j))
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul] at H
    apply H.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    rw [inv_pow];field_simp [show (s:ℂ)≠0 by exact_mod_cast hs.ne']
  refine ⟨h,?_⟩
  have H:=(Complex.continuous_conj.continuousAt.tendsto.comp (h.comp tendsto_neg_atBot_atTop))
  simp only [map_zero] at H;apply H.congr;intro s
  change conj (transition i j (-s))=transition i j s;rw [opposite_clock];simp

theorem coordinate_decay (V:PhysicalClock)(l:Filter ℝ)(h:∀i j,Tendsto (transition i j) l (𝓝 0))(m n:ℕ):
    Tendsto (fun s=>dimensionlessDensity (V.evolve s (eye m)) n) l (𝓝 0):=by
  cases n with
  | zero=>
    simpa only [boundary_row,V.matrix,mul_zero,sub_zero] using
      ((h m 0).const_mul (1/2:ℂ)).sub ((h m 1).const_mul (hopping 0:ℂ))
  | succ n=>
    simpa only [interior_row,V.matrix,mul_zero,sub_zero] using
      (((h m (n+1)).const_mul (1/2:ℂ)).sub ((h m n).const_mul (hopping n:ℂ))).sub ((h m (n+2)).const_mul (hopping (n+1):ℂ))

theorem eigenvolume_density_limit (V:PhysicalClock)(l:Filter ℝ)(h:∀i j,Tendsto (transition i j) l (𝓝 0))(m:ℕ):
    Tendsto (fun s=>‖dimensionlessDensity (V.evolve s (eye m))‖) l (𝓝 0):=by
  let C:=graphBudget m/4+2
  let v:=fun n:ℕ=>C^2/((n:ℝ)+1)^2
  have hv:Summable v:=by
    have hp:Summable (fun n:ℕ=>1/(n:ℝ)^2):=Real.summable_one_div_nat_pow.mpr (by decide)
    have H:Summable (fun n:ℕ=>C^2*(1/((n+1:ℕ):ℝ)^2)):=((summable_nat_add_iff 1).mpr hp).mul_left (C^2)
    apply H.congr;intro n;unfold v;push_cast;ring
  have hrow (n):Tendsto (fun s=>‖dimensionlessDensity (V.evolve s (eye m)) n‖^2) l (𝓝 0):=by
    simpa only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] using (coordinate_decay V l h m n).norm.pow 2
  have heb (s:ℝ)(n:ℕ):‖‖dimensionlessDensity (V.evolve s (eye m)) n‖^2‖≤v n:=by
    have H:=square_frontier (f:=V.evolve s (eye m)) (H:=1) (Q:=graphBudget m)
        (fun j=>by rw [V.matrix];exact entry_le_one V m j s) (fun j=>graph_sup V m j s) n
    rw [Real.norm_of_nonneg (sq_nonneg (‖dimensionlessDensity (V.evolve s (eye m)) n‖))];dsimp only [v]
    rw [←div_pow];apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    simpa [C] using H
  have hs:=tendsto_tsum_of_dominated_convergence (g:=fun _:ℕ=>(0:ℝ)) hv hrow (Eventually.of_forall heb)
  simp only [tsum_zero] at hs;have hh:=hs.sqrt
  simp only [Real.sqrt_zero] at hh;apply hh.congr;intro s
  rw [←show ‖dimensionlessDensity (V.evolve s (eye m))‖^2=∑'n:ℕ,‖dimensionlessDensity (V.evolve s (eye m)) n‖^2 by
      rw [hilb_norm];simp only [mag_norm],Real.sqrt_sq (norm_nonneg _)]

end
end LQG.Phenomenology.ClockReturn.Dilution
#print axioms LQG.Phenomenology.ClockReturn.Dilution.eigenvolume_density_limit
