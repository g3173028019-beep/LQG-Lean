import LQG.Continuum.HanCylinderVacuumSpectrum
/-! With L even time steps, modes satisfying L E≤B contribute at least
exp(−B). Uniformly bounded continuum boxes therefore require a bounded
number of thermally accessible nonzero physical levels, multiplicities
included, as well as uniformly small transverse vacuum-energy shift.
No such uniform spectral count or mass gap is assumed. -/
noncomputable section
open Finset Real Filter
open scoped Topology NNReal
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect
variable {a b c m:ℕ}{t g:ℝ}
def infrared (L:CylinderLevels a b c m t g)(R:ℝ)(N:ℕ)(B:ℝ):Finset (Fin L.dim):=
 univ.filter (fun i=>L.value i≠0 ∧ (N:ℝ)*blockedEnergy 1 R (L.value i) ≤ B)
private theorem thermal_mode {R x:ℝ}(rp:0<R)(nz:x≠0)(n:ℕ):
 (|x|/R)^n=exp (-((n:ℝ)*blockedEnergy 1 R x)):=by
  have e:exp (-(1:ℝ)*blockedEnergy 1 R x)=|x|/R:=by rw [blocked_unit one_pos rp nz,abs_div,abs_of_pos rp]
  rw [←e,←exp_natCast_mul];congr 1;ring
theorem infrared_count (L:CylinderLevels a b c m t g){R:ℝ}(rp:0<R)(N:ℕ)(B:ℝ):
 ((infrared L R N B).card:ℝ)*exp (-B) ≤ excited L R N:=by
  classical
  let S:=infrared L R N B
  have S1:∀i∈S,exp (-B) ≤ (|L.value i|/R)^N:=by
    intro i hi
    obtain ⟨nz,hot⟩:L.value i≠0 ∧ (N:ℝ)*blockedEnergy 1 R (L.value i) ≤ B:=(mem_filter.mp hi).2
    rw [thermal_mode rp nz];exact exp_le_exp.mpr (neg_le_neg hot)
  calc _=∑_i∈S,exp (-B):=by simp [S,nsmul_eq_mul]
       _ ≤ ∑i∈S,(|L.value i|/R)^N:=sum_le_sum S1
       _ ≤ _:=sum_le_sum_of_subset_of_nonneg (f:=fun i:Fin L.dim=>(|L.value i|/R)^N) (subset_univ _) (fun i _ _=>pow_nonneg (div_nonneg (abs_nonneg _) rp.le) _)
theorem necessary_spectral_bounds {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h):
 ∀ᶠm:ℕ in atTop,∀a b c:ℕ,∀L:CylinderLevels a b c m t g,∃j:Fin L.dim,let R:=|L.value j|
 let Δ:=log R-evenPressure m t g*(sliceCells a b c:ℝ)
 (∀i,|L.value i| ≤ R) ∧ 0 ≤ Δ ∧ ∀n:ℕ,let N:=period n
 let Z:=compensated (physicalPressure m t g h) (vbox a b c n)
   (rawBox (generators a b c n) (3*m+1) (t^3/4) g h)
 (N:ℝ)*Δ ≤ log Z ∧ ∀B:ℝ,((infrared L R N B).card:ℝ) ≤ Z*exp B:=by
  filter_upwards [vacuum_excitation_split ht nt g hp] with m H
  intro a b c L;obtain ⟨j,rp,cap,dp,S⟩:=H a b c L
  refine ⟨j,cap,dp,?_⟩;intro n N Z
  let R:=|L.value j|;let Δ:=log R-evenPressure m t g*(sliceCells a b c:ℝ)
  let w:=excited L R N
  have wp:1 ≤ w:=(thermal_edges L j cap rp N).1
  have ep:1 ≤ exp ((N:ℝ)*Δ):=one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg _) dp)
  have e:exp ((N:ℝ)*Δ) ≤ Z:=by rw [show Z=_ from S n];simpa only [mul_one] using mul_le_mul_of_nonneg_left wp (exp_pos _).le
  have wle:w ≤ Z:=by rw [show Z=_ from S n];simpa only [one_mul] using mul_le_mul_of_nonneg_right ep (zero_le_one.trans wp)
  refine ⟨(le_log_iff_exp_le ((exp_pos _).trans_le e)).mpr e,?_⟩
  intro B
  have low:((infrared L R N B).card:ℝ)*exp (-B) ≤ Z:=(infrared_count L rp N B).trans wle
  rw [exp_neg,←div_eq_mul_inv] at low
  exact (div_le_iff₀ (exp_pos _)).mp low
#print axioms necessary_spectral_bounds
end LQG.Continuum.HanBulk
