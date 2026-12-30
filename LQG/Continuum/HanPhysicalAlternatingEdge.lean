import LQG.Continuum.HanOneStepNegativeSpectrum
import LQG.Continuum.HanAlternatingEdgeEstimate
/-! For the original signed Lorentzian one-step transfer, negative spectral
edges are exponentially below the actual spectral radius on the aligned
large-area branch at fixed spatial volume. This uses the true one-period
nuclear bound and two-period subexponential lower bound, not positivity
of even traces alone. It does not assert positivity of every finite H. -/
noncomputable section
open Finset Matrix Filter MeasureTheory
namespace LQG.Continuum.HanReflect
open CubeStar HanPolar Pocket CenterResidue
variable {S:Type*}[Fintype S][AddCommGroup S]
theorem alternating_edge_decouples {t:ℝ}(ht:t∈band)(nt:CenterResidue.eta t≠0)(D:Fin 3→S)(g:ℝ):
 ∃C q:ℝ,0≤C ∧ 0<q ∧ q<1 ∧ ∀ᶠm:ℕ in atTop,∀hm:1 ≤ m,aligned t m→
 ∀(F:Features (seam D (3*m+1) (t^3/4) g false))(R:ℝ),0≤R→
 (∀j,|(transfer_hermitian D (by omega:3≤3*m+1) (band_switch ht).1 g F).eigenvalues j|≤R)→
 ∀i,max 0 (-(transfer_hermitian D (by omega:3≤3*m+1) (band_switch ht).1 g F).eigenvalues i)≤(C*q^m)*R:=by
  obtain ⟨K,r,k,rp,r1,neg⟩:=negative_spectral_share ht nt D g
  obtain ⟨s,rs,s1⟩:=exists_between r1
  have sp:=rp.trans rs
  obtain ⟨L,lp,pair⟩:=pair_signed_floor D ht nt g sp s1
  let U:=(capCost S).toReal;have u:0≤U:=ENNReal.toReal_nonneg
  let C:=K*U
  have cp:0≤C:=mul_nonneg k u
  refine ⟨C*U/L,r/s,by positivity,div_pos rp sp,(div_lt_one sp).mpr rs,?_⟩
  filter_upwards [neg,pair] with m n0 flo;intro hm al F R R0 bd i
  let x:=(transfer_hermitian D (by omega:3≤3*m+1) (band_switch ht).1 g F).eigenvalues
  let δ:=base D
  let a:=(absMass δ t g m).toReal
  have au:a≤U:=uniform_absolute_ceiling ht δ g hm
  have ap:0<a:=absMass_real_pos ht δ g hm
  have af:(∫X,‖fullModel δ (3*m+1) (t^3/4) g X‖ ∂siteMeasure S)=a:=
   integral_norm_eq_lintegral_eNorm (full_L1 δ (by omega) (band_switch ht).1 g).aestronglyMeasurable
  have N:(∑j,|x j|)≤U:=(nuclear_one_period D (by omega:3≤3*m+1) (band_switch ht).1 g F).trans (af.le.trans au)
  have J:= (div_le_iff₀ ap).mp (n0 hm al F)
  have V:0≤∑j,max 0 (-x j):=sum_nonneg (fun j _=>le_max_left _ _)
  have G:K*r^m*a≤K*r^m*U:=mul_le_mul_of_nonneg_left au (mul_nonneg k (pow_nonneg rp.le _))
  have E:∑j,max 0 (-x j)≤C*r^m:=by
    change 2*(∑j,max 0 (-x j))≤K*r^m*a at J
    dsimp [C];linarith only [G,J,V]
  exact compare_spectral_edges x R0 u cp lp rp sp bd N (flo hm al F) E i
#print axioms alternating_edge_decouples
end LQG.Continuum.HanReflect
