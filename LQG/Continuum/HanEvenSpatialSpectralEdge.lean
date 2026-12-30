import LQG.Continuum.HanRectangularVacuumSign
import LQG.Continuum.HanPhysicalAlternatingEdge
/-! No sign-aligned subsequence is required on a fixed even spatial
3-torus. Use the ACTUAL one- and two-period ensembles, whose other
(time) periods are 1 and 2, not an isotropic four-torus substitute. -/
noncomputable section
open Finset Matrix Filter MeasureTheory
open scoped Topology
namespace LQG.Continuum.RectFlux
open CubeStar HanPolar Pocket CenterResidue HanReflect
private theorem signed_floor {V:Type*}[Fintype V][AddCommGroup V]{δ:Axis→V}(ck:Checks δ){t:ℝ}(ht:t∈band)(nt:CenterResidue.eta t≠0)(g:ℝ){s:ℝ}(sp:0<s)(s1:s<1):
 ∃L:ℝ,0<L ∧ ∀ᶠm:ℕ in atTop,∀hm:1 ≤ m,L*s^m≤∫X,(fullModel δ (3*m+1) (t^3/4) g X).re ∂siteMeasure V:=by
  obtain ⟨C,cp,Z⟩:=vacuum_subexponential ht δ g sp s1
  obtain ⟨B,r,_,r0,r1,Sg⟩:=rectangular_sign ck ht nt g
  have q:Tendsto (fun m:ℕ=>B*r^m) atTop (𝓝 0):=by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1).const_mul B
  refine ⟨C/2,by positivity,?_⟩
  filter_upwards [q.eventually_lt_const (by norm_num:(0:ℝ)<1/2),Sg] with m near sign;intro hm
  have A:=ENNReal.toReal_mono (mass_finite ht δ g hm).ne (Z m hm)
  rw [ENNReal.toReal_ofReal (mul_nonneg cp.le (pow_nonneg sp.le _))] at A
  have hp:=absMass_real_pos ht δ g hm
  have d:1/2≤ meanSign δ t g m:=by linarith only [sign.2,near]
  have zz:= (le_div_iff₀ hp).mp d
  linarith only [A,zz]
variable {S:Type*}[Fintype S][AddCommGroup S]
theorem controlled_spectral_edge (D:Fin 3→S)(c1:Checks (base D))(c2:Checks (directions D (1:ZMod 2)))
 {t:ℝ}(ht:t∈band)(nt:CenterResidue.eta t≠0)(g:ℝ):
 ∃C q:ℝ,0≤C ∧ 0<q ∧ q<1 ∧ ∀ᶠm:ℕ in atTop,∀hm:1 ≤ m,
 ∀(F:Features (seam D (3*m+1) (t^3/4) g false))(R:ℝ),0≤R→
 (∀j,|(transfer_hermitian D (by omega:3≤3*m+1) (band_switch ht).1 g F).eigenvalues j|≤R)→
 ∀i,max 0 (-(transfer_hermitian D (by omega:3≤3*m+1) (band_switch ht).1 g F).eigenvalues i)≤(C*q^m)*R:=by
  obtain ⟨K,r,k,rp,r1,neg⟩:=rectangular_sign c1 ht nt g
  obtain ⟨s,rs,s1⟩:=exists_between r1;have sp:=rp.trans rs
  obtain ⟨L,lp,pair⟩:=signed_floor c2 ht nt g sp s1
  let U:=(capCost S).toReal;have u:0≤U:=ENNReal.toReal_nonneg
  let C:=K*U;have cp:0≤C:=mul_nonneg k u
  refine ⟨C*U/L,r/s,by positivity,div_pos rp sp,(div_lt_one sp).mpr rs,?_⟩
  filter_upwards [neg,pair] with m D1 D2;intro hm F R R0 bd i
  let h:=transfer_hermitian D (by omega:3≤3*m+1) (band_switch ht).1 g F
  let x:=h.eigenvalues
  let δ:=base D;let a:=(absMass δ t g m).toReal
  have au:a≤U:=uniform_absolute_ceiling ht δ g hm
  have ap:0<a:=absMass_real_pos ht δ g hm
  have af:(∫X,‖fullModel δ (3*m+1) (t^3/4) g X‖ ∂siteMeasure S)=a:=
   integral_norm_eq_lintegral_eNorm (full_L1 δ (by omega) (band_switch ht).1 g).aestronglyMeasurable
  have N:(∑j,|x j|)≤U:=(nuclear_one_period D (by omega:3≤3*m+1) (band_switch ht).1 g F).trans (af.le.trans au)
  have eps:=negative_weight_bound D (by omega:3≤3*m+1) (band_switch ht).1 g F
  rw [af] at eps
  let z:=∫X,(fullModel δ (3*m+1) (t^3/4) g X).re ∂siteMeasure S
  have low:1-K*r^m≤z/a:=by change 1-K*r^m ≤ meanSign (base D) t g m;linarith only [D1.2]
  have J: (1-K*r^m)*a≤z:=(le_div_iff₀ ap).mp low
  have V:0≤∑j,max 0 (-x j):=sum_nonneg (fun j _=>le_max_left _ _)
  have G:K*r^m*a≤K*r^m*U:=mul_le_mul_of_nonneg_left au (mul_nonneg k (pow_nonneg rp.le _))
  have E:∑j,max 0 (-x j)≤C*r^m:=by
    change 2*(∑j,max 0 (-x j))≤a-z at eps;dsimp [C]
    linarith only [J,G,eps,V]
  have floor:L*s^m≤∑j,x j^2:=by rw [show (∑j,x j^2)=_ from pair_moment D (by omega:3≤3*m+1) (band_switch ht).1 g F];exact D2 hm
  exact compare_spectral_edges x R0 u cp lp rp sp bd N floor E i
/- Both geometric hypotheses above have already been verified for three
even spatial periods, independently of either short temporal period. -/
theorem even_spatial_edge {l:ℕ}(he:2∣l+1){t:ℝ}(ht:t∈band)(nt:CenterResidue.eta t≠0)(g:ℝ):
 ∃C q:ℝ,0≤C ∧ 0<q ∧ q<1 ∧ ∀ᶠm:ℕ in atTop,∀hm:1 ≤ m,
 ∀(F:Features (seam (@spatialGenerator l) (3*m+1) (t^3/4) g false))(R:ℝ),0≤R→
 (∀j,|(transfer_hermitian _ (by omega:3≤3*m+1) (band_switch ht).1 g F).eigenvalues j|≤R)→
 ∀i,max 0 (-(transfer_hermitian _ (by omega:3≤3*m+1) (band_switch ht).1 g F).eigenvalues i)≤(C*q^m)*R:=
 controlled_spectral_edge spatialGenerator (one_period_checks he) (rectangular_checks he (1:ZMod 2)) ht nt g
#print axioms even_spatial_edge
end LQG.Continuum.RectFlux
