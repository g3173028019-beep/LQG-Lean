import LQG.Continuum.HanEvenSpatialSpectralEdge
/-! The *total*, not just largest, negative one-step spectral mass is
exponentially below the spectral radius. The nuclear bound uses actual
one- and two-slice Lorentzian integrals and is independent of matrix rank.
Works on the aligned cap branch or both parities on an even spatial
torus. Constants may depend on the fixed spatial volume. -/
noncomputable section
open Finset MeasureTheory Matrix Filter
open scoped Topology
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect RectFlux
variable {V S:Type*}[Fintype V][AddCommGroup V][Fintype S][AddCommGroup S]
def permitted (D:Fin 3→S)(t:ℝ)(m:ℕ):Prop:=aligned t m ∨ (Checks (base D) ∧ Checks (directions D (1:ZMod 2)))
theorem controlled_sign {t:ℝ}(ht:t∈band)(nt:eta t≠0)(δ:Axis→V)(g:ℝ):
 ∃B r:ℝ,0≤B ∧ 0<r ∧ r<1 ∧ ∀ᶠm:ℕ in atTop,(aligned t m ∨ Checks δ) →
 0 ≤ 1-meanSign δ t g m ∧ 1-meanSign δ t g m ≤ B*r^m:=by
  classical
  by_cases ck:Checks δ
  · obtain ⟨B,r,b,r0,r1,Q⟩:=rectangular_sign ck ht nt g
    exact ⟨B,r,b,r0,r1,Q.mono (fun _ h _=>h)⟩
  · obtain ⟨B,r,b,r0,r1,Q⟩:=aligned_exponential_sign ht nt δ g
    exact ⟨B,r,b,r0,r1,Q.mono (fun _ h ok=>h (ok.resolve_right ck))⟩
theorem controlled_second {t:ℝ}(ht:t∈band)(nt:eta t≠0)(D:Fin 3→S)(g:ℝ){s:ℝ}(sp:0<s)(s1:s<1):
 ∃L:ℝ,0<L ∧ ∀ᶠm:ℕ in atTop,∀hm:1 ≤ m,permitted D t m →
 ∀F:Features (seam D (3*m+1) (t^3/4) g false),L*s^m ≤ ∑i,(transfer_hermitian D (by omega:3 ≤ 3*m+1) (band_switch ht).1 g F).eigenvalues i^2:=by
  let δ:=directions D (1:ZMod 2)
  obtain ⟨C,cp,Z⟩:=vacuum_subexponential ht δ g sp s1
  obtain ⟨B,r,_,r0,r1,Sg⟩:=controlled_sign ht nt δ g
  have q:Tendsto (fun m:ℕ=>B*r^m) atTop (𝓝 0):=by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1).const_mul B
  refine ⟨C/2,by positivity,?_⟩
  filter_upwards [q.eventually_lt_const (by norm_num:(0:ℝ)<1/2),Sg] with m near sign;intro hm P F
  have ok:aligned t m ∨ Checks δ:=P.imp_right And.right
  have A:=ENNReal.toReal_mono (mass_finite ht δ g hm).ne (Z m hm)
  rw [ENNReal.toReal_ofReal (mul_nonneg cp.le (pow_nonneg sp.le _))] at A
  have hp:=absMass_real_pos ht δ g hm
  have d:1/2 ≤ meanSign δ t g m:=by linarith only [(sign ok).2,near]
  have zz:=(le_div_iff₀ hp).mp d
  rw [pair_moment D (by omega:3 ≤ 3*m+1) (band_switch ht).1 g F]
  change _ ≤ ∫X,(fullModel δ (3*m+1) (t^3/4) g X).re ∂siteMeasure (S×ZMod 2)
  linarith only [A,zz]
theorem negative_nuclear_decoupling {t:ℝ}(ht:t∈band)(nt:eta t≠0)(D:Fin 3→S)(g:ℝ):
 ∃C q:ℝ,0 ≤ C ∧ 0<q ∧ q<1 ∧ ∀ᶠm:ℕ in atTop,∀hm:1 ≤ m,permitted D t m →
 ∀(F:Features (seam D (3*m+1) (t^3/4) g false))(R:ℝ),0 ≤ R →
 let x:=(transfer_hermitian D (by omega:3 ≤ 3*m+1) (band_switch ht).1 g F).eigenvalues
 (∀j,|x j| ≤ R) → 2*(∑j,max 0 (-x j)) ≤ (C*q^m)*R:=by
  obtain ⟨K,r,k,rp,r1,sign⟩:=controlled_sign ht nt (base D) g
  obtain ⟨s,rs,s1⟩:=exists_between r1;have sp:=rp.trans rs
  obtain ⟨L,lp,pair⟩:=controlled_second ht nt D g sp s1
  let U:=(capCost S).toReal;have u:0≤U:=ENNReal.toReal_nonneg
  refine ⟨K*U*U/L,r/s,by positivity,div_pos rp sp,(div_lt_one sp).mpr rs,?_⟩
  filter_upwards [sign,pair] with m sg pf;intro hm P F R R0 x bd
  let δ:=base D;let a:=(absMass δ t g m).toReal
  have au:a ≤ U:=uniform_absolute_ceiling ht δ g hm
  have ap:0<a:=absMass_real_pos ht δ g hm
  have af:(∫X,‖fullModel δ (3*m+1) (t^3/4) g X‖ ∂siteMeasure S)=a:=
    integral_norm_eq_lintegral_eNorm (full_L1 δ (by omega) (band_switch ht).1 g).aestronglyMeasurable
  have nuc:(∑j,|x j|) ≤ U:=(nuclear_one_period D (by omega:3 ≤ 3*m+1) (band_switch ht).1 g F).trans (af.le.trans au)
  have neg:=negative_weight_bound D (by omega:3 ≤ 3*m+1) (band_switch ht).1 g F
  let z:=∫X,(fullModel δ (3*m+1) (t^3/4) g X).re ∂siteMeasure S
  rw [af] at neg;change 2*(∑j,max 0 (-x j)) ≤ a-z at neg
  have lo:1-K*r^m ≤ z/a:=by change 1-K*r^m ≤ meanSign δ t g m;linarith only [(sg (P.imp_right And.left)).2]
  have J:=(le_div_iff₀ ap).mp lo
  have G:K*r^m*a ≤ K*r^m*U:=mul_le_mul_of_nonneg_left au (mul_nonneg k (pow_nonneg rp.le _))
  have E:2*(∑j,max 0 (-x j)) ≤ K*U*r^m:=by linarith only [J,G,neg]
  have h: L*s^m ≤ R*U:=(pf hm P F).trans (absolute_spectral_floor x R0 bd nuc)
  have fac:0 ≤ K*U/L*(r/s)^m:=by positivity
  calc _ ≤ K*U*r^m:=E
       _= K*U/L*(r/s)^m*(L*s^m):=by rw [div_pow];field_simp [lp.ne',sp.ne']
       _≤ K*U/L*(r/s)^m*(R*U):=mul_le_mul_of_nonneg_left h fac
       _=_:=by ring
#print axioms controlled_second
#print axioms negative_nuclear_decoupling
end LQG.Continuum.HanBulk
