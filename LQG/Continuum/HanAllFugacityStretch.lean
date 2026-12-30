import LQG.Continuum.HanCylinderVacuumSpectrum
/-! At every positive fugacity, without any condensation or center-
balance hypothesis, a single 2⁴ microscopic seed decides the signed
zero/nonzero sector on the entire family of even four-tori. Nuclear
control is from the noncompact Haar integral and is independent of λ. -/
noncomputable section
open Filter Real Finset MeasureTheory
open scoped Topology ENNReal
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect
theorem generic_nuclear {S:Type*}[Fintype S][AddCommGroup S](D:Fin 3→S){A:ℕ}(ha:3 ≤ A){l:ℝ}(lp:0<l)(g:ℝ)
 (F:Features (seam D A l g false)):(∑i,|(transfer_hermitian D ha lp g F).eigenvalues i|) ≤ stretchCost^(Fintype.card S):=by
  have I:=nuclear_one_period D ha lp g F
  have asL:(∫X,‖fullModel (base D) A l g X‖ ∂siteMeasure S)=(∫⁻X,‖fullModel (base D) A l g X‖ₑ ∂siteMeasure S).toReal:=
    integral_norm_eq_lintegral_eNorm (full_L1 (base D) ha lp g).aestronglyMeasurable
  have B:(∫⁻X,‖fullModel (base D) A l g X‖ₑ ∂siteMeasure S).toReal ≤ (capCost S).toReal:=ENNReal.toReal_mono capCost_lt.ne (lintegral_mono (oriented_absolute_bound (base D) ha lp g))
  rw [cap_per_site] at B
  exact I.trans (asL.le.trans (B.trans (pow_le_pow_left₀ ENNReal.toReal_nonneg (le_max_right ..) _)))
variable {a b c m:ℕ}{t g:ℝ}
theorem universal_levels (a b c:ℕ){m:ℕ}(hm : 1 ≤ m){t:ℝ}(tp:0<t)(g:ℝ):∃L:CylinderLevels a b c m t g,
 (∑i,|L.value i|) ≤ stretchCost^(sliceCells a b c):=by
  let D:=axes a b c;let A:=3*m+1;let l:=t^3/4
  have ha:3 ≤ A:=by dsimp [A];omega
  have lp:0<l:=by dsimp [l];positivity
  obtain ⟨F⟩:=make_features (seam_PD D ha lp g false)
  let H:=transfer_hermitian D ha lp g F
  let x:=H.eigenvalues
  have tr:∀(N:ℕ)(hp:0<N),partitionAt D A l g N hp=((∑i,x i^N:ℝ):ℂ):=by
    intro N hp;obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hp.ne'
    exact (thermal_trace D ha lp g F n).trans (hermitian_power_trace H _)
  refine ⟨⟨F.size,x,tr⟩,?_⟩
  simpa only [triple_card,sliceCells] using generic_nuclear D ha lp g F
theorem universal_stretch (a b c d:ℕ){m:ℕ}(hm : 1 ≤ m){t:ℝ}(tp:0<t)(g:ℝ){u:ℝ}(up:0<u)
 (seed:rectFloor a b c 0 m t g u):rectFloor a b c d m t g (nextBase u):=by
  classical
  obtain ⟨L,nuc⟩:=universal_levels a b c hm tp g
  let V:=sliceCells a b c
  have pair:u^(2*V) ≤ ∑i,L.value i^2:=by
    have S:u^(vbox a b c 0) ≤ rectangle a b c 0 m t g:=seed
    have v:vbox a b c 0=2*V:=by change V*2=2*V;ring
    simpa only [v,cylinder_moment L,show period 0=2 by rfl,sq_abs] using S
  have nz:¬∀i,L.value i=0:=by intro Z; simp only [Z,zero_pow (by decide:2≠0),sum_const_zero] at pair;exact (pow_pos up _).not_ge pair
  push Not at nz;obtain ⟨i,hi⟩:=nz
  obtain ⟨j,_,cap⟩:=exists_max_image (univ:Finset (Fin L.dim)) (fun i=>|L.value i|) ⟨i,mem_univ _⟩
  let R:=|L.value j|;have max(i:Fin L.dim):|L.value i| ≤ R:=cap i (mem_univ _)
  have rp:0<R:=(abs_pos.mpr hi).trans_le (max i)
  have peak:(nextBase u)^V ≤ R:=by
    rw [nextBase,div_pow,←pow_mul];exact (div_le_iff₀ (pow_pos stretch_pos _)).mpr (pair.trans (absolute_spectral_floor L.value rp.le max nuc))
  change (nextBase u)^(V*period d) ≤ rectangle a b c d m t g
  rw [pow_mul,cylinder_moment L];exact (pow_le_pow_left₀ (pow_pos (next_pos up) _).le peak _).trans (single_le_sum
    (f:=fun i:Fin L.dim=>|L.value i|^(period d)) (fun i _=>pow_nonneg (abs_nonneg _) _) (mem_univ j))
theorem universal_floor {m:ℕ}(hm : 1 ≤ m){t:ℝ}(tp:0<t)(g:ℝ)(z:0<rectangle 0 0 0 0 m t g):
 ∃u:ℝ,0<u ∧ ∀a b c d,rectFloor a b c d m t g u:=by
  let b:=min 1 (rectangle 0 0 0 0 m t g);have bp:0<b:=lt_min one_pos z
  have s:rectFloor 0 0 0 0 m t g b:=by
    change b^16 ≤ _;rw [show (16:ℕ)=15+1 by decide,pow_succ]
    exact (mul_le_of_le_one_left bp.le (pow_le_one₀ bp.le (min_le_left ..))).trans (min_le_right ..)
  exact ⟨_,next_pos (next_pos (next_pos (next_pos bp))),fun a b c d=>by
    have A:=floor_cycle (universal_stretch 0 0 0 a hm tp g bp s)
    have B:=floor_cycle (universal_stretch 0 0 a b hm tp g (next_pos bp) A)
    have C:=floor_cycle (universal_stretch 0 a b c hm tp g (next_pos (next_pos bp)) B)
    exact universal_stretch a b c d hm tp g (next_pos (next_pos (next_pos bp))) C⟩
#print axioms universal_floor
end LQG.Continuum.HanBulk
