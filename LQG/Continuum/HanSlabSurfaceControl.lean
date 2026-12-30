import LQG.Continuum.HanTrueEvenVolumeFloor
/-! A quantitative finite-cylinder error independent of transfer rank:
a single large eigenvalue bounds every even clock from below; the
one-period signed nuclear bound controls all small eigenvalues above.
The boundary free-energy penalty scales with cross-sectional area. -/
noncomputable section
open Matrix MeasureTheory Finset Real
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect
theorem surface_slab {t:ℝ}(ht:t∈band)(a b c:ℕ)(g:ℝ){m:ℕ}(hm : 1 ≤ m){u:ℝ}(up:0<u)
 (seed:rectFloor a b c 0 m t g u):
 ∃A:ℝ,∀n:ℕ,let N:ℝ:=period n;let V:ℝ:=Fintype.card (Triple a b c)
 let z:=rectangle a b c n m t g
 0<z ∧ N*A ≤ log z ∧ log z ≤ N*A+V*(log stretchCost-log (nextBase u)):=by
  classical
  let D:=axes a b c;let l:=t^3/4;let cap:=3*m+1
  have ha:3 ≤ cap:=by dsimp [cap];omega
  have p:0<l:=(band_switch ht).1
  obtain ⟨F⟩:=make_features (seam_PD D ha p g false)
  let h:=transfer_hermitian D ha p g F;let x:=h.eigenvalues
  have tr(n:ℕ):rectangle a b c n m t g=∑i,|x i|^(period n):=by
    let k:=2*n+1;have kn:k+1=period n:=by dsimp [k,period];omega
    have E:∀(N:ℕ)(hp:0<N),(partitionAt D cap l g N hp).re=∑i,x i^N:=by
      intro N hp;obtain ⟨s,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hp.ne'
      rw [thermal_trace D ha p g F s,hermitian_power_trace h,Complex.ofReal_re]
    change (partitionAt D cap l g (period n) (by unfold period;omega)).re=_
    rw [E];apply sum_congr rfl;intro i _;simp only [period,pow_mul,sq_abs]
  let V:=Fintype.card (Triple a b c)
  let C:=stretchCost^V
  have c0:0<C:=pow_pos stretch_pos _
  have af:(∫X,‖fullModel (base D) cap l g X‖ ∂siteMeasure (Triple a b c))=(absMass (base D) t g m).toReal:=
    integral_norm_eq_lintegral_eNorm (full_L1 (base D) ha p g).aestronglyMeasurable
  have U:=uniform_absolute_ceiling ht (base D) g hm;rw [cap_per_site] at U
  have nuc:(∑i,|x i|) ≤ C:=(nuclear_one_period D ha p g F).trans (af.le.trans (U.trans (pow_le_pow_left₀ ENNReal.toReal_nonneg (le_max_right ..) _)))
  have base2:u^(2*V) ≤ ∑i,x i^2:=by
    have P:=seed
    change u^(vbox a b c 0) ≤ rectangle a b c 0 m t g at P
    rw [tr] at P
    have eq:vbox a b c 0=2*V:=by dsimp [V];rw [triple_card];unfold vbox;change _*2=2*_;ring
    rw [eq] at P;simpa only [show period 0=2 by rfl,sq_abs] using P
  have nz:¬∀i,x i=0:=by
    intro z;simp only [z,zero_pow (by decide:2≠0),sum_const_zero] at base2
    exact (not_lt_of_ge base2) (pow_pos up _)
  push Not at nz;obtain ⟨i,hi⟩:=nz
  obtain ⟨j,_,mx⟩:=exists_max_image (univ:Finset (Fin F.size)) (fun j=>|x j|) ⟨i,mem_univ _⟩
  let R:=|x j|;have bd(i:Fin F.size):|x i| ≤ R:=mx i (mem_univ _)
  have rp:0<R:=(abs_pos.mpr hi).trans_le (bd i)
  have rfloor:(nextBase u)^V ≤ R:=by
    rw [nextBase,div_pow,←pow_mul];exact (div_le_iff₀ c0).mpr (base2.trans (absolute_spectral_floor x rp.le bd nuc))
  have logs:=(Real.log_le_log (pow_pos (next_pos up) _) rfloor);rw [Real.log_pow] at logs
  refine ⟨log R,?_⟩
  intro n N V' z
  let k:=2*n+1;have Nn:period n=k+1:=by dsimp [period,k];omega
  have floor:R^(period n) ≤ z:=by rw [show z=_ from tr n];exact single_le_sum (f:=fun i=>|x i|^(period n)) (fun i _=>pow_nonneg (abs_nonneg _) _) (mem_univ j)
  have zp:0<z:=(pow_pos rp _).trans_le floor
  have ceil:z ≤ R^k*C:=by
    rw [show z=_ from tr n,Nn]
    calc _=∑i,|x i|^k*|x i|:=by simp only [pow_succ]
         _ ≤ ∑i,R^k*|x i|:=sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (bd i) k) (abs_nonneg _)
         _=R^k*(∑i,|x i|):=(mul_sum ..).symm
         _ ≤ _:=mul_le_mul_of_nonneg_left nuc (pow_nonneg rp.le _)
  have l:=log_le_log (pow_pos rp _) floor;rw [log_pow] at l
  have r:=log_le_log zp ceil;rw [log_mul (pow_pos rp _).ne' c0.ne',log_pow,show log C=(V:ℝ)*log stretchCost from Real.log_pow ..] at r
  refine ⟨zp,l,?_⟩
  have ex:N=(k:ℝ)+1:=by dsimp [N];rw [Nn];push_cast;rfl
  change log z ≤ N*log R+(V:ℝ)*(log stretchCost-log (nextBase u))
  rw [ex];linarith only [r,logs]
#print axioms surface_slab
end LQG.Continuum.HanBulk

