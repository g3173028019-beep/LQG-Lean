import LQG.Continuum.HanSignedNuclearContinuum
/-! Odd as well as even powers of the true boundary spectrum.
The relative trace-norm error is exponentially small in the area-cutoff
index, uniformly in the time period (not uniformly in spatial volume).
No one-step positivity is put in by a sign or square-root convention. -/
noncomputable section
open Finset Matrix Filter
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect
theorem power_absolute_gap (x R:ℝ)(bd:|x| ≤ R)(n:ℕ):
 |x^(n+1)-|x|^(n+1)| ≤ 2*max 0 (-x)*R^n:=by
  by_cases xp:0≤x
  · simp [abs_of_nonneg xp,max_eq_left (neg_nonpos.mpr xp)]
  · have xn:=le_of_lt (lt_of_not_ge xp)
    have h:=abs_add_le (x^(n+1)) (-(|x|^(n+1)))
    rw [abs_neg,abs_pow,abs_of_nonneg (pow_nonneg (abs_nonneg x) _)] at h
    rw [sub_eq_add_neg,max_eq_right (neg_nonneg.mpr xn),←abs_of_nonpos xn]
    apply h.trans
    have y:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) bd n) (abs_nonneg x)
    rw [pow_succ];linarith only [y]
theorem all_clock_gap {J:Type*}[Fintype J](x:J→ℝ){R ε:ℝ}(R0:0≤R)(bd:∀i,|x i| ≤ R)
 (mass:2*(∑j,max 0 (-x j))≤ε*R)(n:ℕ):
 (∑i,|x i^(n+1)-|x i|^(n+1)|) ≤ ε*R^(n+1):=by
  calc _ ≤ ∑i,2*max 0 (-x i)*R^n:=sum_le_sum fun j _=>power_absolute_gap _ _ (bd j) n
       _= (2*∑j,max 0 (-x j))*R^n:=by rw [Finset.mul_sum,Finset.sum_mul]
       _≤(ε*R)*R^n:=mul_le_mul_of_nonneg_right mass (pow_nonneg R0 _)
       _=_:=by rw [pow_succ];ring
theorem thermal_probe_gap {J:Type*}[Fintype J](x:J→ℝ)(b:J→ℂ)(bh:∀i,‖b i‖≤1){d:ℝ}(N:ℕ)
 (h:∑i,|x i^N-|x i|^N|≤d):
 ‖(∑i,b i*(x i:ℂ)^N) - ∑i,b i*(Complex.ofReal |x i|)^N‖≤d:=by
  rw [←sum_sub_distrib]
  calc _ ≤ ∑i,‖b i*(x i:ℂ)^N-b i*(Complex.ofReal |x i|)^N‖:=norm_sum_le ..
       _≤∑i,|x i^N-|x i|^N|:=by
         apply sum_le_sum;intro i _
         rw [←mul_sub,norm_mul,←Complex.ofReal_pow,←Complex.ofReal_pow,←Complex.ofReal_sub,
          Complex.norm_real,Real.norm_eq_abs]
         exact mul_le_of_le_one_left (abs_nonneg _) (bh i)
       _≤d:=h
variable {S:Type*}[Fintype S][AddCommGroup S]
theorem physical_all_clocks {t:ℝ}(ht:t∈band)(nt:eta t≠0)(D:Fin 3→S)(g:ℝ):
 ∃C q:ℝ,0≤C ∧ 0<q ∧ q<1 ∧ ∀ᶠm:ℕ in atTop,∀ (hm : 1 ≤ m),permitted D t m →
 ∀(F:Features (seam D (3*m+1) (t^3/4) g false)),
 let x:=(transfer_hermitian D (by omega:3≤3*m+1) (band_switch ht).1 g F).eigenvalues
 ∀n:ℕ,0<(∑i,|x i|^(n+1)) ∧
 (∑i,|x i^(n+1)-|x i|^(n+1)|) ≤ C*q^m*(∑i,|x i|^(n+1)) ∧
 0<(partitionAt D (3*m+1) (t^3/4) g (n+1) (by omega)).re:=by
  classical
  obtain ⟨C,q,c,qp,q1,cut⟩:=negative_nuclear_decoupling ht nt D g
  have cv:Tendsto (fun m:ℕ=>C*q^m) atTop (nhds 0):=by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one qp.le q1).const_mul C
  obtain ⟨L,lp,floor⟩:=controlled_second ht nt D g (s:=1/2) (by norm_num) (by norm_num)
  refine ⟨C,q,c,qp,q1,?_⟩
  filter_upwards [cut,floor,cv.eventually_lt_const (by norm_num:(0:ℝ)<1)] with m E P sm
  intro hm ok F x n
  have nz:¬∀i,x i=0:=by
    intro zz;have f:=P hm ok F
    change L*(1/2:ℝ)^m ≤ ∑i,x i^2 at f
    simp only [zz,zero_pow (by decide:2≠0),Finset.sum_const_zero] at f
    exact (not_lt_of_ge f) (by positivity)
  push_neg at nz;obtain ⟨i,hi⟩:=nz
  obtain ⟨j,_,mx⟩:=exists_max_image (univ:Finset (Fin F.size)) (fun j=>|x j|) ⟨i,mem_univ _⟩
  let R:=|x j|;have bd(k:Fin F.size):|x k|≤R:=mx k (mem_univ k)
  have rp:0<R:=(abs_pos.mpr hi).trans_le (bd i)
  have nuclear:=E hm ok F R rp.le bd
  have G:=all_clock_gap x rp.le bd nuclear n
  have peak:R^(n+1)≤∑k,|x k|^(n+1):=single_le_sum (f:=fun k=>|x k|^(n+1)) (fun k _=>pow_nonneg (abs_nonneg _) _) (mem_univ j)
  have pos:0<∑k,|x k|^(n+1):=(pow_pos rp _).trans_le peak
  have cb:0≤C*q^m:=mul_nonneg c (pow_nonneg qp.le _)
  have Q:=G.trans (mul_le_mul_of_nonneg_left peak cb)
  refine ⟨pos,Q,?_⟩
  rw [thermal_trace D (by omega) (band_switch ht).1 g F n,hermitian_power_trace
      (transfer_hermitian D (by omega) (band_switch ht).1 g F),Complex.ofReal_re]
  change 0<∑i,x i^(n+1)
  have a:=Finset.abs_sum_le_sum_abs (fun i=>x i^(n+1)-|x i|^(n+1)) univ
  rw [sum_sub_distrib] at a
  have l:=(abs_le.mp (a.trans Q)).1
  have b:=mul_lt_mul_of_pos_right sm pos
  linarith only [l,b]
#print axioms thermal_probe_gap
#print axioms physical_all_clocks
end LQG.Continuum.HanBulk

