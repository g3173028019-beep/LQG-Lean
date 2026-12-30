import LQG.Continuum.PhysicalCenterIdentity
/-! Uniform-in-species bound for removing the physical Casimir cutoff from
the signed and unsigned center fibres. An exponential comparison moment
handles the moving tail without reversing two limits by fiat. -/
noncomputable section
open Filter Real
open scoped BigOperators Topology
namespace LQG.Continuum.CenterResidue

def err (m:ℕ) : ℝ := 2*(1/2:ℝ)^(m/2)+2*tilt⁻¹^m

private theorem t_bounds {t:ℝ} (ht:t∈band) : 1<t ∧ t≤2 ∧ 2≤t^3 := by
  have h:=ht.1
  have h':=ht.2
  have hp:=pow_le_pow_left₀ (by norm_num [lowerT]:0≤lowerT) h 3
  norm_num [lowerT,upperT] at h h' hp
  exact ⟨by linarith,by linarith,by linarith⟩

theorem receipt_bound (b:Bool) {t:ℝ} (ht:t∈band) : |(sgn b*t^3)⁻¹|≤1/2 := by
  obtain ⟨ht1,_,ht3⟩ := t_bounds ht
  rw [abs_inv,abs_mul,show |sgn b|=1 by cases b <;> norm_num [sgn],one_mul,
    abs_of_pos (pow_pos (by linarith:0<t) 3),←one_div]
  exact one_div_le_one_div_of_le (by norm_num) ht3

private theorem bounded_probe (b:Bool) {t:ℝ} (ht:t∈band) (r:Fin 3) : |probe b t r|≤2 := by
  have h := t_bounds ht
  have ht0 : 0<t := by linarith [h.1]
  have hi := (inv_le_one₀ ht0).2 h.1.le
  cases b <;> fin_cases r <;> norm_num [probe,abs_of_pos ht0,abs_of_pos (inv_pos.mpr ht0)] <;> linarith [h.2.1]

/-- Uniform pointwise approximation; only H≤m is needed for the low-energy
estimate, not fixed H. The other configurations are paid by the tilt^H moment. -/
theorem strip_bound (b:Bool) {t:ℝ} (ht:t∈band) (m H:ℕ) :
    |stripped b t m H - probe b t (residue H)| ≤ err m * tilt^H := by
  let c := (sgn b*t^3)⁻¹
  let x := probe b t (residue H)
  have hc : |c|≤1/2 := receipt_bound b ht
  have hx : |x|≤2 := bounded_probe b ht _
  have ht1 : 1≤tilt := by norm_num [tilt]
  have hp : 1≤tilt^H := one_le_pow₀ ht1
  have he : 0≤err m := by unfold err tilt;positivity
  have ha (k:ℕ) : |c^k|≤(1/2:ℝ)^k := by
    rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) hc _
  have h1 (h:H≤3*m+1) :
      |stripped b t m H - x|=|x| * |c^(m-rounded H+1)| := by
    unfold stripped;rw [if_pos h];change |x*(1-c^_)-x|=_
    rw [show x*(1-c^(m-rounded H+1))-x= -(x*c^(m-rounded H+1)) by ring,abs_neg,abs_mul]
  by_cases hHm : H≤m
  · rw [h1 (by omega)]
    have hr : m/2≤m-rounded H+1 := by unfold rounded;omega
    have hpp := (ha (m-rounded H+1)).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr)
    have hhh := mul_le_mul hx hpp (abs_nonneg _) (by norm_num)
    exact hhh.trans ((by unfold err; exact le_add_of_nonneg_right (by unfold tilt; positivity) : 2*(1/2:ℝ)^(m/2)≤err m).trans (le_mul_of_one_le_right he hp))
  · have htail : 1 ≤ tilt⁻¹^m * tilt^H := by
      rw [inv_pow,show (tilt^m)⁻¹*tilt^H=tilt^H/tilt^m by rw [div_eq_mul_inv,mul_comm],one_le_div (pow_pos (by norm_num [tilt]) _)]
      exact pow_le_pow_right₀ ht1 (by omega)
    have low : |stripped b t m H-x|≤2 := by
      by_cases h:H≤3*m+1
      · rw [h1 h]
        exact (mul_le_mul_of_nonneg_left ((ha _).trans (pow_le_one₀ (by norm_num) (by norm_num))) (abs_nonneg x)).trans (by simpa using hx)
      · simpa [stripped,h,x] using hx
    apply low.trans
    have hhigh : 0≤(2*(1/2:ℝ)^(m/2))*tilt^H := mul_nonneg (by positivity) (by norm_num [tilt])
    unfold err; nlinarith only [htail,hhigh]

theorem residual_expectation_error (b:Bool) {t:ℝ} (ht:t∈band) (m D:ℕ) :
    |measureFactor (fug t D)*(∑' n:Fin D→ℕ, productWeight (fug t D) n*
        stripped b t m (totalEnergy (grades D) n)) - phys D t (probe b t) 0| ≤
       err m*Real.exp 8 := by
  let W := productWeight (fug t D)
  let E := totalEnergy (grades D)
  let P := measureFactor (fug t D)
  let G := fun n:Fin D→ℕ=> W n*(probe b t (residue (E n)))
  let d := fun n:Fin D→ℕ=> W n*(stripped b t m (E n)-probe b t (residue (E n)))
  have hq (i:Fin D) : 0≤fug t D i ∧ fug t D i<1 := rel_lt_one ht _ (by omega)
  have hP : 0<P ∧ P≤1 := product_positive hq
  have W0 (n:Fin D→ℕ) : 0≤W n := Finset.prod_nonneg (fun i _=>pow_nonneg (hq i).1 _)
  have he : 0≤err m := by unfold err tilt;positivity
  have hmaj (n:Fin D→ℕ) : ‖d n‖ ≤ err m*(W n*tilt^(E n)) := by
    rw [Real.norm_eq_abs,show d n=_ by rfl,abs_mul,abs_of_nonneg (W0 n)]
    simpa only [mul_left_comm,mul_assoc] using mul_le_mul_of_nonneg_left (strip_bound b ht m (E n)) (W0 n)
  have hM := finite_exponential_moment ht D
  have hsum := hM.1.mul_left (err m)
  have hsub : Summable d := Summable.of_norm_bounded hsum hmaj
  have hg : Summable G := by simpa [G,W,E] using weight_probe_summable (grades D) (fug t D) hq (probe b t) 0
  have hsumd := tsum_of_norm_bounded (hM.1.hasSum.mul_left (err m)) hmaj
  rw [Real.norm_eq_abs] at hsumd
  have hphys : phys D t (probe b t) 0=P*∑' n,G n := by simp [phys,expect,G,E,W,P]; rfl
  have hT : (∑' n:Fin D→ℕ, productWeight (fug t D) n*stripped b t m (totalEnergy (grades D) n))=
       (∑' n,d n)+(∑' n,G n) := by
    rw [←hsub.tsum_add hg];apply tsum_congr;intro n;change W n*_ = d n+G n;dsimp [d,G];ring
  rw [hT,hphys]
  change |P*(_+_)-P*_|≤_
  rw [mul_add,add_sub_cancel_right,abs_mul,abs_of_pos hP.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hP.2).trans (hsumd.trans (mul_le_mul_of_nonneg_left hM.2 he))

#print axioms strip_bound
#print axioms residual_expectation_error
end LQG.Continuum.CenterResidue

