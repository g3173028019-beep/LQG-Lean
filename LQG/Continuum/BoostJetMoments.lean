import LQG.Continuum.BoostJetFactor
/-! First and second angular moments of each true magnetic beta law, for
arbitrary minimal spin and every weight including its two endpoints.
This computes the coefficients from the normalized continuous integral. -/
noncomputable section
open Real Set Filter MeasureTheory
namespace LQG.Continuum.BoostJet
open LQG.SpinFoam.Magnetic
def momentDensity (n k j:ℕ) (t:ℝ):ℝ:=base n k t*(t/(1+t))^j
def moment (n k j:ℕ):ℝ:=(n+1:ℝ)*∫t in Ioi (0:ℝ),momentDensity n k j t
theorem beta_moment {n k:ℕ} (hk:k≤n) (j:ℕ):
    IntegrableOn (momentDensity n k j) (Ioi (0:ℝ)) ∧
    moment n k j=((n:ℝ)+1)*(n.choose k:ℝ)*(k+j).factorial*(n-k).factorial/(n+j+1).factorial:=by
  have hn:k+j+(n-k)=n+j:=by omega
  have he:momentDensity n k j= fun t=> (n.choose k:ℝ)*betaKernel (k+j) (n-k) t:=by
    ext t;unfold momentDensity base betaKernel;rw [hn,div_pow,div_mul_div_comm,pow_add t k j,show (1+t)^(n+j+2)=(1+t)^(n+2)*(1+t)^j by rw [←pow_add];congr 1;omega,←mul_div_assoc,mul_assoc]
  obtain ⟨hi,hh⟩:=magnetic_beta_integral (k+j) (n-k)
  refine ⟨he ▸ hi.const_mul _,?_⟩
  rw [moment,he,integral_const_mul,hh,hn];ring

theorem moment_step {n k:ℕ} (hk:k≤n) (j:ℕ):
    moment n k (j+1)=moment n k j*((k+j+1:ℕ):ℝ)/(n+j+2:ℕ):=by
  rw [(beta_moment hk _).2,(beta_moment hk _).2,show k+(j+1)=k+j+1 by omega,
    show n+(j+1)+1=(n+j+1)+1 by omega,Nat.factorial_succ (k+j),Nat.factorial_succ (n+j+1)]
  push_cast;field_simp <;> ring
theorem moment_zero {n k:ℕ} (hk:k≤n):moment n k 0=1:=by
  have h:=radial_magnetic_norm hk
  have he:momentDensity n k 0=fun t=>(n.choose k:ℝ)*(t^k/(1+t)^(n+2)):=by ext t;simp [momentDensity,base];ring
  rw [moment,he,integral_const_mul,←mul_assoc];exact h
theorem moment_one {n k:ℕ} (hk:k≤n):moment n k 1=((k:ℝ)+1)/((n:ℝ)+2):=by
  simpa [moment_zero hk] using (moment_step hk 0)
theorem moment_two {n k:ℕ} (hk:k≤n):moment n k 2=((k:ℝ)+1)*((k:ℝ)+2)/(((n:ℝ)+2)*((n:ℝ)+3)):=by
  have h:=moment_step hk 1;push_cast at h;rw [moment_one hk] at h;rw [h];field_simp <;> ring
theorem base_int {n k:ℕ} (hk:k≤n):IntegrableOn (base n k) (Ioi (0:ℝ)):=by
  have he:momentDensity n k 0=base n k:=by funext t;simp [momentDensity]
  rw [←he];exact (beta_moment hk 0).1
def rawMoment (n k j:ℕ):ℝ:=(n+1:ℝ)*∫t in Ioi (0:ℝ),base n k t*((angular t).val)^j
private theorem poly1 {n k:ℕ} (hk:k≤n):rawMoment n k 1=moment n k 0-2*moment n k 1:=by
  have e:(fun t=>base n k t*((angular t).val)^1)=ᵐ[volume.restrict (Ioi (0:ℝ))]
    fun t=>momentDensity n k 0 t-2*momentDensity n k 1 t:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    change 0 < t at ht
    rw [angular_val (le_of_lt ht)];simp only [momentDensity,pow_zero,pow_one,mul_one]
    field_simp [show 1+t≠0 by positivity];ring
  rw [rawMoment,integral_congr_ae e,integral_sub (beta_moment hk 0).1 ((beta_moment hk 1).1.const_mul _),integral_const_mul];unfold moment;ring
private theorem poly2 {n k:ℕ} (hk:k≤n):rawMoment n k 2=moment n k 0-4*moment n k 1+4*moment n k 2:=by
  have e:(fun t=>base n k t*((angular t).val)^2)=ᵐ[volume.restrict (Ioi (0:ℝ))]
    fun t=>momentDensity n k 0 t-4*momentDensity n k 1 t+4*momentDensity n k 2 t:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    change 0 < t at ht
    rw [angular_val (le_of_lt ht)];simp only [momentDensity,pow_zero,pow_one,mul_one]
    field_simp [show 1+t≠0 by positivity];ring
  have i:IntegrableOn (fun t=>momentDensity n k 0 t-4*momentDensity n k 1 t) (Ioi (0:ℝ)):= (beta_moment hk 0).1.sub ((beta_moment hk 1).1.const_mul _)
  rw [rawMoment,integral_congr_ae e,integral_add i ((beta_moment hk 2).1.const_mul _),integral_sub (beta_moment hk 0).1 ((beta_moment hk 1).1.const_mul _)]
  simp_rw [integral_const_mul];unfold moment;ring
theorem angular_mean {n k:ℕ}(hk:k≤n):rawMoment n k 1=((n:ℝ)-2*k)/((n:ℝ)+2):=by
  rw [poly1 hk,moment_zero hk,moment_one hk];field_simp;ring
theorem angular_square {n k:ℕ}(hk:k≤n):rawMoment n k 2=(((n:ℝ)-2*k)^2+n+2)/(((n:ℝ)+2)*((n:ℝ)+3)):=by
  rw [poly2 hk,moment_zero hk,moment_one hk,moment_two hk];field_simp;ring
#print axioms angular_mean
#print axioms angular_square
end LQG.Continuum.BoostJet
