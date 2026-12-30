import LQG.Continuum.DepletionExponential
/-! A genuinely global angular envelope for the physical all-spin stack.
In particular the uniform angular gap away from ±I is exponential in m,
not a formal expansion on either component of the flat locus. -/
noncomputable section
open Real Filter Set
open scoped Topology BigOperators
namespace LQG.Continuum.Angular
open HanFace Transfer CenterResidue

def damping (u:ℝ) := max |cos u| rate
def coercivity : ℝ := 1/(16*Real.pi^2)

theorem momentBound_nonneg : 0≤momentBound := by
  unfold momentBound
  exact mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (by norm_num [rho,tilt]))) (exp_pos _).le

theorem single_packet_abs {m:ℕ} (n:Occupation (3*m+1)) (b:Bool) (u:ℝ) :
    |packet n (orient b (cos u))|≤|cos u|^(n 0).val := by
  rw [packet_oriented,abs_mul,show |phase b n|=1 by cases b <;> simp [phase,abs_pow],one_mul]
  unfold packet;rw [Fin.prod_univ_succ,abs_mul,Finset.abs_prod]
  simp only [Fin.val_zero,Nat.zero_add,factor_one,abs_pow]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (Finset.prod_le_one₀
    (fun i _=>pow_nonneg (abs_nonneg _) _) (fun i _=>pow_le_one₀ (abs_nonneg _) (normalized_bounds _ u).1))

theorem packet_envelope {m:ℕ} {n:Occupation (3*m+1)} (hn:n∈states (3*m+1)) (b:Bool) (u:ℝ) :
    |packet n (orient b (cos u))|≤damping u^m*tilt^loss n := by
  apply (single_packet_abs n b u).trans
  have ha:=pow_le_pow_left₀ (abs_nonneg (cos u)) (le_max_left |cos u| rate) (n 0).val
  apply ha.trans
  have hb : 0≤damping u := (abs_nonneg _).trans (le_max_left _ _)
  have hcon : 1≤damping u*tilt := by
    have h:=mul_le_mul_of_nonneg_right (le_max_right |cos u| rate) (show 0≤tilt by norm_num [tilt])
    simpa [rate,tilt,damping] using h
  have hp := one_le_pow₀ hcon (n:=loss n)
  have hsum : (n 0).val+loss n=m := Nat.add_sub_of_le (half_cap hn)
  calc _ ≤ damping u^(n 0).val*(damping u*tilt)^loss n := le_mul_of_one_le_right (pow_nonneg hb _) hp
       _ = _ := by rw [mul_pow,←mul_assoc,←pow_add,hsum]

theorem global_envelope {m:ℕ} (hm:1≤m) {t:ℝ} (ht:t∈band) (b:Bool) (u:ℝ) :
    |height (t^3/4) m (orient b (cos u))|≤momentBound*damping u^m := by
  have hA : 3≤3*m+1 := by omega
  have hl := (band_switch ht).1
  unfold height;rw [face_as_mean]
  apply (abs_mean hA hl _).trans
  have h:=mean_mono_on hA hl (fun n hn=>packet_envelope hn b u)
  apply h.trans
  rw [mean_scale,mul_comm momentBound]
  exact mul_le_mul_of_nonneg_left (loss_moment hm ht) (pow_nonneg ((abs_nonneg _).trans (le_max_left _ _)) _)

theorem outside_exponential {t:ℝ} (ht:t∈band) {a:ℝ} (ha:a<1) :
    ∃ R:ℝ, 0<R ∧ R<1 ∧ ∀ m:ℕ,1≤m→∀u:ℝ,|cos u|≤a →
      |height (t^3/4) m (cos u)|≤momentBound*R^m := by
  have h : 0<rate ∧ rate<1 := by norm_num [rate,tilt]
  refine ⟨max a rate,h.1.trans_le (le_max_right _ _),max_lt ha h.2,?_⟩
  intro m hm u hu
  apply (global_envelope hm ht false u).trans
  apply mul_le_mul_of_nonneg_left _ momentBound_nonneg
  exact pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_left _ _)) (max_le_max_right rate hu) _

theorem coerce_pos : 0<coercivity := by unfold coercivity;positivity

theorem half_sphere {u:ℝ} (hu:0≤u) (hu':u≤Real.pi/2) :
    damping u≤exp (-coercivity*u^2) := by
  have hπ:=Real.pi_pos
  have hπ2 : 0<Real.pi^2 := by positivity
  have hx:=Real.cos_le_one_sub_mul_cos_sq (x:=u) (by rw [abs_of_nonneg hu];linarith)
  have hcos : 0≤cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith,hu'⟩
  have hc : coercivity≤2/Real.pi^2 := by unfold coercivity;field_simp [Real.pi_ne_zero];linarith
  have hcs := mul_le_mul_of_nonneg_right hc (sq_nonneg u)
  have hu2:=pow_le_pow_left₀ hu hu' 2
  have hb : coercivity*u^2≤1/64 := by
    apply (mul_le_mul_of_nonneg_left hu2 coerce_pos.le).trans_eq
    unfold coercivity;field_simp [Real.pi_ne_zero];ring
  have hsmall : rate≤1-1/64 := by norm_num [rate,tilt]
  have he:=Real.add_one_le_exp (-coercivity*u^2)
  unfold damping;rw [abs_of_nonneg hcos];exact max_le (by linarith) (by linarith)

theorem gaussian_envelope {t:ℝ} (ht:t∈band) {m:ℕ} (hm:1≤m) (b:Bool) {y:ℝ}
    (hy:0≤y) (hy':y≤sqrt (m:ℝ)*(Real.pi/2)) :
    |height (t^3/4) m (orient b (cos (y/sqrt m)))|≤momentBound*exp (-coercivity*y^2) := by
  have hm0:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have hm1:=Real.sqrt_pos.mpr hm0
  have h:=half_sphere (div_nonneg hy hm1.le) (by apply (div_le_iff₀ hm1).2;linarith)
  apply (global_envelope hm ht b _).trans
  apply mul_le_mul_of_nonneg_left _ momentBound_nonneg
  apply (pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_left _ _)) h m).trans_eq
  rw [←Real.exp_natCast_mul]
  congr 1;rw [div_pow,sq_sqrt hm0.le];field_simp
#print axioms global_envelope
#print axioms outside_exponential
#print axioms gaussian_envelope
end LQG.Continuum.Angular
