import LQG.Continuum.FluxBarrier
/-! Quantitative positive neighborhood of the finite-lattice trivial
configuration. Under a small enough common angular cutoff on the links,
every genuine bare zero-boost face has weight at least one half,
uniformly throughout Han's certified fugacity interval. -/
noncomputable section
open Real Matrix
open scoped Matrix.Norms.L2Operator BigOperators
namespace LQG.Continuum.Sheet
open LQG.Kinematics.Graph LQG.Continuum.Cube MatrixClass Angular CenterResidue HanFace Transfer

theorem add_star_scalar (g:SU2) : g.val+star g.val = (2*su2HalfTr g:ℝ) • (1:Matrix (Fin 2) (Fin 2) ℂ) :=by
  rw [su2_star_eq_adjugate,Matrix.adjugate_fin_two]
  have ht:=su2_trace g;rw [Matrix.trace_fin_two] at ht
  ext i j;fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply,Matrix.one_apply] <;>
    first
    | exact ht
    | simpa [add_comm] using ht

theorem sq_opdist_id (g:SU2):opdist g 1 ^ 2=2*(1-su2HalfTr g) :=by
  change ‖g.val-1‖^2 = _
  rw [CStarRing.norm_sq]
  have hu:star g.val*g.val=1:=Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  have e:star (g.val-1)*(g.val-1) = (2*(1-su2HalfTr g):ℝ) • (1:Matrix (Fin 2) (Fin 2) ℂ):=by
    rw [star_sub,star_one]
    calc (star g.val-1)*(g.val-1) = star g.val*g.val+1-(g.val+star g.val) :=by noncomm_ring
         _ = _ :=by rw [hu,add_star_scalar,show 2*(1-su2HalfTr g)=2-2*su2HalfTr g by ring,sub_smul,two_smul]
  rw [e,norm_smul,Real.norm_eq_abs,norm_one,mul_one,abs_of_nonneg]
  nlinarith [(su2HalfTr_mem_Icc g).2]

def angle (g:SU2):ℝ:=arccos (su2HalfTr g)
theorem cos_angle (g:SU2):cos (angle g)=su2HalfTr g:=cos_arccos (su2HalfTr_mem_Icc g).1 (su2HalfTr_mem_Icc g).2

theorem angle_opdist (g:SU2):opdist g 1 ≤ angle g ∧ angle g ≤ Real.pi/2*opdist g 1 :=by
  have hd:0 ≤ opdist g 1:=norm_nonneg _
  have hp:=pi_pos
  have ha:0 ≤ angle g:=arccos_nonneg _
  have hb:angle g ≤ Real.pi:=arccos_le_pi _
  have hc:=one_sub_sq_div_two_le_cos (x:=angle g)
  have hl:=cos_le_one_sub_mul_cos_sq (x:=angle g) (by rwa [abs_of_nonneg ha])
  rw [cos_angle] at hc hl
  have hq:=sq_opdist_id g
  constructor
  · nlinarith
  · have hp2:0<Real.pi^2:=sq_pos_of_pos hp
    have hl':(2/Real.pi^2)*(angle g)^2 ≤ 1-su2HalfTr g:=by linarith
    have ub:=mul_le_mul_of_nonneg_left hl' hp2.le
    field_simp [pi_ne_zero] at ub
    have hn:0 ≤ Real.pi/2*opdist g 1:=by positivity
    nlinarith only [ub,hq,ha,hn,mul_nonneg hp2.le (sq_nonneg (opdist g 1))]

theorem inverse_radius (g:SU2):opdist g⁻¹ 1=opdist g 1:=by
  have e:su2HalfTr g⁻¹=su2HalfTr g:=rfl
  have he:opdist g⁻¹ 1^2=opdist g 1^2:=by rw [sq_opdist_id,sq_opdist_id,e]
  have h1:0 ≤ opdist g⁻¹ 1:=norm_nonneg _
  have h2:0 ≤ opdist g 1:=norm_nonneg _
  simpa only [sqrt_sq h1,sqrt_sq h2] using congrArg Real.sqrt he

theorem square_radius (a b c d:SU2) :
    opdist (square a b c d) 1 ≤ opdist a 1+opdist b 1+opdist c 1+opdist d 1:=by
  have hab:=product_error a b 1 1
  have hcd:=product_error c d 1 1
  have hh:=product_error (a*b) ((c*d)⁻¹) 1 1
  simp only [mul_one,inverse_radius] at hab hcd hh
  unfold square;linarith only [hab,hcd,hh]

theorem lipschitz_packet {A:ℕ} {n:Occupation A} (hn:n∈states A) (u:ℝ):
    |Angular.packet n (cos u)-1| ≤ A*u^2/6:=by
  unfold Angular.packet
  apply (product_diff _ _ (fun i _=>by rw [abs_pow];exact pow_le_one₀ (abs_nonneg _) (normalized_bounds _ _).1)).trans
  calc (∑ i:Fin A,|factor (i.val+1) (cos u)^(n i).val-1|)
      ≤ ∑ i:Fin A,(n i).val*((cas (i.val+1):ℝ)*u^2/6):=by
          apply Finset.sum_le_sum;intro i _
          exact (pow_diff (normalized_bounds _ _).1 _).trans
            (mul_le_mul_of_nonneg_left (normalized_bounds _ _).2 (Nat.cast_nonneg _))
    _ = (energy n:ℝ)*u^2/6:=by
      unfold energy;push_cast;rw [Finset.sum_mul,Finset.sum_div]
      apply Finset.sum_congr rfl;intro _ _;ring
    _ ≤ _:=by
      have he:(energy n:ℝ)≤A:=by exact_mod_cast (Finset.mem_filter.mp hn).2.2
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he (sq_nonneg _)) (by norm_num)

theorem face_lower {t:ℝ} (ht:t∈band) {m:ℕ} (hm:1 ≤ m) (g:SU2):
    1-(((3*m+1:ℕ):ℝ)/6)*(angle g)^2 ≤ physical t m g:=by
  have hp:0<t^3/4:=(band_switch ht).1
  have hA:3 ≤ 3*m+1:=by omega
  unfold physical height;rw [←cos_angle g,face_as_mean]
  rw [←mean_const hA hp (1-(((3*m+1:ℕ):ℝ)/6)*(angle g)^2)]
  apply mean_mono_on hA hp
  intro n hn
  linarith [(abs_le.mp (lipschitz_packet hn (angle g))).1]

def cutoffRadius (m:ℕ):ℝ:=1/(4*Real.pi*Real.sqrt (m+1))
theorem near_trivial {t:ℝ} (ht:t∈band) {m:ℕ} (hm:1 ≤ m) (a b c d:SU2)
    (ha:angle a ≤ cutoffRadius m) (hb:angle b ≤ cutoffRadius m)
    (hc:angle c ≤ cutoffRadius m) (hd:angle d ≤ cutoffRadius m):
    (1:ℝ)/2 ≤ physical t m (square a b c d):=by
  have hu:=square_radius a b c d
  have hv:opdist (square a b c d) 1 ≤ 4*cutoffRadius m:=by linarith [(angle_opdist a).1,(angle_opdist b).1,(angle_opdist c).1,(angle_opdist d).1]
  have hw:angle (square a b c d) ≤ 1/(2*sqrt (m+1)):=by
    apply (angle_opdist _).2.trans
    apply (mul_le_mul_of_nonneg_left hv (by positivity:0 ≤ Real.pi/2)).trans_eq
    dsimp [cutoffRadius];field_simp [pi_ne_zero]
    <;> ring
  have hs:0 < (m:ℝ)+1:=by positivity
  have hq:=pow_le_pow_left₀ (show 0 ≤ angle (square a b c d) from arccos_nonneg _) hw 2
  have hr:=face_lower ht hm (square a b c d)
  have hbnd:(((3*m+1:ℕ):ℝ)/6)*(angle (square a b c d))^2 ≤ 1/2:=by
    apply (mul_le_mul_of_nonneg_left hq (by positivity:0 ≤ ((3*m+1:ℕ):ℝ)/6)).trans
    push_cast;rw [div_pow,mul_pow,sq_sqrt hs.le]
    field_simp;linarith
  linarith

#print axioms sq_opdist_id
#print axioms angle_opdist
#print axioms lipschitz_packet
#print axioms near_trivial
end LQG.Continuum.Sheet
