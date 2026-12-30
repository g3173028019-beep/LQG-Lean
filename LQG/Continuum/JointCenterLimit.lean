import LQG.Continuum.CenteredEnsemble
/-! A simultaneous lattice-size/Casimir-cutoff estimate, with an explicit
growth restriction on the four-volume. This is concentration near the
center for the positive variation measure, not a joint continuum limit
of local fields, an asymptotic-freedom beta function, or a thermodynamic
limit taken before the spin cutoff. -/
noncomputable section
open Real Filter
open scoped Topology
namespace LQG.Continuum.Sheet
open LQG.Kinematics.Graph MatrixClass Angular CenterResidue

def volumeSites (l:ℕ):ℕ:=(l+1)^4
def baseCost:ℝ:=2^12/((1/2)^6*haarCoeff^4)

theorem sizes (l:ℕ):Fintype.card (EdgeIdx l)=4*volumeSites l ∧
    Fintype.card (FaceIdx l)=6*volumeSites l:=by
  simp [EdgeIdx,FaceIdx,Lattice,volumeSites,Cycle,Fintype.card_fun,mul_comm]

theorem index_degree (l:ℕ):degree l=12*volumeSites l:=by
  unfold degree;rw [(sizes l).1];omega
theorem coeff_power (l:ℕ):normCoeff l=((1/2:ℝ)^6*haarCoeff^4)^volumeSites l:=by
  unfold normCoeff;rw [(sizes l).1,(sizes l).2,mul_pow,←pow_mul,←pow_mul]

theorem cost_pos:0<baseCost:=by unfold baseCost haarCoeff;positivity

theorem rate_volume (l m:ℕ) {R:ℝ}:
    errCoeff l*(m:ℝ)^degree l*R^m = momentBound*((baseCost*(m:ℝ)^12)^volumeSites l*R^m):=by
  unfold errCoeff baseCost
  rw [coeff_power,index_degree]
  simp only [mul_pow,div_pow,pow_mul]
  ring

private theorem subextensive_exponent (L:ℕ→ℕ)
    (h:Tendsto (fun m:ℕ=>(volumeSites (L m):ℝ)*log (m:ℝ)/(m:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun m:ℕ=>(volumeSites (L m):ℝ)*(log baseCost+12*log (m:ℝ))/(m:ℝ)) atTop (𝓝 0):=by
  have hl:Tendsto (fun m:ℕ=>Real.log (m:ℝ)) atTop atTop:=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp:(Tendsto (fun m:ℕ=>(12:ℝ)+log baseCost/log (m:ℝ)) atTop (𝓝 12)):=by
    simpa using (hl.const_div_atTop (log baseCost)).const_add 12
  have hh:Tendsto (fun m:ℕ=>(12+log baseCost/log (m:ℝ))*((volumeSites (L m):ℝ)*log (m:ℝ)/(m:ℝ))) atTop (𝓝 0):=by
    simpa using hp.mul h
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with m hm
  have hc:1 < (m:ℝ):=by exact_mod_cast (show 1 < m by omega)
  have hz:= (Real.log_pos hc).ne'
  field_simp [hz];ring

/-- If V_m log(m)/m→0, the probability that *any* positively oriented
plaquette of the joint four-torus lies a fixed distance from the center
goes to zero. V_m is the number of sites, not the side length. -/
theorem joint_concentration {a t:ℝ} (ha:a<1) (ht:t∈band) (L:ℕ→ℕ)
    (hV:Tendsto (fun m:ℕ=>(volumeSites (L m):ℝ)*log (m:ℝ)/(m:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun m:ℕ=>defectFraction (L m) a t m) atTop (𝓝 0):=by
  let R:=decay a
  have hr:0<R ∧ R<1:=rate_guard ha
  have hn:log R<0:=Real.log_neg hr.1 hr.2
  let c:=exp (log R/2)
  have hc:0 ≤ c ∧ c<1:=⟨(exp_pos _).le,exp_lt_one_iff.mpr (by linarith)⟩
  have hd:= (subextensive_exponent L hV).eventually_lt_const (by linarith: (0:ℝ)< -(log R)/2)
  have hpow:Tendsto (fun m:ℕ=>momentBound*c^m) atTop (𝓝 0):=by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc.1 hc.2).const_mul momentBound
  apply squeeze_zero' ((eventually_ge_atTop (1:ℕ)).mono fun m hm=>(normalized_defect_bound ha ht (L m) hm).1) _ hpow
  filter_upwards [hd,eventually_ge_atTop (1:ℕ)] with m he hm
  have hm0:0 < (m:ℝ):=by exact_mod_cast (show 0 < m by omega)
  have hex:(volumeSites (L m):ℝ)*(log baseCost+12*log (m:ℝ)) ≤ -(log R)/2*m:=by
    exact ((div_lt_iff₀ hm0).mp he).le
  apply (normalized_defect_bound ha ht (L m) hm).2.trans
  rw [rate_volume]
  apply mul_le_mul_of_nonneg_left _ momentBound_nonneg
  change (baseCost*(m:ℝ)^12)^volumeSites (L m)*R^m ≤ (exp (log R/2))^m
  have heq:(baseCost*(m:ℝ)^12)^volumeSites (L m)*R^m =
      exp ((volumeSites (L m):ℝ)*(log baseCost+12*log (m:ℝ))+(m:ℝ)*log R):=by
    rw [Real.exp_add,Real.exp_natCast_mul,Real.exp_natCast_mul,Real.exp_add,Real.exp_log cost_pos,Real.exp_log hr.1]
    rw [show (12:ℝ)*log (m:ℝ)=(12:ℕ)*log (m:ℝ) by norm_num]
    rw [Real.exp_natCast_mul,Real.exp_log hm0]
  rw [heq,←Real.exp_natCast_mul]
  apply Real.exp_le_exp.mpr;linarith
#print axioms sizes
#print axioms joint_concentration
end LQG.Continuum.Sheet
