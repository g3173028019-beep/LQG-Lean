import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Group.FunctionSeries
/-! Norm topology of a fixed spectral packet under arbitrary independent
unit phases. Compactness uses the compact product torus and the actual
square-summability tail; no finite-dimensional truncation of the clock
flow is assumed. -/
namespace LQG.Canonical.PhaseTorus
noncomputable section
variable {ι:Type*} {E:ι→Type*} [∀i,NormedAddCommGroup (E i)] [∀i,NormedSpace ℂ (E i)]
def turn (θ:ι→Circle)(x:lp E 2):lp E 2:=
  ⟨fun i=>(θ i:ℂ) • x i,by
    apply (memℓp_gen_iff (p:=2) (by norm_num)).mpr
    simpa only [norm_smul,Circle.norm_coe,one_mul] using
      ((memℓp_gen_iff (p:=2) (by norm_num)).mp (lp.memℓp x))⟩
@[simp] theorem at_mode(θ:ι→Circle)(x:lp E 2)(i:ι):(turn θ x) i=(θ i:ℂ) •x i:=rfl
theorem turn_one(x:lp E 2):turn 1 x=x:=by ext i;simp [turn]
theorem turn_mul(a b:ι→Circle)(x:lp E 2):turn (a*b) x=turn a (turn b x):=by
  ext i;simp only [at_mode,Pi.mul_apply,Circle.coe_mul,mul_smul]
theorem norm_turn(a:ι→Circle)(x:lp E 2):‖turn a x‖=‖x‖:=by
  simp only [lp.norm_eq_tsum_rpow (p:=2) (by norm_num),at_mode,norm_smul,Circle.norm_coe,one_mul]
theorem turn_sub(a:ι→Circle)(x y:lp E 2):turn a (x-y)=turn a x-turn a y:=by ext i;simp [smul_sub]
theorem dist_turn(a:ι→Circle)(x y:lp E 2):dist (turn a x) (turn a y)=dist x y:=by
  rw [dist_eq_norm,dist_eq_norm,←turn_sub,norm_turn]
theorem turn_smul(a:ι→Circle)(c:ℂ)(x:lp E 2):turn a (c •x)=c • turn a x:=by
  ext i;change (a i:ℂ) • c •x i = c • (a i:ℂ) •x i
  exact smul_comm _ _ _
theorem square_dist(a b:ι→Circle)(x:lp E 2):
    dist (turn a x) (turn b x)^2=∑'i,‖(a i:ℂ)-(b i:ℂ)‖^2*‖x i‖^2:=by
  rw [dist_eq_norm]
  have h:=lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (turn a x-turn b x)
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_two] at h
  rw [h];apply tsum_congr;intro i
  change ‖(a i:ℂ) •x i - (b i:ℂ) •x i‖^2=_
  rw [←sub_smul,norm_smul,mul_pow]
theorem continuous_packet(x:lp E 2):Continuous (fun a:ι→Circle=>turn a x):=by
  rw [continuous_iff_continuous_dist]
  let f(i:ι)(p:(ι→Circle)×(ι→Circle)):ℝ:=‖(p.1 i:ℂ)-(p.2 i:ℂ)‖^2*‖x i‖^2
  have h1(i:ι):Continuous (f i):=by unfold f;fun_prop
  have sum:Summable (fun i=>‖x i‖^2):=by
    have h:=(memℓp_gen_iff (p:=2) (by norm_num)).mp (lp.memℓp x)
    norm_num only [ENNReal.toReal_ofNat,Real.rpow_two] at h;exact h
  have bd(i:ι)(p:(ι→Circle)×(ι→Circle)):‖f i p‖≤4*‖x i‖^2:=by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤f i p by dsimp [f];positivity)]
    have a:=norm_sub_le (p.1 i:ℂ) (p.2 i:ℂ)
    rw [Circle.norm_coe,Circle.norm_coe] at a
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith [norm_nonneg ((p.1 i:ℂ)-(p.2 i:ℂ))]
  have c:=continuous_tsum h1 (sum.mul_left 4) bd
  convert c.sqrt using 1
  funext p;rw [←square_dist,Real.sqrt_sq dist_nonneg]
theorem compact_packet(x:lp E 2):IsCompact (Set.range (fun a:ι→Circle=>turn a x)):=
  isCompact_range (continuous_packet x)
#print axioms dist_turn
#print axioms compact_packet
end
end LQG.Canonical.PhaseTorus
