import LQG.SpinFoam.AffineExceptionalDirections
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A scalar parametrix simultaneously uses the two genuine angular
first derivatives and attenuation to order k. It never divides by the
face overlap, or by either derivative separately. The scalar inverse
can be smoothly extended off the compact family of cut-off angular
data, uniformly in all external Lorentz boosts. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Set Metric
open scoped ContDiff
noncomputable section
def damp(k:ℕ)(ξ χ:Spinor)(x:V):ℝ:=(1-normSq (Q ξ χ x))^k
def ell(k n:ℕ)(p:ℝ)(ξ χ w:Spinor)(x:V):ℝ:=damp k ξ χ x+normSq (J n p ξ χ w x)+normSq (J n p ξ χ (scale I w) x)
theorem normSqS:ContDiff ℝ ∞ Complex.normSq:=(Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
theorem damp_smooth(k:ℕ)(ξ χ:Spinor):ContDiff ℝ ∞ (damp k ξ χ):=(contDiff_const.sub (normSqS.comp (smoothQ ξ χ))).pow _
theorem ell_smooth(k n:ℕ)(p:ℝ)(ξ χ w:Spinor):ContDiff ℝ ∞ (ell k n p ξ χ w):=((damp_smooth k ξ χ).add (normSqS.comp (smoothJ n p ξ χ w))).add (normSqS.comp (smoothJ n p ξ χ (scale I w)))
def admiss(w:Spinor)(x:V):Prop:=(areaDet (ray x 0) w≠0) ∧ sizeSq (ray x 1)=1 ∧ sizeSq (ray x 2)=1 ∧
    (pull (mat x 0) (ray x 0)=scale (len x 0) (ray x 1)) ∧ (pull (mat x 1) (ray x 0)=scale (len x 1) (ray x 2))
theorem ell_pos(k n:ℕ)(p:ℝ){ξ χ w:Spinor}(ux:sizeSq ξ=1)(uy:sizeSq χ=1){x:V}
    (good:admiss w x)(away:0<discrepancy ξ χ x):0<ell k (n+1) p ξ χ w x:=by
  obtain ⟨tr,ua,ub,ma,nb⟩:=good
  have bound:‖Q ξ χ x‖≤1:=by
    unfold Q crossQ;rw [norm_mul,herm_swap χ _,Complex.norm_conj]
    simpa using mul_le_mul (overlap_bound ua ux) (overlap_bound ub uy) (norm_nonneg _) zero_le_one
  by_cases h:‖Q ξ χ x‖=1
  · by_contra! le
    have a:0≤damp k ξ χ x:=by simp [damp,normSq_eq_norm_sq,h]
    have z1:=normSq_nonneg (J (n+1) p ξ χ w x);have z2:=normSq_nonneg (J (n+1) p ξ χ (scale I w) x)
    unfold ell at le
    exact away.ne' (affine_peak n p ux uy x tr ua ub ma nb h (normSq_eq_zero.mp (by linarith)) (normSq_eq_zero.mp (by linarith)))
  · have b:‖Q ξ χ x‖<1:=lt_of_le_of_ne bound h
    have a:0<damp k ξ χ x:=by unfold damp;rw [normSq_eq_norm_sq];apply pow_pos;nlinarith [norm_nonneg (Q ξ χ x),sq_lt_sq' (by linarith [norm_nonneg (Q ξ χ x)] : -1<‖Q ξ χ x‖) b]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg a (normSq_nonneg _)) (normSq_nonneg _)
theorem smooth_inv_on{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]{f:E→ℝ}(sf:ContDiff ℝ ∞ f){K:Set E}(kc:IsCompact K)(pos:∀x∈K,0<f x):
    ∃R:E→ℝ,ContDiff ℝ ∞ R ∧ ∀x∈K,R x*f x=1:=by
  by_cases no:K.Nonempty
  · obtain ⟨x,hx,lower⟩:=kc.exists_isMinOn no sf.continuous.continuousOn
    let δ:=f x;have dp:0<δ:=pos x hx
    let b:ContDiffBump (0:ℝ):=⟨δ/4,δ/2,by linarith,by linarith⟩
    have den(y:E):0<f y^2+b (f y):=by
      by_cases v:f y=0
      · have b0:b (0:ℝ)=1:=b.one_of_mem_closedBall (by simpa using b.rIn_pos.le)
        simp [v,b0]
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero v) b.nonneg
    refine ⟨fun y=>f y/(f y^2+b (f y)),sf.div ((sf.pow 2).add (b.contDiff.comp sf)) (fun y=>(den y).ne'),?_⟩
    intro y hy
    have lo:δ≤f y:=lower hy
    have zero:b (f y)=0:=b.zero_of_le_dist (by rw [Real.dist_eq,sub_zero,abs_of_pos (pos y hy)];change δ/2≤_;linarith)
    change f y/(f y^2+b (f y))*f y=1
    rw [zero,add_zero];field_simp [(pos y hy).ne']
  · exact ⟨0,contDiff_const,fun x hx=>(no ⟨x,hx⟩).elim⟩
theorem uniform_parametrix(k n:ℕ)(p:ℝ){ξ χ w:Spinor}(ux:sizeSq ξ=1)(uy:sizeSq χ=1){K:Set V}(kc:IsCompact K)
    (good:∀x∈K,admiss w x ∧ 0<discrepancy ξ χ x):
    ∃R:V→ℝ,ContDiff ℝ ∞ R ∧ ∀x∈K,R x*ell k (n+1) p ξ χ w x=1:=
  smooth_inv_on (ell_smooth ..) kc (fun x hx=>ell_pos k n p ux uy (good x hx).1 (good x hx).2)
#print axioms uniform_parametrix
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
