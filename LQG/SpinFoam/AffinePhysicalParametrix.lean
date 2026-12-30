import LQG.SpinFoam.EllipticAngularMultiplier
import LQG.SpinFoam.ResolvedAffineChain
import LQG.SpinFoam.ResolvedPhysicalDerivative

/-! Uniform regularizers for both bounded projective charts, valid for
the actual normalized physical draws for *every* size of the two
Lorentz frames. The closed compact parameter set includes zero
limiting radial lengths rather than assuming bounded inverse boosts. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Matrix Set Metric
open scoped ContDiff
noncomputable section
def affineBox:Set V:=(Set.univ.pi (fun _:Fin 2=>closedBall (0:Raw) 1)) ×ˢ
  ((Set.univ.pi (fun _:Fin 3=>closedBall (0:Spinor) 2)) ×ˢ (Set.univ.pi (fun _:Fin 2=>Icc (0:ℝ) 8)))
def paramSet(w ξ χ:Spinor)(ε:ℝ):Set V:=affineBox ∩ {x|
    (1≤‖areaDet (ray x 0) w‖ ∧ (sizeSq (ray x 1)=1 ∧ sizeSq (ray x 2)=1)) ∧
    ((pull (mat x 0) (ray x 0)=scale (len x 0) (ray x 1)) ∧
    (pull (mat x 1) (ray x 0)=scale (len x 1) (ray x 2))) ∧ ε≤discrepancy ξ χ x}
theorem compact_param(w ξ χ:Spinor)(ε:ℝ):IsCompact (paramSet w ξ χ ε):=by
  have K:IsCompact affineBox:=(isCompact_univ_pi (fun _=>isCompact_closedBall _ _)).prod
    ((isCompact_univ_pi (fun _=>isCompact_closedBall _ _)).prod (isCompact_univ_pi (fun _=>isCompact_Icc)))
  have A:IsClosed {x:V|1≤‖areaDet (ray x 0) w‖}:=isClosed_le continuous_const (by fun_prop)
  have B(i:Fin 3):IsClosed {x:V|sizeSq (ray x i)=1}:=isClosed_eq (by fun_prop) continuous_const
  have coeff (i:Fin 2)(j:Fin 3):IsClosed {x:V|pull (mat x i) (ray x 0)=scale (len x i) (ray x j)}:=isClosed_eq (by fun_prop) (by fun_prop)
  exact K.inter_right ((A.inter ((B 1).inter (B 2))).inter (((coeff 0 1).inter (coeff 1 2)).inter (isClosed_le continuous_const (cont_discrepancy ξ χ))))
theorem size_mag_scale{r:ℝ}(hr:0≤r)(a:Spinor):mag (scale r a)=r*mag a:=by
  rw [mag,sizeSq_scale,normSq_ofReal,Real.sqrt_mul (mul_nonneg hr hr),Real.sqrt_mul_self hr];rfl
theorem affine_len_le(X:Frame){z:Spinor}(nz:z≠(0,0))(bz:‖z‖≤2):rlen X z≤8:=by
  have ur:=unitRay_norm nz
  have h:rlen X z=mag z*rlen X (unitRay z):=by
    change mag (transport X z)/_=mag z*(mag (transport X (unitRay z))/_)
    conv_lhs=>rw [←scale_mag nz,transport_scale,size_mag_scale (mag_pos nz).le]
    ring
  have magB:mag z≤4:=by
    rw [Prod.norm_def,max_le_iff] at bz
    rw [mag,Real.sqrt_le_iff];constructor
    · norm_num
    · simp only [sizeSq,normSq_eq_norm_sq];nlinarith [sq_le_sq' (by linarith [norm_nonneg z.1] : -2≤‖z.1‖) bz.1,sq_le_sq' (by linarith [norm_nonneg z.2] : -2≤‖z.2‖) bz.2]
  rw [h];have est:=mul_le_mul magB (rlen_le X ur) (rlen_pos X (fun e=>by rw [e] at ur;simp [sizeSq] at ur)).le (by norm_num : (0:ℝ)≤4)
  linarith
theorem make_param(X Y:Frame){z w ξ χ:Spinor}{ε:ℝ}(nz:z≠(0,0))(bz:‖z‖≤2)(trans:1≤‖areaDet z w‖)
    (away:ε≤discrepancy ξ χ (make X Y z)):make X Y z∈paramSet w ξ χ ε:=by
  refine ⟨?_,⟨trans,unitRay_norm (transport_ne_zero X nz),unitRay_norm (transport_ne_zero Y nz)⟩,⟨pull_real X nz,pull_real Y nz⟩,away⟩
  constructor
  · intro i _;fin_cases i <;>simp [make,Metric.mem_closedBall,normalized_unit]
  constructor
  · intro i _;fin_cases i
    · simpa [make,Metric.mem_closedBall] using bz
    · simpa [make,Metric.mem_closedBall] using (norm_unit (unitRay_norm (transport_ne_zero X nz))).trans (by norm_num : (1:ℝ)≤2)
    · simpa [make,Metric.mem_closedBall] using (norm_unit (unitRay_norm (transport_ne_zero Y nz))).trans (by norm_num : (1:ℝ)≤2)
  · intro i _;fin_cases i
    · exact ⟨(rlen_pos X nz).le,affine_len_le X nz bz⟩
    · exact ⟨(rlen_pos Y nz).le,affine_len_le Y nz bz⟩
theorem physical_parametrix(k n:ℕ)(p:ℝ){ξ χ:Spinor}(ux:sizeSq ξ=1)(uy:sizeSq χ=1)(w:Spinor){ε:ℝ}(ep:0<ε):
    ∃R:V→ℝ,ContDiff ℝ ∞ R ∧ ∀x∈paramSet w ξ χ ε,R x*ell k (n+1) p ξ χ w x=1:=by
  apply uniform_parametrix k n p ux uy (compact_param ..)
  intro x hx
  obtain ⟨_,⟨h,a,b⟩,⟨m,n⟩,d⟩:=hx
  exact ⟨⟨fun e=>by rw [e,norm_zero] at h;linarith,a,b,m,n⟩,ep.trans_le d⟩
theorem normalized_draw(X Y:Frame){z:Spinor}(nz:z≠(0,0)):draw (N X) (N Y) z=make X Y z:=by
  have A(X:Frame):mag (pull (N X) z)=rlen X z:=by rw [pull_real X nz];exact length_scale (unitRay_norm (transport_ne_zero X nz)) (rlen_pos X nz)
  have B(X:Frame):unitRay (pull (N X) z)=unitRay (transport X z):=by
    change scale (↑(mag (pull (N X) z))⁻¹) (pull (N X) z)=_
    rw [A,pull_real X nz];apply Prod.ext <;>simp [scale,←mul_assoc,(rlen_pos X nz).ne']
  change (![(normalized X),(normalized Y)],![z,unitRay (pull (N X) z),unitRay (pull (N Y) z)],![mag (pull (N X) z),mag (pull (N Y) z)])=make X Y z
  rw [A,A,B,B];rfl
#print axioms physical_parametrix
#print axioms normalized_draw
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
