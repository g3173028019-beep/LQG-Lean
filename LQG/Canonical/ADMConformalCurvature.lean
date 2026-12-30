import LQG.Canonical.ADMConformalChart

/-! Scalar curvature and density from the genuine Christoffels for
q=a⁴δ. The cancellations remove every |∇a|² term in three dimensions.
Pure-trace but arbitrarily space-dependent momentum has a nontrivial
connection term: Dⱼπⁱʲ=∂ᵢp−2p∂ᵢa/a. -/
namespace LQG.Canonical.ADMVariation.Conformal
open Matrix Vendor.Lightlike Filter Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

def lap (a:V3→ℝ) (x:V3) :=∑i,d2 a i i x

theorem ric_contract (u:V3) (d:M3) : (∑i,∑r,
    (L (d r) r i i-L (d i) r r i+∑l,(L u r r l*L u l i i-L u r i l*L u l r i))) =
    -8*∑i,(d i i+(u i)^2) := by
  simp [L,Matrix.one_apply,Fin.sum_univ_three];ring

theorem D_log (a:V3→ℝ) (ha:ContDiff ℝ 2 a) {x:V3} (hz:a x≠0) (i:Coord) :
    pd i (A a i) x+(A a i x)^2 = d2 a i i x/a x := by
  have eq : (fun y=>a y*A a i y)=ᶠ[𝓝 x] (pd i a) := by
    filter_upwards [ha.continuous.continuousAt.eventually_ne hz] with y hy
    dsimp [A];field_simp
  have v:pd i (fun y=>a y*A a i y) x=d2 a i i x := congrArg (fun D:V3→L[ℝ]ℝ=>D (Pi.single i 1)) (eq.fderiv_eq (𝕜:=ℝ))
  rw [pd_mul i (ha.differentiable (by norm_num) x) (A_diff ha i hz)] at v
  unfold A at v ⊢
  field_simp [hz] at v ⊢;linear_combination (norm:=ring) v

theorem ricci_trace (a:V3→ℝ) (ha:ContDiff ℝ 2 a) {x:V3} (hz:a x≠0) :
    (∑i,Vendor.Lightlike.ricci (spatial a) i i x)= -8*lap a x/a x := by
  let u:V3:=fun i=>A a i x
  let d:M3:=Matrix.of (fun j i=>pd j (A a i) x)
  have h:=ric_contract u d
  simp only [Vendor.Lightlike.ricci,Vendor.Lightlike.riemann,derivative_chris a ha hz,
    christoffel_formula a x (ha.differentiable (by norm_num) x) hz]
  change (∑i,∑r,(L (d r) r i i-L (d i) r r i+∑l,(L u r r l*L u l i i-L u r i l*L u l r i)))=_
  rw [h];change -8*∑i,(pd i (A a i) x+(A a i x)^2)=_
  simp_rw [D_log a ha hz];rw [←Finset.sum_div];unfold lap;ring

theorem scalar_curvature (a:V3→ℝ) (ha:ContDiff ℝ 2 a) {x:V3} (hz:a x≠0) :
    Vendor.Lightlike.scalarCurvature (spatial a) x = -8*lap a x/(a x)^5 := by
  change (∑i,∑j,(spatial a x)⁻¹ i j*Vendor.Lightlike.ricci (spatial a) i j x)=_
  rw [inverse_g a x hz]
  have diag (T:M3) (r:ℝ) : (∑i,∑j,iso r i j*T i j)=r*T.trace := by
    simp [iso,Matrix.one_apply,Fin.sum_univ_three,Matrix.trace];ring
  let T:M3:=Matrix.of (fun i j=>Vendor.Lightlike.ricci (spatial a) i j x)
  change (∑i,∑j,iso ((a x)^4)⁻¹ i j*T i j)=_
  rw [diag T]
  change ((a x)^4)⁻¹*(∑i,Vendor.Lightlike.ricci (spatial a) i i x)=_
  rw [ricci_trace a ha hz];field_simp

theorem momentum_divergence (a p:V3→ℝ) {x:V3} (ha:DifferentiableAt ℝ a x)
    (hp:DifferentiableAt ℝ p x) (hz:a x≠0) (i:Coord) :
    Vendor.Lightlike.Canonical.momentumDivergence (spatial a) (momentum p) i x=
      pd i p x-2*p x*A a i x := by
  have d (j:Coord):pd j (fun y=>momentum p y i j) x=pd j p x*(1:M3) i j := by
    change pd j (fun y=>p y*(1:M3) i j) x=_
    rw [pd_mul j hp (differentiableAt_const _),pd_const];ring
  simp only [Vendor.Lightlike.Canonical.momentumDivergence,d,christoffel_formula a x ha hz]
  fin_cases i <;> simp [L,momentum,iso,Fin.sum_univ_three,Matrix.one_apply] <;> ring

theorem conformal_density (a p:V3→ℝ) (ha:ContDiff ℝ 2 a) (x:V3) (hz:0<a x) :
    H (spatial a) (momentum p) x= -(3/2:ℝ)*(a x)^2*(p x)^2+8*a x*lap a x := by
  have vol : Real.sqrt (spatial a x).det=(a x)^6 := by rw [metricDet,show (a x)^12=((a x)^6)^2 by ring,Real.sqrt_sq (by positivity)]
  have iso_mul (r s:ℝ) : iso r*iso s=iso (r*s) := by simp [iso,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm]
  have iso_tr (r:ℝ) : (iso r).trace=3*r :=by simp [iso,Matrix.trace_smul];ring
  change Vendor.Lightlike.Canonical.kineticDensity (spatial a) (momentum p) x - _=_
  rw [Vendor.Lightlike.Canonical.kineticDensity,vol,scalar_curvature a ha hz.ne']
  change ((iso (a x^4)*iso (p x)*iso (a x^4)*iso (p x)).trace -
    (1/((3:ℝ)-1))*(iso (a x^4)*iso (p x)).trace^2)/(a x)^6 - _=_
  simp only [iso_mul,iso_tr];field_simp;ring

#print axioms scalar_curvature
#print axioms momentum_divergence
#print axioms conformal_density
end
end LQG.Canonical.ADMVariation.Conformal
