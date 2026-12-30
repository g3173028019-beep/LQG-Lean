import LQG.SpinFoam.CartanCriticalAxes

/-! Complete wedge selection rule at fixed arbitrary Lorentz frames. If
there is no saturated stationary CP¹ direction, the actual integrated face
is exponentially small (uniform in real γ). If there is one, its demodulated
physical amplitude tends to the explicit nonzero singular-axis transfer.
This treats real-saturated but nonstationary configurations as well. -/
namespace LQG.SpinFoam.Magnetic
open Complex MeasureTheory Set Filter LightlikePort Laplace Edge
open scoped ComplexConjugate Topology
noncomputable section

theorem midpoint_integral_exact (X Y:Frame)(u v:SU2compact)(r:ℝ)(h:X⁻¹*Y=embed u*cartanFrame (2*r)*embed v)
    {ξ η:Spinor}(hx:sizeSq ξ=1)(hy:sizeSq η=1)(γ:ℝ)(n:ℕ):
    (∫z:ℂ,chartDensity γ n X Y ξ η z)=∫z:ℂ,chartDensity γ n (cartanFrame (-r)) (cartanFrame r)
        (act u⁻¹.val ξ) (reverseRay (act v.val (antipode η))) z :=by
  have left:(embed u*cartanFrame r)*(cartanFrame (-r)*embed u⁻¹)=1:=by
    rw [←mul_assoc,mul_assoc (embed u),cartan_add,add_neg_cancel,cartan_zero];simp [embed]
  have right:(embed u*cartanFrame r)*(cartanFrame r*embed v)=X⁻¹*Y:=by
    rw [h,←mul_assoc,mul_assoc (embed u),cartan_add,←two_mul]
  rw [coherent_face_relative _ _ _ _ _ _ hx hy,←left,←right,coherent_face_left_gauge _ _ _ _ _ _ _ hx hy]
  simp_rw [absorb_endpoints]

private theorem compact_gap {a b:Spinor}(ha:sizeSq a=1)(hb:sizeSq b=1)(no:¬singularFor 1 a b):
    mismatch 1 1 a (reverseRay b)≠0:=by
  intro M
  have B:=(saturation_iff_zero_mismatch 1 1 ha (reverse_is_unit hb)).mpr M
  obtain ⟨z,hz,H⟩:=B
  have C:criticalFor 1 1 a (reverseRay b):=⟨z,hz,H,fun w=>by simp [tangentGap]⟩
  apply no
  simpa [dual_inv] using (critical_iff_singular 1 1 ha (reverse_is_unit hb)).mp C

private theorem midway_noncritical (r:ℝ){a b:Spinor}(ha:sizeSq a=1)(hb:sizeSq b=1)
    (N:¬singularFor (cartanFrame (2*r)) a b):∃ q:ℝ,0 ≤ q ∧ q < 1 ∧ ∀(γ:ℝ)(n:ℕ),
    ‖∫z:ℂ,chartDensity γ n (cartanFrame (-r)) (cartanFrame r) a (reverseRay b) z‖ ≤
    q^n*∫z:ℂ,pairMass (cartanFrame (-r)) (cartanFrame r) z:=by
  by_cases Z:r=0
  · have N0:¬singularFor 1 a b:=by simpa only [Z,mul_zero,cartan_zero] using N
    simpa only [Z,neg_zero,cartan_zero] using offshell_face_bound 1 1 ha (reverse_is_unit hb) (compact_gap ha hb N0)
  · have T:2*r≠0:=mul_ne_zero two_ne_zero Z
    have HH:1 < Real.cosh (2*r):=Real.one_lt_cosh.mpr T
    have hr:0<separation r:=mul_pos (by norm_num) (sub_pos.mpr HH)
    obtain ⟨F,B⟩:=axis_tests r ha hb N
    exact nonaxial_suppression r hr (ξ:=a) (η:=reverseRay b) ha (reverse_is_unit hb)
      (by simpa only [dual_inv b] using F) (by simpa only [dual_inv b] using B)

theorem nonstationary_exponential (X Y:Frame){ξ η:Spinor}(hx:sizeSq ξ=1)(hy:sizeSq η=1)(No:¬criticalFor X Y ξ η):
    ∃ q:ℝ,0 ≤ q ∧ q < 1 ∧ ∀(γ:ℝ)(n:ℕ),‖∫z:ℂ,chartDensity γ n X Y ξ η z‖ ≤
      q^n*(∫z:ℂ,pairMass X Y z):=by
  obtain ⟨u,v,s,hg⟩:=exists_cartan (X⁻¹*Y)
  let r:=s/2
  let a:=act u⁻¹.val ξ;let b:=act v.val (antipode η)
  have eqs:2*r=s:=by dsimp [r];ring
  have h:X⁻¹*Y=embed u*cartanFrame (2*r)*embed v:=by rw [eqs,←cartan_bridge];exact hg
  have ha:sizeSq a=1:=(compact_size _ _).trans hx
  have hb:sizeSq b=1:=(compact_size _ _).trans ((sizeSq_antipode _).trans hy)
  have N:¬singularFor (cartanFrame (2*r)) a b:=by
    intro M;apply No;apply (critical_iff_singular X Y hx hy).mpr
    rw [h];exact pull_singular u v _ ξ (antipode η) M
  obtain ⟨q,q0,q1,B⟩:=midway_noncritical r ha hb N
  refine ⟨q,q0,q1,?_⟩
  intro γ n
  rw [midpoint_integral_exact X Y u v r h hx hy γ n]
  apply (B γ n).trans_eq
  apply congrArg (fun t:ℝ=>q^n*t)
  rw [frame_pair_radial_mass,frame_pair_radial_mass,cartan_inv,neg_neg,cartan_add,←two_mul,←cartan_bridge,coshDist_diagR,hg,coshDist_cartan,eqs]

theorem nonstationary_physical_limit (X Y:Frame){ξ η:Spinor}(hx:sizeSq ξ=1)(hy:sizeSq η=1)
    (No:¬criticalFor X Y ξ η)(γ:ℝ):Tendsto (fun n:ℕ=>physicalFace γ n X Y ξ η) atTop (𝓝 0):=by
  obtain ⟨q,hq,h1,H⟩:=nonstationary_exponential X Y hx hy No
  let C:ℝ:=(∫z:ℂ,pairMass X Y z)/Real.pi
  apply squeeze_zero_norm (a:=fun n:ℕ=>((n:ℝ)*q^n+q^n)*C)
  · intro n
    have W:(n:ℂ)+1=↑((n:ℝ)+1):=by norm_cast
    simp only [physicalFace,norm_mul,coherentPhase_norm,W,norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
    apply (mul_le_mul_of_nonneg_left (H γ n) (by positivity)).trans_eq;unfold C;ring
  · simpa using ((tendsto_self_mul_const_pow_of_lt_one hq h1).add (tendsto_pow_atTop_nhds_zero_of_lt_one hq h1)).mul_const C

#print axioms nonstationary_exponential
#print axioms nonstationary_physical_limit
end
end LQG.SpinFoam.Magnetic
