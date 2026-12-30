import LQG.Canonical.ADMScalarClockData
/-! Exact existence test in the whole Cartesian chart: on a regular
positive-clock ADM datum, a smooth massless scalar solves *both*
original constraints if and only if the spatial one-form −Dᵢ/π is
closed. The witness on the sufficient side is the actual radial-path
integral. This neither asserts that every datum admits a clock nor
assumes the spacetime field equations. -/
namespace LQG.Canonical.ADMClock
noncomputable section
open Matrix Finset Vendor.Lightlike ADMVariation
set_option backward.isDefEq.respectTransparency false
theorem energy_branch (G:Gravity)(h:Patch G)(x:V3):
    H G x+(r G x^2+F G x/(r G x)^2)/2=0 ∧ F G x/(r G x)^2<r G x^2:=by
  have reg:ScalarClock.regular (H G x) (F G x*(1:ℝ)^2):=by simpa using h x
  obtain ⟨⟨e,_⟩,_,t⟩:=ScalarClock.reconstruct (H G x) 1 (F G x) reg
  have z:F G x*(-1/r G x)^2=F G x/(r G x)^2:=by ring
  change _ at e
  simp only [one_pow,mul_one] at e t
  change H G x+(r G x^2+F G x*(-1/r G x)^2)/2=0 at e
  change F G x*(-1/r G x)^2<r G x^2 at t
  rw [z] at e t;exact ⟨e,t⟩
theorem matter_norm (G:Gravity)(h:Patch G)(x:V3):
    normQ G x (target G x)=F G x/(r G x)^2:=by
  rw [target,norm_smul];unfold F momentum
  have hr:r G x≠0:=(ScalarClock.value_pos (h x)).ne'
  field_simp [hr,(positive G x).ne']
theorem scalar_given_shift (G:Gravity)(h:Patch G)(φ:V3→ℝ)(x:V3)(e:fderiv ℝ φ x=form G x):
    C G x+scalarH G x (momentum G x) (grad φ x)=0 ∧
      (volume G x)^2*normQ G x (grad φ x)<(momentum G x)^2:=by
  have gd:grad φ x=target G x:=by
    funext i;change fderiv ℝ φ x (ClockCurl.basis i)=_;rw [e,form,lift_basis]
  rw [gd,scalarH,matter_norm _ h]
  have hC:C G x=volume G x*H G x:=by unfold H;field_simp [(positive G x).ne']
  have form:C G x+((momentum G x)^2/volume G x+volume G x*(F G x/(r G x)^2))/2=
    volume G x*(H G x+(r G x^2+F G x/(r G x)^2)/2):=by
    rw [hC];unfold momentum
    field_simp [(positive G x).ne',show r G x≠0 from (ScalarClock.value_pos (h x)).ne'] <;>ring
  obtain ⟨c,t⟩:=energy_branch G h x
  rw [form,c,mul_zero]
  exact ⟨rfl,by simpa only [momentum,mul_pow] using mul_lt_mul_of_pos_left t (sq_pos_of_pos (positive G x))⟩
theorem exact_criterion (G:Gravity)(h:Patch G)(smooth:ContDiff ℝ 2 (form G)):
    ClockCurl.closed (form G) ↔∃φ:V3→ℝ,ContDiff ℝ 2 φ ∧∀x,shell G φ x:=by
  rw [ClockCurl.criterion smooth];constructor
  · rintro ⟨φ,hφ,e⟩;refine ⟨φ,hφ,?_⟩;intro x
    have d:=congrFun e x
    exact ⟨(scalar_given_shift G h φ x d).1,(shift_iff G h φ x).2 d⟩
  · rintro ⟨φ,hφ,e⟩;exact ⟨φ,hφ,funext (fun x=>(shift_iff G h φ x).1 (e x).2)⟩
theorem potential_lifts (G:Gravity)(h:Patch G)(smooth:ContDiff ℝ 2 (form G))(c:ClockCurl.closed (form G))(x:V3):
    shell G (ClockCurl.potential (form G)) x:=by
  have d:=ClockCurl.derivative smooth c x
  exact ⟨(scalar_given_shift G h _ x d).1,(shift_iff G h _ x).2 d⟩
#print axioms matter_norm
#print axioms exact_criterion
#print axioms potential_lifts
end
end LQG.Canonical.ADMClock
