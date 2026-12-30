import LQG.Canonical.VariableIncidenceVertex
/-! Complete Gauss-sector spectrum for arbitrary wedge incidences.
The two roots are measured in the physical flux Hilbert space, not a
symbolic 2x2 matrix postulated in place of the regulated operator. -/
namespace LQG.Canonical.WedgeDynamics
noncomputable section
open Matrix LQG.Geometry.ALFinite LQG.Geometry.HalfSpinActual
open LQG.Canonical.CoarseTetra (pack)
def physicalEigen (A:Mat B) (z:ℂ):Prop:=∃w:B→ℂ,gauss leg w ∧ w≠0 ∧ A*ᵥw=z •w
theorem pack_nonzero (u v:ℂ):pack u v≠0 ↔ u≠0 ∨ v≠0:=by
  rw [←zero_pack];change (¬pack u v=pack 0 0) ↔ _;rw [two_coordinates,not_and_or]
theorem char_necess (a r s z u v:ℂ) (hn:u≠0 ∨ v≠0)
    (h1:(a+s-r)*u-r*v=z*u) (h2:-s*u+(a+r-s)*v=z*v):
    (z-a)^2=r^2+s^2-r*s:=by
  rcases hn with h|h
  · have H:((z-a)^2-(r^2+s^2-r*s))*u=0:=by linear_combination (a+r-s-z)*h1+r*h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right h)
  · have H:((z-a)^2-(r^2+s^2-r*s))*v=0:=by linear_combination s*h1+(a+s-r-z)*h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right h)
theorem char_state (a r s z:ℂ) (h:(z-a)^2=r^2+s^2-r*s):
    ∃u v:ℂ,(u≠0 ∨ v≠0) ∧ (a+s-r)*u-r*v=z*u ∧ -s*u+(a+r-s)*v=z*v:=by
  by_cases hr:r=0
  · by_cases hs:s=0
    · subst r;subst s
      have hz:(z-a)^2=0:=by simpa using h
      have e:z=a:=sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2≠0) |>.mp hz)
      subst z;exact ⟨1,0,Or.inl one_ne_zero,by ring,by ring⟩
    · exact ⟨a+r-s-z,s,Or.inr hs,by linear_combination h,by ring⟩
  · exact ⟨r,a+s-r-z,Or.inl hr,by ring,by linear_combination h⟩
theorem characteristic (c:Counts) (z:ℂ):
    physicalEigen (irregular c) z ↔ (z-(centre c:ℂ))^2=(disc (ra c) (rb c):ℂ):=by
  push_cast [disc]
  constructor
  · rintro ⟨w,hw,hn,hh⟩
    obtain ⟨u,v,he⟩:=LQG.Canonical.CoarseTetra.Full.spans hw
    subst w
    rw [irregular_action,pack_scalar,pencil,two_coordinates] at hh
    exact char_necess _ _ _ _ _ _ ((pack_nonzero u v).mp hn) hh.1 hh.2
  · intro h
    obtain ⟨u,v,hn,h1,h2⟩:=char_state _ _ _ _ h
    refine ⟨pack u v,actual_gauss _ (LQG.Geometry.SingletKernel.pair_closed u v),(pack_nonzero _ _).mpr hn,?_⟩
    rw [irregular_action,pack_scalar,pencil,h1,h2]
theorem spectrum_exact (c:Counts) (z:ℂ):
    physicalEigen (irregular c) z ↔ z=((centre c-Real.sqrt (disc (ra c) (rb c)):ℝ):ℂ) ∨
      z=((centre c+Real.sqrt (disc (ra c) (rb c)):ℝ):ℂ):=by
  rw [characteristic]
  let d:=disc (ra c) (rb c)
  have hd:((Real.sqrt d:ℂ))^2=(d:ℂ):=by exact_mod_cast Real.sq_sqrt (disc_norm (ra c) (rb c)).1
  change (z-(centre c:ℂ))^2=(d:ℂ) ↔ _
  change _ ↔ z=((centre c-Real.sqrt d:ℝ):ℂ) ∨ z=((centre c+Real.sqrt d:ℝ):ℂ)
  push_cast only [Complex.ofReal_add,Complex.ofReal_sub]
  constructor
  · intro h
    have f:(z-centre c-Real.sqrt d)*(z-centre c+Real.sqrt d)=0:=by linear_combination h-hd
    rcases mul_eq_zero.mp f with f|f
    · right;linear_combination f
    · left;linear_combination f
  · rintro (rfl|rfl) <;> linear_combination hd
#print axioms characteristic
#print axioms spectrum_exact
end
end LQG.Canonical.WedgeDynamics
