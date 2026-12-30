import LQG.Canonical.TransportSchwarz

/-! Two paths joining the same endpoints acquire curvature from the first
difference of their transverse derivatives. We divide by an *actual* smooth
group-valued return transport, not by a truncated formal inverse. -/
namespace LQG.Canonical.Plaquette
open LQG.Kinematics.Graph Matrix
noncomputable section

abbrev UField := Plane → SU2
def mat (U : UField) : MField := fun p => (U p).val
def comparison (P Q : UField) : UField := fun p=>P p*(Q p)⁻¹

theorem jet_sub {F G : ℝ→M2} {A B : M2} {x : ℝ} (hf : jet F A x) (hg : jet G B x) :
    jet (fun t=> F t-G t) (A-B) x := fun i j => (hf i j).sub (hg i j)

theorem y_product (F G : MField) (hf : SmoothM F) (hg : SmoothM G) (p : Plane) :
    my (fun u => F u * G u) p = my F p*G p + F p*my G p := by
  ext i j
  exact (jet_mul (jet_y hf p) (jet_y hg p) i j).deriv

private theorem cancel_right (M : M2) (u : SU2) :
    M*u.val*(u⁻¹).val=M := by
  rw [mul_assoc,←Submonoid.coe_mul,mul_inv_cancel]; simp

theorem transverse_compare (P Q : UField) (hp : SmoothM (mat P)) (hq : SmoothM (mat Q))
    (bottom : ∀ s, P (s,0) = Q (s,0)) (s : ℝ) :
    my (mat (comparison P Q)) (s,0) = (my (mat P) (s,0) - my (mat Q) (s,0)) * ((Q (s,0))⁻¹).val := by
  let R:= comparison P Q
  have hr : SmoothM (mat R) := smooth_mul hp (smooth_inverse Q hq)
  have pr : (fun u=> mat R u * mat Q u) = mat P := by
    funext u; change ((P u*(Q u)⁻¹)*Q u).val=(P u).val
    simp
  have rate := y_product (mat R) (mat Q) hr hq (s,0)
  rw [pr] at rate
  have unit : mat R (s,0)=1 := by simp [mat,R,comparison,bottom]
  rw [unit,one_mul] at rate
  have eq := eq_sub_of_add_eq rate.symm
  change my (mat R) (s,0) = _
  rw [←eq]; exact (cancel_right _ _).symm

/-- The two routes coincide on *both* coordinate axes, so their linear
difference at the corner vanishes. The derivative of the return transport
cancels rather than having to be set to zero. -/
theorem mixed_two_routes (P Q : UField) (hp : SmoothM (mat P)) (hq : SmoothM (mat Q))
    (bottom : ∀ s, P (s,0) = Q (s,0)) (left : ∀ t, P (0,t) = Q (0,t))
    (A B : M2) (ha : jet (fun s => my (mat P) (s,0)) A 0)
    (hb : jet (fun s => my (mat Q) (s,0)) B 0) :
    jet (fun s=>my (mat (comparison P Q)) (s,0)) ((A-B)*((Q (0,0))⁻¹).val) 0 := by
  have z : my (mat P) (0,0) = my (mat Q) (0,0) := by
    ext i j; simp [my,mat,left]
  have rate := jet_mul (jet_sub ha hb) (jet_x (smooth_inverse Q hq) (0,0))
  simp only [z, sub_self,zero_mul,add_zero] at rate
  simp_rw [transverse_compare P Q hp hq bottom]
  exact rate

#print axioms mixed_two_routes
end
end LQG.Canonical.Plaquette
