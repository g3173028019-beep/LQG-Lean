import LQG.Continuum.CubeWords
import LQG.Continuum.MatrixCenter
/-! A quantitative version of the center closure step in M. Han,
arXiv:2612.40411v1 §IV (immediately before Eq.10). Actual operator norm
on the matrix SU(2), no independence assumption on the six face holonomies.
The summed errors must be strictly less than the distance between ±I. -/
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace LQG.Continuum.Cube
open LQG.Kinematics.Graph

def opdist (a b:SU2) := ‖a.val-b.val‖
private theorem unit (a:SU2) : a.val ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
  (Matrix.mem_specialUnitaryGroup_iff.mp a.2).1

theorem product_error (a b c d:SU2) : opdist (a*b) (c*d)≤opdist a c+opdist b d := by
  change ‖a.val*b.val-c.val*d.val‖≤‖a.val-c.val‖+‖b.val-d.val‖
  have he:a.val*b.val-c.val*d.val=(a.val-c.val)*b.val+c.val*(b.val-d.val):=by noncomm_ring
  rw [he]
  exact (norm_add_le _ _).trans_eq (by rw [CStarRing.norm_mul_mem_unitary _ (unit b),
    CStarRing.norm_mem_unitary_mul _ (unit c)])

theorem conjugate_error (h a b:SU2) : opdist (h*a*h⁻¹) (h*b*h⁻¹)=opdist a b := by
  change ‖h.val*a.val*(h⁻¹).val-h.val*b.val*(h⁻¹).val‖=‖a.val-b.val‖
  rw [show h.val*a.val*(h⁻¹).val-h.val*b.val*(h⁻¹).val=h.val*(a.val-b.val)*(h⁻¹).val by noncomm_ring,
     CStarRing.norm_mul_mem_unitary _ (unit h⁻¹),CStarRing.norm_mem_unitary_mul _ (unit h)]

def center (bit:Bool):SU2:=if bit then Lightlike.SU2.negOne else 1
def bitCount (b:Bool):ℕ := if b then 1 else 0
def six {A:Type*} [Add A] (f:Fin 6→A):A:=f 0+f 1+f 2+f 3+f 4+f 5

theorem transport_center (h:SU2) (b:Bool) : h*center b*h⁻¹=center b := by
  cases b <;> simp [center,MatrixClass.neg_central]

theorem opposite_distance : opdist (1:SU2) Lightlike.SU2.negOne=2 := by
  change ‖(1:Matrix (Fin 2) (Fin 2) ℂ)-Lightlike.SU2.negOne.val‖=2
  rw [Lightlike.SU2.negOne_coe,sub_neg_eq_add,←two_smul ℂ (1:Matrix (Fin 2) (Fin 2) ℂ),norm_smul]
  norm_num

theorem six_errors (f z:Fin 6→SU2) : opdist (ordered f) (ordered z)≤ six (fun i=>opdist (f i) (z i)) := by
  have h1:=product_error (f 0) (f 1) (z 0) (z 1)
  have h2:=product_error (f 0*f 1) (f 2) (z 0*z 1) (z 2)
  have h3:=product_error (f 0*f 1*f 2) (f 3) (z 0*z 1*z 2) (z 3)
  have h4:=product_error (f 0*f 1*f 2*f 3) (f 4) (z 0*z 1*z 2*z 3) (z 4)
  have h5:=product_error (f 0*f 1*f 2*f 3*f 4) (f 5) (z 0*z 1*z 2*z 3*z 4) (z 5)
  unfold ordered six;linarith only [h1,h2,h3,h4,h5]

theorem central_ordered (b:Fin 6→Bool) :
    ordered (fun i=>center (b i))=Lightlike.SU2.negOne ^ six (fun i=>bitCount (b i)) := by
  have he (q:Bool):center q=Lightlike.SU2.negOne^bitCount q := by cases q <;> simp [center,bitCount]
  unfold ordered six;simp only [he,pow_add]

theorem neg_square : Lightlike.SU2.negOne^2=1 := by
  rw [pow_two]
  apply Subtype.ext
  change Lightlike.SU2.negOne.val*Lightlike.SU2.negOne.val=1
  rw [Lightlike.SU2.negOne_coe];simp

/-- If even one odd cube is present in a sign marking, the six raw matrix
face errors around it cost at least 2 in total. -/
theorem thin_vortex_even (u:Links SU2) (b:Fin 6→Bool)
    (hs:six (fun i=>opdist (rawFace u i) (center (b i)))<2) :
    Even (six (fun i=>bitCount (b i))) := by
  have hc (i:Fin 6):opdist (face u i) (center (b i))=opdist (rawFace u i) (center (b i)) := by
    calc _=opdist (transporter u i*rawFace u i*(transporter u i)⁻¹)
               (transporter u i*center (b i)*(transporter u i)⁻¹) := by rw [transport_center];rfl
         _=_:=conjugate_error _ _ _
  have he:=six_errors (face u) (fun i=>center (b i))
  rw [cube_bianchi,central_ordered,funext hc] at he
  by_contra hn
  obtain ⟨k,hk⟩:=Nat.not_even_iff_odd.mp hn
  rw [hk,pow_succ,pow_mul,neg_square,one_pow,one_mul,opposite_distance] at he
  linarith

theorem uniform_thin_cube (u:Links SU2) (b:Fin 6→Bool)
    (h:∀i,opdist (rawFace u i) (center (b i)) < 1/3) : Even (six (fun i=>bitCount (b i))) := by
  apply thin_vortex_even
  unfold six
  linarith only [h 0,h 1,h 2,h 3,h 4,h 5]
#print axioms opposite_distance
#print axioms thin_vortex_even
#print axioms uniform_thin_cube
end LQG.Continuum.Cube
