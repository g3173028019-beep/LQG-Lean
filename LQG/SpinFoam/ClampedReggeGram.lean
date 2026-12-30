import LQG.SpinFoam.MelonTraceCayleyCoordinates
namespace LQG.SpinFoam.ClampedReggeGram
open Lean.Grind Std LQG.SpinFoam.ClosedTransport
variable {K : Type} [Field K]
def tri (a b c d e f : K) : K := a*d*f+2*b*c*e-a*e^2-d*c^2-f*b^2
def four (x p q r a b c d e f : K) : K := x*tri a b c d e f -
  (p^2*(d*f-e^2)+q^2*(a*f-c^2)+r^2*(a*d-b^2)+2*p*q*(c*e-b*f)+
  2*p*r*(b*e-c*d)+2*q*r*(b*c-a*e))
theorem common_edge (x p q r a b c d e f : K) :
  tri (x*a-p^2) (x*b-p*q) (x*c-p*r) (x*d-q^2) (x*e-q*r) (x*f-r^2)=
    x^2*four x p q r a b c d e f := by unfold four tri; grind only

theorem opposite_basis (x p q r a b c d e f : K) :
  four x (p-x) (q-x) (r-x) (a-2*p+x) (b-p-q+x) (c-p-r+x)
    (d-2*q+x) (e-q-r+x) (f-2*r+x) = four x p q r a b c d e f := by
  unfold four tri; grind only

def nullPlane (u v w : K) : TraceMat3 K :=
  ⟨1-u^2,-u*v,-u*w,-v*u,1-v^2,-v*w,-w*u,-w*v,1-w^2⟩
theorem null_plane_volume (u v w : K) (E : TraceMat3 K) :
  mat3Det (mat3Mul (mat3Transpose E) (mat3Mul (nullPlane u v w) E))=
    (1-u^2-v^2-w^2)*(mat3Det E)^2 := by
  rw [mat3_det_product,mat3_det_product,mat3_det_transpose]
  have H : mat3Det (nullPlane u v w)=1-u^2-v^2-w^2 := by simp only [nullPlane,mat3Det];grind only
  rw [H];grind only

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
theorem no_compact_flux (x p q r a b c d e f : K) (E : TraceMat3 K)
    (h : x^2*four x p q r a b c d e f<0) :
    mat3Det (mat3Gram E)≠tri (x*a-p^2) (x*b-p*q) (x*c-p*r) (x*d-q^2) (x*e-q*r) (x*f-r^2) := by
  rw [common_edge,mat3Gram,mat3_det_product,mat3_det_transpose]
  have pos : 0≤(mat3Det E)^2 := OrderedRing.sq_nonneg
  intro eq;grind
#print axioms common_edge
#print axioms null_plane_volume
#print axioms no_compact_flux
end LQG.SpinFoam.ClampedReggeGram
