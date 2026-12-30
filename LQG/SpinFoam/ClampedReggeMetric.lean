import LQG.SpinFoam.MelonTraceCayleyCoordinates
namespace LQG.SpinFoam.ClampedReggeMetric
open Lean.Grind Std LQG.SpinFoam.ClosedTransport
variable {K : Type} [Field K]
/-- Columns of cof E are twice the oriented face normals of the three origin faces. -/
def cof (E : TraceMat3 K) : TraceMat3 K := mat3Transpose (mat3Adj E)
theorem double_cof (E : TraceMat3 K) : cof (cof E)=mat3Scale (mat3Det E) E := by
  apply mat3_ext <;> simp only [cof,mat3Adj,mat3Transpose,mat3Scale,mat3Det] <;> grind only
theorem cof_det (E : TraceMat3 K) : mat3Det (cof E)=(mat3Det E)^2 := by
  simp only [cof,mat3Adj,mat3Transpose,mat3Det];grind only
theorem gram_scale (s : K) (E : TraceMat3 K) :
    mat3Gram (mat3Scale s E)=mat3Scale (s^2) (mat3Gram E) := by
  apply mat3_ext <;> simp only [mat3Gram,mat3Mul,mat3Transpose,mat3Scale] <;> grind only

theorem metric_from_faces (E : TraceMat3 K) :
    mat3Gram (cof (cof E))=mat3Scale (mat3Det (cof E)) (mat3Gram E) := by
  rw [double_cof,gram_scale,cof_det]

def admissibleParity (a b c h : Nat) : Prop := ∃ k, a+b+c+h=2*k
/-- With the three other doubled spins fixed, allowed doubled h differ by TWO. -/
theorem face_stride (a b c h h₀ : Nat) (le : h₀≤h)
    (H : admissibleParity a b c h) (H₀ : admissibleParity a b c h₀) :
    ∃ t, h=h₀+2*t := by
  obtain ⟨k,hk⟩:=H
  obtain ⟨k₀,hk₀⟩:=H₀
  refine ⟨k-k₀,by omega⟩
#print axioms double_cof
#print axioms metric_from_faces
#print axioms face_stride
end LQG.SpinFoam.ClampedReggeMetric
