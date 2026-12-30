import LQG.SpinFoam.MelonRelativeCharacterChart

namespace LQG.SpinFoam.SixSpinStress
open Lean.Grind LQG.SpinFoam.ClosedTransport
variable {K : Type} [Field K]
def mink (u v : TraceVec K) : K := -u.x*v.x+u.y*v.y+u.z*v.z
def cross (u v : TraceVec K) : TraceVec K :=
  ⟨u.z*v.y-u.y*v.z,u.z*v.x-u.x*v.z,u.x*v.y-u.y*v.x⟩
def fourth (u v w : TraceVec K) : TraceVec K := ⟨-(u.x+v.x+w.x),-(u.y+v.y+w.y),-(u.z+v.z+w.z)⟩
def sub (u v : TraceVec K) : TraceVec K := ⟨u.x-v.x,u.y-v.y,u.z-v.z⟩
private theorem veq (u v : TraceVec K) (h1 : u.x=v.x) (h2 : u.y=v.y) (h3 : u.z=v.z) : u=v := by
  cases u; cases v; simp_all

theorem hodge_norm (u v : TraceVec K) :
    mink (cross u v) u=0 ∧ mink (cross u v) v=0 ∧
    mink (cross u v) (cross u v)=(mink u v)^2-(mink u u)*(mink v v) := by
  simp only [cross,mink]; constructor <;> (try constructor) <;> grind only

theorem three_complements (u v w : TraceVec K) :
    cross u (fourth u v w)=sub (cross w u) (cross u v) ∧
    cross v (fourth u v w)=sub (cross u v) (cross v w) ∧
    cross w (fourth u v w)=sub (cross v w) (cross w u) := by
  constructor <;> (try constructor) <;> apply veq <;> simp only [cross,fourth,sub] <;> grind only

def eta : TraceMat3 K := ⟨-1,0,0,0,1,0,0,0,1⟩
def signedGram (p : TraceMat3 K) := mat3Mul (mat3Transpose p) (mat3Mul eta p)
theorem negative_gram (p : TraceMat3 K) : mat3Det (signedGram p)= -(mat3Det p)^2 := by
  rw [signedGram,mat3_det_product,mat3_det_product,mat3_det_transpose]
  simp only [eta,mat3Det]; grind only

def dualEdges (u v w : TraceVec K) := traceColumns (cross v w) (cross w u) (cross u v)
theorem dual_det (u v w : TraceVec K) : mat3Det (dualEdges u v w)= -(mat3Det (traceColumns u v w))^2 := by
  simp only [dualEdges,traceColumns,cross,mat3Det]; grind only

theorem physical_dual_gram (u v w : TraceVec K) :
    mat3Det (signedGram (dualEdges u v w))= -(mat3Det (traceColumns u v w))^4 := by
  rw [negative_gram,dual_det]; grind only
#print axioms three_complements
#print axioms physical_dual_gram
end LQG.SpinFoam.SixSpinStress
