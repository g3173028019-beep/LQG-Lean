import LQG.SpinFoam.TwoVertexSew

/-! This links the native spinor overlaps to the imported symmetric-power
magnetic matrices: the actual highest-weight D-matrix element is the nth
power of the fundamental spinor overlap. It fixes the phase convention
needed by the coherent gluing formula. -/
namespace LQG.SpinFoam.Edge
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open Complex Matrix Finset
open scoped ComplexConjugate BigOperators Matrix
noncomputable section

def up (n : ℕ) : Lightlike.SU2.Str n := fun _ => 0

theorem no_down {n : ℕ} (s : Lightlike.SU2.Str n) : Lightlike.SU2.downs s=0 ↔ s=up n := by
  constructor
  · intro h
    have hz : univ.filter (fun i => s i=1)=∅ := card_eq_zero.mp h
    funext i
    have hh : s i≠1 := by
      intro hh
      have he : i∈univ.filter (fun j => s j=1) := by simp [hh]
      rw [hz] at he;exact notMem_empty _ he
    exact (show ∀ x : Fin 2,x≠1 → x=0 by decide) _ hh
  · rintro rfl;simp [Lightlike.SU2.downs,up]

theorem zero_class (n : ℕ) : Lightlike.SU2.clsCard n 0=1 := by
  have h : Lightlike.SU2.cls n 0={up n} := by ext s;simp [Lightlike.SU2.cls,no_down]
  simp [Lightlike.SU2.clsCard,h]

theorem zero_column (n : ℕ) (s : Lightlike.SU2.Str n) :
    Lightlike.SU2.emb n s 0=if s=up n then 1 else 0 := by
  simp [Lightlike.SU2.emb_apply,Lightlike.SU2.nrm,no_down,zero_class]

theorem highest (n : ℕ) (g : SU2) : D n g 0 0=(g.val 0 0)^n := by
  change Lightlike.SU2.spinMat n g.val 0 0=_
  simp [Lightlike.SU2.spinMat,Matrix.mul_apply,Matrix.conjTranspose_apply,zero_column,
    Lightlike.SU2.kron_apply,up,mul_ite,ite_mul]

/-- Lift each unit classical boundary spinor to a genuine SU₂ rotation whose
first column is precisely that spinor, including phase. -/
def lift (z : Spinor) (h : sizeSq z=1) : SU2 :=
  ⟨!![z.1,-conj z.2;z.2,conj z.1],by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    have hn : (normSq z.1:ℂ)+(normSq z.2:ℂ)=1 := by exact_mod_cast h
    constructor
    · apply Matrix.mem_unitaryGroup_iff'.mpr
      ext i j;fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,normSq_eq_conj_mul_self] at hn ⊢ <;>
          first | linear_combination hn | ring
    · rw [Matrix.det_fin_two_of]
      simp only [normSq_eq_conj_mul_self] at hn
      linear_combination hn⟩

theorem ray_lift (z : Spinor) (h : sizeSq z=1) : ray (lift z h)=z := by rfl

theorem inverse_entry (g h : SU2) : (g⁻¹*h).val 0 0=herm (ray g) (ray h) := by
  change (g.valᴴ*h.val) 0 0=_
  simp [ray,herm,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two]

theorem magnetic_overlap (n : ℕ) (g h : SU2) :
    herm (ray g) (ray h)^n=∑ m,conj (D n g m 0)*D n h m 0 := by
  have hi : D n g⁻¹=(D n g)ᴴ := by
    change (Lightlike.SU2.spinRep n g⁻¹).val=_;rw [map_inv];rfl
  rw [←inverse_entry,←highest,Dmul,hi,Matrix.mul_apply]
  rfl

theorem spinor_overlap (n : ℕ) {z : Spinor} (hz : sizeSq z=1) (g : SU2) :
    herm z (ray g)^n=∑ m,conj (D n (lift z hz) m 0)*D n g m 0 := by
  simpa [ray_lift] using magnetic_overlap n (lift z hz) g

#print axioms highest
#print axioms magnetic_overlap
#print axioms spinor_overlap
end
end LQG.SpinFoam.Edge
