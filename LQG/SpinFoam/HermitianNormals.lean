import LQG.SpinFoam.CriticalRapidity
import LQG.SpinFoam.RotationCoherence

/-! Matrix-valued normal of a spinor. Spectral resolution of an arbitrary
Hermitian 2×2 form on a nonzero spinor and its antipode, with no diagonal
frame assumption. This connects the scalar rapidity to the normal direction. -/
namespace LQG.SpinFoam
open Complex Matrix
open scoped ComplexConjugate Matrix
noncomputable section

def rayMatrix (z : Spinor) : Mat2 :=
  !![z.1*conj z.1,z.1*conj z.2;z.2*conj z.1,z.2*conj z.2]
def blochMatrix (z : Spinor) : Mat2 := ((2:ℂ)/(sizeSq z:ℝ)) • rayMatrix z-1

theorem action_lin (c d : ℂ) (H M : Mat2) (z : Spinor) :
    act (c • H+d • M) z=scale c (act H z)+scale d (act M z) := by
  apply Prod.ext <;> simp [act,scale,Matrix.smul_apply] <;> ring

theorem unit_action (z : Spinor) : act 1 z=z := by apply Prod.ext <;> simp [act]
theorem ray_action (z w : Spinor) : act (rayMatrix z) w=scale (herm z w) z := by
  apply Prod.ext <;> simp [act,rayMatrix,scale,herm] <;> ring
theorem ray_complement (z : Spinor) : herm z (antipode z)=0 := by simp [herm,antipode];ring

theorem bloch_basis_actions {z : Spinor} (hz : z≠(0,0)) :
    act (blochMatrix z) z=z ∧ act (blochMatrix z) (antipode z)=scale (-1) (antipode z) := by
  have hn : (sizeSq z:ℂ)≠0 := by exact_mod_cast (sizeSq_pos hz).ne'
  have E : blochMatrix z=((2:ℂ)/(sizeSq z:ℝ)) • rayMatrix z+(-1:ℂ) • (1:Mat2) := by
    simp [blochMatrix,sub_eq_add_neg]
  constructor
  · rw [E,action_lin,unit_action,ray_action,herm_self_size]
    apply Prod.ext <;> simp [scale,←mul_assoc,hn] <;> ring
  · rw [E,action_lin,unit_action,ray_action,ray_complement]
    simp [scale]

theorem act_ext_basis {z : Spinor} (hz : z≠(0,0)) (X Y : Mat2)
    (h : act X z=act Y z) (hj : act X (antipode z)=act Y (antipode z)) : X=Y := by
  let B : Mat2 := !![z.1,-conj z.2;z.2,conj z.1]
  have d : B.det=(sizeSq z:ℝ) := by
    simp [B,det_fin_two_of,sizeSq,normSq_eq_conj_mul_self]
    ring
  have hd : IsUnit B.det := isUnit_iff_ne_zero.mpr (by rw [d];exact_mod_cast (sizeSq_pos hz).ne')
  have hh : X*B=Y*B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B,Matrix.mul_apply,Fin.sum_univ_two] <;>
      first | exact congrArg Prod.fst h | exact congrArg Prod.snd h |
        simpa [act,antipode] using congrArg Prod.fst hj | simpa [act,antipode] using congrArg Prod.snd hj
  have := congrArg (· * B⁻¹) hh
  rwa [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hd,mul_one,mul_one] at this

theorem hermitian_antipode (Q : Mat2) (hq : Qᴴ=Q) (z : Spinor) :
    act Q (antipode z)=scale Q.trace (antipode z)-antipode (act Q z) := by
  have h (i j : Fin 2) : conj (Q i j)=Q j i := congrArg (fun H : Mat2 => H j i) hq
  apply Prod.ext <;> simp [act,antipode,scale,trace_fin_two,h] <;> ring

/-- r is the actual positive relative-frame boost eigenvalue; r=1 is
admitted and then the normal term vanishes. -/
theorem boost_normal_decomposition (G : Frame) {a : Spinor} (ha : a≠(0,0)) {r : ℝ} (hr : 0<r)
    (he : act (boostGram G) a=scale (r:ℂ) a) :
    boostGram G = (((r:ℂ)+(r:ℂ)⁻¹)/2) • (1:Mat2)+(((r:ℂ)-(r:ℂ)⁻¹)/2) • blochMatrix a := by
  have ch := characteristic_at_spinor _ ha _ he
  rw [boostGram_det] at ch
  have hn : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  have ht : (boostGram G).trace = (r:ℂ)+(r:ℂ)⁻¹ := by field_simp;linear_combination -ch
  have hq : (boostGram G)ᴴ=boostGram G := by simp [boostGram]
  have hj := hermitian_antipode (boostGram G) hq a
  rw [he,ht] at hj
  obtain ⟨h1,h2⟩ := bloch_basis_actions ha
  apply act_ext_basis ha
  · rw [he,action_lin,unit_action,h1]
    apply Prod.ext <;> simp [scale];all_goals ring
  · rw [hj,action_lin,unit_action,h2]
    apply Prod.ext <;> simp [scale,antipode] <;> ring

theorem frame_normal_from_stationary (X Y : Frame) {z : Spinor} (hz : z≠(0,0))
    (hs : ∀ w,tangentGap X Y z w=0) :
    let r := (sizeSq (transport Y z)/sizeSq (transport X z):ℝ)
    boostGram (X⁻¹*Y)=(((r:ℂ)+(r:ℂ)⁻¹)/2) • (1:Mat2)+
      (((r:ℂ)-(r:ℂ)⁻¹)/2) • blochMatrix (transport X z) :=
  boost_normal_decomposition _ (transport_ne_zero X hz)
    (div_pos (sizeSq_pos (transport_ne_zero Y hz)) (sizeSq_pos (transport_ne_zero X hz)))
    (gradient_boost_eigen hz hs)

#print axioms boost_normal_decomposition
#print axioms frame_normal_from_stationary
end
end LQG.SpinFoam
