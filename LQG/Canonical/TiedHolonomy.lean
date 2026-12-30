import LQG.Canonical.AttachedChannels

/-! Realize the local kinematic statement as a family of cylindrical
matrix coefficients. The new spin-½ reads precisely the *same* group
element as the old third spin, not a fresh independent Haar variable. -/
namespace LQG.Canonical.Attached
noncomputable section
open Matrix Finset Lightlike.SU2
open scoped Kronecker
open LQG.Geometry.ActualAL LQG.Geometry.ActualVolume LQG.Geometry.ALFinite
open LQG.Canonical.SpinCross LQG.Canonical.ThreeGauss LQG.Canonical.Transverse
set_option backward.isDefEq.respectTransparency false
abbrev G:=LQG.Kinematics.Graph.SU2

def oldMat (n:Fin 3→ℕ) (g:Fin 3→G):Mat (SpinBasis n):=
  fun p q=>∏i,spinMat (n i) (g i).val (p i) (q i)
def tied (n:Fin 3→ℕ) (g:Fin 3→G) (w:B n→ℂ):=
  (oldMat n g⊗ₖ(g 2).val)*ᵥw

theorem added_reads_same_link (n:Fin 3→ℕ) (g:Fin 3→G) (v:Z n) (k c:Fin 2) (p:SpinBasis n):
    tied n g (extra k v) (p,c)=(oldMat n g*ᵥv) p*(g 2).val c k:=
  tensor_action _ _ _ _ _ _

theorem old_identity (n:Fin 3→ℕ):oldMat n (fun _=>1)=1:=by
  classical
  ext p q
  change (∏i,spinMat (n i) 1 (p i) (q i))=_
  simp only [spinMat_one,Matrix.one_apply]
  by_cases h:p=q
  · simp [h]
  · obtain ⟨i,hi⟩:∃i,p i≠q i:=by by_contra! t;exact h (funext t)
    rw [if_neg h];exact prod_eq_zero (mem_univ i) (by simp [hi])

theorem tied_identity (n:Fin 3→ℕ) (w:B n→ℂ):tied n (fun _=>1) w=w:=by
  change (oldMat n _⊗ₖ(1:Matrix (Fin 2) (Fin 2) ℂ))*ᵥw=_
  rw [old_identity,Matrix.one_kronecker_one,one_mulVec]

/-- Nonzero locally as an actual spatial-edge holonomy wave function
with the other ends' free indices. No statement about a fully traced
Hamiltonian, a closed graph transfer, or two-Hamiltonian commutator. -/
theorem nonzero_readout {κ:ℝ} (hk:0<κ) (n:Fin 3→ℕ) (v:Z n) (hn:v≠0) (hg:gauss (geomLegs n) v)
    (h0:0<n 0) (h1:0<n 1) (hl:|spin n 0-spin n 1|≤ spin n 2) (hu:spin n 2≤ spin n 0+spin n 1):
    ∃k p,tied n (fun _=>1) (afterV κ n*ᵥextra k v-extra k (Vop κ n frame*ᵥv)) p≠0:=by
  obtain ⟨k,w⟩:=genuine_insertion hk n v hn hg h0 h1 hl hu
  refine ⟨k,?_⟩
  rw [tied_identity]
  by_contra! h
  exact w (funext h)

#print axioms added_reads_same_link
#print axioms nonzero_readout
end
end LQG.Canonical.Attached
