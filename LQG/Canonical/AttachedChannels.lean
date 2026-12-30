import LQG.Canonical.AttachedGrasp
import LQG.Canonical.SpinTrianglePositive
import LQG.Canonical.VolumeKernel

/-! On every nonzero trivalent Gauss state with nonzero j₀,j₁ and
triangle-allowed colours, at least one open spinor channel of the
adapted h–V insertion along the third edge is nonzero. This concerns the
open local factor, *not* its sum with different loops or orderings. -/
namespace LQG.Canonical.Attached
noncomputable section
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.ActualVolume
open LQG.Geometry.SpinParity LQG.Geometry.GeneralGraspCasimir
open LQG.Canonical.SpinCross LQG.Canonical.ThreeGauss LQG.Canonical.Transverse
open LQG.Kinematics.Graph.SpinDiff
set_option backward.isDefEq.respectTransparency false
variable {I:Type} [DecidableEq I] [Fintype I]

def extra (k:Fin 2) (v:I→ℂ) (p:I×Fin 2):ℂ := v p.1*(if p.2=k then 1 else 0)

theorem tensor_action (A:Mat I) (C:Two) (v:I→ℂ) (k:Fin 2) (p:I) (q:Fin 2) :
    ((A⊗ₖC)*ᵥextra k v) (p,q)=(A*ᵥv) p*C q k:=by
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,kronecker_apply,extra,Finset.sum_mul]
  apply sum_congr rfl; intro i _
  have hf (j:Fin 2):A p i*C q j*(v i*(if j=k then 1 else 0))=(if j=k then A p i*v i*C q k else 0):=by
    split_ifs with h <;> simp_all [mul_comm,mul_left_comm,mul_assoc]
  simp_rw [hf];simp

theorem open_components (n:Fin 3→ℕ) (v:Z n) (hg:gauss (geomLegs n) v)
    (p:SpinBasis n) (q k:Fin 2):
    (afterQ n*ᵥextra k v) (p,q)=
      (X n .x*ᵥv) p*π2 .x q k+(X n .y*ᵥv) p*π2 .y q k+(X n .z*ᵥv) p*π2 .z q k:=by
  simp only [split_operator,add_mulVec,Pi.add_apply,left,tensor_action,trivalent_zero_Q n frame v hg,Pi.zero_apply,zero_mul,zero_add]

theorem channels_separate (n:Fin 3→ℕ) (v:Z n) (hg:gauss (geomLegs n) v)
    (h:∀k,afterQ n*ᵥextra k v=0) : ∀a,X n a*ᵥv=0:=by
  intro a;funext p
  have e (q k:Fin 2): (X n .x*ᵥv) p*π2 .x q k+(X n .y*ᵥv) p*π2 .y q k+(X n .z*ᵥv) p*π2 .z q k=0:=
    (open_components n v hg p q k).symm.trans (congrFun (h k) (p,q))
  have aa:=e 0 0;have ab:=e 0 1;have ba:=e 1 0
  norm_num [π2,index,half] at aa ab ba
  cases a
  · change _=0;linear_combination ab+ba
  · change _=0
    have eq:Complex.I*((X n .y*ᵥv) p)=0:=by linear_combination ba-ab
    exact (mul_eq_zero.mp eq).resolve_left Complex.I_ne_zero
  · exact aa

theorem nonzero_open_channel (n:Fin 3→ℕ) (v:Z n) (hn:v≠0) (hg:gauss (geomLegs n) v)
    (h0:0<n 0) (h1:0<n 1) (hl:|spin n 0-spin n 1|≤ spin n 2) (hu:spin n 2≤ spin n 0+spin n 1):
    ∃k,afterQ n*ᵥextra k v≠0:=by
  by_contra! h
  have hz:=channels_separate n v hg h
  have eq:=flux_cross_casimir n v hg
  change cas (X n)*ᵥv=crossCoeff n • v at eq
  simp only [cas,dot,add_mulVec,←mulVec_mulVec,hz,mulVec_zero,add_zero] at eq
  exact hn ((smul_eq_zero.mp eq.symm).resolve_left (cross_nonzero n h0 h1 hl hu))

theorem genuine_insertion {κ:ℝ} (hk:0<κ) (n:Fin 3→ℕ) (v:Z n) (hn:v≠0) (hg:gauss (geomLegs n) v)
    (h0:0<n 0) (h1:0<n 1) (hl:|spin n 0-spin n 1|≤ spin n 2) (hu:spin n 2≤ spin n 0+spin n 1):
    ∃k,afterV κ n*ᵥextra k v-extra k (Vop κ n frame*ᵥv)≠0:=by
  obtain ⟨k,hk'⟩:=nonzero_open_channel n v hn hg h0 h1 hl hu
  refine ⟨k,?_⟩
  rw [trivalent_volume_zero _ _ _ _ hg,show extra k (0:Z n)=0 from by funext p;simp [extra],sub_zero]
  exact fun h=>hk' ((VolumeKernel.cfc_kernel _ (herm_after n) _ hk _).mp h)

#print axioms open_components
#print axioms genuine_insertion
end
end LQG.Canonical.Attached
