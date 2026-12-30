import LQG.Geometry.HighValenceMixedRank
import LQG.Geometry.CGChannelUnitary

namespace LQG.Geometry.HighValenceHomSpace
noncomputable section
open Matrix Finset Complex
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Geometry.ActualAL LQG.Geometry.OrientedVertex
open LQG.Geometry.VertexGaugeFlow (net)
open LQG.Geometry.CGChannelUnitary (Dright)
open LQG.Geometry.HighValenceChannelRank
open LQG.Geometry.HighValenceMixedRank
open LQG.Geometry.HighValenceFusionPaths
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def join (n:ι→ℕ) (c:ℕ) (p:SpinBasis n) (j:Fin (c+1)) : SpinBasis (extend n c) := fun o=>match o with | none=>j | some i=>p i

def split (n:ι→ℕ) (c:ℕ) : SpinBasis (extend n c) ≃ SpinBasis n×Fin (c+1) where
  toFun v:=((fun i=>v (some i)),v none)
  invFun q:=join n c q.1 q.2
  left_inv v:=by funext o;cases o <;> rfl
  right_inv q:=by rcases q with ⟨p,j⟩;rfl

def matrixOf {n:ι→ℕ} {c:ℕ} (v:SpinBasis (extend n c)→ℂ) : Matrix (SpinBasis n) (Fin (c+1)) ℂ := fun p j=>v (join n c p j)

def vectorOf {n:ι→ℕ} {c:ℕ} (A:Matrix (SpinBasis n) (Fin (c+1)) ℂ) : SpinBasis (extend n c)→ℂ := fun p=>A (fun i=>p (some i)) (p none)

theorem matrix_vector {n:ι→ℕ} {c:ℕ} (A:Matrix (SpinBasis n) (Fin (c+1)) ℂ) : matrixOf (vectorOf A)=A := rfl

theorem vector_matrix {n:ι→ℕ} {c:ℕ} (v:SpinBasis (extend n c)→ℂ) : vectorOf (matrixOf v)=v := by
  funext p
  change v ((split n c).symm ((split n c) p))=v p
  rw [Equiv.symm_apply_apply]

theorem matrix_injective {n:ι→ℕ} {c:ℕ} : Function.Injective (fun v:SpinBasis (extend n c)→ℂ=>matrixOf v) := by
  intro u v h
  have hh:=congrArg vectorOf h
  simpa only [vector_matrix] using hh

theorem extended_entry (n:ι→ℕ) (c:ℕ) (g:SU2) (p q:SpinBasis n) (i j:Fin (c+1)) :
    orientNet (extend n c) inputFlag g (join n c p i) (join n c q j)=net n g p q*star (D c g i j) := by
  unfold orientNet tensor
  rw [Fintype.prod_option]
  simp [extend,inputFlag,join,atEnd,LQG.Geometry.VertexGaugeFlow.net,D,mul_comm]

theorem reshape_action (n:ι→ℕ) (c:ℕ) (g:SU2) (v:SpinBasis (extend n c)→ℂ) :
    matrixOf (orientNet (extend n c) inputFlag g*ᵥv)=net n g*matrixOf v*(D c g)ᴴ := by
  ext p i
  change (∑ q:SpinBasis (extend n c),orientNet (extend n c) inputFlag g (join n c p i) q*v q)=_
  rw [←(split n c).symm.sum_comp]
  change (∑ q:SpinBasis n×Fin (c+1),orientNet (extend n c) inputFlag g (join n c p i) (join n c q.1 q.2)*v (join n c q.1 q.2))=_
  rw [Fintype.sum_prod_type]
  simp only [extended_entry,matrixOf,Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro q _
  ring

def homSpace (n:ι→ℕ) (c:ℕ) : Submodule ℂ (Matrix (SpinBasis n) (Fin (c+1)) ℂ) where
  carrier := {A | ∀g:SU2,net n g*A=A*D c g}
  zero_mem' g := by simp
  add_mem' hA hB g := by rw [Matrix.mul_add,Matrix.add_mul,hA g,hB g]
  smul_mem' z A hA g := by rw [Matrix.mul_smul,Matrix.smul_mul,hA g]

theorem matrix_fixed (n:ι→ℕ) (c:ℕ) (v:SpinBasis (extend n c)→ℂ) : v∈mixedSpace n c↔matrixOf v∈homSpace n c := by
  constructor
  · intro hv g
    have h:=reshape_action n c g v
    change ∀g:SU2,orientNet (extend n c) inputFlag g*ᵥv=v at hv
    rw [hv g] at h
    have hh:=congrArg (fun A:Matrix (SpinBasis n) (Fin (c+1)) ℂ=>A*D c g) h.symm
    simpa only [Matrix.mul_assoc,Dstar,Matrix.mul_one] using hh
  · intro hv g
    apply matrix_injective
    change matrixOf (orientNet (extend n c) inputFlag g *ᵥ v) = matrixOf v
    rw [reshape_action n c g v]
    change ∀g:SU2,net n g*matrixOf v=matrixOf v*D c g at hv
    rw [hv g,Matrix.mul_assoc,Dright,Matrix.mul_one]

def homEquiv (n:ι→ℕ) (c:ℕ) : mixedSpace n c≃ₗ[ℂ]homSpace n c where
  toFun v:=⟨matrixOf v.val,(matrix_fixed n c v.val).mp v.property⟩
  invFun A:=⟨vectorOf A.val,(matrix_fixed n c (vectorOf A.val)).mpr (by rw [matrix_vector];exact A.property)⟩
  left_inv v:=Subtype.ext (vector_matrix v.val)
  right_inv v:=Subtype.ext (matrix_vector v.val)
  map_add' u v:=rfl
  map_smul' z v:=rfl

theorem hom_rank (n:ι→ℕ) (c:ℕ) : Module.finrank ℂ (homSpace n c)=(paths (labels n)).count c := by rw [←(homEquiv n c).finrank_eq,mixed_rank]

#print axioms reshape_action
#print axioms homEquiv
#print axioms hom_rank
end
end LQG.Geometry.HighValenceHomSpace
