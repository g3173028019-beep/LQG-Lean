import LQG.Geometry.VertexSideSpectrum

namespace LQG.Geometry.VertexPartitionTensor
noncomputable section
open Matrix Finset
open scoped Kronecker
open LQG.Kinematics.Graph
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.LegSubsetLift
open LQG.Geometry.VertexAreaGeneral (Side)
open LQG.Geometry.VertexSideSpectrum (sideSet sideColor)
open LQG.Geometry.VertexGaugeFlow (net)
variable {ι:Type} [Fintype ι] [DecidableEq ι]

abbrev B (n:ι→ℕ) (sides:ι→Side) (s:Side) := SpinBasis (sideColor n sides s)

def part (n:ι→ℕ) (sides:ι→Side) (s:Side) (v:SpinBasis n) : B n sides s := selected n (sideSet sides s) v

def join (n:ι→ℕ) (sides:ι→Side) (u:B n sides .up) (d:B n sides .down) (t:B n sides .tangent) : SpinBasis n := fun i=>
  if h:sides i=Side.up then u ⟨i,mem_filter.mpr ⟨mem_univ i,h⟩⟩ else
  if h':sides i=Side.down then d ⟨i,mem_filter.mpr ⟨mem_univ i,h'⟩⟩ else
  t ⟨i,mem_filter.mpr ⟨mem_univ i,by cases hs:sides i <;> simp_all⟩⟩

def split (n:ι→ℕ) (sides:ι→Side) : SpinBasis n≃B n sides .up×(B n sides .down×B n sides .tangent) where
  toFun p:=(part n sides .up p,part n sides .down p,part n sides .tangent p)
  invFun q:=join n sides q.1 q.2.1 q.2.2
  left_inv p:=by funext i;cases h:sides i <;> simp [join,part,selected,h]
  right_inv q:=by
    rcases q with ⟨u,d,t⟩
    apply Prod.ext
    · funext i
      have hi : sides i.val=Side.up := (mem_filter.mp i.property).2
      simp [join,part,selected,hi]
    · apply Prod.ext
      · funext i
        have hi : sides i.val=Side.down := (mem_filter.mp i.property).2
        simp [join,part,selected,hi]
      · funext i
        have hi : sides i.val=Side.tangent := (mem_filter.mp i.property).2
        simp [join,part,selected,hi]

def tensor3 (n:ι→ℕ) (sides:ι→Side) (U:Mat (B n sides .up)) (D:Mat (B n sides .down)) (T:Mat (B n sides .tangent)) : Mat (SpinBasis n) :=
    (U ⊗ₖ (D ⊗ₖ T)).submatrix (split n sides) (split n sides)

theorem tensor3_entry (n:ι→ℕ) (sides:ι→Side) (U:Mat (B n sides .up)) (D:Mat (B n sides .down)) (T:Mat (B n sides .tangent)) (p q:SpinBasis n) :
    tensor3 n sides U D T p q=U (part n sides .up p) (part n sides .up q)*(D (part n sides .down p) (part n sides .down q)*T (part n sides .tangent p) (part n sides .tangent q)) := rfl

theorem tensor3_mul (n:ι→ℕ) (sides:ι→Side) (U U':Mat (B n sides .up)) (D D':Mat (B n sides .down)) (T T':Mat (B n sides .tangent)) :
    tensor3 n sides U D T*tensor3 n sides U' D' T'=tensor3 n sides (U*U') (D*D') (T*T') := by
  unfold tensor3
  rw [submatrix_mul_equiv,←mul_kronecker_mul,←mul_kronecker_mul]

theorem tensor3_trace (n:ι→ℕ) (sides:ι→Side) (U:Mat (B n sides .up)) (D:Mat (B n sides .down)) (T:Mat (B n sides .tangent)) :
    (tensor3 n sides U D T).trace=U.trace*(D.trace*T.trace) := by
  unfold tensor3
  have h : ((U ⊗ₖ (D ⊗ₖ T)).submatrix (split n sides) (split n sides)).trace=(U ⊗ₖ (D ⊗ₖ T)).trace := by
    change (∑p:SpinBasis n,(U ⊗ₖ (D ⊗ₖ T)) ((split n sides) p) ((split n sides) p))=∑q,(U ⊗ₖ (D ⊗ₖ T)) q q
    exact (split n sides).sum_comp (fun q:B n sides .up × (B n sides .down × B n sides .tangent) => (U ⊗ₖ (D ⊗ₖ T)) q q)
  rw [h,trace_kronecker,trace_kronecker]

theorem net_split (n:ι→ℕ) (sides:ι→Side) (g:SU2) :
    net n g=tensor3 n sides (net (sideColor n sides .up) g) (net (sideColor n sides .down) g) (net (sideColor n sides .tangent) g) := by
  ext p q
  rw [tensor3_entry]
  let f:=fun i:ι=>Lightlike.SU2.spinMat (n i) g.val (p i) (q i)
  change (∏i,f i)=(∏i:Selected (sideSet sides .up),f i.val)*((∏i:Selected (sideSet sides .down),f i.val)*(∏i:Selected (sideSet sides .tangent),f i.val))
  rw [Finset.prod_coe_sort,Finset.prod_coe_sort,Finset.prod_coe_sort]
  unfold sideSet
  rw [Finset.prod_filter,Finset.prod_filter,Finset.prod_filter,←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases h:sides i <;> simp [h]

#print axioms split
#print axioms tensor3_trace
#print axioms net_split
end
end LQG.Geometry.VertexPartitionTensor
