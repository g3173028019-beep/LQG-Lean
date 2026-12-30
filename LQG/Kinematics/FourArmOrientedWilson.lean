import LQG.Kinematics.ParallelArmReflection
/-! A FOUR-arm Wilson interference observable reads the signed chirality
of the two-site graph. The difference of the paths ij̄kb̄ and kj̄ib̄
is four times the internal oriented volume. It is invariant under both
endpoint Gauss rotations and changes sign under endpoint exchange; its
two-element graph-symmetry average vanishes although it is not the zero
function on unreduced connections. -/
namespace LQG.Kinematics.PetalOrientation.ArmReflection
universe u v
open ClosedCarrier ClosedCarrier.Laws
variable {I:Type v} {R:Type u} [Lean.Grind.CommRing R]
def four (b:I) (A:I→Spin R) (i j k:I):R:=(A i*(A j)⁻¹*A k*(A b)⁻¹).val.tr
def parity (b:I) (A:I→Spin R) (i j k:I):R:=four b A i j k-four b A k j i
private theorem reduced (A:I→Spin R) (b i j k:I):
    Relative b A i*(Relative b A j)⁻¹*Relative b A k=A i*(A j)⁻¹*A k*(A b)⁻¹:=by
  simp only [Relative,inv_mul,inv_inv,assoc,inv_left]
theorem measured (b:I) (A:I→Spin R) (i j k:I):parity b A i j k=4*χ (Relative b A) i j k:=by
  unfold parity four
  rw [←reduced,←reduced]
  let D:=Relative b A
  change (((D i).val.prod (D j).val.bar).prod (D k).val).tr-
      (((D k).val.prod (D j).val.bar).prod (D i).val).tr=4*χ D i j k
  rw [Q.three,Q.three];dsimp only [Q.bar,χ,V.vol,V.dot,V.neg,V.cross];grind
theorem physical_gauss (b:I) {A B:I→Spin R} (e:VertexEq A B) (i j k:I):
    parity b B i j k=parity b A i j k:=by
  rw [measured,measured,preserved ((gauge_iff b A B).mp e)]
theorem relative_reflect (b:I) (A:I→Spin R):
    SameBased (reverse (Relative b A)) (Relative b (reverse A)):=by
  refine ⟨(A b)⁻¹,?_⟩;intro i;simp only [rel_reversal,reverse,inv_inv]
theorem antisymmetric (b:I) (A:I→Spin R) (i j k:I):
    parity b (reverse A) i j k= -parity b A i j k:=by
  rw [measured,measured,preserved (relative_reflect b A),odd];grind
theorem residual_sum_zero (b:I) (A:I→Spin R) (i j k:I):
    parity b A i j k+parity b (reverse A) i j k=0:=by rw [antisymmetric];grind

def orientedBank:Option Petal→Spin R
  | none=>1
  | some p=>⟨tripod true p,all_unit true p⟩
theorem seen (p:Petal):Relative none (orientedBank (R:=R)) (some p)=orientedBank (some p):=by
  change orientedBank (some p)*(1:Spin R)⁻¹=_
  rw [inv_unit,unitR]
theorem nonzero_readout:parity none (orientedBank (R:=R)) (some .i) (some .j) (some .k)=4:=by
  rw [measured];unfold χ;rw [seen,seen,seen]
  dsimp [orientedBank,tripod,V.vol,V.dot,V.cross];grind
theorem symmetry_not_Gauss (distinct:(4:R)≠ -4):
    ¬VertexEq (orientedBank (R:=R)) (reverse orientedBank):=by
  intro h
  have v:=physical_gauss none h (some .i) (some .j) (some .k)
  rw [antisymmetric,nonzero_readout] at v
  exact distinct v.symm
#print axioms measured
#print axioms residual_sum_zero
#print axioms symmetry_not_Gauss
end LQG.Kinematics.PetalOrientation.ArmReflection
