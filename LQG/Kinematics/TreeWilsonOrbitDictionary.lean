import LQG.Kinematics.WilsonMatrixRealDictionary
import LQG.Kinematics.TreeGauge
/-! For a connected graph with a certified maximal tree, a finite set
of short fundamental Wilson measurements separates its full vertexwise
SU(2) gauge orbits. Word length here counts fundamental cycles in the
tree-reduced graph, NOT individual edges of the original embedded graph. -/
noncomputable section
namespace LQG.Kinematics.Graph.WilsonMatrix
open LQG.Kinematics.PetalOrientation
variable {E V:Type*}
structure Short (A B:E→SU2):Prop where
  single:∀i,(A i).val.trace=(B i).val.trace
  double:∀i j,(A i*A j).val.trace=(B i*B j).val.trace
  triple:∀i j k,(A i*A j*A k).val.trace=(B i*B j*B k).val.trace

theorem short_codes (A B:E→SU2):Short A B ↔ Small (code ∘ A) (code ∘ B):=by
  constructor
  · rintro ⟨h1,h2,h3⟩
    constructor
    · intro i;simpa only [matrixTrace,Complex.ofReal_inj,Function.comp_apply] using h1 i
    · intro i j;simpa only [matrixTrace,code_mul,Complex.ofReal_inj,Function.comp_apply] using h2 i j
    · intro i j k;simpa only [matrixTrace,code_mul,Complex.ofReal_inj,Function.comp_apply] using h3 i j k
  · rintro ⟨h1,h2,h3⟩
    constructor
    · intro i;simpa only [matrixTrace,Complex.ofReal_inj,Function.comp_apply] using h1 i
    · intro i j;simpa only [matrixTrace,code_mul,Complex.ofReal_inj,Function.comp_apply] using h2 i j
    · intro i j k;simpa only [matrixTrace,code_mul,Complex.ofReal_inj,Function.comp_apply] using h3 i j k

theorem flowers (A B:E→SU2):
    (∃g:SU2,∀i,B i=g*A i*g⁻¹) ↔ Short A B:=by
  have conjTr (g a:SU2):(g*a*g⁻¹).val.trace=a.val.trace:=by
    have cyc (p q:SU2):(p*q).val.trace=(q*p).val.trace:=Matrix.trace_mul_comm .. 
    rw [cyc,←mul_assoc,inv_mul_cancel,one_mul]
  constructor
  · rintro ⟨g,h⟩
    constructor
    · intro i;rw [h,conjTr]
    · intro i j;simp only [h,mul_assoc,inv_mul_cancel_left];simpa only [mul_assoc] using (conjTr g (A i*A j)).symm
    · intro i j k;simp only [h,mul_assoc,inv_mul_cancel_left];simpa only [mul_assoc] using (conjTr g (A i*A j*A k)).symm
  · intro h
    have d:∀a b:ℝ,2*a=2*b→a=b:=by intros;linarith
    obtain ⟨q,hq,move⟩:=small_implies_gauge d _ _ ((short_codes A B).mp h)
    refine ⟨fromUnit q hq,?_⟩
    intro i
    apply Subtype.ext
    rw [←unitary_shape (B i),←unitary_shape (fromUnit q hq*A i*(fromUnit q hq)⁻¹)]
    rw [code_mul,code_inv,code_mul,fromUnit_code]
    exact congrArg repr (move i)

variable {Γ:Graph V E} {r:V} (T:RootedTree Γ r)
def chords (A:E→SU2) (e:{e:E // ¬T.chosen e}):SU2:=(T.loopAt e.val).eval A
theorem actual_graph (A B:E→SU2):
    (∃g:V→SU2,B=Γ.gauge g A) ↔ Short (chords T A) (chords T B):=by
  rw [T.orbit_iff_chords,←flowers]
  constructor
  · rintro ⟨g,h⟩;exact ⟨g,fun e=>by simpa only [chords,T.fixed_loop] using h e.val e.property⟩
  · rintro ⟨g,h⟩;exact ⟨g,fun e he=>by simpa only [chords,T.fixed_loop] using h ⟨e,he⟩⟩
#print axioms flowers
#print axioms actual_graph
end LQG.Kinematics.Graph.WilsonMatrix
