import LQG.Kinematics.AnalyticPolynomialSpinPackets
import LQG.Kinematics.FundamentalNetwork
/-! Finite products and traces of actual matrix SU(2) holonomy words
(inverses allowed) are exactly finite Peter--Weyl polynomials, not just
uniform limits, on an arbitrary independent frame bank. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Word
open PL Spin
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [Fintype E]
abbrev Gfun (E:Type*) := C(E→SU2,SU2)
abbrev Zfun (E:Type*) := C(E→SU2,ℂ)
def edge (e:E):Gfun E:=⟨_,continuous_apply e⟩
def entry (F:Gfun E) (i j:Fin 2):Zfun E:=⟨fun w=>(F w).val i j,((continuous_subtypeVal.comp F.continuous).matrix_elem i j)⟩
def Poly (F:Gfun E):Prop:=∀i j,entry F i j∈PW.graphAlgebra E
theorem edge_poly (e:E):Poly (edge e):=fun i j=>PW.graph_edge_in_span E e i j
theorem mul_poly {F G:Gfun E} (hf:Poly F) (hg:Poly G):Poly (F*G):=by
  intro i j
  have eq:entry (F*G) i j=∑k:Fin 2,entry F i k * entry G k j:=by
    apply ContinuousMap.ext;intro w
    change ((F w).val*(G w).val) i j=_
    rw [Matrix.mul_apply];simp only [ContinuousMap.sum_apply,ContinuousMap.mul_apply,entry,ContinuousMap.coe_mk]
  rw [eq];exact (PW.graphAlgebra E).sum_mem (fun k _=>(PW.graphAlgebra E).mul_mem (hf _ _) (hg _ _))
theorem inv_poly {F:Gfun E} (h:Poly F):Poly F⁻¹:=by
  intro i j;have eq:entry F⁻¹ i j=star (entry F j i):=by apply ContinuousMap.ext;intro w;rfl
  rw [eq];exact (PW.graphAlgebra E).star_mem' (h j i)
def traced (F:Gfun E):Zfun E:=∑i:Fin 2,entry F i i
theorem trace_poly {F:Gfun E} (h:Poly F):traced F∈PW.graphAlgebra E:=(PW.graphAlgebra E).sum_mem fun i _=>h i i
theorem traced_apply (F:Gfun E) (w:E→SU2):traced F w=halfCharacter (F w):=by simp only [traced,ContinuousMap.sum_apply];rfl
theorem unit_trace:halfCharacter 1=2:=by change Matrix.trace (1:Matrix (Fin 2) (Fin 2) ℂ)=2;norm_num [Matrix.trace_one]
theorem conj_trace (g x:SU2):halfCharacter (g*x*g⁻¹)=halfCharacter x:=by
  have cyc (k h:SU2):halfCharacter (k*h)=halfCharacter (h*k):=Matrix.trace_mul_comm .. 
  rw [cyc (g*x) g⁻¹,←mul_assoc,inv_mul_cancel,one_mul]
#print axioms mul_poly
#print axioms inv_poly
#print axioms trace_poly
end LQG.Kinematics.Graph.AnalyticLines.Word
