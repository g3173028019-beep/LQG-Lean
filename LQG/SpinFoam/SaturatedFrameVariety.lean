import LQG.SpinFoam.ProjectiveMisalignment
import LQG.SpinFoam.ParityVertex
import Mathlib.Algebra.MvPolynomial.Eval

/-! Exact affine algebraic description of the *real-saturated*, not
stationary, locus of a gauge-fixed Lorentzian 4-simplex. In variables
Y_a=(X_a†)^(-1), fourteen complex polynomial equations in sixteen complex
variables eliminate all ten CP¹ representatives. This does not remove
the phase derivative, nor claim all these points give Regge geometries. -/
namespace LQG.SpinFoam.SaturatedFrameVariety
open Complex Matrix MvPolynomial
open scoped Matrix
noncomputable section
abbrev V:=Fin 4×Fin 2×Fin 2
abbrev P:=MvPolynomial V ℂ
abbrev B:=Face→Spinor
def entry(i:Tet)(r c:Fin 2):P:=Fin.cases (C ((1:Mat2) r c)) (fun k=>X (k,r,c)) i
def pulled(i:Tet)(z:Spinor)(r:Fin 2):P:=entry i r 0*C z.1+entry i r 1*C z.2
def edgePolynomial(ξ η:B)(e:Face):P:=pulled e.1.1 (ξ e) 0*pulled e.1.2 (antipode (η e)) 1-
  pulled e.1.1 (ξ e) 1*pulled e.1.2 (antipode (η e)) 0
def nodePolynomial(i:Fin 4):P:=entry i.succ 0 0*entry i.succ 1 1-entry i.succ 0 1*entry i.succ 1 0-1
def eqn(ξ η:B):Fin 4⊕Face→P:=Sum.elim nodePolynomial (edgePolynomial ξ η)
def coords(T:Tet→Frame)(a:V):ℂ:=(parityFrame (T a.1.succ)).val a.2.1 a.2.2
theorem shape_count:Fintype.card V=16 ∧ Fintype.card (Fin 4⊕Face)=14:=by
  constructor <;>simp [V,Fintype.card_prod,Fintype.card_sum,face_count]
theorem eval_entry(T:Tet→Frame)(anchor:T 0=1)(i:Tet)(r c:Fin 2):
    eval (coords T) (entry i r c)=(parityFrame (T i)).val r c:=by
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [entry,anchor,parityFrame]
  · simp [entry,coords]
theorem eval_edge(T:Tet→Frame)(anchor:T 0=1)(ξ η:B)(e:Face):
    eval (coords T) (edgePolynomial ξ η e)=mismatch (T e.1.1) (T e.1.2) (ξ e) (η e):=by
  unfold edgePolynomial pulled mismatch
  rw [←parity_act,←parity_act];simp only [map_sub,map_mul,map_add,eval_C,eval_entry T anchor,act,areaDet]
theorem eval_node(T:Tet→Frame)(anchor:T 0=1)(i:Fin 4):eval (coords T) (nodePolynomial i)=0:=by
  simp only [nodePolynomial,map_sub,map_mul,map_one,eval_entry T anchor]
  rw [←Matrix.det_fin_two,(parityFrame _).property,sub_self]
def saturated(T:Tet→Frame)(ξ η:B):Prop:=∃z:Face→Spinor,∀e,z e≠(0,0) ∧ lorentzRatio (T e.1.1) (T e.1.2) (z e) (ξ e) (η e)=1
theorem physical_iff(T:Tet→Frame)(anchor:T 0=1)(ξ η:B)(ux:∀e,sizeSq (ξ e)=1)(uy:∀e,sizeSq (η e)=1):
    saturated T ξ η ↔ ∀j,eval (coords T) (eqn ξ η j)=0:=by
  classical
  constructor
  · rintro ⟨z,h⟩ (i|e)
    · exact eval_node T anchor i
    · exact (eval_edge T anchor ξ η e).trans ((saturation_iff_zero_mismatch _ _ (ux e) (uy e)).mp ⟨z e,h e⟩)
  · intro h
    have H(e:Face):∃z:Spinor,z≠(0,0) ∧ lorentzRatio (T e.1.1) (T e.1.2) z (ξ e) (η e)=1:=by
      apply (saturation_iff_zero_mismatch _ _ (ux e) (uy e)).mpr;rw [←eval_edge T anchor ξ η];exact h (.inr e)
    choose z hz using H;exact ⟨z,hz⟩
def nodes(u:V→ℂ)(i:Fin 4):Mat2:=Matrix.of (fun r c=>u (i,r,c))
theorem polynomial_nodes(u:V→ℂ)(i:Fin 4):eval u (nodePolynomial i)=(nodes u i).det-1:=by
  simp [nodePolynomial,nodes,entry,det_fin_two]
theorem realizable(u:V→ℂ)(h:∀i,eval u (nodePolynomial i)=0):
    ∃T:Tet→Frame,T 0=1 ∧ coords T=u:=by
  let Y(i:Fin 4):Frame:=⟨nodes u i,by have z:=h i;rw [polynomial_nodes,sub_eq_zero] at z;exact z⟩
  let T:Tet→Frame:=Fin.cases 1 (fun i=>parityFrame (Y i))
  refine ⟨T,rfl,?_⟩
  funext a;rcases a with ⟨i,r,c⟩
  change (parityFrame (parityFrame (Y i))).val r c=u (i,r,c)
  rw [parityFrame_involution];rfl
theorem roots_exact(ξ η:B)(ux:∀e,sizeSq (ξ e)=1)(uy:∀e,sizeSq (η e)=1)(u:V→ℂ):
    (∀j,eval u (eqn ξ η j)=0) ↔ ∃T:Tet→Frame,T 0=1 ∧ coords T=u ∧ saturated T ξ η:=by
  constructor
  · intro h;obtain ⟨T,h0,hu⟩:=realizable u (fun i=>h (.inl i))
    refine ⟨T,h0,hu,(physical_iff T h0 ξ η ux uy).2 ?_⟩;rwa [hu]
  · rintro ⟨T,h0,rfl,sat⟩;exact (physical_iff T h0 ξ η ux uy).1 sat
#print axioms physical_iff
#print axioms roots_exact
end
end LQG.SpinFoam.SaturatedFrameVariety
