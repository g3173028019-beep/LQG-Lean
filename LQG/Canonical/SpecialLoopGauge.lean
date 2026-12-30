import LQG.Canonical.SpecialLoopInsertionMatrix
import LQG.Geometry.OrientedVertex
/-! Finite SU(2), not just infinitesimal, Ward identity of the actual new
special-loop wave, with the loop holonomy transforming by conjugation.
When its argument is a physical Gauss tensor the new loop+magnetic wave
is gauge invariant under the joint action. -/
namespace LQG.Canonical.SpecialLoop
noncomputable section
open Matrix Finset LQG.Kinematics.Graph
open LQG.Geometry.HalfSpinActual LQG.Geometry.ActualAL LQG.Geometry.ALFinite LQG.Geometry.ALGauss
open LQG.Geometry.VertexGaugeFlow LQG.Geometry.OrientedVertex
open LQG.Canonical.WedgeDynamics (leg D exchange spin_exchange)
open LQG.Geometry.FundamentalSpinBridge (stringOne emb_one)
open Lightlike.SU2 (spinMat kron kron_apply permStr)
theorem fundamental (A:Matrix (Fin 2) (Fin 2) ℂ):spinMat 1 A=A:=by
  ext i j
  simp only [spinMat,Matrix.mul_apply,Matrix.conjTranspose_apply,emb_one,kron_apply,Fin.prod_univ_one]
  simp_rw [←stringOne.symm.sum_comp]
  fin_cases i <;> fin_cases j <;>simp [stringOne,Fin.sum_univ_two]
theorem local_factors (g:SU2):net n g=tensor n (fun _=>g.val):=by
  ext a b;simp [net,tensor,n,fundamental]
def slot (i:Fin 4) (g:SU2) (j:Fin 4):Matrix (Fin 2) (Fin 2) ℂ:=if j=i then g.val else 1
theorem hol_slot (i:Fin 4) (g:SU2):hol i g=tensor n (slot i g):=by
  ext s t;rw [hol,←entry_place]
  change _=∏j,slot i g j (s j) (t j)
  rw [←prod_erase_mul _ _ (mem_univ i)]
  rw [show slot i g i=g.val by simp [slot]]
  congr 1;apply prod_congr rfl;intro j hj;simp [slot,(mem_erase.mp hj).1]
theorem transport_hol (i:Fin 4) (u g:SU2):
    net n u*hol i g=hol i (u*g*u⁻¹)*net n u:=by
  rw [hol_slot,hol_slot,local_factors,←tensor_mul,←tensor_mul]
  congr 1;funext a
  by_cases h:a=i
  · subst a
    have h1:(u*g*u⁻¹)*u=u*g:=by group
    simp only [slot,ite_true]
    exact congrArg Subtype.val h1.symm
  · simp [slot,h]
theorem exchange_net (i j:Fin 4) (u:SU2) (w:B→ℂ):
    exchange i j (net n u*ᵥw)=net n u*ᵥexchange i j w:=by
  funext p;rw [local_factors]
  simp only [exchange,mulVec,dotProduct,tensor]
  rw [←Equiv.sum_comp (permStr (Equiv.swap i j))]
  apply sum_congr rfl;intro t _
  rw [Lightlike.SU2.permStr_apply]
  dsimp only [Function.comp_apply]
  exact congrArg (fun z=>z*w (t ∘ Equiv.swap i j))
    (Equiv.prod_comp (Equiv.swap i j) (fun a=>u.val (p a) (t a)))
theorem dot_net (i j:Fin 4) (hi:i≠j) (u:SU2):D i j*net n u=net n u*D i j:=by
  apply Matrix.ext_iff_mulVec.mpr;intro w
  have ex(v:B→ℂ):D i j*ᵥv=(1/2:ℂ) •exchange i j v-(1/4:ℂ) •v:=by
    funext p;exact spin_exchange i j hi v p
  rw [←mulVec_mulVec,←mulVec_mulVec,ex,ex,mulVec_sub,mulVec_smul,mulVec_smul,exchange_net]
theorem gauge_matrix (i j:Fin 4) (hi:i≠j) (u g:SU2):
    net n u*loopOp i j g=loopOp i j (u*g*u⁻¹)*net n u:=by
  rw [intrinsic _ _ hi,intrinsic _ _ hi,br,br,mul_sub,sub_mul,←Matrix.mul_assoc,
    ←dot_net i j hi,Matrix.mul_assoc,transport_hol,←Matrix.mul_assoc]
  rw [←Matrix.mul_assoc,transport_hol]
  simp only [Matrix.mul_assoc]
  rw [dot_net i j hi u]
theorem gauge_invariant_child (i j:Fin 4) (hi:i≠j) (u g:SU2) (w:B→ℂ) (hw:gauss leg w):
    (net n u*ᵥgrow i j w g)=grow i j w (u*g*u⁻¹):=by
  have h(z:SU2):loopOp i j z*ᵥw=grow i j w z:=funext (acts i j z w)
  rw [←h,←h,mulVec_mulVec,gauge_matrix _ _ hi,←mulVec_mulVec,group_fixed n w hw u]
#print axioms transport_hol
#print axioms dot_net
#print axioms gauge_matrix
#print axioms gauge_invariant_child
end
end LQG.Canonical.SpecialLoop
