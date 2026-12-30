import LQG.SpinFoam.OrbitAveragingBound
import LQG.SpinFoam.TwoChartFrameRotation

/-! Keep the old noncompact convergence receipt valid in the anchor-0
geometric coordinates without assuming permutation invariance of
oriented spin data. Only the *positive* radial envelope is transported
across the unordered K5 edges. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open MeasureTheory Complex Matrix Finset GroupHessian LightlikePort Magnetic
noncomputable section
def cycleNode(i:Tet):Tet:=![4,0,1,2,3] i
theorem cycle_injective:Function.Injective cycleNode:=by decide
def cycleEdge(e:Face):Face:=
 let i:=cycleNode e.1.1;let j:=cycleNode e.1.2
 if h:i<j then ⟨(i,j),h⟩ else ⟨(j,i),lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (fun eq=>e.2.ne (cycle_injective eq)))⟩
theorem cycle_bijective:Function.Bijective cycleEdge:=⟨by decide,by decide⟩
def first(G:Fin 4→Frame)(a:Tet):Frame:=fixLast G (cycleNode a)
theorem first0(G:Fin 4→Frame):first G 0=1:=rfl
theorem firstFree(G:Fin 4→Frame)(i:Fin 4):first G i.succ=G i:=by fin_cases i <;>rfl
def mass2(X Y:Frame):ℝ:=∫u,pairMass X Y u
theorem mass_pos(X Y:Frame): (0:ℝ) < mass2 X Y:=by
  rw [mass2,frame_pair_radial_mass];apply mul_pos Real.pi_pos
  unfold sphericalBound;dsimp only
  split_ifs with z
  · norm_num
  · exact div_pos (lt_of_le_of_ne (Real.arcosh_nonneg (coshDist_at_least_one _)) (Ne.symm z)) (Real.sinh_pos_iff.mpr (lt_of_le_of_ne (Real.arcosh_nonneg (coshDist_at_least_one _)) (Ne.symm z)))
theorem mass_sym(X Y:Frame):mass2 X Y=mass2 Y X:=by unfold mass2 pairMass;simp only [mul_comm]
def firstEnvelope(G:Fin 4→Frame):ℝ:=∏e:Face,mass2 (first G e.1.1) (first G e.1.2)
theorem transport_mass(G:Fin 4→Frame)(e:Face):mass2 (first G e.1.1) (first G e.1.2)=Real.pi*edgeRadial G (cycleEdge e):=by
  let a:=cycleNode e.1.1;let b:=cycleNode e.1.2
  by_cases h:cycleNode e.1.1 < cycleNode e.1.2
  · simp only [cycleEdge,first,dif_pos h,edgeRadial,mass2,frame_pair_radial_mass]
  · rw [mass_sym];simp only [cycleEdge,first,dif_neg h,edgeRadial,mass2,frame_pair_radial_mass]
theorem first_integrable(D:Boundary):Integrable firstEnvelope gaugeHaar:=by
  have reindex(w:Face→ℝ):(∏e,w (cycleEdge e))=∏e,w e:=
    Fintype.prod_equiv (Equiv.ofBijective cycleEdge cycle_bijective) (fun e=>w (cycleEdge e)) w (fun _=>rfl)
  have eq(G:Fin 4→Frame):firstEnvelope G=Real.pi^Fintype.card Face*radialProduct G:=by
    unfold firstEnvelope;simp_rw [transport_mass]
    rw [prod_mul_distrib,prod_const,card_univ,reindex];rfl
  rw [show firstEnvelope=(fun G=>Real.pi^Fintype.card Face*radialProduct G) from funext eq];exact (radialProduct_integrable D).const_mul _
#print axioms first_integrable
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
