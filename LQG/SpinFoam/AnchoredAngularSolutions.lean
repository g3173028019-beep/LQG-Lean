import LQG.SpinFoam.TriangleDiagonalInvariant

/-! Genuine classification bound for fixed boundary data. If the four
anchor nodes each admit one transverse boundary triangle, the locus
saturating all faces AND stationary in all ten CP¹ directions has only
finitely many anchored frame solutions. This is a statement of properness
of the exact solutions, not a uniform nonstationary bound at infinity. -/
namespace LQG.SpinFoam.AngularTriangle
open Laplace GroupHessian Set
noncomputable section
abbrev Corners:=Tet→Tet→Frame
def corner(D:VertexDatum)(a b:Tet):Frame:=
  if h:a<b then unitAxes (D.front ⟨(a,b),h⟩) (D.unitFront _)
  else if k:b<a then unitAxes (antipode (D.back ⟨(b,a),k⟩)) ((sizeSq_antipode _).trans (D.unitBack _)) else 1
def Matched(R:Corners)(T:Tet→Frame):Prop:=∀ a b:Tet,a≠b→∃s:ℂˣ,T b*R b a=T a*R a b*diag s
theorem match_ascending(D:VertexDatum)(sat:∀e,faceRatio D e=1)(ang:spinorCritical D)(a b:Tet)(h:a<b):
    ∃s:ℂˣ,D.frame b*corner D b a=D.frame a*corner D a b*diag s:=by
  let e:Face:=⟨(a,b),h⟩
  obtain ⟨s,n,u,v⟩:=singular_pair (D.nonzero e) (D.unitFront e) (D.unitBack e) (sat e) (ang e)
  have H:=diagonal_for_pair ((D.frame a)⁻¹*D.frame b) (D.unitFront e) ((sizeSq_antipode (D.back e)).trans (D.unitBack e)) n u v
  refine ⟨Units.mk0 s n,?_⟩
  have forward:corner D a b=unitAxes (D.front e) (D.unitFront e):=by rw [corner,dif_pos h]
  have reverse:corner D b a=unitAxes (antipode (D.back e)) ((sizeSq_antipode _).trans (D.unitBack e)):=by
    rw [corner,dif_neg (not_lt_of_gt h),dif_pos h]
  rw [forward,reverse]
  exact undiagonalize _ _ _ _ _ H
theorem all_angles_match(D:VertexDatum)(sat:∀e,faceRatio D e=1)(ang:spinorCritical D):Matched (corner D) D.frame:=by
  intro a b ne;rcases lt_or_gt_of_ne ne with h|h
  · exact match_ascending D sat ang a b h
  · obtain ⟨s,eq⟩:=match_ascending D sat ang b a h
    exact ⟨s⁻¹,by rw [eq,←diag_inv];group⟩
def ca(R:Corners)(i j:Fin 4):Frame:=(R 0 j.succ)⁻¹*R 0 i.succ
def cb(R:Corners)(i j:Fin 4):Frame:=(R i.succ 0)⁻¹*R i.succ j.succ
def cj(R:Corners)(i j:Fin 4):Frame:=(R j.succ 0)⁻¹*R j.succ i.succ
def isolatedCorners(R:Corners):Prop:=∀i:Fin 4,∃j:Fin 4,i≠j ∧ plus (ca R i j) (cb R i j)≠0
def realization(R:Corners):Set (Tet→Frame):={T|T 0=1 ∧ Matched R T}
def frameValue(A B:Frame)(z:ℂ):Frame:=if h:z=0 then 1 else A*diag (Units.mk0 z h)*B⁻¹
theorem anchored_triangle{R:Corners}{T:Tet→Frame}(anch:T 0=1)(M:Matched R T){i j:Fin 4}(ne:i≠j){s:ℂˣ}
    (hi:T i.succ*R i.succ 0=R 0 i.succ*diag s):eqn (ca R i j) (cb R i j) (cj R i j) s=0:=by
  obtain ⟨t,ht⟩:=M 0 j.succ (Fin.succ_ne_zero j).symm
  rw [anch,one_mul] at ht
  obtain ⟨v,hv⟩:=M i.succ j.succ (fun h=>ne (Fin.succ_injective _ h))
  exact triangle_constraint _ _ _ _ _ _ _ _ s t v hi ht hv
theorem finite_angular(R:Corners)(nondeg:isolatedCorners R):(realization R).Finite:=by
  classical
  choose j ne hp using nondeg
  let cand(i:Fin 4):Set Frame:=frameValue (R 0 i.succ) (R i.succ 0) '' {z:ℂ | eqn (ca R i (j i)) (cb R i (j i)) (cj R i (j i)) z=0}
  have cf(i:Fin 4):(cand i).Finite:=(finite_choices _ _ _ (hp i)).image _
  let pack(g:Fin 4→Frame):Tet→Frame:=Fin.cases 1 g
  apply ((Set.Finite.pi' cf).image pack).subset
  rintro T ⟨h0,M⟩
  refine ⟨fun i=>T i.succ,?_,?_⟩
  · intro i;obtain ⟨s,eq⟩:=M 0 i.succ (Fin.succ_ne_zero i).symm
    rw [h0,one_mul] at eq
    refine ⟨(s:ℂ),anchored_triangle h0 M (ne i) eq,?_⟩
    simp only [frameValue,dif_neg s.ne_zero,Units.mk0_val,←eq];group
  · funext a;exact Fin.cases h0.symm (fun _=>rfl) a
theorem compact_all_critical(D:VertexDatum)(nondeg:isolatedCorners (corner D)):
   ∃K:Set (Tet→Frame),IsCompact K ∧ ∀E:VertexDatum,corner E=corner D→E.frame 0=1→
      (∀e,faceRatio E e=1)→spinorCritical E→E.frame∈K:=by
  refine ⟨realization (corner D),(finite_angular _ nondeg).isCompact,?_⟩
  intro E ce anchor sat ang
  exact ⟨anchor,ce ▸ all_angles_match E sat ang⟩
#print axioms all_angles_match
#print axioms compact_all_critical
end
end LQG.SpinFoam.AngularTriangle
