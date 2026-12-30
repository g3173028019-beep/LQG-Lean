import LQG.Canonical.SpecialLoopGeometry
/-! An explicit independent second special loop in each of the six
original sectors. The child petal agrees with the first one to order
two at both endpoints (exact cubic divisibility), but their open
analytic arcs are disjoint. Thus the fresh Haar holonomies used by
the two-creation test are not two copies of a single graph edge. -/
namespace LQG.Canonical.SpecialLoop.Tetra
noncomputable section
open Matrix Finset MeasureTheory LQG.Geometry.FluxTetrahedron
open LQG.Kinematics.Graph (SU2 H graphHaar)
open LQG.Canonical.VarTetra (edge)
def shrink (t:ℝ):ℝ:=1-(t*(1-t))^2
def width (b:Bool) (t:ℝ):ℝ:=if b then shrink t else 1
def petal (d:Fin 6) (b:Bool) (t:ℝ):V:=blend (coeff d (width b t*A t) (width b t*B t))
theorem shrink_strict {t:ℝ} (ht:t∈Set.Ioo 0 1):0<shrink t ∧ shrink t<1:=by
  obtain ⟨h0,h1⟩:=ht
  have h:0<t*(1-t):=mul_pos h0 (by linarith)
  have u:t*(1-t)≤1/4:=by nlinarith only [sq_nonneg (t-1/2)]
  unfold shrink;constructor <;>nlinarith only [h,u,mul_nonneg (sub_nonneg.mpr u) h.le,sq_pos_of_pos h]
theorem width_pos (b:Bool) {t:ℝ} (ht:t∈Set.Ioo 0 1):0<width b t:=by cases b <;>simp [width,(shrink_strict ht).1]
theorem original (d:Fin 6) (t:ℝ):petal d false t=γ d t:=by simp [petal,width,γ]
theorem cubic_contact (d:Fin 6) (t:ℝ):
    petal d true t-γ d t=(t^3*(1-t)^3) •(-(1-t) •edge (wi d)-t •edge (wj d)):=by
  funext k;simp [petal,γ,face_formula,shrink,width,A,B];ring
theorem analytic_petal (d:Fin 6) (b:Bool) (t:ℝ):AnalyticAt ℝ (petal d b) t:=by
  have h:petal d b=fun s=> (width b s*A s) •edge (wi d)+(width b s*B s) •edge (wj d):=funext (fun s=>face_formula d _ _)
  rw [h];cases b <;>simp [width,shrink,A,B] <;>fun_prop
theorem only_collision {d e:Fin 6} {a b:Bool} {t s:ℝ} (ht:t∈Set.Ioo 0 1) (hs:s∈Set.Ioo 0 1)
    (hh:petal d a t=petal e b s):d=e ∧ t=s ∧ a=b:=by
  obtain ⟨u,v⟩:=interior_pos ht;obtain ⟨w,z⟩:=interior_pos hs
  have tu:=mul_pos (width_pos a ht) u;have tv:=mul_pos (width_pos a ht) v
  have sw:=mul_pos (width_pos b hs) w;have sz:=mul_pos (width_pos b hs) z
  have C:=sparse_unique _ _ (nonnegative d _ _ tu.le tv.le) (nonnegative e _ _ sw.le sz.le)
    (sparse d _ _) (sparse e _ _) hh
  have eq:d=e:=by
    apply face_identified;intro k;rw [←positive_coordinates d tu tv,←positive_coordinates e sw sz,congrFun C k]
  subst e
  have q:width a t*A t=width b s*A s:=by simpa [coeff,Ne.symm (distinctEnds d)] using congrFun C (wi d)
  have r:width a t*B t=width b s*B s:=by simpa [coeff,distinctEnds d] using congrFun C (wj d)
  have ratio(y f:ℝ):y*(f*A y+f*B y)=f*B y:=by unfold A B;ring
  have tt:t=s:=by
    apply mul_right_cancel₀ (add_pos tu tv).ne'
    calc t*(width a t*A t+width a t*B t)=width a t*B t:=ratio _ _
         _=width b s*B s:=r
         _=s*(width a t*A t+width a t*B t):=by rw [q,r,ratio]
  subst s
  have f:width a t=width b t:=mul_right_cancel₀ u.ne' q
  refine ⟨rfl,rfl,?_⟩
  cases a <;>cases b <;>simp [width] at f ⊢ <;>linarith [(shrink_strict ht).2]
theorem nested_haar:
    MeasurePreserving (fun h:Fin 6×Bool→SU2×SU2=>fun d=>(h d).1*(h d).2)
      (Measure.pi fun _:Fin 6×Bool=>H.prod H) (graphHaar (Fin 6×Bool)):=
  LQG.Kinematics.Graph.graph_subdivide_haar
#print axioms only_collision
#print axioms cubic_contact
#print axioms nested_haar
end
end LQG.Canonical.SpecialLoop.Tetra
