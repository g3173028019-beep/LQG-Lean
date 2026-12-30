import LQG.Kinematics.AnalyticCarrierAtlas
/-! Actual completeness of the mixed atlas for flat carriers in ℝ³,
with no assumption that a segment has nonzero x projection. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas
open PL Set
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
def linear:Track→Prop
  | .X c=>c.Linear
  | .Y ..=>True
  | .Z ..=>True
def lineSpace (j:Track):Line:=carrier (point j 0) (point j 1)
theorem linear_point {j:Track} (h:linear j) (t:ℝ):point j t=AffineMap.lineMap (point j 0) (point j 1) t:=by
  cases j with
  | X c=>
    obtain ⟨m,b,k,d,hy,hz⟩:=h
    funext i;fin_cases i <;> simp [point,hy,hz,evalFn,affine,AffineMap.lineMap_apply_module',smul_eq_mul] <;> ring
  | Y x m b=>funext i;fin_cases i <;> simp [point,AffineMap.lineMap_apply_module',smul_eq_mul] <;> ring
  | Z x y=>funext i;fin_cases i <;> simp [point,AffineMap.lineMap_apply_module',smul_eq_mul] <;> ring
theorem linear_support {j:Track} (h:linear j):support j=(lineSpace j:Set Point):=by
  ext p;constructor
  · rintro ⟨t,rfl⟩;exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t,(linear_point h t).symm⟩
  · intro m;obtain ⟨t,eq⟩:=mem_affineSpan_pair_iff_exists_lineMap_eq.mp m
    exact ⟨t,(linear_point h t).trans eq⟩
theorem carrier_eq {j:Track} (h:linear j) {s t:ℝ} (st:s≠t):
    carrier (point j s) (point j t)=lineSpace j:=
  carrier_selected rfl (show point j s∈lineSpace j from (linear_support h).le (mem_range_self s))
    (show point j t∈lineSpace j from (linear_support h).le (mem_range_self t)) (fun e=>st (point_inj j e))
def straight (u v:Point):Track:=
  if v 0≠u 0 then .X (XGraph.aff (slope u v 1) (intercept u v 1) (slope u v 2) (intercept u v 2))
  else if v 1≠u 1 then
    let m:=(v 2-u 2)/(v 1-u 1)
    .Y (u 0) m (u 2-m*u 1)
  else .Z (u 0) (u 1)
theorem is_linear (u v:Point):linear (straight u v):=by
  unfold straight;split
  · exact XGraph.aff_linear .. 
  · split <;> trivial
theorem marks (u v:Point):let j:=straight u v
    point j (coord j u)=u ∧ point j (coord j v)=v:=by
  dsimp only;by_cases x:v 0=u 0
  · by_cases y:v 1=u 1
    · simp only [straight,x,y,ne_eq,not_true_eq_false,if_false]
      constructor <;> funext i <;> fin_cases i <;> simp [point,coord,x,y]
    · simp only [straight,x,ne_eq,not_true_eq_false,if_false,if_pos y]
      have ne:v 1-u 1≠0:=sub_ne_zero.mpr y
      constructor <;> funext i <;> fin_cases i <;> simp [point,coord,x] <;> field_simp [ne] <;> ring
  · simp only [straight,if_pos x]
    have ne:v 0-u 0≠0:=sub_ne_zero.mpr x
    constructor <;> funext i <;> fin_cases i <;> simp [point,coord,XGraph.aff,evalFn,affine,slope,intercept] <;> field_simp [ne] <;> ring
theorem straight_carrier {u v:Point} (ne:u≠v):lineSpace (straight u v)=carrier u v:=by
  let j:=straight u v;obtain ⟨a,b⟩:=marks u v
  have eq:=carrier_eq (is_linear u v) (show coord j u≠coord j v from fun e=>ne (a.symm.trans ((congrArg (point j) e).trans b)))
  rw [a,b] at eq;exact eq.symm
#print axioms linear_support
#print axioms straight_carrier
end LQG.Kinematics.Graph.Curved.Atlas
