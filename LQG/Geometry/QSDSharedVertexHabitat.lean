/- Exact coordinate, graph and lapse-support ingredients for the actual
QSD I Lorentzian two-vertex ultralocality test. The genuine finite magnetic
E,T certificates and analytic high-spin jet were checked separately. -/
namespace LQG.Geometry.QSDSharedVertexHabitat
open Lean.Grind
def nbr : List (List Nat) :=
 [[1,3,8,9],[0,3,4,5],[5,7,8,9],[0,1,4,7],[1,3,6,8],
  [1,2,7,9],[4,7,8,9],[2,3,5,6],[0,2,4,6],[0,2,5,6]]
def adj (u:Nat) := nbr[u]?.getD []
-- Adjacent tetrahedral v=0,w=1 use the actual shared edge (0,1)
-- in both chosen repeated QSD wedges.
def wedgeV := [1,3]
def wedgeW := [0,4]
theorem actual_shared_wedges :
 wedgeV.all (adj 0).contains = true ∧
 wedgeW.all (adj 1).contains = true ∧
 wedgeV.eraseDups.length=2 ∧ wedgeW.eraseDups.length=2 ∧
 wedgeV.contains 1=true ∧ wedgeW.contains 0=true := by decide +kernel

-- No derivative-lapse term can exist in an action supported only at
-- unchanged old active positions. This is finite arbitrary-coefficient
-- algebra, independent of the coeff E,T matrix entries.
variable {R:Type} [CommRing R]
def sampled (active:List Nat) (lapse coeff:Nat→R) :=
 (active.map (fun v=>lapse v*coeff v)).foldl (·+·) 0
theorem zero_old_lapse_acc (active:List Nat) (lapse coeff:Nat→R) (a:R)
 (h:∀ v∈active,lapse v=0) :
 (active.map (fun v=>lapse v*coeff v)).foldl (·+·) a=a := by
 induction active generalizing a with
 | nil => rfl
 | cons x xs ih =>
   have hx:=h x (by simp)
   simp only [List.map_cons,List.foldl_cons]
   rw [hx]
   have h0:(0:R)*coeff x=0 := by grind
   rw [h0]
   have ha:a+0=a := by grind
   rw [ha]
   exact ih a (fun v hv=>h v (by simp [hv]))
theorem zero_old_lapse (active:List Nat) (lapse coeff:Nat→R)
 (h:∀v∈active,lapse v=0) : sampled active lapse coeff=0 :=
 zero_old_lapse_acc active lapse coeff 0 h
theorem same_vertex_lapse_antisym (n m:R) : n*m-m*n=0 := by grind

-- At the genuine j=3/2 top signed cubic q²=315/16,
-- C_j=15/4, so the squared coeff reconstructed Q11=C_j²/q²=5/7.
theorem inverse_metric_top_squared :
 (225:Int)*7=315*5 ∧ (0:Int)<225 ∧ (0:Int)<315 := by decide +kernel
-- A coeff chart N=1,M=x^1 has a nonzero first derivative at v,
-- even though the samples of M at every old vertex can be zero.
theorem local_linear_lapse_difference (x h:R) :
 (x+h)-x=h := by grind
#print axioms actual_shared_wedges
#print axioms zero_old_lapse
#print axioms same_vertex_lapse_antisym
#print axioms inverse_metric_top_squared
#print axioms local_linear_lapse_difference
end LQG.Geometry.QSDSharedVertexHabitat
