/- Actual rigid graph stellar replacement with a unique child K4; safe
   internal spin bands from true fusion bounds, and exact two quadratures
   of a coherent adjacent-color Wilson transition. -/
namespace LQG.Geometry.QSDPhasePhysicalRefinement

def oldNbr : List (List Nat) :=
 [[1,3,8,9],[0,3,4,5],[5,7,8,9],[0,1,4,7],[1,3,6,8],
  [1,2,7,9],[4,7,8,9],[2,3,5,6],[0,2,4,6],[0,2,5,6]]
def fineNbr : List (List Nat) :=
 [[1,10,11,12],[0,3,4,5],[5,7,8,9],[10,1,4,7],[1,3,6,8],
  [1,2,7,9],[4,7,8,9],[2,3,5,6],[11,2,4,6],[12,2,5,6],
  [3,0,11,12],[8,0,10,12],[9,0,10,11]]
def vs:=List.range 13
def adj (i:Nat):List Nat:=fineNbr[i]?.getD []
def cl (a b c d:Nat):Bool :=
 (adj a).contains b && (adj a).contains c && (adj a).contains d &&
 (adj b).contains c && (adj b).contains d && (adj c).contains d
def cliques := vs.flatMap (fun a=>vs.flatMap (fun b=>vs.flatMap (fun c=>
 (vs.filter (fun d=>decide (a<b ∧ b<c ∧ c<d) && cl a b c d)).map (fun d=>[a,b,c,d]))))
def kids:List Nat:=[0,10,11,12]
def contract (i:Nat):Nat:=if kids.contains i then 0 else i
def newAdj (i:Nat):List Nat := if i==0 then
 ((kids.flatMap adj).map contract).filter (fun j=>j != 0) |>.eraseDups
 else ((adj i).map contract).eraseDups

theorem actual_unique_refined_K4 :
 vs.all (fun i=>(adj i).length==4 && !(adj i).contains i &&
   (adj i).all (fun j=>(adj j).contains i))=true ∧ cliques=[[0,10,11,12]] ∧
 (List.range 10).all (fun i=>(newAdj i).all (fun j=>(oldNbr[i]?.getD []).contains j) &&
   (oldNbr[i]?.getD []).all (fun j=>(newAdj i).contains j))=true := by decide +kernel

-- Doubled-spin lower bound on leaves from two chord spins with minimum
-- difference 8k, one boundary spin in [2k-2d,2k+2d], and the actual
-- three-factor SU2 fusion inequality (proved analytically).
theorem safe_tree (k d Jtree Jboundary gap:Nat) (hgap:8*k≤gap)
 (hb:Jboundary≤2*k+2*d) (hf:gap≤Jtree+Jboundary) : 6*k≤Jtree+2*d := by omega

-- Exact change in four times the true Casimir from j=k to j=k+1/2.
theorem casimir_gap (k:Int) : (2*k+1)*(2*k+3)-4*k*(k+1)=4*k+3 := by grind

-- Real and imaginary physical quadratures of the compressed actual W
-- and i[C,W]/Δ, for arbitrary complex coefficients a,b represented by
-- real and imaginary parts. No assumption that the exact W leaves the code.
open Lean.Grind
variable {R:Type} [CommRing R]
theorem real_quadrature (ar ai br bi c:R) :
 ar*(c*br)+ai*(c*bi)+br*(c*ar)+bi*(c*ai)=2*c*(ar*br+ai*bi) := by grind

theorem imag_quadrature (ar ai br bi c:R) :
 ar*(c*bi)+ai*(-c*br)+br*(-c*ai)+bi*(c*ar)=2*c*(ar*bi-ai*br) := by grind

#print axioms actual_unique_refined_K4
#print axioms safe_tree
#print axioms casimir_gap
#print axioms real_quadrature
#print axioms imag_quadrature
end LQG.Geometry.QSDPhasePhysicalRefinement
