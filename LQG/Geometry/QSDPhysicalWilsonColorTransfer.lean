/- The fundamental Wilson multiplication on an actual closed spin network.
The exact two-end recoupling reduction is in the accompanying note.
All probabilities, matrix identities and color-branch obstructions here
are checked by the stock kernel with no full library build. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
namespace LQG.Geometry.QSDPhysicalWilsonColorTransfer
def rs : List Int := [0,1,2,3]
def R (r:Int) := r*(r+1)
-- Probabilities of spin j±1/2 at the two incidence slots, times 32.
def pp (r:Int) := 20-R r
def pm (r:Int) := R r
def mm (r:Int) := 12-R r
theorem spinor_pair_branches :
 rs.map (fun r => (pp r,pm r,mm r)) =
 [(20,0,12),(18,2,10),(14,6,6),(8,12,0)] ∧
 rs.all (fun r => pp r + 2*pm r + mm r == 32) = true := by decide +kernel

-- 60 times the rationally similar symmetric edge-color transfer matrix:
-- [[1−R/20, R/20],[R/12,1−R/12]].
abbrev M := Int × Int × Int × Int
def ident : M := (1,0,0,1)
def mul (a b : M) : M :=
 (a.1*b.1 + a.2.1*b.2.2.1,
  a.1*b.2.1 + a.2.1*b.2.2.2,
  a.2.2.1*b.1 + a.2.2.2*b.2.2.1,
  a.2.2.1*b.2.1 + a.2.2.2*b.2.2.2)
def tr (a:M) := a.1+a.2.2.2
def transfer (r:Int) : M := (60-3*R r,3*R r,5*R r,60-5*R r)
def pd (xs:List M) := xs.foldl mul ident
theorem triangle_norm_formula :
 rs.all (fun i => rs.all (fun j => rs.all (fun k =>
 tr (pd ([i,j,k].map transfer)) ==
 60^3+(60-8*R i)*(60-8*R j)*(60-8*R k)))) = true := by decide +kernel

-- A generic two-dimensional polynomial algebra makes the same trace
-- identity valid for an arbitrary finite closed cycle, not only triangles.
open Lean.Grind
def algebra (a b:Int) : M := (a-3*b,3*b,5*b,a-5*b)
theorem step (a b x:Int) :
 mul (algebra a b) (algebra 60 x) =
 algebra (60*a) (a*x+(60-8*x)*b) := by
 simp [mul,algebra]
 grind
theorem trace_algebra (a b:Int) :
 tr (algebra a b) = a+(a-8*b) := by simp [tr,algebra]; grind
theorem trace_factor (a b x:Int) :
 60*a-8*(a*x+(60-8*x)*b) = (a-8*b)*(60-8*x) := by grind
def coeffs : List Int → Int × Int
 | [] => (1,0)
 | x::xs => let c := coeffs xs
           (60*c.1,c.1*x+(60-8*x)*c.2)
theorem all_cycle_scalar_factor (xs:List Int) :
 (coeffs xs).1 = 60^xs.length ∧
 (coeffs xs).1-8*(coeffs xs).2 = (xs.map (fun x=>60-8*x)).prod := by
 induction xs with
 | nil => decide
 | cons x xs ih =>
   simp only [coeffs,List.length_cons,List.map_cons,List.prod_cons,Int.pow_succ]
   rcases ih with ⟨ha,hb⟩
   constructor
   · rw [ha]; grind
   · rw [trace_factor,hb]; grind

-- Exact positive norm window for the physical triangle's 64 pair states.
theorem triangle_injective_norm_window :
 rs.all (fun i => rs.all (fun j => rs.all (fun k =>
 let n:=tr (pd ([i,j,k].map transfer))
 decide (2*60^3 ≤ 5*n ∧ n ≤ 2*60^3)))) = true := by decide +kernel
-- For pair data r=3 at one triangle vertex and r=0 at its two neighbors,
-- the all-minus branch is absent. For r=1 it survives with raw norm²=5/6
-- and total norm²=26/15, hence normalized probability 25/52.
theorem disappearing_color_branch :
 mm 3=0 ∧ mm 1=10 ∧ mm 0=12 ∧
 tr (pd (([1,0,0]:List Int).map transfer)) = 374400 ∧
 (5:Int)*15*52 = 25*6*26 := by decide +kernel
#print axioms spinor_pair_branches
#print axioms triangle_norm_formula
#print axioms step
#print axioms trace_factor
#print axioms all_cycle_scalar_factor
#print axioms triangle_injective_norm_window
#print axioms disappearing_color_branch
end LQG.Geometry.QSDPhysicalWilsonColorTransfer
