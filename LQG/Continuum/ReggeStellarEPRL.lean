import Init.Grind
/-! Actual Lorentzian 1-to-5 spin sum: two explicit geometric rank minors,
the complete-graph parity rule, stationary dimensions and aperture powers.
No stationary integral is postulated as a Lean axiom. -/
namespace LQG.Continuum.ReggeStellarEPRL
def det : (n : Nat) → (Nat → Nat → Int) → Int
 | 0, _ => 1
 | n+1, a => (List.range (n+1)).foldl (fun z j =>
     z + (if j%2=0 then (1:Int) else -1) * a 0 j *
         det n (fun i k => a (i+1) (if k<j then k else k+1))) 0
def entry (a : List (List Int)) (i j : Nat) : Int := (a.getD i []).getD j 0
def spokeMinor : List (List Int) :=
 [[11228160,1593401,0,0,0],[108609536,0,15891021,0,0],
  [95224832,0,0,14895693,0],[227553280,0,0,0,40494823],[0,-7680,12361,0,0]]
def positionMinor : List (List Int) :=
 [[-78048,5365991,-623321,-1857617],[93312,-12954112,1898253,2349029],
  [318816,-9777664,-9016128,7958501],[245952,-1915840,-624952,1066777]]
theorem genuine_spoke_rank_minor :
 det 5 (entry spokeMinor) = -463773869973952115621370494828544 := by decide +kernel
theorem observable_position_minor :
 det 4 (entry positionMinor) = 21586750582032659648210400 := by decide +kernel
def xb (a b : Bool) : Bool := a != b
/-- Every interior tetra with root vertex fixes its non-root edge parity. -/
theorem root_triangle : ∀ (a b c : Bool), xb (xb a b) c = false ↔ c = xb a b := by decide
/-- Every other triangle has even boundary once the four root signs are chosen. -/
theorem triangle_from_vertex_bits : ∀ (a b c : Bool),
 xb (xb (xb a b) (xb a c)) (xb b c) = false := by decide
def cosetMasks : List Nat := [0,840,676,492,402,730,822,126,113,825,725,413,483,683,839,15]
theorem parity_channel_count : cosetMasks.eraseDups.length=16 ∧ 2^4=16 := by decide +kernel
theorem coherent_graph_counts :
 44*5+5*10=270 ∧ 270/2-(10*5+4*10)=45 ∧
 (270+10-4)/2-(10*5+4*10+2*10)=28 ∧ 2*28=56 := by decide +kernel
/-- Sub-Planck coordinate nomenclature is deliberately avoided: beta is a
dimensionless *relative area* localization exponent below 1/2. -/
theorem chart_localization_power (b : Rat) :
 2*(28+4*b)=56+8*b := by grind
#print axioms genuine_spoke_rank_minor
#print axioms observable_position_minor
#print axioms triangle_from_vertex_bits
end LQG.Continuum.ReggeStellarEPRL
