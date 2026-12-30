import LQG.SpinFoam.SupermacroscopicOrdinaryEscape

/- True original three paths B--(A,D,E)--C when the six middles are bounded.
   Integrated operator inequalities and dyadic passage: companion note. -/
namespace LQG.SpinFoam.ArbitraryExtremeFiniteMatching
open LQG.SpinFoam.GrowingMatchedEquatorReturn
open LQG.SpinFoam.AxialPairComparablePressure (Flag Edge)

def extremeV : List Nat := nodes.filter (fun v => rank v != 2)
def atV (v : Nat) (e : Edge) : Bool := e.1==v || e.2==v

set_option maxHeartbeats 1800000 in
/-- Three ordinary outgoing half-faces and three matched pairs per genuine
extreme. A pair consists of two flags with the SAME two extreme radii. -/
theorem repeated_path_layout :
    extremeV.length=8 ∧ matched.length=12 ∧ unmatched.length=24 ∧
    extremeV.all (fun v => (matched.filter (atV v)).length==3 &&
                            (unmatched.filter (atV v)).length==3)=true ∧
    matched.all (fun e =>
      let ts:=allFaces.filter (containsEdge e)
      ts.length==2 && ts.all (fun f => f.1==e.1 && f.2.2==e.2))=true ∧
    unmatched.all (fun e => (extremeV.filter (fun v => atV v e)).length==1)=true := by
  decide +kernel

/-- In actual dimensions the fourth leg cannot be far below the largest
path AND far above the second: in particular there is always one large
rim edge at the central site even if the matched output is microscopic. -/
theorem polygon_forces_large_rim (u v w b : Nat) (hw : w≤v)
    (hu : u≤b+v+w) : u≤3*max b v := by omega

/-- The actual varying matched output lies in a band of width O(second),
not O(largest), at a fixed radius tuple and fixed source. -/
theorem matched_colour_interval (u v w b b' : Nat) (hw : w≤v)
    (h₁ : u≤b+v+w ∧ b≤u+v+w) (h₂ : u≤b'+v+w ∧ b'≤u+v+w) :
    max (b-b') (b'-b)≤4*v := by omega

/-- Optimize the actual K4 matching at the two high path sites and
recouple the remaining path site as the root. The largest rim reaches
the high scale, even when the direct outgoing colour does not. -/
theorem three_path_op (u v w b : Int) (hr : u≤max b v) :
    5*u+3*v+w ≤
    3*(u+v)+w+max b u+max b v := by omega

/-- Six times the two-flag margin, with the true Hilbert-Schmidt rank
and the genuine output-colour width each counted exactly once.  The
four raw J powers required on this matched pair are already removed. -/
theorem paired_margin_exact (u v w h x z : Int) (hs : u+v+w=h+x+z) :
    6*(5*u+3*v+w)-3*(h+u+v+w)-7*(x+z)-24*h =
      20*(u-h)+8*v-4*w := by omega

/-- If h is not the unique largest path, the second path is at least h;
otherwise the larger extreme is no larger than the second path. -/
theorem paired_margin_decay (u v w h x z : Int)
    (h₁ : h≤u ∧ x≤u ∧ z≤u ∧ w≤v) (h₂ : max x z≤v ∨ h≤v) :
    2*(x+z) ≤ 4*max x z ∧
    4*max x z ≤ 20*(u-h)+8*v-4*w := by
  constructor
  · omega
  · rcases h₂ with a|a <;> omega

/-- The finite K allowance is an upper bound, not the sharp exponent:
120 for the actual flag flattenings, 24 for unmatched side tags, 30
for input, 24 for ordinary face weights, 12 for ordinary output ranges,
12 for bounded middle radial spin counts AND weights. -/
theorem restored_budget :
    24*5+24+30+24+12+12≤240 ∧
    12*4=48 ∧ 2*3=6 ∧ 3*7=3*(3+4) := by decide

#print axioms repeated_path_layout
#print axioms polygon_forces_large_rim
#print axioms matched_colour_interval
#print axioms three_path_op
#print axioms paired_margin_exact
#print axioms paired_margin_decay
#print axioms restored_budget
end LQG.SpinFoam.ArbitraryExtremeFiniteMatching
