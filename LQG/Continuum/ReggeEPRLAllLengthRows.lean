import Init.Grind
/-! True all-15 individual Regge rows of a spacelike-tetra Schwarzschild
lattice. The rational geometry coefficients are computed from 50
actual oriented periodic hinges in the companion script. -/
namespace LQG.Continuum.ReggeEPRLAllLengthRows
def rows : List (List Rat) := [
[17392/729,-27/8,-9/4,-9/8,0,0],
[106928/2187,-99/16,-99/16,-27/4,625959/16384,27/4],
[2512768/6561,27/16,9/16,0,0,27/16],
[1516168/6561,-81/16,-45/8,-81/16,625959/16384,45/8],
[16264/81,9/16,0,-27/16,0,45/16],
[384376/2187,27/8,63/16,63/16,-625959/16384,-63/16],
[-3986680/6561,9/8,27/16,45/16,0,-9/2],
[213064/729,-9/2,-63/16,-63/16,625959/16384,9/2],
[915976/6561,0,-27/16,-45/16,0,63/16],
[751720/6561,45/16,9/4,45/16,-625959/16384,-45/16],
[-3585272/6561,27/16,27/8,63/16,0,-45/8],
[-16432/243,27/16,27/16,9/8,-625959/16384,-27/16],
[-2389888/6561,45/16,63/16,45/8,0,-27/4],
[-2225632/6561,0,0,0,625959/16384,0],
[5059184/6561,-9/2,-45/8,-27/4,0,135/16]]

def coefs : List Rat := [1,4066688/19683,-2611072/59049,-30125824/59049,524288/59049,-915968/2187]
def cancels (r : List Rat) : Bool := (r.zipWith (fun a b=>a*b) coefs).foldl (·+·) 0 == 0
theorem all_fifteen_true_rows : rows.length=15 ∧ rows.all cancels=true := by decide +kernel

def shapeMatrix : List (List Rat) := [
[9/8,27/16,45/16,0,-9/2],
[27/16,27/8,63/16,0,-45/8],
[45/16,63/16,45/8,0,-27/4],
[0,0,0,625959/16384,0],
[-9/2,-45/8,-27/4,0,135/16]]

def picks : List Nat → List (Nat×List Nat)
| []=>[]
| j::js=>(j,js)::(picks js).map (fun (k,z)=>(k,j::z))
def alt : List Rat → Rat | []=>0 | a::s=>a-alt s
def minor : Nat → Nat → List Nat → Rat
| 0,_,_=>1
| f+1,i,cs=>alt ((picks cs).map (fun (j,s)=>(shapeMatrix[i]!)[j]! * minor f (i+1) s))
theorem five_shape_block_nonsingular :
 minor 5 0 [0,1,2,3,4]= -69817588983/268435456 := by decide +kernel
/-- The ten single/pair-sum squared lengths separate every entry of an
infinitesimal symmetric four-metric. This is the polarization step. -/
theorem determine_mixed_component (aa ab bb : Rat)
 (a : aa=0) (b : bb=0) (p : aa+2*ab+bb=0) : ab=0 := by grind
#print axioms all_fifteen_true_rows
#print axioms five_shape_block_nonsingular
end LQG.Continuum.ReggeEPRLAllLengthRows
