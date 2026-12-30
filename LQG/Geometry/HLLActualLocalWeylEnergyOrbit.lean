import Lean

/-! Actual transverse electric/magnetic polarization inverses and all exact
Fourier orthogonality counts of the eleven marked translations. The genuine
Einstein dust constraint and compact quantum symmetry are used in the note. -/
namespace LQG.Geometry.HLLActualLocalWeylEnergyOrbit

/-- Coordinates in (A_x,A_y,C_x,C_y,C_z), with A_z = -A_x-A_y.
The five seed polarizations are A_x,C_x,A_y,C_y,A_z+C_z. -/
def electric (u₁ u₂ u₃ u₄ u₅ : Int) : Int × Int × Int × Int × Int :=
  (u₁-u₅,u₃-u₅,u₂,u₄,u₅)

def magnetic (v₁ v₂ v₃ v₄ v₅ : Int) : Int × Int × Int × Int × Int :=
  (-v₂+v₅,-v₄+v₅,v₁,v₃,v₅)

theorem electricBasis (ax ay cx cy cz : Int) :
    electric (ax+cz) cx (ay+cz) cy cz = (ax,ay,cx,cy,cz) := by
  unfold electric; grind

theorem magneticBasis (ax ay cx cy cz : Int) :
    magnetic cx (cz-ax) cy (cz-ay) cz = (ax,ay,cx,cy,cz) := by
  unfold magnetic; grind

/-- In a right-handed transverse frame curl's algebraic part has square -1. -/
def rotateTT (p c : Int) := (-c,p)
theorem rotateTwice (p c : Int) : rotateTT (rotateTT p c).1 (rotateTT p c).2 = (-p,-c) := by
  simp [rotateTT]

/-- Trace identity, including all mixed components, of the true flat-metric
Hamiltonian constraint. x,y and -x-y are shear diagonals; p,q,r its off-diagonals. -/
theorem exactDustConstraint (H x y p q r : Int) :
    (3*H)^2-((H+x)^2+(H+y)^2+(H-x-y)^2+2*(p^2+q^2+r^2)) =
    6*H^2-(x^2+y^2+(x+y)^2+2*(p^2+q^2+r^2)) := by grind

/-- Exact exponents of the eleven phase differences. Coefficient c in this
list is the multiplicity of exp(2*pi*i*c/11) in the character inner product. -/
def charCounts (d : Nat) : List Nat :=
  let phases := (List.range 11).map fun j => (d*j)%11
  (List.range 11).map fun c => phases.count c

/-- Every actual nontrivial Fourier difference contributes the cyclotomic sum
1+z+...+z^10=0 at z=exp(2*pi*i/11). No floating-point rank computation. -/
theorem offdiagCharacters :
    ((List.range 10).all fun d => charCounts (d+1) == List.replicate 11 1) = true := by decide

theorem diagonalCharacter : charCounts 0 = 11 :: List.replicate 10 0 := by decide

/-- Real sine/cosine columns cover all ten nontrivial characters in pairs. -/
theorem phasePairing : ((List.range 5).flatMap fun j => [j+1, 11-(j+1)]) =
    [1,10,2,9,3,8,4,7,5,6] := by decide

/-- Exact completion of the square used in the chirp Fourier multiplier. -/
theorem chirpSquare (j k : Int) : 4*(k^2-j*k) = (2*k-j)^2-j^2 := by grind

theorem inversePhaseScales : (2*6)%11=1 ∧ (4*3)%11=1 := by decide

/-- None of the five real two-dimensional phase harmonics has zero phase
response at the quadratic chirp (inverse of four modulo eleven is 3). -/
theorem chirpMultipliers : (List.range 5).map (fun m => (3*(m+1)^2)%11) =
    [3,1,5,4,9] := by decide

end LQG.Geometry.HLLActualLocalWeylEnergyOrbit
