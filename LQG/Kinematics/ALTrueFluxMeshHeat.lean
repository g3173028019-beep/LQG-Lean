import Std.Tactic
/-! Coherent SU(2) flux kicks at fresh real punctures.  The actual
magnetic weights at every spin control the heat limit, its finite
quartic error, and a two-spin test separating every sufficiently
small nonzero finite kick from true heat. -/
namespace LQG.Kinematics.TrueFluxMesh
open Lean.Grind
def weights : Nat → List Int
 | 0=>[0]
 | 1=>[1,-1]
 | n+2=>((n:Int)+2)::(-((n:Int)+2))::weights n
def moment (p:Nat) : List Int → Int
 | [] => 0
 | x::xs => x^p+moment p xs
theorem casimir_two : ∀ n:Nat,3*moment 2 (weights n) =
             ((n:Int)+1)*(n:Int)*((n:Int)+2)
 | 0=>by decide
 | 1=>by decide
 | n+2=>by
   have h:=casimir_two n
   simp only [weights,moment,Int.natCast_add,Int.cast_ofNat_Int]
   grind
theorem casimir_four : ∀ n:Nat,15*moment 4 (weights n) =
             ((n:Int)+1)*(n:Int)*((n:Int)+2)*(3*(n:Int)*((n:Int)+2)-4)
 | 0=>by decide
 | 1=>by decide
 | n+2=>by
   have h:=casimir_four n
   simp only [weights,moment,Int.natCast_add,Int.cast_ofNat_Int]
   grind
variable {R:Type}[CommRing R]
/-- x=cos²(β), where β is the fundamental eigenangle of the actual
kick. For true heat the cube of the spin-one attenuation equals the
eighth power of the fundamental attenuation. Here their difference
instead has a strict quadratic node only at zero squared chord. -/
theorem finite_heat_defect (x:R):
 27*x^4-(4*x-1)^3=(1-x)^2*(27*x^2-10*x+1):=by grind
theorem positive_factor (x:R):
 27*(27*x^2-10*x+1)=(27*x-5)^2+2:=by grind
#print axioms casimir_two
#print axioms casimir_four
#print axioms finite_heat_defect
end LQG.Kinematics.TrueFluxMesh

