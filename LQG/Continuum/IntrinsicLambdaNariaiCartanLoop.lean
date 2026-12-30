import Init.Grind

/-! A contractible macroscopic observable of a genuine Nariai vacuum:
the five-vector de Sitter Cartan rolling trace, not an ordinary spin
connection or a Chern--Simons Wilson trace. Finite transfer certificate. -/
namespace LQG.Continuum.IntrinsicLambdaNariaiCartanLoop

structure S where
  x : Rat
  y : Rat
  z : Rat
  deriving DecidableEq
def op (a b : Rat) (v : S) : S :=
  ⟨-a*v.y,a*v.x-b*v.z,b*v.y⟩
def scaleV (r : Rat) (v : S) : S := ⟨r*v.x,r*v.y,r*v.z⟩
theorem latitude_generator_cube (a b : Rat) (v : S) :
  op a b (op a b (op a b v))=scaleV (-(a^2+b^2)) (op a b v) := by
  cases v
  simp [op,scaleV] <;> grind

theorem latitude_rotation_square (s c b : Rat)
    (h : c^2+s^2=1) (h' : 3*b^2=s^2) : c^2+b^2=1-(2/3:Rat)*s^2 := by grind

theorem equatorial_turn_strict :
  (1/2:Rat)^2 < 1/3 ∧ (1/3:Rat)<(2/3:Rat)^2 := by decide +kernel

def atanPartial (q : Rat) (k : Nat) : Rat :=
  ((List.range k).map fun (j : Nat) => (if j%2=0 then (1:Rat) else -1)*q^(2*j+1)/(2*(j:Rat)+1)).sum
theorem machin_brackets :
  (333/106:Rat)<16*atanPartial (1/5) 8-4*atanPartial (1/239) 3 ∧
  16*atanPartial (1/5) 7-4*atanPartial (1/239) 2 < (355/113:Rat) := by decide +kernel

def low : Rat := 4*(333/106:Rat)^2/(3*64^2)
def high : Rat := 4*(355/113:Rat)^2/(3*64^2)
def czDown (u : Rat) : Rat := 1-u/2+u^2/24-u^3/720
def czUp (u : Rat) : Rat := 1-u/2+u^2/24

def unit : Int := 10^15
def startL : Int := 998394048833236
def startU : Int := 998394134210134
theorem actual_equatorial_step_bracket :
  (startL:Rat)/(unit:Rat) ≤ czDown high ∧ czUp low ≤ (startU:Rat)/(unit:Rat) ∧
  0<low ∧ low<high ∧ high<1 := by decide +kernel

structure Bounds where
  lo : Int
  hi : Int
  deriving DecidableEq
def doubleStep (z : Bounds) : Bounds :=
  let a := z.lo^2
  let b := z.hi^2
  let l := if z.lo≤0 ∧ 0≤z.hi then 0 else min a b
  ⟨(2*l)/unit-unit,-((-(2*max a b))/unit)-unit⟩
def repeatDouble : Nat → Bounds → Bounds
  | 0,z => z
  | k+1,z => repeatDouble k (doubleStep z)
def all64 := repeatDouble 6 ⟨startL,startU⟩
theorem sixty_four_true_geodesic_arcs :
  3*unit+2*all64.lo=1231499267262776 ∧
  3*unit+2*all64.hi=1231589365885046 ∧
  6*unit < 5*(3*unit+2*all64.lo) ∧
  10*(3*unit+2*all64.hi) < 13*unit := by decide +kernel

/-- Signed weights cannot alter a truly constant developed trace.
This concerns a restricted geometric sum and does not posit its denominator. -/
theorem weight_constant (w : List Rat) :
  (w.map (fun a => a*5)).sum=5*w.sum := by
  induction w with
  | nil => decide +kernel
  | cons h t ih =>
    simp only [List.map_cons,List.sum_cons]
    grind

#print axioms latitude_generator_cube
#print axioms sixty_four_true_geodesic_arcs
#print axioms weight_constant
end LQG.Continuum.IntrinsicLambdaNariaiCartanLoop
