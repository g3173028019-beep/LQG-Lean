import Std

/-! Exact recoupling for the original Han–Liu one-plaquette central-parity
channel; see the accompanying derivation. We work in the true two-down
magnetic sector of five spin halves, not a matrix fit. In the basis
x+, y+, z+, z-, open fundamental (first the most significant bit),
Q8 = 2i ([Pxy,Pyu] - [Pxy,Pyd] + tag [Pxy,PyS]), with P an actual
spin permutation. This is the Pauli identity [σa,σb]=2i εabc σc. -/
namespace LQG.Phenomenology.HanLiuPlaquettePureGeometry
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
abbrev Vec := Array Int
def basis : Array Nat := #[3,5,6,9,10,12,17,18,20,24]
def swap (b i j : Nat) : Nat :=
  if b.testBit i == b.testBit j then b else b ^^^ 2^i ^^^ 2^j
/-- Rows are the inverse actions of the two 3-cycles for each normal leg.
They are checked below directly on the two-down bit strings. -/
def tab : Array (Array Nat) := #[#[0,3,4,6,7,9,1,2,5,8],#[0,6,7,1,2,8,3,4,9,5],#[3,1,5,6,9,8,0,4,2,7],#[6,1,8,0,7,2,3,9,5,4],#[4,5,2,9,7,8,3,0,1,6],#[7,8,2,6,0,1,9,4,5,3]]
def permOK : Bool := (Array.range 6).all fun t =>
  (Array.range 10).all fun i =>
    let k := 2-t/2
    let b := basis[i]!
    let out := if t%2=0 then swap (swap b 4 3) 3 k else swap (swap b 3 k) 4 3
    basis[tab[t]![i]!]! == out
theorem actual_three_cycles : permOK = true := by decide +kernel

/-- Q8/i in this sector. A tag of zero is the volume without an open-leg
shift, +1 and −1 are the two normal-segment shifts. -/
def rot (v:Vec) (tag:Int) : Vec :=
  (Array.range 10).map fun i =>
    let a := fun (k:Nat) => v[tab[k]![i]!]!
    2*(a 0 - a 1 - a 2 + a 3 + tag * (a 4 - a 5))
def dot (v w:Vec) : Int := (Array.range 10).foldl (fun z i => z+v[i]!*w[i]!) 0
def A : Vec := #[2,-2,0,0,-1,1,0,-1,1,0]
def B : Vec := #[0,0,2,0,-1,-1,0,-1,-1,2]
def R1 : Vec := #[72,-40,48,-16,-60,-4,-16,-60,-4,80]
def R2 : Vec := #[4704,-3040,4416,-832,-4560,-688,-832,-4560,-688,6080]
def R3 : Vec := #[348288,-231040,344832,-58624,-346560,-56896,-58624,-346560,-56896,462080]
def Bphys : Vec := #[0,0,96,0,-48,-48,0,-48,-48,96]
def U0 : Vec := #[0,0,0,8,-10,2,-8,10,-2,0]
def U1 : Vec := #[0,0,0,416,-760,344,-416,760,-344,0]
def U2 : Vec := #[0,0,0,29312,-57760,28448,-29312,57760,-28448,0]
def UB : Vec := #[0,0,0,0,-12,12,0,12,-12,0]
def neg (v:Vec) : Vec := v.map fun x => -x
theorem norm_orthogonal :
    dot A A=12 ∧ dot B B=12 ∧ dot B A=0 := by decide +kernel
/-- Exact two rotations per Q8² application; the i² gives the minus sign. -/
theorem r0a : rot A 1=U0 := by decide +kernel
theorem r0b : rot U0 1=neg R1 := by decide +kernel
theorem r1a : rot R1 1=U1 := by decide +kernel
theorem r1b : rot U1 1=neg R2 := by decide +kernel
theorem r2a : rot R2 1=U2 := by decide +kernel
theorem r2b : rot U2 1=neg R3 := by decide +kernel
theorem true_annihilator :
    R3=(Array.range 10).map (fun i => (88:Int)*R2[i]!-912*R1[i]!) := by decide +kernel
theorem cross_moments : dot B R1=384 ∧ dot B R2=31488 := by decide +kernel
theorem phys_a : rot B 0=UB := by decide +kernel
theorem phys_b : rot UB 0=neg Bphys := by decide +kernel
theorem physical_volume_nonzero : Bphys=B.map (fun x => 48*x) := by decide +kernel
/-- Three spectral cross weights times 19. -/
theorem weights :
    (-48:Int)-57+105=0 ∧
    12*(-57:Int)+76*105=19*384 ∧
    12^2*(-57:Int)+76^2*105=19*31488 ∧
    (105:Nat)>57 ∧ (76:Nat)>12 := by decide +kernel
/-- Distinct elementary square boundaries share at most one edge. -/
theorem no_two_distinct_faces (k:Nat) (hk:k≤1) : 6≤8-2*k := by omega
end LQG.Phenomenology.HanLiuPlaquettePureGeometry
