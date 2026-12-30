import Std

/-! Finite original-operator certificate, not a surrogate scalar on the tube.
Each permutation below is evaluated on the genuine five half-spin magnetic
basis; powers are cached exact integer vectors and every one is checked.
The physical fourth-root interpolation and mass-density statement are analytic.
-/

namespace LQG.Canonical.CubicDustTubeClockActivation

private abbrev Vec := List Int
private def basis : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
private def atPair (v : Vec) (x y : Nat) : Int :=
  let i := min x y
  let j := max x y
  let k := i*(9-i)/2+(j-i-1)
  v[k]?.getD 0
private def trsp (a b i : Nat) : Nat := if i=a then b else if i=b then a else i

/-- Exchange physical spin factors a and b. A basis pair records the
two magnetic down-spins in the total-M=+1/2 subspace. -/
private def sw (a b : Nat) (v : Vec) : Vec :=
  basis.map (fun ij => atPair v (trsp a b ij.1) (trsp a b ij.2))
private def sub (v w : Vec) : Vec := List.zipWith (fun x y => x-y) v w
private def add (v w : Vec) : Vec := List.zipWith (fun x y => x+y) v w
private def smul (r : Int) (v : Vec) : Vec := v.map (fun x => r*x)

/-- The true triple grasp is i/4 times this difference of permutations. -/
private def grasp (a : Nat) (v : Vec) : Vec :=
  sub (sw a 2 (sw 2 3 v)) (sw 2 3 (sw a 2 v))
private def step (plus : Bool) (v : Vec) : Vec :=
  add (sub (grasp 0 v) (grasp 1 v)) (smul (if plus then 1 else -1) (grasp 4 v))

/-- Two epsilon singlets (0,2),(1,3) and auxiliary spin up, unnormalized. -/
private def row : Bool → Nat → Vec
  | _, 0 => [1,0,-1,0,-1,0,0,1,0,0]
  | true, 1 => [2,-3,2,-1,2,-5,1,2,-1,1]
  | true, 2 => [-12,-3,8,7,20,1,-9,-14,-3,5]
  | true, 3 => [-30,41,-30,19,-38,95,-27,-38,35,-27]
  | true, 4 => [204,57,-128,-133,-380,-19,195,266,57,-119]
  | true, 5 => [546,-731,546,-361,722,-1805,537,722,-713,537]
  | true, 6 => [-3804,-1083,2360,2527,7220,361,-3777,-5054,-1083,2333]
  | false, 1 => [2,-5,2,1,2,-3,-1,2,1,-1]
  | false, 2 => [-12,1,20,-9,8,-3,7,-14,5,-3]
  | false, 3 => [-30,95,-38,-27,-30,41,19,-38,-27,35]
  | false, 4 => [204,-19,-380,195,-128,57,-133,266,-119,57]
  | false, 5 => [546,-1805,722,537,546,-731,-361,722,537,-713]
  | false, 6 => [-3804,361,7220,-3777,2360,-1083,2527,-5054,2333,-1083]
  | _, _ => []

private def products (s : Bool) : Bool :=
  (List.range 6).all (fun k => decide (step s (row s k) = row s (k+1)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem allPhysicalProducts : products true && products false = true := by decide

/-- X=-A². X(X-3)(X-19) kills this input on BOTH shifted holonomies. -/
private def killed (s : Bool) : Vec :=
  add (row s 6) (add (smul 22 (row s 4)) (smul 57 (row s 2)))
theorem localSpectralSupports :
    killed true = List.replicate 10 0 ∧ killed false = List.replicate 10 0 := by decide

/-- Matrix entries that flip the auxiliary from up to down. -/
private def flip (v : Vec) : Vec := [3,6,8,9].map (fun k : Nat => v[k]?.getD 0)
theorem twoIndependentFlips :
    flip (sub (row true 2) (row false 2)) = [16,-16,-8,8] ∧
    flip (sub (row true 4) (row false 4)) = [-328,328,176,-176] := by decide

theorem fourthRootCannotCancel (a b : Rat)
    (h1 : 16*a-328*b=0) (h2 : -8*a+176*b=0) : a=0 ∧ b=0 := by grind
theorem nonzeroMinor : (16:Int)*176-(-8)*(-328)=192 := by decide

/-- Two distinct elementary square boundaries share ≤1 edge (n≥5).
Their parity XOR cannot be the single plaquette written by C_E. -/
theorem twoSquaresNotOne (common : Nat) (hc : common≤1) : 8-2*common≠4 := by omega

end LQG.Canonical.CubicDustTubeClockActivation
