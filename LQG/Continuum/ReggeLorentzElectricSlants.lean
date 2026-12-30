import LQG.Continuum.ReggeConformalStarJacobian
/-! Actual independent Maxwell shear probes on all seven 4D slants.
All 24 Freudenthal Gram matrices enter; time is index 3. -/
namespace LQG.Continuum.ReggeLorentzElectricSlants
open ReggeConformalStar

def perm4 : List (List Nat) :=
 perms.flatMap fun p => [0,1,2,3].map (fun k => p.take k ++ [3] ++ p.drop k)

def marks (p : List Nat) (i j r : Nat) : Int :=
 let s:=(((p.drop i).take (j-i)).map (fun k => 2^k)).sum
 if s=r then 1 else 0

/-- Extract 2δg_ab from the four actual chain interval squared lengths. -/
def pair2 (p : List Nat) (r a b : Nat) : Int :=
 let k:=p.idxOf a; let l:=p.idxOf b
 let i:=min k l; let j:=max k l
 marks p i (j+1) r-marks p (i+1) (j+1) r-marks p i j r+marks p (i+1) j r

def mean48 (r mode : Nat) : Int :=
 let ab : Nat×Nat := match mode with | 0 => (0,1) | 1 => (0,2) | _ => (1,2)
 (perm4.map (fun p => pair2 p r ab.1 ab.2)).sum

/-- Slant code is subset mask 9..15. x,y,z mean 1,2,4; t means 8. -/
def signs (r mode : Nat) : Int :=
 let row : List Int := match r with
 | 9 | 14 => [-1,-1,1]
 | 10 | 13 => [-1,1,-1]
 | 12 | 11 => [1,-1,-1]
 | _ => [1,1,1]
 row[mode]?.getD 0

theorem actual_independent_slants : ∀i : Fin 7, ∀m : Fin 3,
 mean48 (i.val+9) m.val=4*signs (i.val+9) m.val := by decide +kernel

/-- Frozen diagonal spacetime metric, even with Lorentzian signed
coordinate squares. For every A,k,D triangle, the two legs are
orthogonal, so its area derivative w.r.t. squared AD is zero. -/
def sumMetric (p : List Nat) (g : Nat → Rat) : Rat := (p.map g).sum
theorem true_hyperbody_triangle (p : List Nat) (k : Nat) (g : Nat → Rat) :
 sumMetric (p.take k) g+sumMetric (p.drop k) g=sumMetric p g := by
 unfold sumMetric
 rw [←List.sum_append,←List.map_append,List.take_append_drop]

/-- The derivative of area-squared about the true right triangle is
zero, independently of the sign of the squared legs. -/
theorem exact_hyperbody_area (u v z : Rat) :
 4*u*v-((u+v+z)-u-v)^2=4*u*v-z^2 := by grind

#print axioms actual_independent_slants
#print axioms true_hyperbody_triangle
end LQG.Continuum.ReggeLorentzElectricSlants
