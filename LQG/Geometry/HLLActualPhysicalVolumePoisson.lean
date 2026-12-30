import Lean

/-! Finite identities used to extract the actual volume-count characteristic
function. The central limit and finite-time identification use the analytic
source and Gaussian L² argument in the companion note. -/
namespace LQG.Geometry.HLLActualPhysicalVolumePoisson

/-- A local first source action can meet at most one of the D=16-volume
markers even with a conservative five-step collar around each one. -/
theorem noTwoMarkers (a b v : Int) (hab : a+16≤b)
    (ha : a-5≤v ∧ v≤a+5) : ¬(b-5≤v ∧ v≤b+5) := by omega

/-- Marking or not marking an internal same-Hermite pair gives the same
numerical contraction with opposite signs. This finite inclusion-exclusion
sum handles an arbitrary number of such internal pairs. -/
def cancelInternal : Nat → Int → Int
  | 0, x => x
  | k+1, x => cancelInternal k x + cancelInternal k (-x)

theorem zeroWithInternal (k : Nat) : ∀ x : Int, cancelInternal (k+1) x=0 := by
  induction k with
  | zero => intro x; change x + -x = 0; omega
  | succ k ih =>
    intro x
    change cancelInternal (k+1) x + cancelInternal (k+1) (-x) = 0
    simp only [ih,Int.add_zero]

def ifac : Nat→Int | 0 => 1 | k+1 => ((k:Int)+1)*ifac k

/-- Each endpoint in the first family must be paired with a distinct
endpoint of the second at ordered covariance c. -/
def cross (c : Int) : Nat→Nat→Int
  | 0,0 => 1
  | 0,_+1 => 0
  | _+1,0 => 0
  | p+1,q+1 => ((q:Int)+1)*c*cross c p q

theorem hermiteCrossPolynomial (c : Int) (p q : Nat) :
    cross c p q = if p=q then ifac p*c^p else 0 := by
  induction p generalizing q with
  | zero => cases q <;> simp [cross,ifac]
  | succ p ih =>
    cases q with
    | zero => simp [cross]
    | succ q =>
      by_cases h : p=q
      · subst q
        simp [cross,ifac,ih,Int.pow_succ]
        <;> grind
      · simp [cross,ih,h]

/-- Isolate the exact contribution of the one occupied marker. The general
identity is polynomial in all weights and phase variables and therefore
also applies separately to the real and imaginary characteristic data. -/
def bare : List (Int×Int)→Int | [] => 0 | (w,_)::xs => w+bare xs
def phased : List (Int×Int)→Int | [] => 0 | (w,f)::xs => w*f+phased xs
def phaseShift : List (Int×Int)→Int | [] => 0 | (w,f)::xs => w*(f-1)+phaseShift xs

theorem characteristicShift (vac : Int) (xs : List (Int×Int)) :
    (vac+phased xs) - (vac+bare xs) = phaseShift xs := by
  induction xs with
  | nil => simp [phased,bare,phaseShift]
  | cons h t ih =>
    rcases h with ⟨w,f⟩
    simp only [phased,bare,phaseShift]
    grind

theorem fixedSparseDensity : 16^3=4096 ∧ 4*1024=4096 := by decide

end LQG.Geometry.HLLActualPhysicalVolumePoisson
