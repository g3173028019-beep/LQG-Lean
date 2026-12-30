import Std.Tactic

/-! Exact finite spectral sign-twirl and all-list second/fourth
moments for real private AL-edge readouts, with no independence
assumed of the absolute values or the underlying matter modes. -/
namespace LQG.Kinematics.KS.ALDetectorTwirl
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Sum over every independent sign of the shift, unnormalized. -/
def twirl (f : R → R) : List R → R → R
  | [], z => f z
  | a::xs,z => twirl f xs (z+a)+twirl f xs (z-a)

def mass : List R → R
  | [] => 1
  | _::xs => 2*mass xs
def qsum : List R → R
  | [] => 0
  | a::xs => a^2+qsum xs
def fsum : List R → R
  | [] => 0
  | a::xs => a^4+fsum xs

theorem second_all (xs : List R) (z : R) :
    twirl (fun w => w^2) xs z=mass xs*(z^2+qsum xs) := by
  induction xs generalizing z with
  | nil => simp [twirl,mass,qsum] <;> grind
  | cons a xs ih =>
    simp only [twirl,mass,qsum,ih]
    grind

theorem fourth_all (xs : List R) (z : R) :
    twirl (fun w => w^4) xs z=
      mass xs*(z^4+6*z^2*qsum xs+3*(qsum xs)^2-2*fsum xs) := by
  induction xs generalizing z with
  | nil => simp [twirl,mass,qsum,fsum] <;> grind
  | cons a xs ih =>
    simp only [twirl,mass,qsum,fsum,ih]
    grind

/-- Choose per-edge factors (e^(s b),e^(−s b)) for the moment
generating function, or (e^(it b),e^(−it b)) for the characteristic
function. No transcendental library is needed for the factorization. -/
def pick : List (R × R) → R → R
  | [], z => z
  | (a,b)::xs,z => pick xs (z*a)+pick xs (z*b)
def fac : List (R × R) → R
  | [] => 1
  | (a,b)::xs => (a+b)*fac xs

theorem twirl_product (xs : List (R × R)) (z : R) : pick xs z=z*fac xs := by
  induction xs generalizing z with
  | nil => simp [pick,fac] <;> grind
  | cons p xs ih =>
    cases p with
    | mk a b =>
      simp only [pick,fac,ih]
      grind

theorem private_parity (q q' : R) (same : q'=q) (odd : q'= -q) : 2*q=0 := by grind

end LQG.Kinematics.KS.ALDetectorTwirl
