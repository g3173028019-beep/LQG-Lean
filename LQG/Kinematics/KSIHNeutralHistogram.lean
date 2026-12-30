import Std.Tactic

/-! Exact compact U(1) half-network histograms and nonasymptotic
neutral-sector dimension bounds at every cutoff and even puncture count. -/
namespace LQG.Kinematics.KS.IHNeutralHistogram
open Lean.Grind

def addP : List Nat → List Nat → List Nat
  | [], ys => ys
  | a::xs, [] => a::xs
  | a::xs, b::ys => (a+b)::addP xs ys

def coeff : List Nat → Nat → Nat
  | [], _ => 0
  | a::_, 0 => a
  | _::xs, i+1 => coeff xs i

def mass : List Nat → Nat
  | [] => 0
  | a::xs => a + mass xs

def sqmass : List Nat → Nat
  | [] => 0
  | a::xs => a*a + sqmass xs

theorem coeff_add (xs ys : List Nat) (i : Nat) :
    coeff (addP xs ys) i=coeff xs i+coeff ys i := by
  induction xs generalizing ys i with
  | nil => simp [addP,coeff]
  | cons a xs ih =>
    cases ys with
    | nil => simp [addP,coeff]
    | cons b ys => cases i <;> simp [addP,coeff,ih]

theorem mass_add (xs ys : List Nat) :
    mass (addP xs ys)=mass xs+mass ys := by
  induction xs generalizing ys with
  | nil => simp [addP,mass]
  | cons a xs ih =>
    cases ys with
    | nil => simp [addP,mass]
    | cons b ys => simp only [addP,mass,ih]; omega

theorem len_add (xs ys : List Nat) :
    (addP xs ys).length=max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [addP]
  | cons a xs ih =>
    cases ys with
    | nil => simp [addP]
    | cons b ys =>
      simp only [addP,List.length_cons,ih]
      omega

/-- Multiplication by 1+X+...+X^w, adding one allowed integer flux. -/
def step : Nat → List Nat → List Nat
  | 0, xs => xs
  | w+1, xs => addP xs (0::step w xs)

theorem coeff_step (w i : Nat) (xs : List Nat) :
    coeff (step (w+1) xs) (i+1)=coeff xs (i+1)+coeff (step w xs) i := by
  simp only [step,coeff_add,coeff]

theorem mass_step (w : Nat) (xs : List Nat) :
    mass (step w xs)=(w+1)*mass xs := by
  induction w with
  | zero => simp [step]
  | succ w ih => simp only [step,mass_add,mass,Nat.zero_add,ih]; grind

theorem len_step (w : Nat) (xs : List Nat) :
    (step w xs).length=xs.length+w := by
  induction w with
  | zero => simp [step]
  | succ w ih =>
    simp only [step,len_add,List.length_cons,ih]
    rw [Nat.max_eq_right (by omega)]
    omega

def histogram (w : Nat) : Nat → List Nat
  | 0 => [1]
  | p+1 => step w (histogram w p)

theorem hist_mass (w p : Nat) : mass (histogram w p)=(w+1)^p := by
  induction p with
  | zero => simp [histogram,mass]
  | succ p ih =>
    rw [histogram,mass_step,ih,Nat.pow_succ]
    exact Nat.mul_comm _ _

theorem hist_len (w p : Nat) : (histogram w p).length=w*p+1 := by
  induction p with
  | zero => simp [histogram]
  | succ p ih => rw [histogram,len_step,ih]; grind

private theorem twice_prod (a b : Nat) : 2*a*b ≤ a*a+b*b := by
  by_cases h : a≤b
  · have e : a*a+(a+(b-a))*(a+(b-a)) =
        2*a*(a+(b-a))+(b-a)*(b-a) := by grind
    rw [show a+(b-a)=b by omega] at e
    omega
  · have e : (b+(a-b))*(b+(a-b))+b*b =
        2*(b+(a-b))*b+(a-b)*(a-b) := by grind
    rw [show b+(a-b)=a by omega] at e
    omega

private theorem sum_cross (a : Nat) (xs : List Nat) :
    2*a*mass xs ≤ xs.length*(a*a)+sqmass xs := by
  induction xs with
  | nil => simp [mass,sqmass]
  | cons b xs ih =>
    have h := twice_prod a b
    simp only [mass,sqmass,List.length_cons]
    calc
      _ = 2*a*b + 2*a*mass xs := by grind
      _ ≤ (a*a+b*b)+(xs.length*(a*a)+sqmass xs) := by omega
      _ = _ := by grind

theorem cauchy (xs : List Nat) :
    mass xs*mass xs ≤ xs.length*sqmass xs := by
  induction xs with
  | nil => simp [mass,sqmass]
  | cons a xs ih =>
    have h := sum_cross a xs
    simp only [mass,sqmass,List.length_cons]
    calc
      _ = a*a+2*a*mass xs+mass xs*mass xs := by grind
      _ ≤ a*a+(xs.length*(a*a)+sqmass xs)+xs.length*sqmass xs := by omega
      _ = _ := by grind

theorem diagonal_upper (xs : List Nat) :
    sqmass xs ≤ mass xs*mass xs := by
  induction xs with
  | nil => simp [mass,sqmass]
  | cons a xs ih =>
    simp only [mass,sqmass]
    calc
      _ ≤ a*a+mass xs*mass xs := by omega
      _ ≤ a*a+2*a*mass xs+mass xs*mass xs := by omega
      _ = _ := by grind

/-- Orient the first half outward, the second inward. Equal half
labels are precisely zero physical total; orientation reversal is
a bijection of the symmetric integer charge alphabet. -/
def balanced (m r : Nat) := sqmass (histogram (2*m) r)

theorem exact_neutral_bounds (m r : Nat) :
    ((2*m+1)^r)*((2*m+1)^r) ≤ (2*m*r+1)*balanced m r ∧
    balanced m r ≤ ((2*m+1)^r)*((2*m+1)^r) := by
  constructor
  · simpa only [balanced,hist_mass,hist_len] using cauchy (histogram (2*m) r)
  · simpa only [balanced,hist_mass] using diagonal_upper (histogram (2*m) r)

theorem four_puncture_cutoff_two : balanced 2 2=85 := by decide
end LQG.Kinematics.KS.IHNeutralHistogram
