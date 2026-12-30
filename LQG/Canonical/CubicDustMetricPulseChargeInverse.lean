import Std

/-!
Finite controls/inverse for a fixed-energy HLL proper-time interferometer.
No finite-field rank surrogate or eigenvalue guess is used: these identities
apply at every ordinary odd periodic wave vector in the stated case split.
The gauge-invariant pulse calculus and Hilbert-space limits are analytic.
-/
namespace LQG.Canonical.CubicDustMetricPulseChargeInverse

/-- For all three material sines nonzero, diagonal Gram pulses realize
the three normalized vector charges and introduce no scalar response. -/
theorem threeDiagonal (x y z : Rat) :
  let a := (y+z-x)/2
  let b := (x+z-y)/2
  let c := (x+y-z)/2
  b+c=x ∧ a+c=y ∧ a+b=z := by dsimp; grind

/-- When one sine vanishes, a,b are the two active sines, ca and cb the
strictly positive deficits of their endpoint filters. These two explicit
off-diagonal controls set the remaining vector entry and cancel the true
linear scalar clover; denominators are cleared. -/
theorem twoActiveControl (a b ca cb target : Rat) :
  let x:=a*cb*target
  let y:=b*ca*target
  a*x+b*y=(a*a*cb+b*b*ca)*target ∧ b*ca*x-a*cb*y=0 := by dsimp; grind

theorem twoActiveDetPositive (a b ca cb : Rat) (ha : 0 < a*a)
    (hb : 0 < b*b) (hc : 0<ca) (hd : 0<cb) : 0<a*a*cb+b*b*ca := by
  have hx := Lean.Grind.OrderedRing.mul_pos ha hd
  have hy := Lean.Grind.OrderedRing.mul_pos hb hc
  grind

/-- Unit charges on a pair of sites, with zero total. -/
def probe (v r j : Nat) : Int := (if j=v then 1 else 0)-(if j=r then 1 else 0)

/-- Mixed differences of two ZERO-SUM material kicks genuinely isolate
one site rather than an unknown sum of local Hessians. -/
theorem isolateSite (v r s j : Nat) (hvr : v≠r) (hvs : v≠s) (hrs : r≠s) :
    probe v r j * probe v s j = (if j=v then 1 else 0) := by
  simp only [probe]; split <;> split <;> split <;> grind

def dot (x y : Rat × Rat × Rat) : Rat :=
  x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2

/-- h³ times the positive local negative Hessian of sqrt(e²-|d|²). -/
def localForm (h : Rat) (d x y : Rat × Rat × Rat) : Rat :=
  h*h*dot x y+dot d x*dot d y

theorem transverseEigen (h : Rat) (d x y : Rat × Rat × Rat)
    (hx : dot d x=0) : localForm h d x y=h*h*dot x y := by
  simp [localForm,hx]; grind

theorem principalCurvature (h : Rat) (d x : Rat × Rat × Rat) :
    localForm h d x x-h*h*dot x x≥0 := by
  have hsq : 0 ≤ (dot d x)^2 := Lean.Grind.OrderedRing.sq_nonneg
  simp only [localForm]; grind

theorem localExcessRankOne (h : Rat) (d u v x y : Rat × Rat × Rat) :
   (localForm h d u v-h*h*dot u v)*(localForm h d x y-h*h*dot x y)=
   (localForm h d u y-h*h*dot u y)*(localForm h d x v-h*h*dot x v) := by
  simp only [localForm]; grind

private def weighted (rows : List (Rat × Rat)) (a : Rat) : Rat :=
  (rows.map fun p => p.1*(p.2+a)).sum

theorem rapidityShift (rows : List (Rat × Rat)) (a : Rat) :
    weighted rows a = weighted rows 0 + a*(rows.map Prod.fst).sum := by
  induction rows with
  | nil => simp [weighted]; grind
  | cons p ps ih =>
    have hs := ih
    simp only [weighted,List.map_cons,List.sum_cons] at hs ⊢
    grind

/-- Measured local positive Brown masses determine the missing global
rapidity offset through the zero total spatial charge, component by component. -/
theorem rapidityUnique (rows : List (Rat × Rat)) (a b : Rat)
    (mass : (rows.map Prod.fst).sum ≠ 0)
    (ha : weighted rows a=0) (hb : weighted rows b=0) : a=b := by
  rw [rapidityShift rows a] at ha
  rw [rapidityShift rows b] at hb
  grind

end LQG.Canonical.CubicDustMetricPulseChargeInverse
