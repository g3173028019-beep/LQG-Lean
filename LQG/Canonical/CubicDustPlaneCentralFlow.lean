import Std

/-! Exact coefficient certificates for the nonlinear central Einstein–dust reduction.
The continuum existence argument and identification with proper-time
observables are in notes/canonical-dust-plane-central-flow.md. -/
namespace LQG.Canonical.CubicDustPlaneCentralFlow

abbrev Laurent := List (Int × Rat)
def coeff : Laurent → Int → Rat
  | [], _ => 0
  | t :: ts, n => (if t.1 = n then t.2 else 0) + coeff ts n
def eqC (p q : Laurent) : Bool :=
  (p ++ q).all fun t => decide (coeff p t.1 = coeff q t.1)
private theorem absent (p : Laurent) (n : Int)
    (ha : ∀ t ∈ p, t.1 ≠ n) : coeff p n = 0 := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    have hn : t.1 ≠ n := ha t (by simp)
    have hi : coeff ts n = 0 := ih (by intro u hu; exact ha u (by simp [hu]))
    simp [coeff,hn,hi] <;> grind
/-- Test all support indices, not samples of a Taylor series or
evaluations at a few rational values of the scale factor. -/
theorem eqC_sound {p q : Laurent} (h : eqC p q = true) (n : Int) :
    coeff p n = coeff q n := by
  by_cases hb : ∃ t ∈ p ++ q, t.1 = n
  · obtain ⟨t,ht,rt⟩ := hb
    have hh : ∀ t ∈ p ++ q, coeff p t.1 = coeff q t.1 := by simpa only [eqC,List.all_eq_true,decide_eq_true_eq] using h
    simpa [rt] using hh t ht
  · have hp : ∀ t ∈ p, t.1 ≠ n := by
      intro t ht he; exact hb ⟨t, by simp [ht], he⟩
    have hq : ∀ t ∈ q, t.1 ≠ n := by
      intro t ht he; exact hb ⟨t, by simp [ht], he⟩
    rw [absent _ _ hp, absent _ _ hq]

def times (c : Rat) (p : Laurent) : Laurent := p.map fun t => (t.1,c*t.2)
def shift (e : Int) (p : Laurent) : Laurent := p.map fun t => (t.1+e,t.2)
def prod (p q : Laurent) : Laurent :=
  p.flatMap fun a => q.map fun b => (a.1+b.1,a.2*b.2)
def dx (p : Laurent) : Laurent := p.map fun t => (t.1-1,(t.1:Rat)*t.2)
def dD (p : Laurent) : Laurent := times (1/2) (shift (-1) (dx p))
def atOne (p : Laurent) : Rat := (p.map Prod.snd).foldr (·+·) 0

/-- x=√D. Brown radial modulation A_B/D=1+alpha*b1. -/
def b1 : Laurent := [(2,4/15),(-3,-4/15)]
/-- Gaussian y=A_G/D and Z=W_r/b² at first two gradient orders. -/
def y1 : Laurent := b1 ++ [(-1,4/3),(0,-4/3)]
def z1 : Laurent := [(0,2/3),(-3,-2/3)]
def y2 : Laurent := [(2,-8/45),(1,16/15),(0,-8/3),(-1,32/9),
                     (-2,-8/3),(-3,16/15),(-4,-8/45)]
def z2 : Laurent := [(0,-4/9),(-1,16/15),(-3,-16/9),(-4,4/3),(-6,-8/45)]
def k0 : Laurent := [(0,2),(-1,-2)]
def k1 : Laurent := [(1,-16/15),(0,4),(-1,-16/3),(-2,8/3),(-4,-4/15)]
def operator (y : Laurent) := dD (shift 5 (dD y))

/-- First and second variations of (D^(5/2)y')'=D^(3/2)Z,
Z'=alpha*D^(-5/2)y^(-2), with common exact initial data. -/
theorem variations :
    eqC (operator y1) (shift 3 z1) = true ∧
    eqC (dD z1) [(-5,1)] = true ∧
    eqC (operator y2) (shift 3 z2) = true ∧
    eqC (dD z2) (times (-2) (shift (-5) y1)) = true ∧
    atOne y1=0 ∧ atOne (dD y1)=0 ∧ atOne z1=0 ∧
    atOne y2=0 ∧ atOne (dD y2)=0 ∧ atOne z2=0 := by decide +kernel

theorem normalMassIntegral :
    eqC (dD k0) [(-3,1)] = true ∧
    eqC (dD k1) (times (-2) (shift (-3) y1)) = true ∧
    atOne k0=0 ∧ atOne k1=0 := by decide +kernel

/-- Brown solution checks the EXACT central energy variation. After
division by b*s it obeys d_D A + A/(2D)=3/2+(s/b)D.
The polynomial coefficient below multiplies s/b, not alpha. -/
def radial : Laurent := [(4,2/5),(-1,-2/5)]
theorem brownExact :
    eqC ((dD radial) ++ times (1/2) (shift (-2) radial)) [(2,1)]=true ∧
    atOne radial=0 ∧ eqC (times (2/3) (shift (-2) radial)) b1=true := by decide +kernel

def diff2 : Laurent :=
  prod b1 b1 ++ times (-1) (prod y1 y1) ++ y2 ++
    times (-2/3) (prod k0 y1) ++ times (2/3) k1
def factored : Laurent :=
  times (8/45) (shift (-3) (prod (prod [(1,1),(0,-1)] [(1,1),(0,-1)])
    [(3,1),(2,2),(1,3),(0,4)]))
/-- The invariant scalar has NO first-order difference at any epoch.
At second order x³G=(8/45)(x-1)²(x³+2x²+3x+4). -/
theorem scalarSeparation :
    eqC b1 (y1 ++ times (2/3) k0)=true ∧
    eqC diff2 factored=true ∧
    eqC factored [(2,8/45),(-2,-8/9),(-3,32/45)]=true := by decide +kernel
end LQG.Canonical.CubicDustPlaneCentralFlow
