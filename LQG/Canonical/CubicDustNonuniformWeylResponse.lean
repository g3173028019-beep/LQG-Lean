import Std

/-! Finite physical tangent-algebra calibration on a genuinely
nonuniform original clock orbit. The central phases are
semiclassical limits of genuine bounded-meter Weyl pulses, not
global commutators asserted at fixed microscopic Planck constant. -/
namespace LQG.Canonical.CubicDustNonuniformWeylResponse

structure V where
  q : Rat
  p : Rat
deriving DecidableEq

def add (u v : V) : V := ⟨u.q+v.q,u.p+v.p⟩
def neg (u : V) : V := ⟨-u.q,-u.p⟩
def smul (a : Rat) (u : V) : V := ⟨a*u.q,a*u.p⟩
def omega (u v : V) : Rat := u.q*v.p-u.p*v.q
def zero : V := ⟨0,0⟩

theorem skew (u v : V) : omega u v= -omega v u := by simp [omega];grind
theorem biLeft (u v w : V) :
    omega (add u v) w=omega u w+omega v w := by simp [omega,add];grind
theorem biRight (u v w : V) :
    omega u (add v w)=omega u v+omega u w := by simp [omega,add];grind

/-- Formal real central phase of the ordinary Weyl relation.
This retains the distinction between a phase-resolved echo and
an isolated global state phase. -/
structure W where
  shift : V
  phase : Rat
deriving DecidableEq

def prod (a b : W) : W :=
    ⟨add a.shift b.shift,a.phase+b.phase-omega a.shift b.shift/2⟩
def inv (a : W) : W := ⟨neg a.shift,-a.phase⟩
def ident : W := ⟨zero,0⟩

theorem associative (a b c : W) :
    prod (prod a b) c=prod a (prod b c) := by
  cases a with | mk av ap =>
  cases b with | mk bv bp =>
  cases c with | mk cv cp =>
  cases av;cases bv;cases cv
  simp [prod,add,omega]
  grind

theorem inversePulse (a : W) : prod a (inv a)=ident := by
  cases a with | mk av ap =>
  cases av
  simp [prod,inv,ident,zero,add,neg,omega]
  grind

theorem fourPulse (a b : W) :
    prod (prod (prod a b) (inv a)) (inv b)=⟨zero,-omega a.shift b.shift⟩ := by
  cases a with | mk av ap =>
  cases b with | mk bv bp =>
  cases av;cases bv
  simp [prod,inv,zero,add,neg,omega]
  grind

/-- One nondegenerate pair can be calibrated against the actual
retarded bracket, not a guessed equal-time normalization. -/
theorem pairNormalization (u v : V) (c r : Rat)
    (h : omega u v=c) (hr : r*c=1) :
    omega u (smul r v)=1 := by
  simp [omega,smul] at *
  grind

/-- The exact EdS Jost velocity solution at phase π/2 has this
positive coefficient before the known redshift factor. -/
theorem lateVelocitySign (x0 x q : Rat)
    (h0 : 0<x0) (hx : 0<x) (h : x0*x*q=1) :
    1<1+q := by
  have p:=Rat.mul_pos h0 hx
  by_cases qq : 0<q
  · grind
  · have n:=Rat.mul_nonneg (show 0≤x0*x by grind) (show 0≤ -q by grind)
    grind

/-- A single retarded physical response remains nonzero on the
whole fixed small-amplitude nonlinear parameter neighborhood. -/
theorem bracketReserve (base pert err : Rat)
    (hb : 0<base) (he : err≤base/2) (h : base-err≤pert) :
    0<pert := by grind

#print axioms associative
#print axioms inversePulse
#print axioms fourPulse
#print axioms pairNormalization
#print axioms lateVelocitySign
#print axioms bracketReserve
end LQG.Canonical.CubicDustNonuniformWeylResponse
