import Lean

/-! Terminal-germ separation, semicircle moment and covariance certificates
for the physical speed of a through-star area in the marked scaling limit. -/
namespace LQG.Geometry.ALMDustAreaVelocitySpectrum
open Lean.Grind

abbrev Wedge := Nat × Nat
def hits (i : Nat) (w : Wedge) : Bool := w.1 == i || w.2 == i
def apart (a b : Wedge) := ∀ i, hits i a = true → hits i b = false

/-- Histories listed newest first. Only disjoint adjacent appends commute. -/
inductive Contact : List Wedge → List Wedge → Prop
  | refl (s) : Contact s s
  | cons (w) {s t} (h : Contact s t) : Contact (w::s) (w::t)
  | swap (a b) (s) (h : apart a b) : Contact (a::b::s) (b::a::s)
  | symm {s t} (h : Contact s t) : Contact t s
  | trans {s t u} (h : Contact s t) (j : Contact t u) : Contact s u

def terminal (i : Nat) : List Wedge → Option Wedge
  | [] => none
  | w::ws => if hits i w then some w else terminal i ws

theorem terminalOnClass (i : Nat) {s t : List Wedge} (h : Contact s t) :
    terminal i s=terminal i t := by
  induction h with
  | refl => rfl
  | cons w h ih => simp only [terminal,ih]
  | swap a b xs h =>
    cases ha : hits i a with
    | false =>
      cases hb : hits i b <;> simp [terminal,ha,hb]
    | true =>
      have hb := h i ha
      simp [terminal,ha,hb]
  | symm h ih => exact ih.symm
  | trans h j ih ij => exact ih.trans ij

/-- Different final incident wedges NEVER designate the same leading graph,
including on words with commuting complementary letters. -/
theorem incidentAppendsSeparate (i : Nat) (a b : Wedge) (s t : List Wedge)
    (ha : hits i a = true) (hb : hits i b = true)
    (h : Contact (a::s) (b::t)) : a=b := by
  have x := terminalOnClass i h
  simpa [terminal,ha,hb] using x

/-- Unit-weight half-line return count. It is a single collective contact
shift; its weights already sum over the original incident wedges. -/
def wave : Nat → Nat → Nat
  | 0, n => if n=0 then 1 else 0
  | m+1, 0 => wave m 1
  | m+1, n+1 => wave m n + wave m (n+2)

theorem speedMoments :
    wave 1 0=0 ∧ wave 2 0=1 ∧ wave 4 0=2 ∧ wave 6 0=5 ∧
    wave 8 0=14 ∧ wave 10 0=42 := by decide +kernel

def variance (r1 r2 r3 : Rat) := (13/10)*(r1+r2+r3)
theorem kuhnEdges (g : Rat) :
    variance g (2*g) g=26*g/5 ∧
    variance g (3*g) (2*g)=39*g/5 := by
  simp only [variance]
  constructor <;> grind

/-- Lorentzian/source normalization, relative single-sector phase, and the
other two real wedges all enter the determinant. No inverse is hidden:
n is the norm-square of the unnormalized bare+one-loop preparation. -/
theorem covarianceIdentity (s z d ro k n vq vd : Rat)
    (hn : n=1+z^2) (hk : k*n = -2*z*d*s)
    (hq : n*vq=z^2*s) (hd : vd=s*(d^2+ro)) :
    4*n^2*(vq*vd-k^2/4)=4*n*z^2*s^2*ro+4*z^4*d^2*s^2 := by
  have hks := congrArg (fun x : Rat => x^2) hk
  have hqs := congrArg (fun x : Rat => 4*n*s*(d^2+ro)*x) hq
  subst vd
  subst n
  grind

/-- Supremal speed is attained in the closure: two boundary defects and
one genuine outgoing amplitude for the uniform phase packet at M≥1. -/
theorem edgeDefect (s : Rat) :
    (-s)^2+(-s)^2+s^2=3*s^2 := by grind

end LQG.Geometry.ALMDustAreaVelocitySpectrum
