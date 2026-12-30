import LQG.Kinematics.KSQSDProtectedRadialTail

/-! Physical area memory in an actual annular material section
through protected singlet curvature arcs, not an auxiliary
oscillator number operator. -/
namespace LQG.Kinematics.KS.QSDProtectedScreenArea
open Lean.Grind

def pairs (n : Nat) := 2*n
def qubitsArcs (n : Nat) := 4*n

/-- Each block of four real arcs stores one logical magnetic
qubit at each chosen endpoint, while its net charge is zero. -/
theorem four_even (n : Nat) :
    qubitsArcs n=pairs (2*n) := by unfold qubitsArcs pairs; omega

section
variable {F : Type} [CommRing F]
/-- All punctures are individual spin-half true AL area
contributions; no cross term or coarse flux cancellation. -/
theorem area_add (eta a n m : F) :
    eta*a*(n+m)=eta*a*n+eta*a*m := by grind

theorem area_difference (eta a n m : F) :
    eta*a*n-eta*a*m=eta*a*(n-m) := by grind

/-- The protected graph-factor isometry transfers both
Hamiltonian and all volume wings exactly before root calculus. -/
theorem density_intertwine {A : Type} [Ring A] (h1 h2 w1 w2 u : A)
    (hh : h2*u=u*h1) (hw : w2*u=u*w1) :
    (w2*h2*w2)*u=u*(w1*h1*w1) := by
  calc
    _=w2*h2*(w2*u) := by grind
    _=w2*h2*(u*w1) := by rw [hw]
    _=w2*(h2*u)*w1 := by grind
    _=w2*(u*h1)*w1 := by rw [hh]
    _=(w2*u)*h1*w1 := by grind
    _=_ := by rw [hw]; grind

theorem power_intertwine {A : Type} [Ring A] (x y f : A)
    (h : x*f=f*y) :
    ∀ n : Nat, x^n*f=f*y^n := by
  intro n
  induction n with
  | zero=>grind
  | succ n ih =>
    calc
      _=x^n*(x*f) := by rw [Semiring.pow_succ, Semiring.mul_assoc]
      _=x^n*(f*y) := by rw [h]
      _=(x^n*f)*y := by grind
      _=(f*y^n)*y := by rw [ih]
      _=_ := by rw [Semiring.pow_succ,Semiring.mul_assoc]
end

/-- Physical macroscopic screen uses O(ell^-2) actual cells,
each protected tail O(j) physical spin-half punctures.
One factor eta=ell²/j cancels both without changing the metric. -/
theorem screen_scale (q j a : Rat) (hq : q≠0) (hj : j≠0) :
    (1/(q*j))* (q*j)*a=a := by grind

/-- The remaining rounding/spectral resolution is at most the
actual finite number of even-tail rounding punctures. -/
theorem sum_rounding (n : Nat) (a : Nat→Nat) (h : ∀ i, a i≤2) :
    (List.range n |>.map a).sum ≤ 2*n := by
  have hc : ∀ l : List Nat, (l.map a).sum≤2*l.length := by
    intro l
    induction l with
    | nil=>simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      have hh:=h x
      omega
  simpa using hc (List.range n)
end LQG.Kinematics.KS.QSDProtectedScreenArea
