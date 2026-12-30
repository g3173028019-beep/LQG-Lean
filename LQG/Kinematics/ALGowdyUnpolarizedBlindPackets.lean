import Std.Tactic

/-! Exact unpolarized Gowdy blind spot of two primitive Killing lengths.
Left and right cross-polarized packets are spatially disjoint for the chosen
time interval; balancing their integrated squared slopes enforces the
periodic Einstein momentum constraint. The metric includes Q nonlinearly. -/
namespace LQG.Kinematics.GowdyUnpolarizedPackets
open Lean.Grind
variable {R : Type} [CommRing R]

def qt (f g : R) : R := -f+g
def qx (f g : R) : R := f+g
/-- Twice P_t=-r for r=1/t, with exp(2P)=r. -/
theorem coupled_wave_source (r f g : R) :
    r^2+r*(-r)-2*r*((qt f g)^2-(qx f g)^2) = 8*r*f*g := by
  dsimp [qt,qx]; grind

theorem actual_vacuum_wave (r f g : R) (separated : f*g=0) :
    r^2+r*(-r)-2*r*((qt f g)^2-(qx f g)^2) = 0 := by
  rw [coupled_wave_source]; grind

/-- The left/right ansatz solves the Q equation without small amplitudes:
Qtt=Qxx=f'+g' and t^(-1)+2Pt=0. -/
theorem second_wave (r f g df dg : R) :
    (df+dg)-(df+dg)+(r-r)*qt f g=0 := by grind

theorem einstein_quadratures (t r f g : R) (recip : t*r=1) :
    t*(r^2+4*r*((qt f g)^2+(qx f g)^2)) = r+8*(f^2+g^2) ∧
    2*t*r*qt f g*qx f g = 2*(-f^2+g^2) := by
  dsimp [qt,qx]; constructor <;> grind

def lambdaTimeDerX (f g df dg : R) : R := 2*(2*f*df+2*g*dg)
def lambdaXDerTime (f g df dg : R) : R := 2*(-2*f*(-df)+2*g*dg)
theorem constraints_integrable (f g df dg : R) :
    lambdaTimeDerX f g df dg=lambdaXDerTime f g df dg := by
  dsimp [lambdaTimeDerX,lambdaXDerTime]; grind

/-- Squared geometrical length of the (m,n) Killing cycle divided
by (2 pi)^2 times the chosen area time; E=exp(P), I=exp(-P). -/
def length2 (E I Q m n : R) : R := E*(m+Q*n)^2+I*n^2
theorem determinant (E I Q : R) (ei : E*I=1) :
    length2 E I Q 1 0 * length2 E I Q 0 1 - (E*Q)^2=1 := by
  dsimp [length2]; grind

theorem two_blind_third_sees (E I F G : R) (disjoint : F*G=0) :
    length2 E I (F+G) 1 0 = length2 E I (F-G) 1 0 ∧
    length2 E I (F+G) 0 1 = length2 E I (F-G) 0 1 ∧
    length2 E I (F+G) 1 1 - length2 E I (F-G) 1 1 = 4*E*G := by
  dsimp [length2]; constructor
  · grind
  constructor <;> grind

theorem three_reconstruct (E I Q : R) :
    length2 E I Q 1 1-length2 E I Q 1 0-length2 E I Q 0 1=2*E*Q := by
  dsimp [length2]; grind

theorem injective_marked (E I Q E' I' Q' h : R)
    (recip : (2*E)*h=1)
    (first : length2 E I Q 1 0=length2 E' I' Q' 1 0)
    (second : length2 E I Q 0 1=length2 E' I' Q' 0 1)
    (mixed : length2 E I Q 1 1=length2 E' I' Q' 1 1) :
    E=E' ∧ Q=Q' ∧ I=I' := by
  have l := three_reconstruct E I Q
  have r := three_reconstruct E' I' Q'
  have he : E=E' := by dsimp [length2] at first; grind
  have cross : 2*E*Q=2*E*Q' := by grind
  have hq : Q=Q' := by
    calc Q = h*(2*E*Q) := by grind
         _ = h*(2*E*Q') := by rw [cross]
         _ = Q' := by grind
  dsimp [length2] at second
  exact ⟨he,hq,by grind⟩

#print axioms actual_vacuum_wave
#print axioms einstein_quadratures
#print axioms constraints_integrable
#print axioms two_blind_third_sees
#print axioms injective_marked
end LQG.Kinematics.GowdyUnpolarizedPackets
