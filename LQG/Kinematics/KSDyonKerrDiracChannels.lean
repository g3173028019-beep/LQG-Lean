import Std.Tactic

/-! Exact magnetic azimuthal weights and patch-independent chemical
frequencies of the massless zero channel of a dyonic Kerr--Newman hole. -/
namespace LQG.Kinematics.KS.DyonKerrDiracChannels
open Lean.Grind

def sumAP (x : Int) : Nat → Int
  | 0 => 0
  | n+1 => sumAP x n + (x+2*(n:Int))
def sqAP (x : Int) : Nat → Int
  | 0 => 0
  | n+1 => sqAP x n + (x+2*(n:Int))^2

theorem sum_progression (x : Int) (n : Nat) :
    sumAP x n=(n:Int)*(x+(n:Int)-1) := by
  induction n with
  | zero => simp [sumAP]
  | succ n ih =>
    simp only [sumAP,Int.natCast_succ,ih]
    grind only

theorem square_progression (x : Int) (n : Nat) :
    3*sqAP x n=(n:Int)*(3*x^2+6*x*((n:Int)-1)+2*((n:Int)-1)*(2*(n:Int)-1)) := by
  induction n with
  | zero => simp [sqAP]
  | succ n ih =>
    simp only [sqAP,Int.natCast_succ]
    calc
      _=3*sqAP x n+3*(x+2*(n:Int))^2 := by grind only
      _=_ := by rw [ih]; grind only

/-- Twice-m weights 1-q,3-q,...,q-1: no spurious second angular
chirality, even when q is even and m is half-integral. -/
theorem monopole_magnetic_sum (q : Nat) : sumAP (1-(q:Int)) q=0 := by
  rw [sum_progression]
  grind only

theorem monopole_magnetic_squares (q : Nat) :
    3*sqAP (1-(q:Int)) q=(q:Int)*((q:Int)^2-1) := by
  rw [square_progression]
  grind only

variable {R : Type} [CommRing R]

/-- Constant polar string-gauge changes shift both the local azimuthal
label and the horizon gauge potential; omega-chemical is unchanged. -/
theorem regular_patch (w m omega e gauge aH : R) :
    w-(m+e*gauge)*omega+e*(aH+gauge*omega)=w-m*omega+e*aH := by grind only

theorem split_conjugate_potentials (c m o : R) :
    (c+m*o)^2+(c-m*o)^2=2*c^2+2*m^2*o^2 := by grind only

theorem first_rotating_doublet : sqAP (-1) 2=2 ∧ sumAP (-1) 2=0 := by decide

end LQG.Kinematics.KS.DyonKerrDiracChannels
