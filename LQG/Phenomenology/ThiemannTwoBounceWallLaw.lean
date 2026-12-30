import Std

/-! # Fourier energy localization and the mLQC-I two-bounce transition
A Gaussian-sized derivative residual in ordinary Fourier norm does not
immediately give concentration in the true |D_b|-weighted tape norm.
We prove the nontruncated-window estimate at *every* finite frequency
cutoff with explicit complex coefficient weights. The analytic passage
to the actual spectral packets, including the transition law, is in
tr-two-bounce-wall-law.md, not hidden as an axiom in this file. -/
namespace LQG.Phenomenology.TRTwoBounce
open Lean.Grind

private theorem sq_nn (a : Rat) : 0 ≤ a*a := by
  by_cases h:0≤a
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -a := by grind
    have z:=Rat.mul_nonneg h' h'
    grind

/-- Excising a band in the actual *weighted* Fourier norm costs only
one ordinary quadratic derivative residual, with a uniform tail factor. -/
def farLabel (freq m r : Rat) : Rat :=
  if r ≤ freq - m ∨ r ≤ m - freq then freq else 0

theorem row_window {freq m r : Rat} (hfreq : 0≤freq) (hm : 0≤m) (hr : 0≤r) :
    r*r*farLabel freq m r ≤ (m+r)*((freq-m)*(freq-m)) := by
  unfold farLabel
  split
  next h =>
    rcases h with hh | hh
    · let e := freq-m-r
      have he : 0≤e := by dsimp [e]; grind
      have ha := Rat.mul_nonneg hm hr
      have hb := Rat.mul_nonneg (Rat.add_nonneg hm hr) he
      have hc := sq_nn r
      have hsum : 0≤2*m*r+r*r+(m+r)*e := by grind
      have hz:=Rat.mul_nonneg he hsum
      have eq : (m+r)*((freq-m)*(freq-m)) =
        r*r*freq + e*(2*m*r+r*r+(m+r)*e) := by dsimp [e]; grind
      grind
    · let e := m-freq-r
      have he : 0≤e := by dsimp [e]; grind
      have ha := Rat.mul_nonneg hfreq he
      have hb := sq_nn (r+e)
      have hpos : 0≤2*r+e := by grind
      have hz:=Rat.mul_nonneg hpos (Rat.add_nonneg ha hb)
      have eq : (m+r)*((freq-m)*(freq-m)) =
        r*r*freq + (2*r+e)*(freq*e+(r+e)*(r+e)) := by dsimp [e]; grind
      grind
  next => have h:=Rat.mul_nonneg (Rat.add_nonneg hm hr) (sq_nn (freq-m)); grind

structure FourierRow where
  n : Nat
  re : Rat
  im : Rat

def frequency (a : FourierRow) : Rat := 2*(a.n:Rat)
def mass (a : FourierRow) : Rat := a.re*a.re+a.im*a.im

def farNorm (m r : Rat) : List FourierRow → Rat
  | [] => 0
  | a::rest => farLabel (frequency a) m r * mass a + farNorm m r rest

def derivativeResidual (m : Rat) : List FourierRow → Rat
  | [] => 0
  | a::rest => (frequency a-m)*(frequency a-m)*mass a + derivativeResidual m rest

/-- No assumption that an excised high-frequency tail has small support
or small maximum frequency. freq=2n, the cosine frequencies of the actual
bare-volume Hilbert norm, including zero. -/
theorem all_finite_windows (rows : List FourierRow) {m r : Rat}
    (hm : 0≤m) (hr : 0≤r) :
    r*r*farNorm m r rows ≤ (m+r)*derivativeResidual m rows := by
  induction rows with
  | nil => simp [farNorm, derivativeResidual]
  | cons a xs ih =>
    have hmass : 0 ≤ mass a := Rat.add_nonneg (sq_nn a.re) (sq_nn a.im)
    have hf : 0 ≤ frequency a := by
      unfold frequency
      have h : 0 ≤ (a.n : Rat) := Rat.natCast_nonneg
      grind
    have q:=Rat.mul_le_mul_of_nonneg_right (row_window hf hm hr) hmass
    simp only [farNorm, derivativeResidual]
    grind

section ContinuumAlgebra
variable {R : Type} [Field R]

/-- Fidelity of the two different extensions in the same bare tape.
Incoming and outgoing probabilities w,1−w have opposite phase shifts.
The diagonal laws can agree even when the state fidelity vanishes. -/
theorem extension_fidelity (c s w : R) (cs : c*c+s*s=1) :
   1-((w*c+(1-w)*c)*(w*c+(1-w)*c)
      +(w*s-(1-w)*s)*(w*s-(1-w)*s)) = 4*w*(1-w)*s*s := by grind

/-- Exact comparison between scaled inverse outer-chart slope and
the two-bounce trajectory, before any asymptotic substitution. -/
theorem inverse_chart_calibration (E g S C den x : R)
    (hyp : C*C-S*S=1) (hden : den=1+g*C*C)
    (hvol : x*S=E*den) :
    x*S = E*(1+g) + E*g*S*S := by grind

end ContinuumAlgebra
end LQG.Phenomenology.TRTwoBounce
#print axioms LQG.Phenomenology.TRTwoBounce.all_finite_windows
#print axioms LQG.Phenomenology.TRTwoBounce.extension_fidelity
#print axioms LQG.Phenomenology.TRTwoBounce.inverse_chart_calibration
