import Std

namespace LQG.Canonical.CubicDustCrossedTensorRadiation

/-- All algebra is integer-valued after multiplying the mixed spatial
Ricci coefficient by four. The two incoming Fourier momenta are the
unit x and y axes; the i from a Fourier derivative is handled in ric4. -/
def ax : Nat → Int | 0 => 0 | 1 => 1 | _ => -1
def byy : Nat → Int | 0 => 1 | 1 => 0 | _ => -1
def kx : Nat → Int | 0 => 1 | _ => 0
def ky : Nat → Int | 1 => 1 | _ => 0
def sum3 (f : Nat → Int) : Int := f 0+f 1+f 2
def entry (w : Nat → Int) (i j : Nat) := if i=j then w i else 0

/-- Twice the real coefficient of Gamma/i for a diagonal polarization. -/
def g (w p : Nat → Int) (a b c : Nat) : Int :=
  p b*entry w a c+p c*entry w a b-p a*entry w b c

/-- exp(epsilon*Q), rather than a linear metric: the two commuting
diagonal polarisations contribute their matrix product to q_(2). -/
def g2 (a b c : Nat) : Int :=
  g (fun i => ax i*byy i) (fun i => kx i+ky i) a b c-
  ax a*g byy ky a b c-byy a*g ax kx a b c

/-- tr Gamma=0 exactly by unit determinant of exp(Q). Thus R_down is
div Gamma minus the quadratic crossed contraction; raising the first
index gives the final -4*ax*by term. -/
def ric4 (b c : Nat) : Int :=
  -2*(g2 0 b c+g2 1 b c)+
  sum3 (fun a => sum3 (fun u =>
    g ax kx a b u*g byy ky u a c+g byy ky a b u*g ax kx u a c))-
  (if b=c then 4*ax b*byy b else 0)

set_option maxRecDepth 12000 in
theorem mixedRicci :
    ric4 0 0 = -2 ∧ ric4 0 1 = 3 ∧ ric4 0 2 = 0 ∧
    ric4 1 0 = 3 ∧ ric4 1 1 = -2 ∧ ric4 1 2 = 0 ∧
    ric4 2 0 = 0 ∧ ric4 2 1 = 0 ∧ ric4 2 2 = 4 := by decide +kernel

/- Eight times the contraction e_plus:R with e_plus =
 ((x-y)/sqrt(2))^2-z^2. Its negative, divided by sixteen, is the
real cosine sum-sideband source for two real unit cosines. -/
set_option maxRecDepth 12000 in
theorem outgoingPolarization :
    ric4 0 0+ric4 1 1-ric4 0 1-ric4 1 0-2*ric4 2 2= -18 := by decide +kernel

/-- Initial velocity seeds produce a quartic, not quadratic, outgoing
tensor signal: integrating source (9/8)y² twice gives (3/32)y⁴. -/
theorem earlyQuartic : (12:Rat)*(3/32)=9/8 := by grind

/-- Flat short-wave forced sidebands: constant and double-frequency
particular terms have frequencies 0 and 2, whereas the free outgoing
frequency squared is 2. Their initial value fixes the free cosine. -/
theorem freeCosine (qx qy vx vy : Rat) :
  -(9/32)*((qx*qy+vx*vy)-(qx*qy-vx*vy)) = -(9/16)*vx*vy := by grind

end LQG.Canonical.CubicDustCrossedTensorRadiation
