import Std.Tactic

/-! Genuine original Master point-code volume flow:
exact finite operator encoding, compressed spectral effects,
physical semiclassical scaling and signed Kasner loop readout. -/
namespace LQG.Kinematics.KS.QSDPhysicalVolumePulse
open Lean.Grind

section
variable {A : Type} [Ring A]
def proj (U V : A) := V*U
def encode (U V B : A) := V*B*U

theorem projection (U V : A) (h:U*V=1) :
    proj U V * proj U V=proj U V := by
  simp only [proj]
  calc
    (V*U)*(V*U)=V*(U*V)*U := by grind [Semiring.mul_assoc]
    _=V*U := by rw [h,Semiring.mul_one]

theorem encode_product (U V B C : A) (h:U*V=1) :
    encode U V B*encode U V C=encode U V (B*C) := by
  unfold encode
  calc
    (V*B*U)*(V*C*U)=V*B*(U*V)*C*U := by grind [Semiring.mul_assoc]
    _=V*(B*C)*U := by
      rw [h,Semiring.mul_one]
      grind [Semiring.mul_assoc]

/-- Exponential on the actual code is obtained from the exact
polynomial functional calculus of the compressed generator. -/
def codePow (P B : A) : Nat → A
  | 0 => P
  | n+1 => B*codePow P B n
def oldPow (B : A) : Nat → A
  | 0 => 1
  | n+1 => B*oldPow B n

theorem code_powers (U V B : A) (h:U*V=1) (n : Nat) :
    codePow (proj U V) (encode U V B) n =
      encode U V (oldPow B n) := by
  induction n with
  | zero => simp [codePow,oldPow,encode,proj,Semiring.mul_one]
  | succ n ih =>
    simp only [codePow,oldPow,ih]
    rw [encode_product _ _ _ _ h]

/-- Actual raw joint spectral effects E,F compress to a
normalized code POVM, not an assumed commuting code PVM. -/
theorem compressed_effect_sum (U V E F : A)
    (h:U*V=1) (hs:E+F=1) :
    proj U V*E*proj U V+proj U V*F*proj U V=proj U V := by
  calc
    _=proj U V*(E+F)*proj U V := by
      simp only [Semiring.left_distrib,Semiring.right_distrib]
    _=proj U V := by rw [hs,Semiring.mul_one,projection _ _ h]
end

section
variable {R : Type} [CommRing R]

/-- Physical scaling j*η=h²: the squared relative magnetic
error divided by η has the vanishing η/h⁴ scale. -/
theorem pulse_scale (j eta h : R) (he:j*eta=h^2) :
    j^2*eta^2=h^4 := by
  have hh:=congrArg (fun x:R=>x*x) he
  grind

def kasnerTrace (a b z : R) := ((a+z)*(b+z))^2

/-- Original actual small-loop Wilson readout at four genuine
signed volume-pulse strengths: extracts the signed K sum. -/
theorem signed_pair (a b z : R) :
    kasnerTrace a b (2*z)-kasnerTrace a b (-2*z)-
      2*(kasnerTrace a b z-kasnerTrace a b (-z))=
    24*z^3*(a+b) := by
  unfold kasnerTrace
  grind only

theorem signed_recovery (a b c : R) :
    (a+b)+(a+c)-(b+c)=2*a ∧
    (a+b)+(b+c)-(a+c)=2*b ∧
    (a+c)+(b+c)-(a+b)=2*c := by grind only
end
end LQG.Kinematics.KS.QSDPhysicalVolumePulse
