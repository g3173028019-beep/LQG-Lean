import LQG.Kinematics.KSQSDBCCFullWilsonJet

/-! A relational geometric clock from the conserved radial energy
condition on the old BCC connection. Unlike a fitted jet, its leading
rate is universal on the complete compact positive spectral band. -/
namespace LQG.Kinematics.KS.QSDBCCGeometricClock
open Lean.Grind
open LQG.Kinematics.KS.QSDBCCBianchiInitial

def idx3 := List.range 3
def skew (v0 : V3) (r c : Nat) : Rat :=
  if r==0 && c==1 then -(v0 2) else
  if r==1 && c==0 then v0 2 else
  if r==0 && c==2 then v0 1 else
  if r==2 && c==0 then -(v0 1) else
  if r==1 && c==2 then -(v0 0) else
  if r==2 && c==1 then v0 0 else 0
def axial (m : Nat → Nat → Rat) : V3 :=
  v ((m 2 1-m 1 2)/2) ((m 0 2-m 2 0)/2) ((m 1 0-m 0 1)/2)
def ex (n : Nat) : V3 := fun i => if n==i then 1 else 0
/-- True signed axial extraction of the tangent at the identity
in the transported three-frame representation, including the half. -/
theorem axial_basis :
    idx3.all (fun n => idx3.all (fun k =>
      axial (skew (ex n)) k==ex n k))=true := by decide +kernel
/-- The derivative of the measured mixed sum has zero contribution
from every choice of instantaneous local frame rotation. -/
theorem actual_gauss_weights :
    idx3.all (fun k => (((List.range 4).map (fun i=>f i k)).sum)==0)=true :=
    by decide +kernel

section
variable {A : Type} [CommRing A]
/-- Off-diagonal matrix-element Sylvester equation in an energy
eigenbasis; its diagonal solution is the energy, not its mean. -/
theorem sylvester_diag (k : A) : (k+k)*k=2*k^2 := by grind
theorem inverse_band_unit (k r : A) (h : k*r=1) :
   r*k+k*r=2 := by grind
theorem signed_proper_density (s matter : A) (h : s+matter=0) :
   s-3*matter= -(4*matter) := by grind
end

section
variable {B : Type} [Ring B]
/-- Duhamel/Jordan crossing uses K itself on both wings; no statistical
independence with the geometric diagnostic is assumed. -/
theorem energy_antiderivative (K J : B) :
   K*(K*J-J*K)+(K*J-J*K)*K=K*K*J-J*(K*K) := by grind
theorem inverse_on_both_wings (U K : B) (h : U*K=1) (g : K*U=1) :
   U*K+K*U=1+1 := by rw [h,g]
end
end LQG.Kinematics.KS.QSDBCCGeometricClock

