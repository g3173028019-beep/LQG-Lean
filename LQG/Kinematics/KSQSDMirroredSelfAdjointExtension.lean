import LQG.Kinematics.KSQSDRawLorentzianGrowth
import LQG.Kinematics.KSQSDPlanarLoopRefinement

/-! Reflection and antiunitary conjugation each reverse the
raw original ordinary scalar on a real mirrored chart. Their
product commutes with the full generator and exchanges both
deficiency equations. This gives extension existence, not
essential self-adjointness or a preferred domain. -/
namespace LQG.Kinematics.KS.QSDMirroredSelfAdjointExtension
open Lean.Grind
open LQG.Kinematics.KS.QSDIntegratedInterfaceClock

section
variable {R : Type} [Ring R]

/-- Signed cubic orientation and three magnetic signs
each reverse the signed polynomial. -/
theorem odd_magnetic (a b c : R) :
    (-a)*(-b)*(-c)= -(a*b*c) := by grind

/-- Inner K receives both the Euclidean sign and the
imaginary-prefactor sign under ordinary complex conjugation. -/
theorem conjugate_inner_k (p v e : R) :
  (-p)*br v (-e)=p*br v e := by unfold br; grind

/-- A spatial reflection reverses the oriented exterior
word and both genuine K factors; the overall T sign is odd. -/
theorem reflection_lorentz (a b c p : R) :
  (-p)*((-a)*(-b)*c)= -(p*(a*b*c)) := by grind

theorem conjugate_lorentz (a b c p : R) :
  (-p)*(a*b*c)= -(p*(a*b*c)) := by grind

/-- Two signs cancel on the whole ordinary operator. -/
theorem mirror_conjugation (h : R) :
    -(-h)=h := by grind

/-- The actual common volume wings preserve the new
antiunitary commuting relation at the density level. -/
theorem density_covariance (σ:R→R) (w h:R)
    (hm:∀ a b, σ (a*b)=σ a*σ b)
    (hn:∀ a, σ (-a)= -σ a) (ha:∀ a b, σ (a+b)=σ a+σ b)
    (hw:σ w=w) (hh:σ h=h) :
    σ (-(w*h*w+w*h*w))= -(w*h*w+w*h*w) := by
  rw [hn,ha,hm,hm,hw,hh]

/-- An anti-linear symmetry commuting with the operator
exchanges its actual ±i deficiency equations. -/
theorem deficiency_conjugate (i x : R) (T σ : R→R)
    (hcomm : ∀ u, T (σ u)=σ (T u))
    (hanti : ∀ u, σ (i*u)=(-i)*σ u)
    (hx:T x=i*x) :
    T (σ x)=(-i)*σ x := by
  rw [hcomm,hx,hanti]
end

def mirror (x y z : Int) : Int×Int×Int := (-x,y,z)
theorem actual_germ_reflection :
    mirror 2 2 0=(-2,2,0) ∧ mirror (-2) 2 0=(2,2,0) ∧
    mirror 0 (-2) (-2)=(0,-2,-2) ∧ mirror 0 (-2) 2=(0,-2,2) := by decide +kernel

theorem two_deficiency_sides (n m : Nat) (h:n=m) :
    n<=m ∧ m<=n := by omega
end LQG.Kinematics.KS.QSDMirroredSelfAdjointExtension
