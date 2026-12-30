import Lean

/-! Coherent total signed-source matter Ward phase, exactly
transported to a fixed physical Planck parameter by the
original full-source length/time scaling. -/
namespace LQG.Geometry.HanLiuActualFixedPlanckMatterWardPhase
open Lean.Grind

structure Pulse where
  x : Rat
  y : Rat
  phase : Rat

/-- Central phase convention for the genuine canonical
fluctuation Weyl algebra with symplectic coefficient omega. -/
def mul (omega : Rat) (p q : Pulse) : Pulse :=
  ⟨p.x+q.x,p.y+q.y,
    p.phase+q.phase-omega*(p.x*q.y-p.y*q.x)/2⟩

def firstPulse (a : Rat) : Pulse := ⟨a,0,0⟩
def secondPulse (b : Rat) : Pulse := ⟨0,b,0⟩

theorem genuineFourPulse (omega a b : Rat) :
    mul omega
      (mul omega
        (mul omega (firstPulse a) (secondPulse b))
        (firstPulse (-a)))
      (secondPulse (-b)) = ⟨0,0,-omega*a*b⟩ := by
  congr 1 <;> simp [mul,firstPulse,secondPulse] <;> grind

/-- Full source and bounded true lapse meter both scale
by the same physical length ratio as sqrt(h). -/
theorem fixedPlanckPulse (r H root a : Rat)
    (hr : r≠0) (hroot : root≠0) :
    a*(r*H)/(r*root)=a*H/root := by grind

/-- A small reference proper pulse sqrt(h)*a becomes the
fixed physical duration sqrt(h_*)*a, independent of r. -/
theorem properPulseDuration (r root a : Rat) :
    r*(root*a)=(r*root)*a := by grind

theorem strictMatterPhase (alpha beta omega : Rat)
    (ha : alpha≠0) (hb : beta≠0) (ho : 0<omega) :
    -(omega*alpha*beta)≠0 := by grind

end LQG.Geometry.HanLiuActualFixedPlanckMatterWardPhase
