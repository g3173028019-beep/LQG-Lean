import Std
namespace LQG.Canonical.MasterQSDMacroscopicSusceptibility
structure V where
  x : Rat
  y : Rat
  z : Rat
  deriving DecidableEq
def det (p q r : V) := p.x*(q.y*r.z-q.z*r.y)-p.y*(q.x*r.z-q.z*r.x)+p.z*(q.x*r.y-q.y*r.x)
def dot (p q : V) := p.x*q.x+p.y*q.y+p.z*q.z
def sub (p q : V) : V := ⟨p.x-q.x,p.y-q.y,p.z-q.z⟩
def linearAL (a : Rat) (g s : V) := s.x*det g ⟨0,2*a^2,0⟩ ⟨0,0,2*a^2⟩ + s.y*det ⟨2*a^2,0,0⟩ g ⟨0,0,2*a^2⟩ + s.z*det ⟨2*a^2,0,0⟩ ⟨0,2*a^2,0⟩ g
theorem insertion (a : Rat) (g s : V) : linearAL a g s=4*a^4*dot s g := by unfold linearAL det dot; grind
theorem clusters : det ⟨10,1,1⟩ ⟨-1,10,1⟩ ⟨1,1,10⟩=990 ∧ dot (sub ⟨1,1,1⟩ ⟨-1,1,1⟩) ⟨1,1,1⟩=2 := by decide +kernel
theorem wardRemainder (d s : Rat) : (8*d*s-3*s^2)^2-64*d^2*s^2=(-48*d*s^3+9*s^4) := by grind
end LQG.Canonical.MasterQSDMacroscopicSusceptibility
