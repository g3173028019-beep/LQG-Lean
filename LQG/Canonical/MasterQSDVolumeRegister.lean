import Std
namespace LQG.Canonical.MasterQSDVolumeRegister
structure U where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq
def sc (k : Int) (u : U) : U := ⟨k*u.x,k*u.y,k*u.z⟩
def sub (a b : U) : U := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
def twiceA (u : U) : U := ⟨-15*u.x-2*u.y,-11*u.y-8*u.z,-3*u.z⟩
def b (u : U) : U := ⟨-3*u.x+u.y,6*u.x+4*u.z,2*u.y-u.z⟩
def comm (u : U) := sub (twiceA (b u)) (b (twiceA u))
def fourQ2 (u : U) := sc (-1) (comm (comm u))
def z0 : U := ⟨5,-6,6⟩
def p1 : U := ⟨-1,2,0⟩
def p2 : U := ⟨-3,0,4⟩
def det (u v w : U) := u.x*(v.y*w.z-v.z*w.y)-v.x*(u.y*w.z-u.z*w.y)+w.x*(u.y*v.z-u.z*v.y)
theorem exactBands : fourQ2 z0=⟨0,0,0⟩ ∧ fourQ2 p1=sc 416 p1 ∧ fourQ2 p2=sc 416 p2 ∧ det z0 p1 p2=52 := by decide +kernel
theorem ranks : 6*2-3=9 ∧ 6*1-3=3 := by decide
end LQG.Canonical.MasterQSDVolumeRegister
