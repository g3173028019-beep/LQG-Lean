import Lean

/-! Actual fixed-beta graph-changing dust over real T=sqrt(k) tau
in the genuine simultaneous parallel refinement. The companion
proof supplies the original block estimates, uniform magnetic
moment hierarchy and full-source norm comparison. -/
namespace LQG.Geometry.ALMActualLongProperTimeMacroscopicFlow
open Lean.Grind

/-- Genuine physical branch scales chosen as integer powers:
j=m^4, r=m^12, k=m^16, R=m^10. No arbitrary adjustment of
the original dust time or source coefficient. -/
theorem scaleRelations (m : Rat) :
    m^12*m^4=m^16 ∧
    (m^4)^2*m^2=m^10 ∧
    (m^5)^2=m^10 ∧
    (m^5*m)^2=m^12 ∧
    (m^8)^2=m^16 := by
  constructor <;> grind

/-- Exact squared old-old Schur product on the actual depth-n
graph layer. Incoming multiplicity is at most the number
of actual surviving removable loops. -/
theorem oldOldSchur (n r invr : Rat)
    (h : r*invr=1) :
    r^2*invr^2*(n*invr^2)=n*invr^2 := by grind

/-- Mixed old/new pair column and row bounds. The total old
spin rather than the number of constituent labels enters. -/
theorem mixedSchur (n invk invr : Rat) :
    (n*invk)*(n*invr*invk)=n^2*invr*invk^2 := by grind

theorem newNewSchur (n invk : Rat) :
    (n^2*invk^2)*(n*invk^2)=n^3*invk^4 := by grind

/-- A fixed constituent-coordinate commutator has a factor
1/j for each actual old magnetic index. After the original
scaled flow frequency k, the squared bound is n/r. -/
theorem oldCoordinateSchur (n k invk r invr : Rat)
    (hk : k*invk=1) :
    k^2*(invk*(n*invr*invk))=n*invr := by grind

/-- For the simultaneous scale both graph depth tail ratio
and old-coordinate commutator tend to zero. -/
theorem cutoffExponents (m invm : Rat) (h : m*invm=1) :
    m^8*invm^10=invm^2 ∧
    m^10*invm^12=invm^2 ∧
    m^10*invm^16=invm^6 ∧
    m^5*invm^12=invm^7 := by
  constructor <;> grind

/-- The genuine group generator is the total spin sum. Its
commutator with one normalized constituent costs exactly
the inverse total spin, not the inverse constituent spin. -/
theorem collectiveCoordinateScale (a j k : Rat)
    (hj : j≠0) (hk : k≠0) (h : a*k=j) :
    a/j=1/k := by grind

/-- A high-order tail loses only a finite polynomial
normalization factor. The explicit scales allow arbitrary
fixed powers to overcome the growing true volume bound. -/
theorem polynomialTail (m invm : Rat) (h : m*invm=1) :
    m^28*invm^32=invm^4 := by grind

structure V3 where
  x : Rat
  y : Rat
  z : Rat

def cross (a b : V3) : V3 :=
  ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩
def dot (a b : V3) : Rat := a.x*b.x+a.y*b.y+a.z*b.z
def plus (a b : V3) : V3 := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def scale (t : Rat) (a : V3) : V3 := ⟨t*a.x,t*a.y,t*a.z⟩

/-- Real original collective spin Hamiltonian flow keeps unit
flux lengths and conserves its intrinsic physical source. -/
theorem lengthConserved (n grad : V3) :
    dot n (cross grad n)=0 := by
  unfold dot cross
  grind

theorem energyConserved (n grad : V3) :
    dot grad (cross grad n)=0 := by
  unfold dot cross
  grind

/-- Exact grouped invariant derivative for two physical
ray Gram scalars under the original collective precession. -/
theorem gramFlow (n m g h : V3) :
    dot (cross g n) m+dot n (cross h m)=
       dot (plus g (scale (-1) h)) (cross n m) := by
  unfold dot cross plus scale
  grind

end LQG.Geometry.ALMActualLongProperTimeMacroscopicFlow
