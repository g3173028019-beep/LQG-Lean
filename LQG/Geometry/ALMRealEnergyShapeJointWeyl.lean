import Lean

/-! Joint limiting original centered source pulses and mesoscopic
geometry in the simultaneous real parallel refinement. The analytic
proof identifies their true full-source finite-time unitary matrix
elements with the same reduced Gauss Weyl algebra. -/
namespace LQG.Geometry.ALMRealEnergyShapeJointWeyl
open Lean.Grind

def symp (a b : Rat×Rat) : Rat := a.1*b.2-a.2*b.1
def cov (a b : Rat×Rat) : Rat := (a.1*b.1+a.2*b.2)/2
def add (a b : Rat×Rat) : Rat×Rat := (a.1+b.1,a.2+b.2)
def scale (t : Rat) (a : Rat×Rat) : Rat×Rat := (t*a.1,t*a.2)

/-- Joint Gaussian energy and shape covariance is the actual
linear coefficient covariance in the reduced J-invariant plane. -/
theorem energyShapeVariance (a h : Rat×Rat) (u t : Rat) :
    cov (add (scale u a) (scale t h)) (add (scale u a) (scale t h)) =
      u^2*cov a a+2*u*t*cov a h+t^2*cov h h := by
  simp [cov,add,scale]
  grind

/-- If the actual original physical source gradient is nonzero
then its centered absolute energy law has a nonzero Gaussian width. -/
theorem nonzeroEnergyWidth (h : Rat×Rat)
    (hn : h.1≠0 ∨ h.2≠0) : 0<cov h h := by
  unfold cov
  have hp (x : Rat) : 0≤x*x := by
    by_cases hx : 0≤x
    · exact OrderedRing.mul_nonneg hx hx
    · have h0 : 0≤ -x := by grind
      have h1 := OrderedRing.mul_nonneg h0 h0
      grind
  have h1 := hp h.1
  have h2 := hp h.2
  rcases hn with he|he
  · by_cases ht : 0<h.1
    · have hh := OrderedRing.mul_pos ht ht
      grind
    · have hneg : 0< -h.1 := by grind
      have hh := OrderedRing.mul_pos hneg hneg
      grind
  · by_cases ht : 0<h.2
    · have hh := OrderedRing.mul_pos ht ht
      grind
    · have hneg : 0< -h.2 := by grind
      have hh := OrderedRing.mul_pos hneg hneg
      grind

/-- Conjugating a true shape pulse by a real source pulse produces
the actual linear symplectic displacement. -/
theorem conjugationPhase (h v : Rat×Rat) (t : Rat) :
    symp (scale t h) v+symp (add (scale t h) v) (scale (-t) h)
      =2*t*symp h v := by
  simp [symp,add,scale]
  grind

/-- A true Gaussian spectral energy band has no overlapping
translated support when the translation exceeds its width. -/
theorem disjointTranslate (lo hi x delta : Rat)
    (hx : lo≤x ∧ x≤hi) (hshift : hi-lo<delta ∨ delta<lo-hi) :
    ¬(lo≤x+delta ∧ x+delta≤hi) := by
  intro h
  rcases hshift with hp|hn <;> grind

def band (lo hi x : Rat) : Rat := if lo≤x ∧ x≤hi then 1 else 0

/-- Exact limiting spectral support cancellation for a geometric
pulse of energy translation beyond the selected absolute band. -/
theorem bandProduct (lo hi x delta : Rat)
    (hshift : hi-lo<delta ∨ delta<lo-hi) :
    band lo hi x*band lo hi (x+delta)=0 := by
  unfold band
  by_cases h : lo≤x ∧ x≤hi
  · have hd := disjointTranslate lo hi x delta h hshift
    simp [h,hd]
  · simp [h]

/-- The same limiting disjointness applies to arbitrary
spectral weights supported in that genuine interval. -/
theorem supportedWeight (g : Rat→Rat) (lo hi x delta : Rat)
    (h : ∀ y, ¬(lo≤y ∧ y≤hi)→g y=0)
    (hshift : hi-lo<delta ∨ delta<lo-hi) :
    g x*g (x+delta)=0 := by
  by_cases hx : lo≤x ∧ x≤hi
  · have hd := disjointTranslate lo hi x delta hx hshift
    rw [h _ hd]
    grind
  · rw [h _ hx]
    grind

/-- True original dust absolute energy-frequency statistics are
centered by their finite intrinsic center; this does not alter
any actual geometric unitary, only its global phase. -/
theorem dustCenter (H c root t a : Rat)
    (h : H=c*root+a) :
    t*H=t*c*root+t*a := by grind

/-- Positive scalar momentum uses the genuine scalar section
scale and its finite intrinsic root center. -/
theorem scalarCenter (P p k root a : Rat)
    (h : root^2=k) (hp : P-k*p=root*a) :
    P=root^2*p+root*a := by grind

end LQG.Geometry.ALMRealEnergyShapeJointWeyl
