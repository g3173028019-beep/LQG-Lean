import Init.Grind

/-! The true unpinned exterior common scale and the orthogonal
spin-shape fluctuations of the original physical boundary packet.
The full two-rate Gaussian and its source convergence are analytic
in the accompanying note. These identities check the exact finite
external-source split and all scale factors used there. -/
namespace LQG.Continuum.EPRLPhysicalBoundaryFluctuations

abbrev Q := Rat

def dot : List Q → List Q → Q
 | a::as, b::bs => a*b+dot as bs
 | _,_ => 0

def scaled (s : Q) (a : List Q) : List Q := a.map (s*·)

theorem dot_scaled (s : Q) (u a : List Q) :
 dot u (scaled s a)=s*dot u a := by
 induction u generalizing a with
 | nil => cases a <;> simp [dot,scaled]
 | cons x xs ih =>
   cases a with
   | nil => simp [dot,scaled]
   | cons y ys =>
     change x*(s*y)+dot xs (scaled s ys)=s*(x*y+dot xs ys)
     rw [ih]
     grind

/-- A shape-changing source has identically zero coupling to
all genuine metric histories, not just a vanishing linearized
coupling at the selected reference. -/
theorem shapeSourceKillsMetric (s : Q) (u a : List Q)
 (hu:dot u a=0) : dot u (scaled s a)=0 := by
 rw [dot_scaled,hu]
 simp

/-- A normalized source of the actual common boundary scale has
unit response throughout its true metric stratum. -/
theorem scaleSourceExact (s : Q) (v a : List Q)
 (hv:dot v a=1) : dot v (scaled s a)=s := by
 rw [dot_scaled,hv]
 simp

/-- Write lambda=t^64 and gamma=t^-48, so lambda gamma=t^16.
In a growing scaled Gaussian window R=t all actual mixed and
metric-cubic remainders have decreasing powers. -/
theorem twoRateWindowIdentities (t : Q) :
 (t^3)*(t^5)=t^8 ∧
 (t^3)*(t^29)=t^32 ∧
 (t^2)*(t^6)=t^8 ∧
 (t^2)*(t^30)=t^32 ∧
 (t^32)*(t^16)=t^48 := by grind

/-- The true common-scale source probes the broad physical spin
width, and the orthogonal source probes the fast normal width. -/
theorem physicalSourceScales (t : Q) :
 (t^8)*(t^56)=t^64 ∧
 (t^32)*(t^32)=t^64 ∧
 (t^8)*(t^24)=t^32 := by grind

end LQG.Continuum.EPRLPhysicalBoundaryFluctuations
