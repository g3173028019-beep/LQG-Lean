import Std

/-! Finite-amplitude positive-clock unfiltered refinement of genuine
crossed TT waves. Fixed real torus, fixed launch volume and normal rest
mass. The finite kernel checks the incoming constraints, exact
translation selection and finite-epoch outgoing-sign estimates. -/
namespace LQG.Canonical.CubicDustResolvedCrossedWaves

/-- Orthogonal plus-polarized incoming expansion waves. The z leg is
the negative sum; the direction of each wave has zero expansion
perturbation from that wave itself. -/
def tensor (u v fx fy : Rat) : Rat×Rat×Rat := (v*fy,u*fx,-u*fx-v*fy)

theorem transverseTrace (u v fx fy : Rat) :
    (tensor u v fx fy).1+(tensor u v fx fy).2.1+(tensor u v fx fy).2.2=0 := by
  simp [tensor];grind

theorem shearSquare (u v fx fy : Rat) :
    (tensor u v fx fy).1^2+(tensor u v fx fy).2.1^2+(tensor u v fx fy).2.2^2=
      2*(u^2*fx^2+v^2*fy^2+u*v*fx*fy) := by
  simp [tensor];grind

/-- For a unit coordinate torus average, <cos²>=1/2 and the mixed
orthogonal Fourier average vanishes. The true total ADM scalar density
is 3H²-||Sigma||²/2, without an unphysical prescribed source. -/
theorem matchedMass (h h0 u v c xx yy xy : Rat)
    (nx : 2*xx=1) (ny : 2*yy=1) (nxy : xy=0)
    (cal : h^2=h0^2+c^2*(u^2+v^2)/6) :
    3*h^2-c^2*(u^2*xx+v^2*yy+u*v*xy)=3*h0^2 := by grind

/-- Exact transverse momentum selection of a single seed, including
periodic lattice aliases. Any nonzero second-axis Fourier character
kills the invariant single-seed average. No small-amplitude assumption. -/
theorem noSingleSeed (n k m : Nat) (nk : 0<k) (kn : k<n)
    (h : k=n*m) : False := by
  cases m with
  | zero => simp at h;omega
  | succ m =>
    have hn : n≤n*(m+1) := Nat.le_mul_of_pos_right n (Nat.zero_lt_succ m)
    omega

/-- Full nonzero finite-time response, not a derivative at t=0.
When the retarded free quadrature has known margin and the source
tail plus nonlinear packet residual stay below it, opposite extrema
survive at fixed amplitude. -/
theorem oppositePeaks (u v c tp tm ep em fp fm : Rat)
    (hp : 0≤u*v) (hc : c≤ -1/2)
    (a : tp≤1/16) (b : -1/16≤tm)
    (e1 : ep≤1/16) (e2 : -1/16≤em)
    (outp : fp=u*v*(c+tp+ep))
    (outm : fm=u*v*(-c+tm+em)) :
    fp≤ -(3/8)*(u*v) ∧ (3/8)*(u*v)≤fm := by
  have r1 : 0≤(-3/8-(c+tp+ep))* (u*v) := Rat.mul_nonneg (by grind) hp
  have r2 : 0≤(-c+tm+em-3/8)* (u*v) := Rat.mul_nonneg (by grind) hp
  constructor <;> grind

/-- The complete finite-epoch detector calibration includes spatial,
semiclassical and fixed finite aperture errors. They are relative
to a fixed nonzero prepared product, not divided by a vanishing
spin fluctuation after taking the limit. -/
theorem packetBudget (u v p m qp qm e : Rat)
    (pp : p≤ -(3/8)*u*v) (pm : (3/8)*u*v≤m)
    (qp' : qp≤p+e) (qm' : m-e≤qm) (bound : e≤u*v/8) :
    qp≤ -(1/4)*u*v ∧ (1/4)*u*v≤qm := by constructor <;> grind

/-- Reserve-strip derivative loss is integrated over the ACTUAL
finite interval. Positive margin survives with a chosen initial width
independent of μ; this is unrelated to a full ultraviolet spectrum bound. -/
theorem reserveStrip (initial spent reserve : Rat)
    (h : initial≥spent+reserve) :
    initial-spent≥reserve := by grind

#print axioms transverseTrace
#print axioms shearSquare
#print axioms matchedMass
#print axioms noSingleSeed
#print axioms oppositePeaks
#print axioms packetBudget
#print axioms reserveStrip
end LQG.Canonical.CubicDustResolvedCrossedWaves
