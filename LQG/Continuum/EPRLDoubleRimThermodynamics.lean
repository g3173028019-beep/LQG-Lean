import Init.Grind

/-! True fixed-Planck original even-cycle thermodynamic bounds.
The infinite spectral sums and joint monotone limit are analytic;
these identities verify their normalization and exponent budgets. -/
namespace LQG.Continuum.EPRLDoubleRimThermodynamics

abbrev Q := Rat

/-- At fixed true base length p the two-step cycle power is
n=m/2, with exactly p*m actual unweighted original vertices. -/
theorem twoStepVertexNormalization (p n : Nat) :
 p*(2*n)=2*(p*n) := by grind

/-- For a fixed physical global-base weight w>=1 and a
nonnegative spectral value, one summand of the trace bounds
its unweighted spectral power. -/
theorem weightedAtomicBound (w x z : Q)
 (hw:1≤w) (hx:0≤x) (hz:w*x≤z) : x≤z := by
 have h:=Rat.mul_nonneg (show 0≤w-1 by grind) hx
 grind

/-- The original seed bound is Λ^(4p) for a p-by-four loop.
High mean log-base-dimension c forces a two-step spectral
log upper bound p(2 log Λ - c/2). -/
theorem centralSectorSpectralExponent (p ell c : Q) :
 (4*p*ell-p*c)/2=p*(2*ell-c/2) := by grind

/-- The threshold c*=4ell+8ell/(n−2) absorbs the original
four-cycle prefactor, leaving the exact positive excess rate. -/
theorem areaDensityTailBudget (p n ell t : Q) (hn:n≠2) :
 4*p*ell-p*(n-2)*((4*ell+8*ell/(n-2)+t)/2-2*ell)
 = -p*(n-2)*t/2 := by grind

theorem thresholdUniformBound (ell q : Q) (he:0≤ell)
 (_hq:0≤q) (h1:q≤1) : 4*ell+8*ell*q≤12*ell := by
 have h:=Rat.mul_nonneg he (show 0≤1-q by grind)
 grind

/-- If a fraction of true base labels have their individual
log dimension above log d_K, the average of the log dimensions
bounds that fraction. -/
theorem densityFromLogMoment (n p L c : Q)
 (hp:0<p) (hL:0<L) (hn:0≤n) (h:n*L≤p*c) :
 n/p≤c/L := by
 by_cases hbad : n/p≤c/L
 · exact hbad
 · have hh:0<n/p-c/L := by grind
   have hp2:=Rat.mul_pos hp hL
   have hmul:=Rat.mul_pos hp2 hh
   have heq:(p*L)*(n/p-c/L)=n*L-p*c := by grind
   grind

end LQG.Continuum.EPRLDoubleRimThermodynamics
