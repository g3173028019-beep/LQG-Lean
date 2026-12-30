[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# An original signed Wilson contour with a genuinely physical long side

Take the same signed Lorentzian Han vacuum and t, gamma, A=3m+1 as
before, and an axis-aligned contractible rectangle. Its long side is
k links, its width w>=1 links; leave a two-link collar in the physical
torus to avoid winding ambiguities. For the normalized trace in ANY
fixed half-integer spin of the true compact Wilson holonomy,
  |<W_(k,w)>_signed| <= 2 exp(-c_(t,gamma) k)
for all sufficiently large m, uniformly for 1<=w<=m^(1/100) and
k>=w with the stated fit. k may be proportional to the exponentially
long physical period. The same center-odd estimate applies to the
dressed compact links. Thus the **bare** fundamental loop vanishes
even with one side of fixed nonzero physical length and a slowly
growing transverse number of lattice cells. Both sides may also
diverge in lattice units as squares in this mesoscopic range. The
numerical damping constant may be extremely small (it involves q^6).
This establishes neither a nonzero physical string tension nor a
finite renormalized Wilson loop of fixed nonzero *area*.

## Quantitative sign-pressure budget

The finite bulk proof also gives a sufficiently weak power-law
upper for s_m=V^(-1)log(Z_abs/Z) to allow explicit widening.
Use even block side L~m^(1/60) instead of (log m)^2, for both the
signed periodic seed and the absolute open-cell comparison. The seed
has V~L⁴<<m so its true sign control still applies. In each comparable
block let the small-face and small-diameter cutoff be r=K L²/sqrt(m)
with K fixed sufficiently large. The true envelope estimate for the
bad complement is
 m^(-15 V_block) exp(-c K² L⁴ + C V_block + C L³ log m).
As V_block<=16 L⁴, choose K to make the relative error exponentially
small in L⁴, against the bounded finite per-site rate, uniformly over
blocks. For the upper every gauged chord of an open block is within
C L V_block r of a center by its tree loop filling. Hence all compact
scaled chart coordinates obey |z|<=C L^7, |y|<=C L². The true
spin-half log action differs from its quadratic shape by at most
C L^21/sqrt(m) per face; the log Haar Jacobian difference and
higher-spin centered occupation corrections are smaller. Constants
may depend on q>0. Lower via relative chords uses Gaussian truncation
at L^6 log m (the actual variance bound by the squared filling
length O(L^10)) and shell links at m^(-1), as before. Its Taylor
and displacement errors obey the same weaker estimate.

Open/relative center-pressure boundary cost is O(1/L) for fixed q:
change at most O(L³) edge variables/incident energies per cell in
the finite partition and divide out the gauge multiplicity. The
four-dimensional interval-spectrum logarithmic Riemann sums for the
free/relative curl determinant cost O(log L/L). For example, away
from the lowest lattice cell bound the oscillation by C/(L |k|);
summing the four-dimensional shells gives O(1/L). Removed/additional
grid hyperplanes cost at most O(log L/L), and the lowest retained
cell costs O(log L/L⁴). The shell Haar-volume cost is O(log m/L).
The unperturbed true transfer comparison from seed to physical bulk
costs O(1/L). Thus, uniformly on physical boxes as above,
  0<=s_m<=C[(log m)/L + L^21/sqrt(m)]
          =O(m^(-1/60) log m).
In particular s_m(w+1)->0 on the specified width window. For fixed
w, no quantitative rate at all is needed beyond s_m=o(1).

## Use center flips only after signed reflection

Take a supporting rectangle with a fixed collar in each of the four
directions. Signed OS doubles its Wilson insertion into M mirrored
copies in disjoint boxes, V/M<=C (k+1)(w+1). Each copy has |F|<=1
and is odd under a physical center flip U_e->-U_e at every edge on
one of its two k-link straight sides. Reflections may repin Lorentz
half-frames, but in the raw variables this only permutes/reanchors
site slots; the center at a compact edge is unchanged by inverse or
by its site-dependent left/right polar rotations. Thus each mirrored
insertion retains its k odd edges. All their six-face stars are
disjoint INSIDE each copy (each incident square has as its initial
long coordinate the initial coordinate of that link); the collars
make stars disjoint ACROSS copies as well. Put J=k M.

Let a selected star be good when all its six measured face gaps
Gamma_p are below the fixed threshold for the true central quotient
and every flipped representative. This is a center-invariant event.
Condition the finite Haar integral on the center flip orbit of the
J selected links BEFORE passing to a modulus. On any one good star
the two true signed products of its six face factors have a common
sign (the six parity changes cancel). By the actual occupation
estimate every magnitude divided by its shared |tau|^m factor is
uniformly comparable to 1 or q. Each of the two branches therefore
has at least delta_(t,gamma)>0 of the total absolute orbit mass,
independently of the other stars and the box/cutoff. A center-odd
test replaces its branch sum by a difference with modulus at most
(1-2delta) times the absolute sum. On a bad star use only the triangle
inequality. The stars do NOT interact THROUGH ANY CHANGED FACE:
orbit sums of the star weights factor exactly, even though the fixed
boost backgrounds may be arbitrarily correlated. A replicated product
of Wilson traces transforms by the single total parity and remains
bounded by one. On configurations with >=J/2 good stars this gives
an upper for the absolute value of the REPLICATED original signed
insertion at most
  (1-2delta)^(J/2) Z_abs / Z.
This bound is on the integrated orbit; it would be false to insert
the modulus BEFORE summing the center signs.

For the complementary event at least J/2 distinct marked faces have
Gamma_p>=epsilon. Across the entire true lattice
sum_p Gamma_p <= C (sum_p(1-|tau_p|) + sum_v min(D_v,1)^2):
this is the same compact gap vs real-row/boost-diameter inequality
used for signed local widths. Keep fixed angular AND radial fractions
of the actual envelope and charge these marks a penalty exp(-a m J).
The retained caps and descending pivot bound apply everywhere else.
Dividing by Z gives
  exp(-a m J + C V + C(V/Lmax)log m).
No independence of bad sites or signed union bound. Now V/J<=C(w+1).
The good exponent is <=-cJ+s_m V<=-cJ/2 eventually since
s_m(w+1)->0; the bad exponent is <=-cJ since (w+1)=o(m).
Taking the M-th root in the genuine signed Schwarz inequality gives
the displayed attenuation. This argument does not require patch local
TV to be bounded on the long rectangle itself, and therefore permits
the exponentially long side k.

In integer spin a center flip has character +1, so this proof does
not give the same attenuation. It does not settle Wilson rectangles
with *both* sides exponential in m: after reflection V/(kM) can grow
as their transverse width, and the actual signed/absolute pressure
budget proved here no longer pays for that width. Nor does this
change the status of R(2B).

Stock HanPhysicalStripWilson 56079de3 verifies the actual six-face
stars, disjointness along a genuine line and the center-odd orbit
bound. The case of the macroscopic long side is an analytic join to
the actual signed four-way reflection and regulator estimates.
