[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Does solving the Regge conformal constraints and the lapse really give static Einstein–Maxwell? A complete selected test

Take positive harmonic F on a puncture-free region of ordinary
Cartesian three-space, a,b≥0, and set
 Y=y²=(1+aF)(1+bF),  L=(b−a)∇F,   g=Y²δ.
This family includes any set of positive common-ratio
Brill–Lindquist punctures. Time symmetry, purely electric field.
All conformal Hamiltonian and Maxwell Gauss constraints of the actual
lattice construction are solved as before. The physical conformal
lapse is fixed by the same end variation at every center:
  y_τ²=(e^τ+e^(−τ)aF)(e^τ+e^(−τ)bF),   L_τ=L EXACTLY,
  N=(1−abF²)/Y.
The cross terms in U∇V−V∇U cancel because the pole parts are
proportional. The continuum constraints hold for every τ; the
complex-family finite implicit estimate from the static-lapse note
gives true metric, lapse and electric readouts converging to these
formulas on fixed compact puncture-free domains. Nonextremal
asymptotically flat data with F=Σ c_i/r_i, c_i>0, have N→+1 on the
common end and →−1 on every puncture end. Any other bounded solution
of the same normalized complete maximal lapse with the same end
values agrees by the maximum principle.

The remaining static spatial tensor does *not* generally vanish.
For the whole selected family there is an explicit residual
  B_ij=N(Ric[g]_ij+2E_i E_j−g_ij |E|²_g)−Hess[g](N)_ij
      =(2ab/Y)[ F F_ij−3 F_i F_j+δ_ij |∇F|² ].
This is the initial ADM maximal-lapse rate of extrinsic curvature
in zero shift when K_ij=0; it is not a general gauge-independent
acceleration of an observer. The trace vanishes by the independently
solved lapse constraint, but that alone is not sufficient for staticity.
No division by a possibly vanishing lapse is used in this diagnostic.

## All terms in the genuine field equation

Write u=log Y, with primes denoting d/dF. Then the flat-coordinate
conformal Ricci expression for g=e^(2u)δ, using ΔF=0, is
 −u' F_ij+[(u')²−u'']F_i F_j−δ_ij[u''+(u')²]|∇F|².
The conformal Hessian of N is
 N' F_ij+[N''−2u'N']F_i F_j+δ_ij u'N'|∇F|².
The physical electric covector is E_flat=(b−a)dF/Y. Hence the
Hessian-F coefficient is −(NY)'/Y=2abF/Y. Substituting
T=NY=1−abF² into the two remaining coefficients, multiplying by
Y³, gives respectively
 −T''Y²+4T'Y'Y−2T(Y')²+2T(a−b)²=−6ab Y²,
 −TYY''−T(a−b)²−T'Y'Y+T(Y')²=2ab Y².
These are actual finite polynomial identities (stock 7140a76d).
The electrostatic curl condition is independently true:
 N E_flat=(b−a)T dF/Y² depends only on F and is exact locally.
Conservation div L=0 was already exact on every original tetrahedron.
Thus for a nonzero lapse the full smooth static Einstein–Maxwell
equations in this electric, zero-shift family leave precisely the
displayed residual; near a horizon use the lapse-multiplied statement.

## Sharp classification and a measured binary distinction

If ab=0, B vanishes for *every* positive harmonic F. The limiting
metric, lapse, and Maxwell field then give the actual full smooth
Majumdar–Papapetrou static solution on each compact region, not
only its time-symmetric scalar constraint. This is the known
physical equilibrium class, e.g. [Hartle–Hawking (1972)](https://projecteuclid.org/journals/communications-in-mathematical-physics/volume-26/issue-2/Solutions-of-the-Einstein-Maxwell-equations-with-many-black-holes/cmp/1103858037.full),
not a new no-force claim or an exact finite Regge four-equation theorem.

If ab>0, B=0 on a connected open region iff F is constant or
F=C/|X−X₀| there. Indeed G=F^(−2) satisfies
  Hess_flat G=λ I,     λ=2|∇F|²/F⁴≥0
iff the displayed residual vanishes. Commutation of smooth third
derivatives of G gives ∂_kλ=∂_k G_ii=∂_i G_ik=0 by choosing i≠k.
Hence λ is constant there. G=(λ/2)|X|²+p·X+c and
|∇G|²=2λ G. For λ=0 F is constant; otherwise |p|²=2λc, and
completing the square gives the claimed inverse distance. Conversely
such a pole's actual Hessian satisfies F F_ij=3F_i F_j−δ_ij|∇F|².
Thus any nonextremal genuinely distinct multipole arrangement in the
common-ratio family fails the smooth static tensor somewhere; finite
positive point charges cannot coincide with a single pole on an open
set by harmonic unique continuation. The result refers to this family
and end normalization, not arbitrary gravitational constraint data.

For two unit-strength poles separated by D on the z-axis, their
midpoint has F=4/D, ∇F=0, F_ij=(16/D³)diag(−1,−1,2). In a *physical
orthonormal* frame on the solved limiting slice, the zz-minus-xx
rate is, exactly,
  B_zz^orth−B_xx^orth
    =384ab/(D⁴ Y³)
    =96[(a+b)²−(a−b)²]/(D⁴ Y³).
This vanishes exactly for the extremal no-force class even though it
can have many distinct centers, and is strictly positive at every
finite D for the nonextremal pair. Its D⁻⁴ leading behavior and its
tensor origin distinguish a nonstatic binary from a failed maximal
lapse solve or an apparent-horizon coordinate distortion.

There is a real finite-data operational check, but one must not
pretend the native unsmoothed PL curvature is pointwise. In this
specified Cartesian conformal chart smooth the measured actual
edge Gram coefficients g_h, the independently solved N_h and electric
covector E_h with a symmetric positive mollifier of width ρ about
the midpoint. On a fixed neighborhood g_h−g=O(h) in L∞, N_h−N
=O(h^{3/2}) and E_h−E=O(h) as above. Up to two derivatives of the
smoothed fields differ from the smooth target by O(ρ²+h/ρ²) for
smooth data; this follows by differentiating the mollifier on the
bounded errors and using the vanishing first moments on the target.
Positivity of the smoothed metric persists. Evaluating its Ricci,
Hessian and stress therefore gives the stated limiting component
for ρ→0, h=o(ρ²), at fixed physical D. These are physical fields
read from genuine constrained lattice variables, with the smoothing
explicit; no claim that every bare hinge's Ricci equals this
classical tensor at finite h. The manifold restricted to this
variational sector does not solve unrestricted finite 4D Regge
dynamics. Stock 7140a76d verifies all the true tensor coefficient/
midpoint identities, analytic classification and measured limit separate.
