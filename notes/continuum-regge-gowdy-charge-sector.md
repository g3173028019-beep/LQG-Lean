[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Fourth-order Regge work and the compact quantum momentum sector: what regular shear can and cannot select

Two consequences of the original oblique-edge susceptibility (not of a
postulated continuum constraint). Eliminating that physical mean edge
from the real length-Regge action gives a definite, extensive fourth-
order work proportional to the *square of the total oriented wave
momentum*, even when different wavelengths carry opposite momentum.
After quantization of the actual finite odd gravitational Hessian,
bounded regular-shear tests on a fixed finite mode/occupation sector
select the known polarized Gowdy zero-momentum Hilbert subspace, not
merely zero expectation of momentum. In contrast, the unfiltered
instantaneous shear has divergent pair fluctuations even on the
matched vacuum. There is no inference of a full EPRL physical inner
product, exponential path-integral suppression, or bare-operator
convergence.

## 1. An exact finite quadratic charge, and what the original shear sees

Take a fixed finite set of non-self-conjugate integer harmonics on the
actual curved backgrounds of continuum-regge-gowdy-shiftcharge.md.
For the true phase-rotated wave recurrence with the marked Jacobi
normalization of continuum-regge-kasner-wave-stability.md define
 W_m = n alpha_(r,m) Im(u_(r+1,m) conj(u_(r,m))),
 J_n = (1/2) sum_m k_m W_m,   k_m=2 pi m.
W_m is exactly conserved: subtract the two conjugate real-coefficient
wave recurrences, or use the genuine discrete symplectic form. This
continuous rotation of each real Fourier pair is a symmetry of the
quadratic equations only; the original nonlinear fixed mesh is not
invariant under arbitrary spatial translations. The factors 1/2 and
the sign follow from Re[(A-iB) exp(ikx)] with mean cosine square 1/2.

In the exact principal-area formula for the original y force, restore
the marked ratio chi and the time-link phase. For fixed-band smooth
data the squared standing term is uniformly O(d^4), d=1/n. Rotating
the interlayer phase changes the sin(q) Im term by O(d^4), since
arg changes by O(d^2 sin q). Before approximation, the time-edge
weight is alpha=(l/C)S_-S_+ +O(d^2) (here C=n Delta T). Thus the
imaginary quadrature in that identity is chi_-chi_+ W_m/(n alpha)
up to O(d^3), giving, per slab,
 f_y= -d^2 J_n/l^2 + O(d^4).
Spatial summation kills all cross terms of inequivalent modes; for
fine grids of fixed band no alias occurs. The paired angular remainder
is O(d^4) as in the shift proof. The bounds, bilinearized by polarization,
are uniform on the unit ball of any fixed finite initial-data space.
Consequently distinct traveling modes with J_n=0 exactly give
bounded marked mean shear, even if none is a standing mode.
With the genuine quartic stiffness this gives a finite background
coefficient C_n bounded above and away from zero and tending to
16 S^2/(X^4 dot(S)^4) such that
 G2_r= -n^2 C_n J_n+ R_(r,n),
where R is a uniformly bounded quadratic form on this fixed band.
For example C_n can use the *unexpanded* K in its leading coefficient:
C_n= -d^4/(2l^3 C K)>0. This avoids losing O(n) through an
uncontrolled expansion of the sampled clock.

## 2. The actual fourth-order stationary work

Keep the same original bulk variational problem, and compare restoring
versus freezing *only* the homogeneous y_r directions at their
background values. In the order-four on-shell expansion their exact
contribution per spatial cell is K y2^2/2+f_y y2=−f_y^2/(2K).
No other second-order variables change this difference: their original
Hessian cross terms with y vanish identically at this background, as
does the clock's first y derivative. At fixed boundary U the same
action comparison applies; if the clock determines U separately this
is still the identified stationary bulk contribution, not a claim that
every other term in an unspecified boundary functional is bounded.
Sum over n longitudinal cells after the n^2 transverse replication
already included in the dimensionless true area action. Then
 lim n^-2 Delta I4 =
  8 J^2 integral_{T0}^{T1} S/(rho_x X^4 dot(S)^4) dT.
Here K=−rho_x d^4 dot(S)^4/(16 S C)+o(d^4), C=n Delta T. If J_n
vanishes exactly, f_y=O(d^4), the *unscaled* stationary difference
instead tends to zero as O(d^2). These are Taylor coefficients of a
Lorentzian action; the positive sign is not a Gibbs weight, nor does
this calculation justify carrying a nonuniform small-epsilon expansion
to a fixed nonzero amplitude. Multiplication by (8 pi G_N)^−1 restores
physical action units.

For X=2T^-1/3, S=T^2/3, T0=1, T1=3/2 the multiplier of J^2 is
243[(3/2)^(16/3)-1]/512=3.65101509451487... . Independently the
single-slab n=129 outward enclosure of the complete original Schlaefli
row for the charged Bessel wave gives Delta I4/(n² Delta T)=
71.96626086875267... at T=1, against the local limiting density 72.
This is not a claim about all other fourth-order exchanges.

## 3. Quantized finite Hessian: level matching vs a zero expectation

In the symplectic convention with action I/(8 pi G_N), the momenta
of a real cosine/sine pair (A,B) are n times its true interlayer
momenta divided by 8 pi G_N. The phase generator on this pair is
k(B Pi_A-A Pi_B); the preceding Wronskian gives J_n=4 pi G_N P
with P the sum of these genuine quadratic generators. Symmetric
quantization introduces no constant in a signed angular momentum.
In the matched circular oscillator basis (chosen labels fixing the
orientation)
  P_hat=hbar sum k_m(N_m^+ - N_m^-).
The identical oscillator changes within each cosine/sine pair and
the original pairwise Bogoliubov evolution preserve P_hat. This is
the same physical selection as Corichi, Cortez and Mena Marugan,
[gr-qc/0603006v1, Eq. (6.15)](https://arxiv.org/html/gr-qc/0603006v1),
after changing the marked coordinate period from 2 pi to 1. That
paper does not derive our discrete oblique-edge response.

First truncate the **measured field** to finitely many fixed Fourier
pairs, not just a state with the ultraviolet modes left in their
vacuum; quantize the original quadratic G2 readout in these variables
by Weyl symmetrization. On a finite occupation cutoff each coefficient
of the remainder R is uniformly bounded by the first section, so the
compressed operator has bounded norm. There is a gap of at least
2 pi hbar between the zero and nonzero P sectors. Therefore the
spectral projector of the compressed |G2| onto [0,n] converges in
norm to the exact P=0 projector: dividing by n^2 gives a bounded
O(n^-2) error off a gapped self-adjoint finite matrix, and [0,1/n]
eventually surrounds just its zero group. A fixed surrounding circle
resolvent identity gives norm error O(n^-2). The kernel includes
cancellations across different frequencies, for instance two +1
quanta and one -2 quantum. A balanced superposition of a +1 particle
and a -1 particle has <P>=0 but nonzero norm P|state>; its rms shear
grows of order n^2. Simply imposing discrete cyclic invariance is
also weaker at finite n: n same-sign unit-momentum particles have
unit one-site translation phase but nonzero P. The last example has
growing energy and is not a finite-energy limiting state.

Taking the occupation and fixed-mode cutoffs to infinity **after**
the above limit recovers the known global compact translation projector
strongly, because finite circular-number vectors are dense. This is
an iterated regularity test, not an order-independent raw geometry
operator or a derivation of a nonperturbative spin-foam constraint.

## 4. Why simply removing the cutoff on the equal-time operator fails even in the vacuum

At the initial time on the same regular geometry take a positive-density
spatial band q in [q0,q1] strictly inside (0, pi) with strict CFL.
Use the matched finite vacuum of continuum-regge-kasner-fock.md.
The actual shear satisfies G2=−f_y/(2 l C K),
K comparable to −n^-4. In its leading proper-area formula the signed
Im term is the cosine/sine angular momentum, up to the small true
time-link phase, and annihilates the vacuum. The independent *even*
term is a positive, uniformly nonzero multiple of
 lambda[(Delta A)^2+(Delta B)^2].
On that first slice Delta u=p'/alpha plus O(d) times a quadrature,
p'=p_center−b u/2, b=lambda beta, and the two real oscillators
have identical alpha,b,Z in compact positive intervals. This follows
also for the area-weighted chord S_-F/L−S_+G1/U since the ratio of
the two background prefactors is 1+O(d). The phase-removal correction
is O(d^2); the final Fock endpoint shear changes raw momentum by O(d).
The exact remaining angular f_y has coefficients smaller by O(d)
than the displayed even form on this band: first take nodal quadrature
sizes O(d), for which physical gradients are bounded and unpaired
mixed-wall errors are O(d^3) against an O(d^2) quadratic test, then
use polarization and homogeneity. This estimates all coefficients,
not merely the expectation on one special phase.

The canonical bracket for each raw oscillator is 8 pi G_N hbar/n.
In a matched vacuum the coefficient of pair creation in (p')^2 has
absolute size a positive constant times
 (8 pi G_N hbar/n)[Z+b^2/(4Z)] =
 (8 pi G_N hbar/n) alpha b/Z,
uniformly away from zero in units of 1/n. The imaginary and real
parts of the defining quadrature cannot cancel in this modulus.
Adding the two real-oscillator squares creates a nonzero circular
pair with opposite momenta. The true error in this coefficient is
O(n^-2) per mode, so it cannot cancel the leading O(n^-1) in f_y.
Normal ordering can remove a vacuum expectation but not this
two-particle component. After multiplying by 1/(2l C |K| n^2),
the amplitude per pair in *G2/n^2* is bounded below by a positive
constant times n. Distinct q pairs are orthogonal. Consequently
 ||projection_to_two_particles :G2: |vacuum>/n^2||^2 >= c_* n^3
for the full fixed positive-density band at fine n (restoring
(8 pi G_N hbar)^2 in c_*). The divergence is entirely *within*
the zero-total-momentum sector; it is not particle creation by
the time evolution or failure of its matched Fock unitarity.
It rules out mistaking the finite-mode regularity projector above
for strong convergence of the unfiltered bare equal-time shear on
the physical vacuum. Temporal/coarse observable smearing and a
different renormalized geometry operator are separate questions.

Files continuum-regge-gowdy-charge-sector.py (directed original
density; exact fixed-occupation projector dimensions) and stock
Lean ReggeGowdyChargeSector, source 689f0323c025821c68bf41e0dbbb0da00b1775c0798f997613884bfe5be1f2c4,
check the stationary algebra, not the full analytic/Fock argument.
