[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A parity-paired original metric readout recovers the full polarized quantum physical projector

The bare equal-time averaged shear G2 has divergent zero-total-momentum
pair fluctuations, as documented in continuum-regge-gowdy-charge-sector.md.
Here is a *different, physically specified two-preparation measurement*
that removes them exactly at finite cutoff, not a formal normal-order
subtraction. On the same actual curved original-edge Regge mesh compare
the driven mean marked shear for given initial gravitational field and
canonical momentum and for their x-reflected preparation. Half the
difference is its orientation-odd channel. Equivalently compare two
mirror triangulations using a fixed orientation for the physical shift.
Use the true propagation and zero-mode response in each experiment.
This recovers the strong full-Fock zero-total-momentum projector with
a single unfiltered sequence of regulated measurements. It does not
claim that the original one-preparation unsmeared readout has a
vacuum limit, or that the nonlinear EPRL physical inner product has
been derived.

## 1. Why the difference is an exact charge on the complete original angular action

At an original homogeneous layer the real odd metric Hessian is cyclic
in x. Each 12-corner 4D cell has either the lower i to upper i edge,
or lower i to upper i+1. There are no other cross-time site separations.
In the real cosine/sine normalization of previous notes the cross part
of the per-cell spatially averaged quadratic action is therefore
 -Re[D(q) v_+ conj(v_-)],  D(q)=A+B exp(iq), q=2 pi m/n,
with two real *actual* coefficients including all 4D angular terms.
Here v is the marked Jacobi-normalized odd amplitude before the true
time-link phase is removed; its normalization is held fixed when taking
the y derivative. The same formula holds at nonzero sufficiently small
homogeneous y because cell incidence has not changed, irrespective of
whether that geometry is itself stationary. Let Ay,By be derivatives
of those coefficients in the original squared-diagonal departure, and
write D=|D|exp(i theta). The true propagator rotates the relative
interlayer phase by theta, so u_+ conj(u_-)=exp(i theta)v_+ conj(v_-)
has a real recurrence and
 W_m=n|D| Im(u_+ conj(u_-))
is exactly conserved. The lower original canonical coordinates transform
under a spatial reflection by complex conjugation (onsite endpoint
momentum shear is real and even); the rotated solution with these
reflected initial conditions is the complex conjugate u at every
layer. It would be wrong to require that the unrotated fields on the
*same diagonal mesh* simply remain exact mirror images at every time.

Every same-time contribution (including its y derivative) is real
times |u_-|^2 or |u_+|^2 and cancels from the difference. From the exact
cross part the half difference of the *true squared-edge sources* is
 f_y^odd = (1/n) sum [(A By-Ay B) sin(q) / |A+B exp(iq)|²] W_m.
This follows by taking the imaginary part of D_y conj(D), and requires
no expansion of the state, no fixed-mode approximation, and no assumed
continuum spatial momentum equation. In particular a rotationally even
pair or any standing real input has exactly zero orientation-odd
signal, despite its potentially large single-preparation shear.

The common factor is really measurable and nonzero. For example in the
rectangular-sheet limit the true temporal coefficient is
A=(l/C) S_-S_+ plus O(d²), B=O(d²), d=1/n, C=n Delta T. The
principal oblique area formula of the shift note gives
 (A By-Ay B)/A² -> -1/(2 X^2).
To check that the discarded actual angular derivatives do not change
this limit: test arbitrary local normalized fields O(d), for which
all physical first gradients and their y variations are bounded.
The mixed-wall remainder in f_y is then O(d³) against the O(d²)
principal quadratic. By polarization of the 3-vertex triangle forms
the errors in the individual cross coefficients of the derivative are
O(d); Ay remains bounded. The true time-cross value estimate for B
itself is O(d²) by the original off-diagonal inversion pairing.
All bounds hold throughout a fixed compact causal box. Raw K_y is
strictly nonzero as in the true quartic-softness proof, so the
measured G2^odd is exactly -f_y^odd/(2 l C K_y).

Calibrate once at one sign-tagged fundamental wave, or equivalently
divide by the above common background factors. In usual physical
translation units, the exact frequency multiplying angular momentum per
pair in the calibrated orientation-odd measurement is
 omega_n(m) = 2 pi [sin(q_m)/sin(q_1)]
                 [1+2t cos(q_1)+t²]/[1+2t cos(q_m)+t²],
 t=B/A=O(n^-2).
This is an actual finite regulator symbol, in general *not* 2 pi m.
For even n, the Nyquist real mode has no orientation pair and zero
odd response. The reversal also eliminates the vacuum two-particle
fluctuation of the single-geometry readout exactly, rather than just
lowering its asymptotic order.

## 2. Complete quantum mode sum and a single physical-evolution limit

In the matched genuine finite gravitational Fock variables the
calibrated symmetric readout is exactly
 P_geom(n)=hbar sum omega_n(m) (N_m^+ - N_m^-).
The previous note relates this angular charge to the true symplectic
flux with J=4 pi G_N P before normalization. No creation pair is
hidden in P_geom: a real scalar-field reflection reverses the signed
number differences and the quadratic FLRW/Kasner pair drive preserves
each of them. Extend weights by zero on unrepresented high modes
when comparing across n. Uniformly |omega_n(m)|<=C |m|;
for each fixed m, omega_n(m)=2 pi m+O_m(n^-2).
The same occupation-difference operators describe the initial and later
matched complex structures because equal cosine/sine squeezes preserve
that charge. Thus by dominated convergence the unfiltered readouts
converge strongly on the domain of total absolute Fourier energy
dGamma(|k|), and in strong resolvent sense on Fock space, to
 P=hbar sum 2 pi m(N_m^+-N_m^-).
The operator can be defined by its self-adjoint diagonal realization
on the circular-number basis; no finite-particle graph-core assumption
is needed for the bounded resolvent argument.

More importantly, for the *single mesh scale* projector
 E_n = 1_{[-hbar/sqrt(n),hbar/sqrt(n)]}(P_geom(n)),
one has E_n -> 1_{0}(P) **strongly on the entire Fock space**. Every
fixed finite occupation vector has eventually all of its modes present;
if its integer signed total is zero the O(n^-2) spectral error lies
inside that window, whereas a nonzero total is separated by at least
2 pi hbar. Density and uniform operator norm one give the claim on all
vectors. This is not the iterated, prefixed mode cutoff of the bare
shear in the preceding note. In particular no assumption of finitely
many occupied modes is imposed on the final Hilbert space. Combining
strong convergence of the matched actual quadratic Regge implementers
on a fixed positive-time interval (continuum-regge-kasner-fock.md)
with uniform boundedness gives
 E_n(final) U_n E_n(initial) -> P0 U P0 strongly,
where P0=1_{0}(P), and the continuum dynamics commutes with P0.
The independently identified target is the usual polarized Gowdy
physical prescription [Corichi, Cortez & Mena Marugan, Eq. 6.15](https://arxiv.org/html/gr-qc/0603006v1).
The originating measurements are nonlinear mean *variations* of
the real classical metric; the quantization/evolution here is for its
polarized Hessian. Neither a quantum construction through the initial
singularity nor full spin-sum gluing follows.

## 3. Strong, not operator-norm, convergence and an independent raw check

There is a genuine high-band alias. Choose n divisible by 8 and a
state with one +n/8 and one -3n/8 quantum. Their sines are identical
and their cosines opposite, hence the calibrated weights differ by
only O(n*|t|)=O(n^-1). For large n this unbalanced state passes E_n's
n^-1/2 window, while the genuine continuum total is -2 pi hbar n/4
and P0 annihilates it. Thus ||E_n-P0||=1 on this subsequence. Its
energy grows with n; this does not contradict strong convergence
on fixed Fock states.

Independent finite geometry test, not the proposed frequency stencil:
on the n=128 curved exactly constrained T=1 one-slab background,
differentiate the true original Schlaefli *upper rod momenta* with
respect to a lower cosine, then differentiate that row in the actual
base diagonal square. The two Fourier symbols at pi/2 determine
A,B,Ay,By. Their actual complex symbols and phase derivatives at three
other momenta agree with the predicted two-link form to <1e-39
(48-decimal arithmetic; not a directed enclosure). On this particular
slab (A By-Ay B)/A²=-0.124999271498... against the independent limit
-1/8; B/A is numerically indistinguishable from zero on this fixture
(no such identity is assumed). The fundamental gives omega/(2 pi)=1;
m=16 and m=48 both give 14.4108476890... on this fixture even though
their true continuum momenta differ by 32 units. Files
continuum-regge-gowdy-orientation-projector.py and stock Lean
ReggeGowdyOrientationProjector source
4e80a7d3debbaaff923e5ae5c88c19d2f09f66c21a002647d3989f373e07daa8
check the raw time-cross coupling and exact finite phase identities;
the Fock limit is analytic rather than kernel-formalized end-to-end.
