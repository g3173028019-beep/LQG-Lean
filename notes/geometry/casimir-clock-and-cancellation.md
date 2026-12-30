[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Controlled geometric exchange at an unequal-spin node

Fix positive doubled base spins m_i, shape normals n_i, strictly
noncollinear closed data and normalized Livine–Speziale Haar state.
At spin dilation k write f_i=m_i n_i/2. Choose a cut A and consider
the gauge-invariant, explicitly specified generator H=J_A²/(2k).
Apart from on-site constants, it is the sum of the pair-angle operators
inside A divided by k. Let K be the flux of a subset of A, W the flux
of a disjoint subset outside A, and Y=K·W/k². Write f_u,f_w for the
corresponding classical flux sums. This is a real finite graph
**kinematical shape evolution** under an exchange generator, not
the Wheeler–DeWitt/Hamiltonian constraint of LQG.

## I. Exact transition clock and revivals

In a source spin-j cut channel, the genuine crossing scalar Y has
only j→j,j±1 elements, from the Pauli commutator/actual Casimir
annihilator in CrossCutShapeBand. Writing Y=Y_0+Y_++Y_- accordingly,
B=sqrt(J_A²+1/4)−1/2 with eigenvalue j, the exact Heisenberg law is

 Y(t)=Y_0 + Y_+ exp(it(B+1)/k) + Y_- exp(−it B/k).

The exponentials act on the *source* on the right. Distinct j thus
precess at genuinely different speeds, unlike the linear B bending
clock. Each Y_± has norm at most ||Y||, since its source/target
spectral blocks are mutually orthogonal. Cut parity 2j≡kΣ_(i∈A)m_i
mod 2 is fixed by the representation tensor product. At t=2πk
the two moving bands get sign (−1)^(kΣ_A m_i); at t=4πk the
whole observable returns exactly. CasimirBendingClock kernel-checks
these times/factors from the actual magnetic crossing, at arbitrary
valence with arbitrary spectator multiplicities.

## II. Nonzero macroscopic cut: leading classical motion and resolvable dephasing

Let F=Σ_A f_i, r=|F|>0, e=F/r, p=(f_u·e)(f_w·e),
a=f_u·f_w−p, b=(e×f_u)·f_w. Set g_i=e for i∈A and g_i=0 otherwise;
v=C(g,g) with the constrained shape covariance C from
coherent-shape-central-limit.md. The derivative of the invariant
function |F| is exactly g. At t=t0+√k τ with fixed real t0,τ,

  ⟨Y(t)⟩ = p + exp(−vτ²/2) [a cos(rt)+b sin(rt)] + o(1).

Thus the classically expected rigid bending is recovered at fixed
time; at √k times the quantum spread of the cut spin dephases the
oscillation, with a shape-dependent rate. The exact revival in §I
reinstates this envelope locally, possibly sign-flipped. No conclusion
at *every* intermediate sequence between √k and k is needed.

**Why quantum band amplitudes have the claimed symbols.** Let h=H.
The source frequencies of [h,Y] equal 0,(B+1)/k,−B/k; the double
commutator has their squares. On the packet, B/k converges to r with
all fixed centered moments on scale k^(-1/2). Indeed B(B+1)=J_A² and
y=B/k satisfies (y−r)(y+r+1/k)=J_A²/k²−r²−r/k with nonzero
denominator ≥r. The projected polynomial fluctuation theorem applied
to J_A²/k² gives √k(y−r) ⇒ N(0,v), with bounded moments; it applies
also when v=0. Consequently, on that same packet

  Y_± = ( [h,[h,Y]]/r² ± [h,Y]/r )/2 + O_state(k^(-1/2)).

Here O_state is the norm of the action on this packet: subtract the
band formula, bound each Y_± by ||Y|| and apply the cut moment bound.
All three surrogates, including the commutators, are finite-degree
invariant polynomials in J_i/k with coefficients having bounded
1/k expansions, since actual Lie brackets of normalized generators
provide one factor 1/k. At classical level the vector field generated
by |F|²/2 is f_u'=F×f_u, f_w'=F'=0. Thus i[h,Y] has symbol rb,
−[h,[h,Y]] has symbol −r²a. The polynomial mean-square bound gives
Y_±ψ=(a∓ib)ψ/2+O(k^(-1/2)); this also controls the adjoints,
Y_+†=Y_-. In the expectation of each evolved band, replace this
left vector uniformly in time and take the characteristic function
of (B−kr)/√k on the right. This proves the displayed expression.
It is not obtained by pretending the crossing observable and the
spectral detuning are independent random variables.

Example: regular equal-spin tetrahedron, cut 01 and crossing 02.
r=1/√3, p=−1/12, a=0, b=−sgn(q)/6 where q=f0·(f1×f2).
The D01 CLT variance 1/18 gives v=1/6 by differentiating r.
Hence ⟨D02(t)/k²⟩=−1/12−sgn(q) exp(−τ²/12) sin(t/√3)/6+o(1).
At t=0 a real pair readout is blind to chirality. Collective exchange
followed by a single pair measurement reads opposite signs already on
fixed times. Exact t=2πk revival because the cut has even slot parity.

## III. Singular cuts: a finite-quantum motion where the classical one is stationary

The previous expansion deliberately excludes F=0. Suppose now A and
its complement each close separately. Define
G_A=Σ_A(m_i/4)(1−n_i n_iᵀ), G_B analogously,
G=G_A+G_B>0, S=G_A−G_A G⁻¹ G_A. On spin scale √k the true cut
Casimir obeys J_A²/k ⇒ |X|² where X is a zero-mean real Gaussian
with covariance S; hence sqrt(J_A²)/√k ⇒ |X|. This follows from
the true projector moment functional: covectors with value t on A
and zero outside have zero imaginary mutual and Gauss cross
covariances since Σ_A m_i n_i=0. Their ordered moments therefore
become commuting Gaussian moments. Taking joint *rotation scalar*
polynomials, such as powers of the Casimir, gives the physical Born
law. Individual lab components of a singlet do not have an
unaveraged preferred frame. S can be singular (e.g. antipodal rays);
no inverse of S is required.

On t=τ√k the genuine evolved angle satisfies the limiting identity

   lim ⟨Y(τ√k)⟩ = f_wᵀ E[ exp(τ [X]_×) ] f_u.

[ X ]_× denotes the real cross-product matrix. It is the *cut flux
fluctuation itself* which generates the random leading bend in this
double limit; replacing it by its zero expectation gives the wrong
answer. For isotropic S=s² I, s>0, the right side evaluates to

   (f_w·f_u) [1+2(1−s²τ²) exp(−s²τ²/2)]/3.

The initially static correlation retains one-third in the iterated
k→∞ then |τ|→∞ limit. This is compatible with finite-k revivals.

**Noncommuting operator proof.** For J=J_A and K⊂A one has *exactly*
i[J²/2,K]=J×K−iK with left multiplication by J; K and J cannot be
silently interchanged. This is derived directly from the actual
magnetic waves in MagneticBendingPrecession.genuine. J commutes
with H. Write L_k=[J/√k]_× on the direct sum of three copies of the
finite Hilbert space. It is skew-adjoint. With vectors
U_a=W_a ψ/k, V_a=K_a ψ/k the actual evolved correlation is
exp(−iτ/√k) ⟨U, exp(τ L_k) V⟩. W is outside A and commutes with
every entry of J. This exact identity follows from the Heisenberg
ODE and its finite-dimensional uniqueness; the apparently complex
scalar factor compensates magnetic ordering and tends to one.

For any fixed n the matrix element ⟨U,(i L_k)^n V⟩ and the
diagonal/polarized versions are rotation-invariant polynomials.
In the direct projected moment functional expand J/√k into the
centered sum (since F=0) and K/k,W/k about their symbols f_u,f_w.
Any nonleading term carries at least k^(-1/2) multiplying a word
in finitely many centered flux factors of bounded expectation.
The leading polynomial is the contraction of (i[X]_×)^n between
f_w,f_u in the commuting Gaussian with covariance S. This argument
works as well for U±V and U±iV: their positive spectral measures
have moments converging to the corresponding three-dimensional
Gaussian matrix-mixture spectral measures. These limit measures
are moment determinate (matrix norm ≤|X|, Gaussian exponential
tails); tightness follows from the second moment, and all higher
moments pass using the subsequent even bounds. The moment theorem
and polarization therefore give the unitary characteristic-function
identity above, with no unsupported interchange of a long-time
exponential series. Isotropic directions average the Rodrigues
axis projector to I/3. The Maxwell radial law has
E cos(τ|X|)=(1−s²τ²)e^(−s²τ²/2), proving the closed form.

A genuine eight-face example: A and B each contain four spin k/2
faces with tetrahedral normals, the two tetrahedral sets in any
relative proper orientation. Both sums vanish. G_A=G_B=(2/3)I,
hence S=I/3; area/√k has Maxwell mean 2√(2/(3π)) and second
moment 1. The factor on the cross-face readout is
[1+2(1−τ²/3)e^(−τ²/6)]/3. The cancellation is macroscopic, not
the imposition of a separately exact quantum Gauss singlet on A.
If the latter were imposed instead, J_A annihilates the state and
there is no such motion.

**Status.** Exact magnetic frequency rule, revival factors and correctly
ordered precession are targeted native Lean theorems. The long-time
Gaussian moments and spectral-measure passage are analytic proofs
here (using the earlier corrected coherent-node Haar CLT). These
claims do not solve continuum spacetime evolution or the LQG
Hamiltonian constraint. No new-literature priority is asserted.
