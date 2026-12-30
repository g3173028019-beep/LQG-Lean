[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A positive boundary degree restores the physical Schwarzschild graviton parity equivalence at a generic fixed wall

The two special *static* Robin/Dirichlet pairings in the preceding Schwarzschild note are not a no-go for a physical wall that can store reversible energy. For every ordinarily stable axial Robin choice b≥0 at x=a, the full positive-frequency axial dynamics is exactly unitarily equivalent to a polar bulk field **plus a single positive kinetic point mass on the boundary trace**. This is an actual intertwinement of self-adjoint operators and their Fock spaces, not substitution of a frequency-dependent Robin constant into a self-adjoint bulk domain. Conversely the sign of the required response rules out a broad passive completion for b<−w. It is an illustrative inner-boundary benchmark; no assertion that an LQG horizon literally carries this mass.

Let H_−,H_+,A=∂_x+W and Ω>0 be the true exterior Schwarzschild Regge–Wheeler/Zerilli quantities of the previous note, with x≥a and w=W(a)>Ω. The input axial wall is q'(a)=b q(a), a real, energy-independent Robin condition. The formal Darboux transport of a wave of spectral energy E requires the polar impedance

    y'(a)=[w−(E+Ω²)/(b+w)] y(a).

The explicit E dependence makes this unsuitable as an ordinary fixed-domain separated boundary condition on bulk L² alone. Set d=b+w, μ=1/d, σ=w−μΩ². If b≥0, both μ and σ are positive (w>Ω). Use the physical polar Hilbert space K=L²([a,∞)) ⊕ C with norm ||y||²+μ|z|². On the regular domain z=y(a) define

    H_edge(y,z)=(H_+y, [σz−y'(a)]/μ).

The real wave boundary equation is μ z̈+σz=y'(a). Its energy contains the actual boundary term [μ|ż|²+σ|z|²]/2. Its derivative cancels the bulk flux −Re(conj(ż)y'(a)); the wall need not be absorbing to change its reflection phase. In the completed kinetic Hilbert space z is a genuine endpoint degree; on the smooth form and operator domains it equals the trace and is not a detached independent oscillator.

## The closed operator giving an exact positive-metric completion

Take B:L²→K on H¹ with

    Bq=(q'+Wq, d q(a)).

It is densely defined and closed since W is bounded, the first component controls the H¹ derivative, and the trace is H¹-continuous. Integration by parts gives

    Dom B*={(y,z): y∈H¹, z=y(a)},     B*(y,z)=−y'+Wy.

The endpoint condition comes from −conj(q(a))y(a)+μd conj(q(a))z. This trace-coupled domain is dense in K; a shrinking smooth boundary bump can approximate an independent endpoint entry in the kinetic norm. Thus B*B=H_(−,b)+Ω² with exactly q'(a)=b q(a), and BB*=H_edge+Ω² with the indicated regular H² bulk domain and z=y(a). One can independently read the input Robin term from ||Bq||²=||q'+Wq||²+d|q(a)|², since integration of the cross derivative leaves −w|q(a)|² and d−w=b.

For b≥0 the true axial half-line operator is nonnegative. Therefore B*B≥Ω² I and Ran B is closed. Ker B* is trivial since the A*-null bulk solution exp(∫W) grows at +∞ and the boundary component is its trace. Hence

    U_edge=B(H_(−,b)+Ω²)^(-1/2): L²→K

is an onto real unitary intertwining H_(−,b) with H_edge. Applying it to both energy-normalized canonical data q,p preserves the symplectic form and complex positive-frequency structure; its second quantization maps the corresponding physical Fock theories with no missing oscillator or negative branch. In particular H_edge is self-adjoint and nonnegative. Terminal Robin response alone would not have established completeness or the boundary component of the norm. For ℓ=2 and r_wall=3M, ordinary axial Neumann b=0 gives w=55/(27M), Ω=2/M, hence μ=27M/55 and σ=109/(1485M), both positive.

## Why the sign and the point mass are not arbitrary in a passive completion

More generally let a proposed real conservative scalar-trace boundary carry direct kinetic mass μ₀≥0, stiffness σ₀, and any finite-dimensional positive-metric auxiliary coordinates ξ with stiffness matrix D self-adjoint and linear displacement coupling c to the trace. Diagonalize the kinetic metric first. Eliminating these coordinates at E away from their poles gives

    b_eff(E)=σ₀−μ₀ E−〈c,(D−E)^(-1)c〉,
    b_eff'(E)=−μ₀−||(D−E)^(-1)c||² ≤ 0.

The sign refers throughout to the derivative in *increasing* tortoise coordinate on this right half-line. Since the true Darboux response has derivative −1/d, for d<0 it cannot be supplied by this or any analogous positive passive bath on a pole-free interval, even if some spring constants themselves are negative. For d>0, matching the exact affine response throughout an open regular interval forces μ₀=1/d, σ₀=w−Ω²/d and c=0 up to uncoupled spectators within this model: the rational resolvent term vanishes at large complex E and its poles have nonnegative spectral weights, so a nonzero c cannot give an identically affine correction. This is a minimality/obstruction for the stated linear trace-coupled conservative model, not a ban on arbitrary nonlocal walls, velocity couplings, multiple boundary traces, indefinite metrics or frequency-dependent active control. At d=0 the previous exceptional static Dirichlet partner and the true axial unstable mode apply instead; there is no limit formula with an ordinary finite point mass.

The familiar Schwarzschild Darboux inputs are those of [Glampedakis, Johnson and Kennefick](https://arxiv.org/abs/1702.06459). Kernel file ALSchwarzschildParityEdgeMass.lean checks the signed endpoint Green term, completed norm, self-adjoint boundary product, energy-dependent response, energy exchange identity, passive single-pole secant and exact quadrupole example. Domain, polar factor, and finite passive realization arguments are analytical; this is a regulated true linearized GR comparison, not the nonperturbative gravitational Hamiltonian.
