[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original negative exponential canonical matter: exact quantum reality/domain obstruction at fixed LQC volume

Primary matter source: Cailleteau et al., *Singularities in loop quantum cosmology*, arXiv:0808.0190, https://arxiv.org/pdf/0808.0190, Eqs.(1)–(3). The previous packet proved the actual effective scalar chirp and its metric/test-field limit, not the full nonperturbative matter sector. Here analyze the exact Schrödinger-quantized **matter Hamiltonian entering this original model** at a fixed nonzero spatial volume. It has a genuine limit-circle endpoint at the same divergent field direction, and its quantum boundary data affect the reflection phase and negative spectrum. This is a fixed-volume matter-operator result, not a theorem that the coupled LQC Hamiltonian constraint has the same deficiency indices or that scalar-field relational time must be treated as Schrödinger configuration time.

## 1. Actual canonical scalar matter operator and exact Bessel transformation

For fixed geometric volume v>0 the canonical Hamiltonian of the specified homogeneous source scalar, with p_φ=v φ_dot in unit lapse, is

    H_m(v)=p_φ²/(2v)+vV(φ)
          =p_φ²/(2v)−v U exp(λ_s κ φ),     U,λ_s,κ>0.

Using the usual Schrödinger representation on L²(R,dφ) gives the symmetric minimal operator on C_c^∞(R),

    H_m(v)=−ℏ²/(2v) ∂²_φ−v U exp(2aφ),    a=λ_sκ/2>0.

This has no ordering ambiguity at fixed real v. Divide by ℏ²/(2v), let V_*=2v² U/ℏ², and introduce the dimensionless positive variable

    z=(√V_*/a) exp(aφ),   dφ=dz/(a z).

For eigenvalue E of the scaled operator L=−∂²_φ−V_* exp(2aφ), the exact differential equation becomes

    z² f''+z f'+(z²+E/a²)f=0.

Thus it is the ordinary Bessel equation of order ν with ν²=−E/a². No semiclassical approximation to the negative potential or its large-field cancellation is used.

For arbitrary nonreal E the Bessel solutions at z→∞ have oscillatory magnitude O(z^-1/2) with their standard complex-order constant factors. Both independent solutions are square-integrable there in dz/z. Hence φ→+∞ is a limit-circle endpoint. At z→0, taking the square-root branch Re ν>0, one solution z^ν is square-integrable and the independent z^-ν is not, making φ→−∞ limit point. The Weyl endpoint classification therefore gives deficiency indices (1,1) for this real minimal symmetric matter Hamiltonian. In particular the usual local differential expression does not specify a unique self-adjoint operator despite the original scalar field matter being canonical, not phantom.

## 2. Exact one-parameter self-adjoint family and negative eigenvalues

Let W_φ denote the ordinary Sturm–Liouville boundary Wronskian (with derivatives with respect to φ). The reference zero-energy Bessel solutions J₀(z),Y₀(z) have nonzero Wronskian and are square-integrable at the right endpoint. The self-adjoint extensions are indexed by a real separated boundary phase χ∈[0,π), modulo π, requiring

    lim_(φ→∞) W_φ(f, cosχ J₀(z)+sinχ Y₀(z))=0

on the appropriate maximal operator domain. This is the standard one-limit-circle endpoint boundary form condition; no boundary condition is imposed at the left limit-point endpoint. For exact eigenfunctions, using the large-z asymptotics of the Bessel functions, it fixes their standing-wave asymptotic phase proportional to

    z^-1/2 cos(z−π/4−χ),

with an arbitrary complex normalization. The Wronskian limit exists because Bessel derivative asymptotics give a constant leading boundary form, and higher powers of z^-1 disappear after the ∂_φ=a z∂_z factor. Equivalently this is the zero flux condition at the divergent-field endpoint, with a freely chosen reflection phase.

For a negative scaled eigenvalue E=−a²ν², ν>0, the unique square-integrable left solution is J_ν(z), which has large-z phase cos(z−π/4−πν/2). Hence it obeys the selected endpoint condition iff

    πν/2 ≡ χ (mod π),
    ν=2(n+χ/π)>0, n integer.

These are all negative point eigenvalues because the left solution space is one-dimensional. At χ=0 the n=0 value has ν=0 and is excluded: E=0 is not square-integrable at the left endpoint (solutions constant or linear in φ asymptotically). At χ∈(0,π) one can index n=0,1,2,…; at χ=0 use n=1,2,… . The physical H_m(v) eigenvalues are exactly

    E_m,n = −(ℏ² a²/(2v)) [2(n+χ/π)]².

Every extension has an unbounded negative sequence, and different boundary phases shift the entire level family. The lack of a separate U factor in these expressions is not a missing scale: translating φ absorbs a changed positive U, and we fixed the extension convention relative to the corresponding physical Bessel coordinate z. A different convention for comparing extensions across U must be specified.

## 3. Positive-energy exact scalar reflection and dependence on endpoint data

At positive scaled energy E=a² p², p>0, use the exact independent solutions J_(ip)(z) and J_(-ip)(z). At the left they behave as the respective plane-wave carriers

    (z/2)^(±ip)/Γ(1±ip)
      = [√V_*/(2a)]^(±ip) e^(±iapφ)/Γ(1±ip).

At the right, put q=πp/2. Relative to the running phases exp[±i(z−π/4)], J_(ip) has respective coefficients exp(q),exp(−q), and J_(-ip) has exp(−q),exp(q), up to their common real amplitude. Take f=A J_(ip)+B J_(-ip), and impose the chosen endpoint standing-wave condition, whose right running coefficient ratio is exp(−2iχ). Solving the actual two complex linear equations gives

    B/A = [1−e^(-2iχ)e^(-πp)]/[e^(-2iχ)−e^(-πp)].

The denominator is nonzero at every p>0. Because the complex phase lies on the unit circle, numerator and denominator have equal modulus. Thus, taking the left e^(iapφ) carrier as incident, its exact reflection coefficient is

    S_χ(p) = (B/A) [√V_*/(2a)]^(-2ip)
                         Γ(1+ip)/Γ(1−ip),   |S_χ(p)|=1.

This is the actual scalar spectral reflection for the fixed-volume extension; it depends on χ even though the local differential operator and source scalar Hamiltonian are identical. Positive energies belong to the essential spectrum by the usual Weyl sequences localized far at φ→−∞ where the negative exponential potential decays uniformly. They have no square-integrable eigenstate because the two independent left asymptotic plane waves have nondecaying modulus in φ (the coefficient combination cannot vanish identically). We need no assertion of a full spectral type theorem or coupled constraint scattering to establish the displayed exact reflection amplitudes for the generalized positive-energy modes.

## 4. Meaning for the original divergent scalar branch and remaining constraint gap

The effective canonical source solution drives φ→+∞ in finite proper time. In the fixed nonzero-volume matter differential expression this is precisely the limit-circle direction where standard unitary quantum evolution requires extra endpoint specification. The original local scalar action alone does not fix the self-adjoint boundary phase of this restricted operator. The exact negative eigenvalues and positive reflection coefficient make that dependence quantitative instead of a generic warning about singular potentials.

The actual coupled LQC constraint is not this fixed-volume Hamiltonian: it superposes/discretely couples geometries, may use φ as relational clock, and its physical Hilbert space and admissible constraint domain must be defined from that coupled operator. Coupling could change the endpoint analysis. In particular one must not infer the full quantum theory singular, or that this parameter is necessary for every coupled quantization, from the fixed-volume result. Conversely, any proposed argument that obtains full uniqueness merely by assuming the matter differential operator is essentially self-adjoint *at each fixed positive volume* would fail for the actual source negative exponential model. This fills a concrete matter-operator reality gap while leaving the coupled physical operator question explicit.

Lean boundary: LQCNegativeExponentialMatterReality.lean records the exact Bessel chain coefficient and unit-circle reflection norm algebra. Limit-point/circle classification, self-adjoint boundary form, Bessel eigenvalues and scattering amplitudes are analytic proofs separate from finite kernel validation.
