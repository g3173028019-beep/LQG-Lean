[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Ordinary unweighted group averaging at the original all-mode scheme-A Gowdy clock threshold

**Result.** In the exact original hybrid scheme-A Gowdy T³ model, on each compact transverse interval J contained in the explicit small nonzero |S| range of [the previous transverse positivity theorem](scheme-a-gowdy-small-transverse-zero-threshold.md), the actual full signed constraint has an ordinary continuous scalar spectral density in an energy neighborhood of zero for a dense class of ordinary smooth transverse/clock profiles with finite Hilbert-tensor values. No |D|^(1/2) flux normalization and no restriction of these profiles away from D=0 are required. Their ordinary group-averaged physical pairing is the complete coarea pairing of the true spectral measures, including every spectral type of the full interacting K_S. There is no extra threshold atom or divergent contribution on this class. The original infinite perturbation-mode cutoff and ordinary zero-window limit can be taken simultaneously at arbitrary relative rates. Each fixed s fibre uses its uniquely self-adjoint original signed source, not an arbitrarily selected finite signed matrix.

The mechanism is an actual transverse **spectral average** of the noncommuting complete Gowdy pencil. It does not require that a fixed-s fibre separately have any continuous density at zero. In particular it does not solve the distinct massive longitudinal inflaton's signed-domain problem or scheme B. This extends the earlier genuine *flux-normalized* joint cutoff/threshold result to ordinary unweighted tests, precisely where local inverse-square-root spectral weighting was previously unresolved.

## Original source, existing physical Hilbert construction and the exact positive slope

The primary original source is Garay, Martín-Benito and Mena Marugán, [1005.5654, *Inhomogeneous Loop Quantum Cosmology: Hybrid Quantization of the Gowdy Model*](https://arxiv.org/html/1005.5654), especially Eq. (29), the scheme-A sector discussion and §V. In §V.2 the authors themselves identify the noninvariance of the original polynomial state domain under successive interaction/free-energy applications, and supply an initial-data physical inner product by observable reality conditions. We retain that original ordering and all original modes. The [original detailed scheme-A block proof in this project](../canonical-gowdy-hybrid-constraint.md) established the actual essential self-adjointness by scalar block-Jacobi Carleman, using the true self-adjoint Fock onsite oscillators, without assuming their products are well-defined on a common invariant occupation core. The present result uses this established source theorem; it is not another Fock representation or a new extension.

The supplied papers [1006.2369v2](https://arxiv.org/html/1006.2369v2), [1012.3713v1](https://arxiv.org/html/1012.3713v1) concern the improved Bianchi-I dynamics and corresponding Gowdy scheme B, with genuine volume initial data and more complicated anisotropy superselection sectors. Their initial-data quantization and observable-reality physical Hilbert construction are not the same spectral-pencil assertion as the scheme-A calculation here. We do not transfer a physical inner product of initial data from one scheme to another, nor claim the present spectral pairing has already been matched to the original formal volume-initial-data solution coefficients in either scheme. The general ESA criterion in [1805.08644v5, Appendix C](https://arxiv.org/html/1805.08644v5#A3) requires a positive comparison-operator graph bound and commutator form bound; its specific application is the two-valent vertex sector, not this full coupled hybrid inflaton. The distinct gauge-invariant perturbation Hamiltonian of [1503.03907v2](https://arxiv.org/html/1503.03907v2) is likewise not substituted for the present original vacuum Gowdy model.

Use precisely the true transverse spectral variables S=ωσ+ωδ, D=ωσ−ωδ, the ordinary Lebesgue-normalized measure (1/2)dS dD, and the fixed-positive θ semilattice. On either sign of S the actual phase-gauged full fibre is

    C_(S,D)=K_s+D²/(2γ²),    s=|S|>0,
    K_s=s T+H_A+s² D_0,
    H_A=diag(A_n H0),        D_0=diag(B_(0,n) Hint)−c0 I,
    c0=1/(2γ²)>0.

All original coefficients and the original momentum-zero Fock space are unchanged. T is the true infinite volume hopping, H0 the original all-mode energy, Hint the original full pair interaction. The ordinary finite-mode approximants K_(s,M) retain the same original free spectators and remove only the actual tail of Hint as in the existing proofs. The original finite-volume/finite-occupation core is a core of each unique self-adjoint operator and the full cutoff converges there uniformly for s in a compact set. In particular the present block-Jacobi closure is a specification of an original signed graph, not a chosen positive master.

Denote A_min=inf_n A_n>0, B_max=sup_n B_(0,n)<∞, and recall the exact upper form bound on the interaction:

    ⟨f,D_0 f⟩ ≤ B_max (2 h+2 sqrt(ζ(3))||f|| sqrt(h))−c0||f||²,
    h=⟨f,H0 f⟩.

This was proved by the true pair annihilation/creation sum and Cauchy–Schwarz; removing an original Hint tail cannot enlarge the upper bound from that proof. It therefore holds with identical constants for D_(0,M). The previous completed-square estimate gives an explicit s_*>0 such that for every 0<v<s_*,

    H_A/v²−D_0 ≥ c I,       c=c0/2,

as a quadratic form on the original separated core, and **the same for every actual cutoff**. This is an inequality on the needed core, not an inference from eigenstate positivity alone. The earlier small-s theorem located absence of threshold eigenvectors almost everywhere. Here the definite slope yields uniform spectral averaging of **continuous and point masses together**; no eigenbranch differentiability is assumed.

## Exact transverse spectral average of the full uncompressed operator

Fix a compact interval J inside (0,s_*), then choose an open diameter interval (a,b) with 0<a<min J≤max J<b<s_*. Use its complex upper half-disc. Write z=u+iv there (v>0); in particular u>a and a<|z|<b. Choose y_0>0 with y_0/a²≤c/2. Let y≥−y_0 and ε>0 be real.

For clarity first compress T,H_A,D_0 to a finite original core subspace F_L. These subspaces exhaust the actual finite-volume/finite-occupation core; let P_L be the Hilbert projections. On F_L define the actual coefficient pencil

    L_L(z;y,ε) = T_L+(H_(A,L)+y I−iε I)/z+ z D_(0,L).

This is only a proof device for a uniform form/analytic inequality. There is no fit to a signed finite matrix or boundary selection. The exact imaginary part is

    Im L_L(z;y,ε)
       = −v [H_(A,L)/|z|²−D_(0,L)+y I/|z|²]−ε u I/|z|²
       ≤ − (c/2) v I − ε u I/|z|².

The first identity is direct imaginary part algebra, because the three true real-symmetric matrices are self-adjoint. The inequality is exactly the positive slope at |z| and the lower y bound. It holds uniformly in L and every original cutoff M. Hence L_L is invertible throughout the half-disc and ||L_L^(-1)||≤2/(c v), since the imaginary form gives a lower bound on its norm action. For real s∈(a,b) the ε term gives invertibility as well. The same argument bounds the inverse near the remaining boundary for fixed ε>0 since u≥a and |z|≤b; no uncontrolled boundary singularities are used in the next step.

For any fixed core or Hilbert vector f put f_L=P_L f and define

    u_L(z)=Im⟨f_L,L_L(z;y,ε)^(-1)f_L⟩ ≥0.

This is a nonnegative harmonic function in the half-disc. Its positivity follows from the exact ordered identity Im L_L^(-1)=−L_L^{-*}(Im L_L)L_L^(-1), not from entrywise real matrix positivity. It is bounded for fixed ε>0 including the lower boundary, as just checked. Pick one fixed interior point z_0 with positive imaginary part. Then u_L(z_0)≤2||f||²/(c Im z_0), uniformly in y,ε,L and cutoff. The conformal map

    g(z)=((z−a)/(b−z))²

takes the upper half-disc to the upper half-plane, its diameter into the positive real axis. At z_0 the standard harmonic measure on that real diameter has density

    P_(g(z_0))(g(s)) g'(s),
    P_(x+i v)(t)=v/[π((t−x)²+v²)].

It is strictly positive and continuous on J, hence bounded below by a constant depending only on this fixed geometry of the parameter interval. Nonnegativity of u_L on the entire boundary and the harmonic measure formula (or the usual maximum principle for this bounded harmonic function) now give

    ∫_J u_L(s) ds ≤ C_J ||f||².

At real s, the exact matrix identity is

    s L_L(s;y,ε)=K_(s,L)+y I−iε I.

Since s≥a, dividing by s and writing the ordinary Abel filter r_ε(t)=ε/[π(t²+ε²)] proves

    ∫_J ⟨f_L,r_ε(K_(s,L)+y)f_L⟩ ds ≤ C_J' ||f||².               (1)

The constant is independent of L,y≥−y_0,ε>0 and the genuine finite-mode cutoff. This estimate is the actual noncommuting pencil estimate, not a fictitious affine scalar spectrum.

To remove the finite core compression fix s,y,ε and either one actual original cutoff M or the uncut full operator. Extend the finite compressed K_(s,L) by, e.g., zero on the perpendicular complement solely for this convergence argument. On each vector of the common original core it converges in graph action: the vector belongs to some F_L and P_L K_s f→K_s f in the true Hilbert space. Since the **actual** original K_s closure is self-adjoint and that core is graph dense, the uniformly bounded resolvents converge strongly on the dense range of the core under K_s−i, hence everywhere. Thus r_ε(K_(s,L)+y) on f_L converges to the actual full operator's readout on f. For fixed ε, dominated convergence in s is justified by the uniform (π ε)^(-1) bound; the parameter functions are measurable by the same core resolvent convergence. Passing in (1) yields

    sup_(y≥−y0, ε>0) ∫_J ⟨f,r_ε(K_s+y)f⟩ ds ≤ C_J'||f||².       (2)

Exactly the same bound holds for every original full-spectator K_(s,M), with no M-dependent constant. The proof did not take any complex-domain limit of the unbounded operator or assume that D(K_s) is independent of s. Only actual self-adjointness and its common-core graph were used to pass at real s and fixed nonreal energy. No finite Cayley interpolation appears.

In particular the finite averaged spectral measure ν_f(I)=∫_J⟨f,E_I(K_s)f⟩ds has a bounded Radon–Nikodym density on the neighborhood (−∞,y_0) of the negative spectrum and zero, with bound from (2). This follows by integrating the nonnegative Poisson kernels against a continuous compact energy test supported there and letting ε→0; the approximate identity converges on the genuine finite spectral measure. The identical statement and bound hold under each true cutoff. It is a statement of transverse parameter averaging, **not** a claim that every fixed s possesses such a density.

## Ordinary clock threshold estimate without any flux factors

Consider the following dense genuine kinematical class on J with arbitrary bounded compact clock support, with no condition at D=0:

    F(S,D)=Σ_(i=1)^l g_i(S,D) f_i,

where g_i are smooth compact scalar functions supported inside the chosen nonzero transverse interval and in a finite D interval, and f_i arbitrary vectors of the original balanced geometry×all-mode Fock Hilbert space. One may further restrict f_i to the finite genuine source core if desired. The same definition applies to the other sign of S. All statements include the ordinary source transverse factor 1/2. No flux amplitude is multiplied into F.

At physical energy E with |E|<y_0/2, put y=D²/(2γ²)−E. Then y≥−y_0. The finite-energy positive operator C's Abel readout with actual D acts diagonally as r_ε(K_s+y); the same holds for the true all-mode cutoff. At any fixed D, Cauchy–Schwarz on the finite tensor sum and boundedness of its scalar coefficients, followed by (2), bounds its positive S-integrated expectation by a constant depending on this fixed test but independent of D,E,ε,cutoff:

    ∫_J ||r_ε(K_s+y)^(1/2)F(S,D)||² dS
      ≤ l Σ_i ||g_i||_∞² C_J' ||f_i||².

Therefore the genuine unweighted ordinary small-clock part satisfies the uniform bound

    ⟨1_(|D|≤δ)F,r_ε(C−E) 1_(|D|≤δ)F⟩ ≤ C_F δ.            (3)

The actual 1/2 transverse change-of-variables factor is included in C_F. This also holds for every original C_M. The off-diagonal version for two such tests follows by positivity and Cauchy–Schwarz or polarization. Thus the true D=0 threshold region has uniformly vanishing ordinary zero-window contribution on this dense class, no matter how one removes the UV cutoff or narrows the energy window. A nonuniform moving sequence of transverse probes converging to an exceptional individual s is not covered; neither is an arbitrary L² transverse section with uncontrolled values at the clock threshold.

The estimate is equivalently a quantitative solution of the inverse-square-root coarea singularity after the **actual transverse** integration. For a fixed f, the density bound for ν_f gives

    ∫_J ∫_(−δ²/(2γ²)<λ<0) |λ|^(−1/2) d⟨f,E_λ(K_s)f⟩ ds
       ≤ C_f δ

(up to fixed physical constants). For finite tensor profiles the same bound follows by bounded coefficients. This is not implied by absence of a zero eigenvalue alone: it uses the quantitative noncommuting spectral average. There is no artificial modification of the bare canonical clock measure.

## Continuous ordinary full constraint density, including zero

We now show more than bounded Abel filters. Write η_F for the actual finite scalar spectral measure of the full direct-integral constraint C on this test F, and use the true analogous measure η_(M,F) for C_M. Choose a smooth scalar clock cutoff 0≤χ_δ(D)≤1, zero when |D|≤δ and one when |D|≥2δ, monotone as δ decreases. It is an analytic aid, not a measurement in the defined physical state. The exact spectral measures of χ_δ^(1/2)F and (1−χ_δ)^(1/2)F add to η_F, since the original C commutes with D. Likewise for every C_M.

The first measure has a bounded continuous ordinary density in energy. Indeed on each sign D make the honest coarea change y=D²/(2γ²). Its Jacobian is

    dD/dy = γ²/|D|.

At λ a genuine K_s spectral value, evaluate the finite scalar products of test profiles at D=±sqrt(2γ²(E−λ)), with this Jacobian and χ_δ(D); use zero whenever E−λ≤0. On the compact clock support away from zero these scalar coefficients are bounded continuous functions with a common modulus of continuity in E uniform in S. The spectral theorem and the true S integral therefore produce the density p_(F,δ)(E), continuous in E. This applies to each cutoff p_(M,F,δ) with the same bounds. No individual fibre density is required: the D variable was integrated for its own actual spectral measure.

The second, small-clock measure has a Radon–Nikodym density bounded by C_F δ on the energy interval |E|<y_0/2. To see this directly, its Poisson regularization is bounded there by (3) with 2δ. Integrating it against every smooth nonnegative energy test supported in the interval and passing ε→0 via the Poisson approximate identity proves domination of the measure itself by C_F δ times Lebesgue measure. The same holds uniformly for the exact small-clock cutoff measures. Thus for δ′<δ the difference of the two away-threshold densities p_(F,δ′)−p_(F,δ) is nonnegative and bounded by C_F δ almost everywhere in the interval; because it is continuous the bound is pointwise. The difference inequality for the cutoff densities is uniform in M. Consequently the functions p_(F,δ) converge locally uniformly to a continuous p_F(E) on this whole neighborhood, and by the measure decomposition it is a genuine density of the complete original spectral measure there. Each p_(M,F) is likewise continuous and has the same tail bounds. Complex cross densities follow by polarization. The zero value is exactly the ordinary coarea limit, with no missing atom or additional threshold half-copy.

For fixed δ, genuine strong resolvent K_(s,M)→K_s and the bounded continuous coarea spectral multipliers imply p_(M,F,δ)(E)→p_(F,δ)(E) for each E after bounded S integration. Their common uniform continuity modulus in E (from the scalar g_i and the fixed cutoff and Jacobian) promotes this to uniform convergence on each compact energy subinterval. Now take δ small using (3) and then M large. Thus

    p_(M,F)(E) → p_F(E)

locally uniformly near zero. In particular for any simultaneous M_j→∞, ε_j↓0 the ordinary Abel filters of the true full cutoffs converge to p_F(0). To justify this directly, the Poisson kernel averages the locally uniform continuous densities near zero, and the contribution of energy outside any fixed smaller neighborhood is O(ε_j) times the bounded total actual spectral mass ||F||². The sharp symmetric energy-window mass divided by 2ε_j gives the same value. Off-diagonal pairings follow again by polarization. This is a quantitative solution of the raw ordinary window/UV interchange on the stated original interacting parameter range, not an ordered preliminary flux probe limit.

## Actual physical inner product and relation to initial data

With the lapse group averaging convention of the earlier original scheme-A construction the physical sesquilinear pairing on these ordinary dense tests is 2π p_(F,G)(0). Equivalently it is the positive coarea pairing

    π ∫ dS ∫_(λ<0) Σ_(σ=±)
       γ²/√(−2γ²λ)
       ⟨F(S,σ√(−2γ²λ)), E_(K_s)(dλ) G(S,σ√(−2γ²λ))⟩.

For finite tensor test profiles the notation is shorthand for the corresponding matrix of actual scalar spectral measures, so no generalized evaluation of an arbitrary Hilbert vector at a spectral point is needed. The convergence, finiteness and positivity of the expression are the results above. It includes all negative spectral components of K_s, not only the independently constructed Cook scattering channel. The rescaled negative spectrum and the smooth flux-normalized description are ordinary coarea-equivalent away from the threshold. The new ordinary test space includes those regular tests and has no extra zero-weight or zero-clock atom in its completion. Thus the completed positive pairing has the same two sign branches of the full regular negative-energy physical space on the selected S interval, with exact clock phases exp(±i T sqrt(−2γ²K_s)). Nontriviality follows already from the actual previously established AC channel of the uncompressed original scheme-A operator (hence from states on open negative-energy windows).

In this precisely stated sense the unique original signed spectral realization now yields ordinary continuous zero density and an ordinary physical inner product without imposing flux normalization, discarding near-threshold clock profiles, assuming a continuous K_s density at every s, or choosing an arbitrary finite-matrix extension. The claim is local in the true transverse parameter interval, on a concrete dense ordinary test topology; no claim of equality of the physical inner product with the primary paper's formal volume-initial-data normalization is made without a proof of the corresponding trace map and its isometry. The threshold no longer gives a separate obstruction on these actual smeared probes. Large |S| where the pencil slope need not be definite, scheme-B noncompact anisotropy sectors, the massive longitudinal hybrid's full signed-domain problem, and the BO effective perturbation dynamics remain distinct.

Lean GowdySchemeAOrdinarySpectralAverage checks the exact complex-pencil imaginary numerator and cleared uniform shifted-slope budget. The essential use is the existing true original common-core self-adjointness and interaction form estimate; full positive harmonic-measure averaging, spectral measure density, genuine unweighted coarea pairing and joint cutoff limit are analytic proofs above.
