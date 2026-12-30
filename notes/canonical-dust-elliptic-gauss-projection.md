[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact parity-covariant Gauss projection at fixed physical holonomies: uniform analytic inverse and higher-order regular starts

The previous general exact Gauss lift solved independent incoming-link rotations, leaving physical source fluxes unchanged. Here is a complementary exact gauge-covariant construction which leaves every **sampled physical link holonomy unchanged**, adjusts only physical fluxes by the minimum-norm correction, and has a rigorous complete even-power consistency expansion on smooth analytic irreducible connection data. It is useful for higher-order original regular graph-to-GR comparisons and exact preparation of nonuniform holonomy/evolving geometry, without a nonsymmetric incoming-edge bias. It introduces no new Hamiltonian; after this initial exact constraint solution the original positive roots propagate normally.

## The actual discrete covariant divergence and its elliptic projection

On the periodic material cube with positive edge spacing μ, let physical normalized SOURCE flux P_i(v)=physical flux/μ², and holonomy h_i(v) along v→v+μe_i. Write U_i(v)=Ad(h_i(v)), an orthogonal rotation in the physical color inner product. The exact normalized lattice Gauss residual is the linear operator in P

    (L_μ P)(v)= μ^(-1) Σ_i [P_i(v)−U_i(v−μe_i)^(-1) P_i(v−μe_i)].

Thus G=0 exactly iff L_μP=0; the normalization removes the trivial leading orientation spacing factor. This is the actual incoming-target transported flux, not a coordinate difference without parallel transport. Use the physical inner products μ³Σ dot products on source edge color vectors and on vertex color vectors. The exact adjoint by shifting the second term is

    (L_μ^* u)_i(v)= μ^(-1)[u(v)−U_i(v)u(v+μe_i)].

It is minus the actual covariant forward discrete gradient. In particular the normal operator Q_μ=L_μ L_μ^* is the positive self-adjoint finite covariant graph Laplacian,

    Q_μ u(v)= μ^(-2) Σ_i [2u(v)−U_i(v)u(v+μe_i)
                              −U_i(v−μe_i)^(-1)u(v−μe_i)].

For sufficiently fine meshes in the regular irreducible case proved below, Q_μ is invertible. Given any initial analytic midpoint sample P^sam of the prescribed smooth continuum Gauss data, set

    u_μ=Q_μ^-1 L_μ P^sam,
    P^G=P^sam−L_μ^* u_μ.                                    (1)

This is an EXACT Gauss zero configuration on the finite graph: L_μP^G=0, with every h_i left identical. It is also the unique closest flux correction in the physical source-vector norm, because the subtracted term lies in the range of L_μ^* and is orthogonal to ker L_μ; any other exact flux differs by a kernel vector and the Pythagorean identity gives the minimum. The use of physical source flux norm instead of bare canonical log-coordinate momentum is important: under lattice gauge rotations P_i transforms by the adjoint at its source and h transforms by its two endpoint factors. Both inner products and L,L^*,Q are genuinely equivariant. Therefore (1) is gauge covariant under EVERY finite lattice SU(2) gauge transformation, not merely smooth continuum ones or a specially chosen frame.

## Uniform discrete gap from continuum irreducibility (no fictitious inverse of gauge zero modes)

Assume the sampled smooth analytic connection A on the real torus has no nonzero periodic covariantly constant adjoint vector. This is the precise irreducibility needed, not a generic gauge-fixing determinant claim. It holds, for example, on the actual large-contrast expanding plane reference at a point with two nonparallel curvature axes: a covariantly parallel vector would have to commute with both independent curvature generators there and hence vanish; parallel propagation on the connected torus makes it identically zero. Work if desired in a compact family/time interval with this irreducibility retained, so the constants below can be chosen uniformly by a compactness argument. Flat or reducible A requires a pseudoinverse treatment and possible small eigenvalues, not this stated uniform invertibility theorem.

Let all discrete norms use minimal Fourier frequencies on the periodic quotient and physical μ³ quadrature. The plain forward difference D_i has multiplier (e^(ik_i μ)−1)/μ with modulus between (2/π)|k_i| and |k_i| on each minimal frequency range. Since U_i=I+O(μ) uniformly for the fixed smooth physical connection, L_μ^*u is minus the ordinary forward gradient plus a bounded connection coefficient multiplying a shift of u. Thus if the desired gap failed, there would be normalized vertex fields u_μ with ||u_μ||_2=1 and ||L_μ^*u_μ||_2→0. The ordinary discrete first derivative norms would then be bounded. Their trigonometric interpolants have uniform H¹ norm on the unit torus; compact Rellich gives a subsequence converging strongly in L² to a unit vector u. Testing L_μ^* against smooth vector fields and using exact transposition, bounded weak derivative convergence and actual smooth connection consistency show the limit covariant gradient vanishes weakly. The first-order parallel system, with smooth coefficients, implies u is its smooth covariantly constant solution (iterate derivatives or elliptic regularity), contradicting the assumed irreducibility. Hence there is a fixed c>0 such that

    ||L_μ^*u||_2²≥c||u||_2²

for all vertex fields at sufficiently small real μ. In particular Q_μ invertible with inverse L² norm ≤1/c, independent of the number of cells. If uniformity failed along a compact regular connection family, take a converging connection subsequence and repeat the argument at its irreducible limit.

## Elliptic H² and uniform analytic weighted inverse

The same actual stencil gives a simple uniform H² estimate. Put Q_flat for the ordinary positive central difference Laplacian. In Q_μ−Q_flat expand each term around u(v) to get ordinary one-difference shifts with coefficients (I−U_i)/μ, (I−U_i(v−μe_i)^-1)/μ, plus the zeroth-order coefficient Σ[2I−U_i−U_i(v−μe_i)^-1]/μ². All these have uniformly bounded fixed derivatives and analytic norms on a positive reserve strip: the first two denominators cancel by U=I+O(μ), while in the latter the signed first-order terms cancel up to the O(μ²) centered connection difference. These are exact expansions of the actual discrete operator, not neglect of a variable highest-order part. Hence ||(Q_μ−Q_flat)u||₂≤C(||Du||₂+||u||₂). Fourier elliptic estimates for Q_flat and the elementary interpolation inequality ||Du||≤δ||u||_(H²)+C_δ||u|| absorb the first-order correction, giving

    ||u||_(H²_μ) ≤ C [||Q_μ u||₂+||u||₂] ≤ C' ||Q_μ u||₂.

Here H²_μ may use ordinary minimal-frequency polynomial weight; the symbol comparison justifies the equivalence. Higher fixed Sobolev orders follow from differentiating the actual shift products if necessary.

For quantitative analytic regularity let M_ρ multiply each minimal Fourier mode by exp(ρ|k|₁). Shifts and ordinary differences commute with it. Multiplication by a sampled analytic coefficient a has discrete convolution coefficients with uniformly bounded weighted ℓ¹ norm on a reserve strip (aliasing is bounded by the original analytic continuum Fourier weights). The quotient triangle inequality gives | |k|₁−|l|₁ |≤|k−l|_(min,1). For small ρ the operator difference `M_ρ a M_ρ^-1−a` has L² norm at most Σ_q |a_q|(exp(ρ |q|)−1)≤Cρ, uniformly in μ. Apply this to all bounded analytic first/zero-order coefficients above; Q_flat commutes exactly with M_ρ. Therefore

    ||M_ρ Q_μ M_ρ^-1−Q_μ||_(H²_μ→L²) ≤ C ρ.

Choose a fixed positive ρ small enough compared with the already uniform inverse bound. A convergent Neumann series then yields uniform bounded inverse of the conjugated operator L²→H²_μ, i.e. Q_μ^-1 maps the weighted analytic L² norm to its weighted two-derivative norm uniformly in real μ. With a fixed spare strip shrink, Cauchy-Schwarz from weighted ℓ² to ℓ¹ gives the needed discrete Wiener analytic estimates for the corrected flux and any chosen fixed derivatives; the constants are independent of mesh. L_μ^* uses only one difference plus bounded analytic coefficients, so the same weighted estimates control it. The continuum covariant Laplacian Q_0 has the corresponding gap and analytic inverse by the identical Fourier conjugation perturbation argument (or its analytic elliptic regularity); no external continuum gauge choice is imposed by this projection.

## True midpoint parity and correction through every fixed even order

Use the actual signed-edge midpoint canonical sampling of canonical-dust-midpoint-parity.md: normalized physical P^sam is obtained from midpoint Darboux j by the analytic dexp conversion of the true sampled link angle. This precise placement is important. For smooth continuum Gauss data the original normalized residual L_μ P^sam converges to the continuum covariant divergence zero. Under signed spacing reversal the same unoriented link is traversed backwards, h→h^-1 and the physical normalized flux is transported by Ad(h^-1) (with the original signed-mesh convention where the sign is in μ). At each vertex the Gauss numerator changes sign. Division by signed μ cancels it. This link reversal transport is an ISOMETRY of the physical flux norm, and L_μ on corresponding orientation-reversed source fields is unchanged as a vertex operator. Thus its adjoint transforms by the same isometry, Q_μ is even under the signed mesh test, and the full projection (1) commutes with that orientation reversal. This establishes parity for the corrected canonical midpoint momentum, keeping the actual connection samples fixed. Unlike selecting independent incoming-only corrections, this symmetric minimum-norm projection does not introduce an uncontrolled odd mesh bias.

On smooth analytic TEST fields the exact shift and Ad expressions are holomorphic in a signed small spacing after removal of divided differences; their coefficients have uniform fixed-order Taylor remainder estimates on a spare strip. Thus the normalized actual sampled residual has an even series with leading order μ²,

    g_μ=μ² g_2+μ⁴ g_4+...,

and Q_μ=Q_0+μ² Q_2+... on smooth tested vertex fields. Do NOT assume holomorphic dependence of the inverse on a complex mesh with varying finite lattice dimension. For each fixed integer k solve continuum analytic elliptic recursions for the tested coefficients

    Q_0 u_2=g_2,
    Q_0 u_(2j)=g_(2j)−Σ_(l=1)^(j-1) Q_(2l) u_(2j−2l).

Use smaller reserve strips as needed for the finitely many smooth derivatives; the fixed Q_0 inverse is available by the stated irreducibility and analytic inverse estimate. The finite tested sum `u^(k)=Σ_(j≤k) μ^(2j) u_(2j)` then has actual discrete residual Q_μ u^(k)−g_μ=O(μ^(2k+2)) on a fixed smaller strip for any real mesh, including the literal shifts. The already proved uniform real-mesh analytic inverse yields the SAME error for the exact solution u_μ−u^(k) in the indicated weighted H² norm. Applying L_μ^* and the exact analytic dexp inverse to the corrected flux proves an all-fixed-orders EVEN expansion of the true Gauss-corrected midpoint momentum, on the regular irreducible data. This is a rigorous finite-asymptotic statement, NOT convergence of a formal infinite series or uniform complex-mesh analyticity of its inverse.

In particular the norm error of (1) is O(μ²) including all required fixed derivatives. The actual local physical flux and volume/energy signs remain regular for sufficiently fine meshes; holonomies are literally unchanged by this correction, not merely close. Parameter derivatives for any fixed small analytic family with irreducibility margin follow by the same uniform inverse and analytic parameter Neumann series (or differentiating the finite linear systems with uniform bounds). This is directly applicable to the previous genuine strongly nonuniform analytic Gaussian graph-to-GR comparison and initial total mass/volume calibration, and allows true high-order symmetric initial-data expansions for those regular families. It is a preprocessing solution of the ORIGINAL Gauss constraint only; no projection is repeated during the original free physical evolution, and no Brown dynamical instability is thereby removed. For reference connections with genuine parallel adjoint zero modes, the uniform inverse theorem stated here does not apply without appropriate treatment of the kernel and nearby small eigenvalues.

**Proof scope:** stock Lean checks exact projection residual, orientation sign, even inverse recursion coefficients and elementary inverse perturbation arithmetic. The original physical gauge-covariant adjoints, discrete compactness gap, elliptic estimates, analytic Fourier conjugation and fixed-order tested expansion are analytical proofs above.
