[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual AWE massless-scalar Bianchi I high-volume WDW spectral correspondence

Primary source: Ashtekar–Wilson-Ewing, arXiv:0903.3397 (https://arxiv.org/pdf/0903.3397), Eqs.(3.35)–(3.37) actual positive-octant constraint and (4.10)–(4.12) its slowly-varying comparison. This generalizes the explicit compensated prime sampling in the preceding AWERegularAnisotropyBand packet to a growing volume band and proves a scalar-clock spectral correspondence. It is a convergence theorem for actual original finite-volume compressions and specially prepared states, not an identification of the full unbounded self-adjoint constraint.

## 1. Exact rescaled stencil in logarithmic coordinates

Use v∈{2+4n} with v>4, far from the orientation-changing boundary, q=log(v/N), x=log λσ, y=log λδ, and rescale

    Ψ(v,x,y)=2 Φ(q,x,y)/√v.

The factor 2 compensates the volume lattice spacing 4 when comparing the original counting norm to L²(dq dx dy): ∑_v (4/v)|Φ(log(v/N))|² is a logarithmic Riemann sum. The original scalar clock sign convention is ∂_T²Ψ=−ΘΨ. In the regular angular representation of the exact six rational translations, Eq.(3.35) gives on the rescaled wave function

    (√v/2) Θ Ψ
      = −(πG/2) v [(v+2)(S_4^+−S_0^+) + (v−2)(S_4^-−S_0^-)] Φ,

where every S is the exact source sum of six translations, with q shifted for S4 and unchanged for S0. This equality is in the interior of any volume band; artificial boundary rows will never enter the following consistency test on fixed compact-support functions.

Write t=2/v. Define p(t)=log[(1+2t)/(1+t)], b(t)=log(1+t), d(t)=log(1+2t)=p(t)+b(t). Then S4^+ is the sum of translations by

    (d,p,b), (d,p,0), (d,b,p), (d,b,0), (d,0,b), (d,0,p)

in (q,x,y). S0^+ is the sum by

    (0,b,−b), (0,b,0), (0,−b,b), (0,−b,0), (0,0,−b), (0,0,b).

The two minus operators are exactly the same functions at −t. Let D(t)=S4(t)−S0(t). For compact smooth Φ we can Taylor expand each displacement at t=0, uniformly on compact ranges of q,x,y:

    p=t−3t²/2+O(t³),
    b=t−t²/2+O(t³),
    d=2t−2t²+O(t³).

The sum of six forward first moments is (6d,2d,2d); the zero-step first moments cancel. Define A=12∂q+4∂x+4∂y. The first moments therefore contribute (t−t²)A. The leading second moments contribute t²Q with

    Q=12∂q²+8∂q∂x+8∂q∂y+4∂x∂y.

For example the six leading forward vectors divided by t are (2,1,1) twice, (2,1,0) twice, (2,0,1) twice; the six zero-step vectors are (0,1,−1),(0,1,0),(0,−1,1),(0,−1,0),(0,0,−1),(0,0,1). Half the difference of the squared directional derivative sums is precisely Q. Thus

    D(t)Φ=t AΦ+t²(−A+Q)Φ+t³ EΦ+O(t⁴)

for an irrelevant third-order local differential operator E (Taylor through third order with bounded fourth). The weighted combination (1+t)D(t)+(1−t)D(−t) is even in t, and the drift cancels at second order, giving 2t²Q+O(t⁴). Consequently the rescaled actual difference operator equals

    Θ_W Φ + O_Φ(v^(-2)),
    Θ_W=−16πG(3∂q²+2∂q∂x+2∂q∂y+∂x∂y).

This matches source Eq.(4.12), as σ1=x, σ2=y, σ3=q−x−y+log(N/2), so the three directional log derivatives are ∂σ1=∂q+∂x, ∂σ2=∂q+∂y, ∂σ3=∂q. The mixed derivative sum expands to the polynomial above. The bound follows from Taylor's integral remainder for fixed smooth compact Φ, and both the operator residual and its support lie in a fixed compact enlargement of the original support for all large N.

## 2. Growing bands and genuine polymer approximants

Take the finite band I_N of v=2+4n such that |log(v/N)|≤R_N, for instance R_N=(1/4)log N. Its smallest volume tends to infinity like N^(3/4), and its log-range exhausts the real line. Compress the original scalar-clock gravitational operator to I_N with zero boundary values at the two artificial edges. The actual operator Θ_N is bounded self-adjoint on the direct sum of original rational-orbit ℓ² anisotropy Hilbert spaces, from the finite band row coefficients, translations and symmetric reverse entries. No sign-definiteness of this anisotropic operator is assumed.

First consider the regular angular realization of the same compressed stencil, on ⊕_(v∈I_N)L²(R²). The volume sampling K_NΦ has entries (2/√v)Φ(log(v/N), ·,·). Its norm and inner products tend to their continuum L²(R³) counterparts. To see this, note log((v+4)/v)=4/v+O(v^-2) and fixed compact q support contains O(N) lattice points with v=Θ(N). Then (4/v) is the correct asymptotic Riemann weight; all compact smooth test inner products converge. By the exact local expansion in §1,

    ||Θ_(N,reg)K_NΦ−K_NΘ_W Φ||→0

on C_c∞(R³). Indeed for all large N the support and its enlarged one-step neighborhood are strictly inside I_N, and the weighted sum of squared O(v^-2) residuals tends to zero. No edge value enters.

For each N take all finitely many rational shifts in the actual band I_N, including inverses and both anisotropy directions. Use the compensated prime sampling J_(δ_N,L_N) from the preceding packet on each volume slice, with its appropriate finite prime list. For fixed N the new small δ_N is selected using two other primes and the integer approximation to their irrational log ratio; choose δ_N→0. Let H_N be a finite upper bound on the ℓ¹ norm of every prime exponent shift vector in I_N, and M_N a finite row bound on the actual stencil coefficients. Choose box size L_N so M_N√((1+H_N)/L_N)→0, for example L_N ≥ N²(1+M_N)²(1+H_N). This is an existence construction of normalizable finite-support states in the original polymer Hilbert space; no finite resource cutoff is proposed as an approximation of the quantum operator itself.

Define P_N=J_(δ_N,L_N) K_N on C_c∞(R³). Uniform shifted-grid Riemann estimates over the compact support and uniform smooth angular derivatives yield ||P_NΦ||→||Φ|| and corresponding inner products. The exact geometric multiplication sampling identity holds for coordinates (q,log λσ,log λδ). The same uniform translation error estimate, times M_N and summed with the true volume Riemann weights, yields

    ||Θ_N P_NΦ − P_N Θ_W Φ||→0.

More explicitly, within the one-step volume support the factor 2/√v is O(N^-1/2), and there are O(N) contributing rows; squaring the uniform angular boundary error and summing leaves a factor bounded by a Φ-dependent constant. The sample of the regular stencil residual also tends to zero: the expansion in §1 gives uniform bound in x,y with support in a fixed compact set; the shifted δ-grid number of sampled points within that set is O(δ^-2), so compensated sampling respects this pointwise bound uniformly in the box offsets. No unjustified bounded sampling map on arbitrary L² functions is needed. The construction is entirely on C_c∞ and finite volume data.

## 3. Generalized resolvent convergence to the actual WDW scalar generator

Θ_W is the self-adjoint Fourier multiplier by the real polynomial

    16πG(3 k_q²+2 k_q k_x+2 k_q k_y+k_x k_y)

on its maximal L² domain. It is not nonnegative on the entire space (the anisotropic kinetic form is indefinite). C_c∞(R³) is an operator core. Indeed approximate any graph-domain Fourier function by smooth compactly supported functions in Fourier space with both L² and multiplier norms; their inverse transforms are Schwartz. Then truncate a Schwartz function with smooth spatial cutoffs equal to one on increasing balls, which gives convergence of the function and all derivatives appearing in this fixed differential polynomial. Hence (Θ_W−z)C_c∞ is dense in L² for every Im z≠0.

For f=(Θ_W−z)h with h∈C_c∞, graph consistency in §2 gives

    ||(Θ_N−z)⁻¹ P_N f − P_N h||→0,

using the self-adjoint resolvent bound |Im z|^-1 on every Θ_N. For any other compact smooth f, approximate it in L² by such range vectors (also compact smooth), use the norm convergence of P_N on their fixed differences, and the same uniform resolvent bound. It follows that for any compact smooth f,g,

    <P_N g,(Θ_N−z)⁻¹ P_N f> → <g,(Θ_W−z)⁻¹ f>.

All scalar resolvents are continuous bounded functions vanishing at infinity. Finite linear combinations of them are uniformly dense in C0(R): products at distinct nonreal poles reduce by the resolvent identity to sums, repeated poles are uniform limits of nearby distinct-pole products, and the resulting self-conjugate algebra separates points and vanishes nowhere, so Stone–Weierstrass applies on the one-point compactification. Consequently

    <P_N g,F(Θ_N) P_N f> → <g,F(Θ_W) f>

for every F∈C0(R). This is a genuine spectral correspondence for the growing actual original regulator compressions despite their operator norms not being uniformly bounded.

## 4. Actual positive-frequency dynamics and geometric matrix elements

Choose any continuous energy filter a(E) compactly supported strictly inside E>0. For every fixed scalar-clock time T the function F_T(E)=a(E) exp(iT√E) for positive E and zero otherwise lies in C0(R). Thus original spectrally filtered positive-frequency evolution agrees in the limit with the WDW positive-frequency evolution in all such transition amplitudes. The norms also converge by using |F_T|². Both signs of the anisotropic kinetic form are treated without silently taking a square root of a negative operator.

A bounded smooth geometric multiplication V(q,x,y) can be inserted between two filtered states. To prove this, first approximate F(Θ_W)f and H(Θ_W)g in L² by compact smooth f',g'. Norm and matrix element convergence from §3 then gives

    ||F(Θ_N)P_Nf−P_N f'||²→||F(Θ_W)f−f'||²

and similarly for H,g'. On compact test states the geometric multiplication commutes exactly with sampling and norms converge. Uniform boundedness of V controls the errors before letting approximations improve. Hence the full filtered relational geometric matrix elements converge on actual polymer preparations.

This result implements the AWE source's slowly varying comparison by a controlled family of normalizable original quantum states, with geometric readouts retained, not by treating a fixed normalizable polymer angular profile as regular. It is a genuine high-volume WDW correspondence, but the proof uses the actual finite volume compressions (boundaries recede in logarithmic coordinate), not a chosen full-volume self-adjoint extension. It does not establish universality over all states, strong convergence of unfiltered discontinuous positive projectors, or bounce-region equality to WDW (the minimum volume in I_N tends to infinity). Those are separate physical questions.

## Lean boundary

The finite target AWEWheelerDeWittClockLimit.lean checks exact first and quadratic stencil moments, the symmetric weighted drift cancellation and directional-log symbol match. Taylor estimates, the graph core, generalized resolvent argument and geometric matrix-element convergence are analytical statements, not claimed full Lean verification.
