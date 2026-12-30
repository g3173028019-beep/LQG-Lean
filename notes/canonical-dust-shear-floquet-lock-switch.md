[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Two degenerate actual dust-graph locks exhibit infinitely many different transverse shear stability bands

The preceding HLL barrier result determined the cost of traversing the exchange-invariant wall. It said nothing about a gravitational trajectory launched slightly off that wall. Here a new proper-time mechanism appears: although the instantaneous transverse shear stiffness is a nonnegative **perfect square**, the genuine periodic motion can exponentially amplify an arbitrarily small split between two marked face areas. Close to the barrier the aligned (A) and antipodal-pair (M) wells have the *same* wall shear energy, but each of the four stability combinations (both stable, either one alone unstable, both unstable) occurs in infinitely many open energy windows. This concerns the homogeneous slow dynamics and its finite-proper-time graph readouts, not thermodynamic stability or full-graph chaos.

## 1. Exact gravitational normal equation

Use the regular three-equal-area graph preparation and the full resonant Hamiltonian of canonical-dust-three-axis-relative-phase-locks.md with Λ<0, L=|Λ|, β²=3/13. It is the averaged actual [Han–Li–Liu graph dust Hamiltonian](https://arxiv.org/abs/2005.00883). The two independent traceless holonomy shapes obey q″=(L/2)∇U, U=(S₂+S₃−S₁)/26. Write q=(u+v,u−v,−2u) so the wall v=0 remains invariant by axis exchange; |q′|²/2=3u′²+v′². Along it the correct energy relative to the wells is E=3u′²+(3L/26) sin²(3u). Both the doubled-difference modes and the genuine Lorentz mixed modes matter:
    S₁=cos(2v)+2cos(3u)cos v,
    S₂=cos(4v)+2cos(6u)cos(2v),
    S₃=2cos(3u)cos(3v)+cos(6u).
Thus 26 U_vv(u,0)=−12−16cos(3u)−8cos(6u)=−4(1+2cos(3u))². Since v″=(L/4)U_v at linear order, the exact transverse equation is v″+(L/26)(1+2cos(3u))²v=0.

Set E*=3L/26, k²=E/E*∈(0,1), x=3√(L/26)τ. The proper wall pendulum has sin(3u)=±k sn(x;k), cos(3u)=σ dn(x;k), σ=+1 in the aligned well and −1 in the antipodal well, with a harmless shift of the origin of x. Hence the transverse equation is the actual periodic Hill equation
    d²v/dx² + (1+2σ dn(x;k))² v/9=0,
of period P=2K(k) for its coefficients. The full wall oscillation returns to the same *position and velocity* after twice this period; squaring the monodromy does not change stable versus hyperbolic. On the minus branch the instantaneous frequency can transiently vanish. It never becomes imaginary in either case.

## 2. Separatrix transfer, with certified nonzero squeezing

Put κ=1/3. At k→1 the isolated proper-time excursion is
    v_xx+[κ²+V_σ(x)]v=0,   V_σ(x)=(4σ sech x+4 sech² x)/9.
For the right Jost solution f(x)∼exp(iκx) let F=f(0), G=f′(0). Evenness of V gives the left positive-frequency incoming solution as conj(f(−x)); its right asymptotic coefficients are
    α_σ=i conj(FG)/κ,       β_σ=−i Re(F conj G)/κ .
The Wronskian gives |α|²−|β|²=1. The exact rational replay establishes
    + branch: .303<|β₊|<.305,   α₊≈−0.3007175440+1.0008680839 i;
    − branch: .462<|β₋|<.464,   α₋≈ 0.6653415918−0.8784029347 i.
The displayed real/imaginary α components have rationally bounded error below 1.1·10⁻¹⁰ *relative to the script's exact rational approximants*, before display rounding. These are not inferred from sampling a plot.

Here is the validation behind the included independent, standard-library rational script. Set p=e^(−x), y=p/(1+p)∈[0,1/2], f=p^(−iκ)g(y), D=y(1−y)∂y. With d=1−2y+2y² and h=y(1−y) the exact equation is
    d²(D²−2iκD)g + [(8σ/9)h d+(16/9)h²]g=0.
At y=0 prescribe g(0)=1. The n-th monomial's first three coefficients of D²−2iκD are n²−2iκn, −n(2n+1)+2iκn, n(n+1). The rational-complex polynomial g_M through M=100 makes every residual coefficient up to M identically zero. Only the next six residual coefficients e_j can remain. Since d≥1/2 on the real interval,
    ∫₀^∞ |(∂²+κ²+V_σ)(p^(−iκ)g_M)| dx
         ≤ 8 Σ_{j>M} (|Re e_j|+|Im e_j|)/(j 2^j).
In the normalized complex vector norm (f,f′/κ), free oscillator transfer is unitary. The variation-of-constants error at x=0 is at most κ⁻¹ exp(∫|V_σ|/κ) times that L¹ residual; ∫|V_σ|/κ ≤(4/3)(π/2+1)<4, exp(4)<81. Thus using the rational factor 1944 in the script gives certified errors at most 1.49·10⁻¹¹ and 3.70·10⁻¹¹ respectively. Both the polynomial approximation and f have exactly the same outgoing data at infinity. The solution can alternatively be defined by its convergent Volterra equation; no truncation of a putatively convergent Taylor series is assumed to control the remainder. Final conversion uses F_M=g_M(1/2), G_M=iκF_M−g′_M(1/2)/4. The four inequalities used below are checked over these rational enclosures.

## 3. All four actual stability choices infinitely near one proper shear energy

Extend dn(x;k) from [−K,K] by zero outside. It is nonnegative, converges pointwise to sech x, and its integral is exactly π for all k since the derivative of the Jacobi amplitude is dn. The integrals of sech x have the same total. Therefore the extended dn converges in L¹, as does its square by boundedness. In the free-rotation interaction frame, Grönwall now implies convergence of the single-period scattering matrix to the isolated Jost scattering matrix. Putting back the two free endpoint rotations yields the Floquet discriminant
    tr M_σ(k)/2 = Re(α_σ exp(i P/3))+o(1),  P=2K(k)→∞.
An independent direct integration at 1−k²=10⁻⁷ agrees within 4·10⁻⁷ in both branches with this phase convention. The proof of convergence is the L¹ argument; this extra check fixes the sign used for phase selection.

For a target unit phase (c,d) choose P/3 tending to its argument modulo π, possible by continuity and strict divergence of K. The absolute limiting half-discriminant is |Re(α)c−Im(α)d|. Four explicit choices with strictly certified margins are:
    (1,0):                      A stable,    M stable;
    (−21/29,−20/29):            A stable,    M unstable;
    (−11/61,−60/61):            A unstable,  M stable;
    (−12/37,−35/37):            A unstable,  M unstable.
Here stable means nondegenerate elliptic *linear* transverse monodromy; unstable means hyperbolic, with a transverse perturbation growing through repeated periods. There is no assertion that every arbitrary perturbation or the whole graph is nonlinearly stable in the elliptic windows. Parameters in each small open window are shared across the two equal-energy wells, not tuned independently. For each σ the limiting interval of instability in P/3 has half-width arccos(1/|α_σ|)>0 per π period. Since [K(k)∼log(4/√(1−k²))](https://dlmf.nist.gov/19.12), successive same-signature phase centers have distance 1−k² from the barrier in asymptotic ratio exp(−3π). At the most unstable phase the per-coefficient-period eigenvalue magnitude tends to |α_σ|+|β_σ|>1. The exponent per unit proper time nevertheless tends to zero with 1/P; this is not a uniform infinite-time Lyapunov bound.

The transverse physical perturbations are not a coordinate ghost. The imaginary part of the bounded transported relative twist D₁ conj(D₂) reads sin(2v), while the scaled physical opposed-area difference reads a nonzero multiple of v′ at the prepared homogeneous states. As elsewhere, choose a finite k inside a strict window and a finite number of periods *first*. One can approximate the linear transfer to arbitrarily high relative fidelity by a sufficiently small homogeneous shear perturbation over that fixed proper interval, and then use the established fixed-ħ, fixed-negative-Λ, large-spin finite-time graph realization. This does not exchange j→∞ with infinitely many periods or the separatrix k=1. No graph-spectrum gap, quantum particle creation theorem, or nonlinear chaos classification is being claimed.

**Formal scope.** CubicDustShearFloquet checks the true projected wall Hessian, Frobenius algebra and four rational phases. The included exact interval replay certifies the isolated transfer matrices and all four disjoint stability decisions; the Jacobi transfer limit and physical graph interpretation are analytical.
