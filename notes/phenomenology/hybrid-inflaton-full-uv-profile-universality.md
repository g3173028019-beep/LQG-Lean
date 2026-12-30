[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual uncompressed longitudinal hybrid inflaton renormalization: cutoff-profile-independent full moving graph, and exact finite subtraction difference

The previous genuine full noncompact longitudinal hybrid massive source (arXiv:1307.5222v2 (51)–(52)) has its complete densely defined renormalized operator graph on the actual dressed geometry×all-mode Fock domain, with all unbounded noncommuting subleading background coefficients and the original unbounded densitization included. Its definition used an exact sharp high-frequency cutoff with leading logarithmic a² subtraction. Here establish the same complete source graph for arbitrary bounded modewise cutoff profiles, identifying the exact squared-profile subtraction required by the genuine paired amplitudes. This is a regulator independence result for the original full noncommuting source on its proven domain, not a claim that its still unknown self-adjoint realization or fixed-source zero spectral measure is unique.

## 1. True profile family and exact controlled background squeeze

Use the actual normalized longitudinal source, a=F_∞^+/4 (its full uncompressed self-adjoint background coefficient), true real torus modes w=2π|n|, original leading pair term a X^+/w, and free spectators retained. Keep the same fixed high cutoff W used for the proven dense graph construction, and the original convention for the finitely many low modes (any finite scalar correction there is kept fixed). For each regulator index R let λ_(R,m)∈[0,1] with finite mode support, converging to one for each fixed original mode m. Equal cutoffs on sine/cos partners preserve the original translation sector. For the actual subleading terms allow bounded profiles μ_(R,m) of the same kind (can simply be λ, no uniform derivative/shape assumption). Define the actual normalized regulated leading expression on w>W by

    H0 + a ⊗ Σ λ_(R,m) X_m^+/w_m
       + a² ⊗ 1 Σ λ_(R,m)²/w_m³.

The subtraction uses the square of the actual pairing strength. This is essential at the finite transition region if λ is not an indicator. The unnormalized counterterm is exactly the previous actual A M^-1 A congruence with these weights, i.e. M^(1/2)a² M^(1/2) Σλ²/w³ on the genuine graph, not a scalar approximation.

Use the actual full-background unitary

    K_R=Σ_(w>W) λ_(R,m) (a_m²−a_m†²)/(2i w_m²),
    U_R=exp(i a⊗K_R),

with the same sign convention as the previous linear-dressing proof. The coefficient sequence λ_R/w² is bounded in ℓ² by the uncut high tail and converges in ℓ² by dominated convergence. On the actual finite-number Fock domain the previous exact pair annihilation/creation estimate therefore gives K_R→K in vector norm, where K is the actual uncut tail generator. Its repeated-action bound is uniform in profile: on number≤N0 each application increases number by at most two and has norm bounded by C||w^-2||_ℓ²(N+1). Consequently K_R and K are self-adjoint on their analytic finite-number cores, with uniform analytic radius and exponential spectral moments on the finite-number sectors. Strong resolvent convergence follows by core range approximation. W is chosen in the original proof sufficiently high that this uniform spectral-moment radius dominates the actual original unbounded background graph propagation constants.

Recall the actual homogeneous graph Q=⊕(1+n)^p(1+3πφ²+m² V_n²φ²)^k, with large fixed p,k controlling all real noncommuting source coefficients and their M^(1/2) left multiples. The previous source propagation estimate ||Q e^(it a)f||≤exp(C_Q |t|)||Qf|| and uniform analytic tail estimate imply
```
Q U_R ψ → Q U ψ
```
in actual Hilbert norm on each finite-total-number sector with D(Q) background. The same proof is valid for the profile family: compact K_R spectral windows use strong resolvent and norm-continuous Q e^(it a)f, and the uniformly controlled exponential-moment tails tend to zero uniformly. Tensor density gives finite-number entangled vectors. No global finite-volume compression or boundedness of the background scalar a is assumed.

## 2. Uniform exact mode cancellation for arbitrary profiles

On actual analytic homogeneous test f=exp(-η a²)f_0 with original finite-volume×Schwartz f_0, the previous Q graph functional estimates hold for all powers of a times exp(ba) uniformly on compact b. At each original high mode the real linear squeeze parameter is now r_m=a λ_(R,m)/w_m² in the actual a spectral calculus, with |λ|≤1. Its conjugated leading mode coefficients are exactly

    A_m = w cosh(2r)−(2aλ/w)sinh(2r)            (number),
    P_m = (aλ/w)cosh(2r)−(w/2)sinh(2r)         (pair),
    J_m = w sinh²r−(aλ/w)sinh(2r)+a²λ²/w³      (scalar).

The actual linear pair cancellation is aλ/w−wr=0, and exact quadratic scalar cancellation is wr²−2(aλ/w)r+a²λ²/w³=0. They hold for every mode and every permitted profile, not merely in the limit λ→1. Taylor's integral remainder controlled by the true analytic a graph estimates gives uniformly in R and m,

    Q(A_m−w)f = O_f(w^-3),
    Q P_m f   = O_f(w^-5),
    Q J_m f   = O_f(w^-7),

with the exact leading retained H0. The original 3d counting makes pair-coefficient square sums and scalar-coefficient absolute sums converge uniformly. Pointwise λ_R→1 therefore gives convergence of these actual transformed high leading actions in Q graph on the same dense test products of analytic backgrounds and finite-mode finite occupation vectors. The result is exactly the previous sharp-cutoff limit, since each fixed coefficient converges to its λ=1 value and the above dominating sums suffice. Newly created vectors have uniformly bounded total occupancy (initial occupancy plus two) even though infinitely many mode indices can occur. The earlier Q graph convergence of U_R on such sectors carries the same limit back to the genuine original representation. This proves leading profile independence on the actual moving graph rather than only on bounded background spectral intervals.

## 3. Genuine noncommuting subleading terms and unnormalized source

The remaining actual normalized original longitudinal source terms are the same unbounded homogeneous coefficients L_O times the original Fock sums of order w^-1 N, w^-3 N, iw^-2 X^- and w^-3 X^+, plus normalized homogeneous C0. At finite cutoff use their genuine profile μ_R,m. As in the previous proof, do not commute L_O with a or U_R. Instead compute V_R=U_R^*(1⊗O_R)U_R by the exact real-mode squeeze identities on the given finite-occupation test sector. The X^- term is invariant. The number/pair terms give finite-number occupied contributions, pair coefficients already square summable (w^-2 or smaller), plus scalar shifts bounded by the previously established w^-5 or w^-7 in Q graph. The additional λ profile factors ≤1 in these transformations preserve all bounds. μ_R→1 and λ_R→1 then give strong Q graph convergence V_Rψ to precisely the same sharp-limit vector, with bounded total number.

Use Q graph convergence of U_R on these transformed finite-number vectors to obtain

    (L_O⊗O_R)U_R ψ = (L_O⊗1)U_R V_Rψ

converging in the actual uncompressed full Hilbert norm to the same result as the original sharp profile. This is the genuine noncommuting homogeneous ordering from the source, with no c-number substitution. The same argument with O=1 covers the homogeneous term. Applying it also to formal adjoint coefficient expressions preserves the true closability and symmetric-ordering properties of the original domain.

Summing, the full normalized actual renormalized profile family obeys

    D_R^ren U_R ψ → D_ren U ψ

on the previous dense original product test class; D_ren is exactly the already constructed sharp-profile graph operator. Its transformed fixed-test version U_R^* D_R^ren U_R ψ also converges to U^*D_ren Uψ by strong unitary convergence. With original densitization f_R=M^-1/2 U_Rψ, the known Q domination of the genuine M^(1/2) coefficient and every M^(1/2)L_O gives the corresponding exact original Hilbert norm limit

    f_R→M^-1/2 Uψ,   C_R^ren f_R→C_ren M^-1/2 Uψ .

In particular the original full physical source symmetric/closable **dense graph** does not depend on the particular shape, monotonicity or frequency ordering of any such bounded profile family, when its correct pair-strength-squared subtraction and fixed finite-counterterm convention are used. This does not assume or prove the self-adjointness of the full interacting graph.

## 4. Exact finite correction or divergence if the wrong profile power is used

For indicator λ the linear and squared subtraction coincide. For a genuine smooth transition the difference between subtracting a²λ/w³ instead of a²λ²/w³ is the explicit original background operator

    a² Δ_R,   Δ_R=Σ_(w>W) [λ_R−λ_R²]/w³ ≥0.

For normalized and unnormalized source alike its actual graph action on the dressed tests is respectively Δ_R a² U_Rψ and Δ_R M^(1/2)a² U_Rψ. The relevant Q graph vectors converge by the same analytic-background and source estimates (a²f_0 is again original finite-volume×Schwartz). Their limiting operator action is nonzero for tests with a²ψ≠0. Consequently if Δ_R→finite Δ one obtains exactly a finite extra real background term Δ a² (or original Δ A M^-1 A) on the very same dense domain. If Δ_R diverges no finite graph limit exists on such tests without a compensating subtraction. This is an operator effect on the true coupled system, not a change in a frozen vacuum's scalar zero point.

For example take λ_R(w)=χ(w/R) with a fixed continuous χ equal one below 1 and zero above 2, valued in [0,1]. The original real torus counting N(w)~w³/(6π²) and a shell-supported Riemann sum give
```
Δ_R → (1/(2π²)) ∫_1^2 [χ(s)−χ(s)²] ds/s .
```
The integral is generally strictly positive. A broader but still perfectly pointwise-convergent bounded profile family can give divergence: take λ_R=1 below R, fixed c∈(0,1) on R<w≤R², and zero above R². The exact original logarithmic lattice count then gives Δ_R∼ c(1−c) log R/(2π²). Both examples have no effect on the universal source graph with correct squared subtraction; they show why a linear cutoff subtraction is not an innocuous universal scheme when the interaction's pair amplitude is tapered. This does not choose a finite renormalization convention beyond the stated one.

## Scope

The original full uncompressed noncommuting renormalized longitudinal constraint, including its genuine original unbounded densitization and all modes, has a regulator-independent moving dense graph under the indicated bounded actual profiles and correct squared-strength subtraction. Any real self-adjoint cutoff realizations' positive tight generalized spectral limits constructed earlier therefore extend this same regulator-independent graph, but the graph is not yet proven essentially self-adjoint; distinct generalized spectral/PVM or zero-shell completions might still depend on extension and other finite physical choices. No whole-spectrum or raw fixed-probe zero-density claim for the total interacting source follows merely from this universality. Lean checks exact profile cancellation, finite difference and source congruence algebra; the full Q graph and mode-dominance proof is analytical.
