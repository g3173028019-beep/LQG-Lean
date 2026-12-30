[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True dust-time quantum propagation from the original difference Hamiltonian to a unique continuum operator

**Scope and main result.** Spatially flat, homogeneous, dust only, Λ=0; retain the actual infinite symmetric sandwich shift Hamiltonian of [Husain–Pawłowski §3.2, Eq. (11)](https://arxiv.org/html/1108.1147v1), not an effective trajectory or a bracket. At fixed ħ all lattice offsets have the SAME strong macroscopic limit for quantum propagation, bounded energy projectors and finite sequences of bounded volume measurements. The limit is an explicit singular Bessel Hamiltonian; it propagates both orientations autonomously. The strongest corresponding operator-norm assertion fails maximally, even for the parity-even half-offset. The sharp energy–minimum-volume relation and an optimal exact time-dependent packet are explicit. These are facts about a specified minisuperspace operator, not about an unreduced SU(2) graph or about geodesic completeness.

## 1. Scaling that does not require changing the area gap

Use physical oriented volume centers x_n=δ(n+s), n∈ℤ, s∈[0,1). In the homogeneous canonical project normalization, c=16/(3β²κΔ), δ₀=3κβ√Δ ħ and A=c δ₀²/4=12κħ². Write X_s=√q(2-S-S*)√q with q_n=|n+s|. The scaled Hamiltonian is

    H_(δ,s)=(A/δ)X_s=(A/δ²)√|x_n| (2−S−S*) √|x_n| .

The discussion is unchanged by the paper's positive overall normalization. These are positive self-adjoint operators on ℓ²(ℤ): finite support is a core by the limit-point Carleman sums at both ends; s=0 separates two half-ladders and an optional isolated zero site. There are TWO readings of δ↓0. One may change the area regulator at fixed ħ and fixed other couplings. Alternatively keep the microscopic area gap, ħ AND microscopic operator H_(δ₀,s) exactly fixed, use macroscopic units x=V/R, observe at physical proper time R t, and scale energy as E=R E_micro. Then δ=δ₀/R and H_(δ,s)=R H_(δ₀,s) identically on the same sequence space. This is a low microscopic energy / long physical clock scaling; it is not uniform over all microscopic preparations.

## 2. Unique limiting domain; what the published WDW comparison says

On L²(ℝ,dx) start with the differential expression

    H f = −A √|x| (√|x| f)'' ,   f∈C_c^∞(ℝ\{0}).

Separate the two half-lines. At x>0 the expression is A[−x f''−f'+f/(4x)]. With r=2√x and (Uf)(r)=√(r/2) f(r²/4), a unitary L²(dx)→L²(dr), it is exactly A[−d²/dr²+3/(4r²)]. On the negative side use |x|. For zero spectral parameter the two independent local solutions are r^(3/2),r^(−1/2): at zero the latter has logarithmically divergent squared norm, and at infinity the former is not square integrable. Thus neither endpoint is limit-circle; both are limit-point. Equivalently the original zero-energy solutions are √|x| and 1/√|x|. This proves essential self-adjointness on the punctured smooth compact core, on the full two-orientation space and also restricted to the reflection-even subspace (unitarily one half-line). The unique closure is nonnegative. The Bessel transform of order 1 diagonalizes it, giving purely a.c. [0,∞), of multiplicity 2 before parity, 1 after even parity. No connecting self-adjoint boundary condition is freely available.

The distinction matters because [the authors' actual Eq. (6) and the sentences after it](https://arxiv.org/html/1108.1147v1#S3.SS1) explicitly give the same √|v| b² √|v| ordering, specify L² even in v with measure dv, and assert a one-parameter family of self-adjoint extensions. The [journal text](https://doi.org/10.1088/0264-9381/28/22/225014) makes the same assertion. With b proportional to a constant times i∂_v this is precisely the above half-line problem up to units. Furthermore the expression applied to a smooth even Schwartz f with f(0)≠0 is ~ A f(0)/(4|v|) away from zero, not even an L² vector: the whole stated Schwartz space cannot be an operator domain. Any symmetric realization agreeing with the expression on the punctured test core has the same unique closure. A family of phase choices for an auxiliary first-order expression is not a family of distinct self-adjoint extensions of this original operator on the stated Hilbert space. This is a specific domain and uniqueness correction, not a dismissal of their dust-clock prescription, the polymer construction, or other factor orderings. It also does not identify a curvature operator or transform an expectation-value bound into geodesic completeness.

## 3. Operator convergence, all s, positive time evolution

Map J_δ u to δ^(−1/2)u_n on the cell [x_n−δ/2,x_n+δ/2). Cell averaging J_δJ_δ*→I strongly, uniformly over the offset, by approximation by smooth functions. For each f on the punctured core sample u_n=√δ f(x_n). For small δ the active sites and their neighbors are bounded away from zero. The ordinary centered second difference of g=√|x|f then converges uniformly on this fixed compact support to g'', with O(δ²) stencil error. Placement of the result on cells introduces O(δ). Thus J_δ u→f and J_δ H_(δ,s)u→Hf in norm. All constants at this step are independent of the offset and the lattice need not be nested.

For z=i the range of (H−i) on the test core is dense, and resolvents have norm at most one. Applying these observations to (H_(δ,s)−i)u and extending by density proves J_δ(H_(δ,s)−i)^(−1)J_δ*→(H−i)^(−1) strongly. Equivalently extend the lattice operator by zero on the cell-space orthocomplement; its extra resolvent term on I−J_δJ_δ* tends strongly to zero. The unitary group convergence theorem now gives

    J_δ exp(−it H_(δ,s)/ħ) J_δ* f → exp(−itH/ħ)f

in L², uniformly for t on any fixed compact interval. The same holds for all bounded-interval energy projectors (no continuum endpoint atoms). Grid multiplication by a bounded continuous function of physical volume or by an interval indicator converges strongly to its continuum counterpart, since cell centers converge pointwise off the interval boundaries. Finite products interspersed with propagation converge strongly; in particular ordinary measurement probabilities converge for fixed macroscopic states. Any choice s=s(δ) is allowed. The zero-site atom for s=0 has no surviving normal macroscopic vector. None of this promotes strong convergence to convergence of raw unbounded moments for arbitrary varying states.

For t>0 put τ=A t/ħ. The same-sign Lebesgue-measure propagator is explicitly

    K_t(x,y)=−τ^(−1) exp[i(|x|+|y|)/τ] J₁(2√|xy|/τ).

It vanishes on opposite signs. For a direct normalization check the heat kernel at time ε for H/A is ε^(−1) exp[−(|x|+|y|)/ε] I₁(2√|xy|/ε) on each sign: use r=2√|x| and the order-one Hankel product integral [NIST DLMF 10.22.67](https://dlmf.nist.gov/10.22.E67). Take the boundary value ε→iτ from Re ε>0 (oscillatory integration). At each strictly shifted finite lattice positive-energy transmission is nonetheless nonzero; the independently derived threshold law gives T_s(δ E/A) ~ π²/log²(A/(δ E)) at each fixed E>0 and fixed 0<s<1. Exact decoupling is therefore a limiting dynamical result, not imposed on the chain.

## 4. Sharp focusing, not only consistency of finite differences

Let g=√x f on each orientation, normalized in total. The energy form is E/A=∑∫|g'|², the norm is ∑∫|g|²/x=1, and the mean absolute volume is V=∑∫|g|². For every μ>0 integration by parts gives

    ∑∫ |g'−(1/x−μ)g|² dx = E/A+μ² V−2μ.

This holds first on the test core, then by truncating in the joint form domain (g∈H¹₀, finite V); the half-line Hardy inequality controls g/x. Hence E V≥A at every time at which the expectations are finite. Equality is possible at every E=Aμ: initially on x>0 take f=2μ√x exp(−μx). The exact Schrödinger wave function is

    f(x,t) = 2μ √x (1+iAμt/ħ)^(−2)
             exp[−μx/(1+iAμt/ħ)] .

Indeed H(√x e^(−a x))=A(2a−a²x)√x e^(−a x); the displayed wave stays normalized, with
    V(t) = A/E + (A E/ħ²)t² .
An even physical state is the identical superposition divided by √2 on each side. On the unshifted positive half-ladder the true optimal packets from the previous packet are a_k=(1−q²)√k q^(k−1), q=(1−Eδ/(2A))/(1+Eδ/(2A)). Their cell embeddings converge to this initial f by the exponential limit and dominated Riemann sums. Their true focused V is A/E+Eδ²/(4A), and the same quadratic coefficient A E/ħ² occurs at every δ. This is the limit of actual normalized states and actual unbounded means for this preparation, separately from the general bounded-probe theorem. The inverse-energy minimum is a quantum fixed-ħ state/energy constraint, not a universal classical critical density.

## 5. Maximal failure of norm convergence inside the physical cells

For 0<s<1 choose an even compact Lipschitz χ on ℝ, equal to 1 on |u|≤1/2, zero for |u|≥1. Set u_n=χ((n+s)/N)/√|n+s| and normalize. The unnormalized squared norm is ≥c log N uniformly in s, while the unnormalized energy is (A/δ)∑|χ((n+1+s)/N)−χ((n+s)/N)|²≤C A/(Nδ). The orientation-changing central bond is included. The normalized mean energy is therefore ≤C A/(L log N), L=Nδ. For a reference volume L₀ choose N=floor[L₀/(δ√log(L₀/δ))]; thus L→0 and this mean tends to zero. At s=1/2 these are genuine even states; at s=0 the exact zero-site state works if retained. A convention discarding that isolated atom does not affect the shifted even example.

In contrast the continuum form on a half-line is A∫[x|f'|²+|f|²/(4x)]dx. Hence H≥A/(4|x|) in the form sense. For η>0 denote R_η(B)=η(B+η)^−1. On the normalized embedded trial vectors ψ=J_δu above, supported in |x|≤L+δ, operator antitonicity gives ⟨ψ,R_η(H)ψ⟩ ≤ η/[η+A/(4(L+δ))]→0. The discrete expectation of 1−R_η is ≤⟨H_(δ,s)⟩/η→0. Since both operators are positive contractions, the upper norm bound is 1 and these physical witnesses give the lower bound:

    || J_δ R_η(H_(δ,s)) J_δ* − R_η(H) || → 1 .

Likewise for every M>0 the [0,M] energy projectors have norm discrepancy tending to 1 (on the continuum 1_[0,M](H)≤(1+M/η)R_η(H)); ditto the heat operators at fixed positive time by bounding the heat multiplier by a constant times R_η on the continuum and 1−exp(−tH_δ) by tH_δ on the lattice. These are not spurious states in a complementary artificial subspace: the witnesses lie inside J_δℓ². The strong convergence of all fixed macroscopic preparations in §3 still holds. Soft dust states whose volume support shrinks with the mesh distinguish the two descriptions essentially perfectly.

**Verification boundary.** The companion Std Lean leaf checks the radial substitution numerator and central-stencil coefficients, equal-center ramp cost, and lattice sharp-focus numerator. Spectral domain, strong convergence, Bessel kernel, heat bounds and the maximal norm obstruction above are analytic proofs; they are not asserted as kernel-certified operator theorems. No full build is required.
