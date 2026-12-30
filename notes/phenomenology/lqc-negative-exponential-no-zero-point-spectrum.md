[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Zero is continuous, never a point eigenvalue, for every self-adjoint realization of the genuine negative exponential constraint

**Theorem.** For every a,q>0 in the real orientation-even flat LQC model of [Ashtekar–Singh (2.45),(4.22)](https://arxiv.org/pdf/1108.0893), coupled to the original canonical negative exponential of [Cailleteau et al. (3)](https://arxiv.org/pdf/0808.0190), there is no nonzero distributional solution of C u=0 in the auxiliary L²(dφ;K), already on a complete past half-line with L² scalar norm. This includes weak solutions without finite Cauchy energy. Thus every self-adjoint realization of the full constraint has P_A({0})=0. Zero nevertheless belongs to the essential spectrum by the prior quasimodes. The previous [zero Green Ward identity](lqc-negative-exponential-physical-zero-green-ward.md) consequently has **no projection corrections for any volume channel**. The two real domains constructed there have exactly L_nm=a d n δ_nm on the same compact-scalar-slab sources, not a conditional rank dichotomy.

Here K=ℓ²(1/n), n=|ν|/(4λ)≥1. In the proof t=φ (not auxiliary group-averaging time), N is multiplication by n, and the *original* weak zero equation is

    u''+H(t)u=0,       H(t)=Θ+q exp(2at)N².                 (1)

H(t)>0 is the instantaneously confining positive form from this equation; no choice of positive-frequency square root is being made. The sign of its increasing derivative H' is essential. The result is not inferred from point spectra of finite lattice compressions.

## 1. Instantaneous spectral gap closes quadratically in inverse log-volume length

For t=−T, T large, choose M=ceil(exp(aT))≥2. Beyond M the true potential contributes at least q times that part of the K norm squared. For compactly supported u let E=〈u,H(−T)u〉. Since Σ_{M≤j≤2M}1/j≥c₀>0, some j between M and 2M has |u_j|²≤C E. For each n≤M, weighted telescoping along the actual chain gives

    |u_n−u_j|² ≤ [Σ_{k=n}^{j−1}(k+1/2)^−1] Σ_{k=n}^{j−1}(k+1/2)|u_{k+1}−u_k|²
                 ≤ C[1+log(2M/n)]E.

The sum of positive link energies is controlled by the true Θ form; no boundary sign or anchor at n=1 is needed. Sum this estimate and the anchor with weights 1/n up to M and include the potential tail. By form closure,

    ||u||²_K ≤ C(1+T)² 〈u,H(−T)u〉,   ||R(−T)||≤C(1+T)²,  R=H^−1.     (2)

The scale cannot be uniformly improved by a power. With L=aT, take u_n=g(log(n)/L) for a nonzero smooth compact g supported in (1/3,2/3). Its squared K norm is comparable to L by a logarithmic Riemann sum. Each neighboring difference is O(1/(nL)) on the support, giving Θ energy O(1/L); potential expectation divided by its norm is O(e^(−2L/3)). Thus inf σ(H(−T)) is between positive constants times (1+T)^−2. At fixed finite t the form domain is K₁=Dom N, coercive and equivalent to its usual norm (and compactly embedded in K). This gap estimate is for the instantaneous operator, not for the full constraint C.

## 2. Inverse energy and weak local regularity

Write K_j for the N^j Hilbert scale, including negative indices by completion; p=u'. On each compact t interval the form H is a differentiable uniformly bounded isomorphism from K₁ to K₋₁; indeed Θ is positive form-bounded by a constant times N² and the literal potential gives a positive uniform lower bound in the K₁ norm. Its inverse R:K₋₁→K₁ is norm differentiable and

    R' = −R H'R,    0 ≤ H'=2a q exp(2at)N² ≤ 2a H,
    0 ≤ −R' ≤ 2a R                                              (3)

as forms with the appropriate dual pairings. For smooth reference data define

    U=||u||²,  P=〈p,Rp〉,  J=U+P,   Kmix=Re〈u,Rp〉.

All t dependence is scalar clock dependence. Direct differentiation gives

    J'=〈p,R'p〉≤0,    0≤−J'≤2aJ,
    Kmix'=P−U+X,      X=Re〈u,R'p〉.                              (4)

These identities hold for **every** auxiliary L² distributional solution, not only on the strong energy domain. Here are the regularity details to justify use on a prospective point state. The explicit band coefficients of order n² make H(t) bounded K→K₋₂ on compact clock intervals. Thus u∈L²_loc K implies u''∈L²_loc K₋₂ by (1); interior one-dimensional interpolation gives u'∈L²_loc K₋₁. Concretely on nested compact intervals apply the interior estimate ∫|v'|² ≤ C ||v||₂ (||v''||₂+||v||₂) componentwise on the larger interval, weight by 1/n³, and sum by Cauchy–Schwarz with the K and K₋₂ weights. The estimates follow from first integrating by parts with a cutoff equal to one on the smaller interval. Thus at almost every t₀ the Cauchy values lie in K⊕K₋₁. The distributional data also have continuous representatives in K₋₁⊕K₋₂ by the time Sobolev bounds.

For smooth data the true coupled propagator and higher-volume norms exist on finite scalar intervals by the [full-coupling construction](lqc-full-exponential-right-endpoint-scattering.md). Equations (3)–(4) control J, equivalent locally to the K⊕K₋₁ squared norm, in both directions, so smooth data approximate any of these weak Cauchy data uniformly in this weaker topology. The resulting solution is the given distributional u, not an alternative completion: if their difference has zero data at t₀, solve the inhomogeneous adjoint clock equation backwards from terminal zero data against any smooth compact time test source of finite volume support. The strong propagator gives an adjoint test in K₂ with derivative in K₁ on the compact interval. Integrating the weak Wronskian against it gives zero pairing with that arbitrary source; continuity of the two weak traces justifies the initial term. Smooth-volume tests can equivalently be truncated, since they have all higher volume norms there. The same reasoning works on both sides of t₀. Passing the integral identities (4) through the uniform weak-energy approximation proves them for u. In particular J is positive everywhere for a nonzero solution and, for t≤t₀, bounded below by J(t₀)>0.

## 3. No past-square-integrable weak solution

Suppose ||u|| is square integrable on (−∞,t₀]. Establish a first polynomial, not exponential, upper control on J in the past. Around any large negative t=−T use a smooth bump z supported within a fixed distance of t, equal to one on [t−1,t]. Multiply the second of (4) by z² and integrate by parts. Cauchy–Schwarz for R and −R', and (3), give on the bump

    |Kmix|≤ √||R|| ||u||√P,       |X|≤2a√||R|| ||u||√P.

Thus 2|z z' Kmix| and |z² X| can each absorb at most a quarter of ∫z²P, leaving a constant times (1+T)² ∫(z²+z'²)U by (2). Consequently ∫_{t−1}^t J ≤ C(1+T)² ||u||²_{L²(past;K)}. By monotonicity J(t) is at most that integral. Write g=−J'/J∈[0,2a]. This polynomial bound and the positive lower bound imply there are arbitrarily large dyadic T=2^j with

    ∫_{−2T}^{−T}g=log[J(−2T)/J(−T)]≤log 8.                        (5)

Otherwise J(−2^j) would grow at least as 8^j while the proved upper bound is O(4^j).

On such an interval I set F=Kmix/J and j₀=J(t₀)>0. Equations (2),(3),(4) imply

    F' = 1−2U/J+X/J+F g,
    |F| ≤ C T ||u||/√j₀,      |X|/J ≤ C T ||u|| √g/√j₀.

For the last bound apply Cauchy–Schwarz to −R' and use its −〈p,R'p〉/J=g. From (5) both ||√g||₂ and ||g||₂ on I are uniformly bounded (also g≤2a). Hence on **every subinterval** of I the combined integrals of |X|/J and |F|g cost at most C T ||u||_{L²(I)}=o(T). The integral of 2U/J is o(1). Choose t₁ in the first tenth and t₂ in the last tenth of I with ||u(tᵢ)||≤C ||u||_{L²(I)}/√T. Then F(tᵢ)=o(√T), whereas integrating F' between them gives

    F(t₂)−F(t₁)=(t₂−t₁)+o(T),        t₂−t₁≥(4/5)T.

Contradiction. This proof does not assume the metric geometry freezes for all volumes at once in the past. It controls that moving high-volume regime by (2)–(5); vanishing of the potential merely at each fixed n would not justify the conclusion.

## Physical consequence and remaining boundary

Any zero eigenvector of any closed self-adjoint extension must satisfy (1) distributionally on the minimal test core and be in auxiliary L². It cannot therefore exist. There is no residual spectrum for a self-adjoint operator; earlier true Weyl sequences place 0 in essential spectrum. So zero is continuous spectrum, not a point atom, for all these realizations, including the illustrated slope λ_s=1. This does **not** erase generalized zero solutions: the previously constructed reducing rigging sectors are compatible with absence of auxiliary-normalizable zero states. In particular

    lim_{ε↓0}R_{A_s}(iε)k_m=g_m,    lim_{ε↓0}R_{A_c}(−iε)h_n=f_n,
    lim_{ε↓0}〈h_n,[R_{A_s}(iε)−R_{A_c}(iε)]k_m〉=a d n δ_nm.

Those are zero-valued-parameter, real mixed Green matrix elements with a compact scalar-slab preparation for each source. They do not alone identify the continuous physical spectral density for arbitrary localized sources, or prove asymptotic completeness of the entire group-averaging space.

The Lean companion `LQG.Phenomenology.LQCExponentialWeakZeroNoAtom` checks the weighted resistance step, inverse-energy cancellation, normalized virial quotient, differentiated cutoff and dyadic growth certificates. Original unbounded-operator coercivity, weak-solution regularity and limiting argument above are analytic, not mislabelled as a kernel proof of spectral theory.
