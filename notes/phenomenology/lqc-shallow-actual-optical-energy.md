[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Polynomial, not exponential, scalar-time propagation loss on the actual shallow LQC moving wall

The [steep null-packet argument](lqc-negative-exponential-steep-null-abel-response.md) is not valid for the illustrated λ_s=1. This note instead studies the exact original difference operator for ρ=a/c=λ_s/√6<1. It identifies the moving spatial wall without a continuum replacement, and proves a polynomial past-to-future Cauchy estimate uniform over **all** volumes on the true prelimit equation. This language concerns clock-time evolution of homogeneous solutions and is not the auxiliary group-averaging time.

## Exact sine transform of the infinite-volume difference stencil

Set t=φ, K=ℓ²(n^−1), and for kinematic data f on n≥1 put χ(t,b)=Σ_{n≥1} f_n(t) sin(nb)/n, 0<b<π. Up to a fixed normalization this maps K isometrically to the sine-series H^(1/2) space (norm squared proportional to Σ n|χ_n|²). For finite-support smooth data, direct neighboring-volume index shifts in [Ashtekar–Singh, (2.45),(4.22)](https://arxiv.org/pdf/1108.0893) give

    Θ ↔ −c²[2 sin(b/2)∂b]²,        N² ↔ −∂b².

The missing n=0 sine mode is precisely the original zero-volume exclusion; test a lone f₁ to get 2c² sin b−(3/2)c² sin(2b). Thus the original negative exponential of [Cailleteau et al. (3)](https://arxiv.org/pdf/0808.0190) gives the exact Dirichlet wave

    χ_tt = [4c² sin²(b/2)+q exp(2at)]χ_bb + c² sin b χ_b.         (1)

No n continuum/large spin assumption is present. Odd reflection at both b endpoints is consistent with the coefficients and represents the actual full sine series. Compact smooth data are propagated smoothly at any finite t by strict hyperbolicity.

Let x=c^−1 log cot(b/4) so b=π corresponds to x=0 and b=0 to x=∞. Since dx/db=−[2c sin(b/2)]^−1 and cosh(cx)=1/sin(b/2), (1) is equivalently

    u_tt=A u_xx+(1/2) A_x u_x+F,  A=1+s, s=q exp(2at) cosh²(cx)/(4c²).   (2)

F is an optional transformed source. The moving wall is at x≈ρ|t|, not at the free null ray x≈|t|.

## Co-moving multiplier on the *actual* full equation

For T=−t≥T₀>1, choose v(t,x)=ρ g(x/(ρT)) where 0≤g≤1 is smooth nondecreasing, zero near 0 and one above 3/4. In the wall region v=ρ; at the left endpoint v=0. Let B=A−v², h=√B, w=1/h, l=u_x, p=u_t−v l. Because 0<ρ<1, B, A are uniformly comparable. Equation (2) gives

    p_t=B l_x−v p_x+(A_x/2−v_t−v v_x)l+F,
    l_t=p_x+v l_x+v_x l.

For real u, the exact moving energy density e=(w p²+h l²)/2 satisfies

    e_t = ∂x[h p l−v w p²/2+v h l²/2]
          +(w_t+(v w)_x)p²/2 + (h_t−v h_x+v_x h)l²/2
          −w v_t p l + w p F.                                      (3)

Take real parts for complex u. Crucially the mixed l·p coefficient is **only** −w v_t; the order-one derivatives of the optical coefficient cancel. On x≥3ρT/4, (∂t−v∂x)A=2a s(1−tanh(cx))=O(exp(−2aT)) uniformly even as x→∞, since cosh²(cx)−cosh(cx)sinh(cx)=(1+e^(−2cx))/2. To the left where v may differ from ρ, s=O(exp(−aT/2)); all its first derivatives there have that same bound. Furthermore v_t,v_x=O(1/T), and A_x≥0. Therefore

    |(∂t−v∂x) log h| ≤ C/T,        w_x/w=−(A_x−2v v_x)/(2B) ≤ C/T.

For the coefficient of p² use (∂t+v∂x)log w=(∂t−v∂x)log w+2v w_x/w; the extra term is bounded **above**, which is the needed forward inequality. The three bulk coefficients in (3) are thus bounded above in form by C e/T. The boundary flux vanishes: at x=0 both v and u_t vanish by the fixed Dirichlet condition; as x→∞ smooth odd data in b have u,u_t,u_x=O(e^−cx) at fixed t while h=O_t(e^cx). Approximation yields the same upward energy bound for its completion. Writing E=∫e dx gives

    E(t)^1/2 ≤ C (|s₀|/|t|)^C E(s₀)^1/2
          + C∫_{s₀}^t (|τ|/|t|)^C ||F(τ)||_{L²(w dx)} dτ,
        s₀≤t≤−T₀.                                                (4)

The polynomial exponent need not be optimized. In particular source errors decaying to arbitrarily high polynomial order need not overcome the exp(a(t−s₀)) loss of the naive instantaneous strong-energy bound in this optical energy. The estimate includes wall interactions; it does not assert that the H^(1/2) auxiliary norm is equal to E at each time. Higher derivative and norm conversions are separate whenever needed. In the shallow region the analogous strictly nonzero positive zero-shell liminf on compact-slab sources is not established by (4) alone.

The Lean leaf `LQG.Phenomenology.LQCExponentialShallowOpticalEnergy` certifies the neighbor coefficients, transformed time system, full pointwise flux identity including the mixed-sign terms and the subcharacteristic denominator. The exact sine transform and uniform PDE estimates are analytic.
