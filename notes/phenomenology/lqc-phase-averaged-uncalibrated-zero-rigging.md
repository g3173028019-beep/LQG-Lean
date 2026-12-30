[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact ordinary zero-energy response after averaging one genuine reflection phase

There is now an exact **uncalibrated**, positive threshold quantity for the full original negative-exponential LQC model at *every* a,q>0 (including a=c). It uses two fixed real preparations localized on the same arbitrary compact scalar interval and a uniform average of one genuine reflecting phase, leaving all other strict channels and any unknown rough boundary freedoms fixed. The sum of the two averaged ordinary Abel, symmetric sharp and Gaussian zero-energy responses exists, and equals 4ad/π, d=√q/a. No reference Gram division, factor depending on energy resolution, or subsequence is used. This is a boundary-phase ensemble construction, not the unaveraged zero spectral measure of every fixed full-line domain.

## Real rank-one reflection family from the actual full graph

Fix any real self-adjoint full-line realization A_∞ containing the [strict causal reflection domain](lqc-whole-compact-source-spectral-matching.md) with U=−I. On a chosen finite scalar interval I, use the real version of the [exact control theorem](lqc-whole-clock-joining-and-causal-control.md) to prepare:

    v = v_k with raw future traces (e₁,e₁),       k=C*v,
    w = v_h with raw future traces (i e₁,−i e₁),  h=C*w.

Here e₁ is the first actual physical volume of unit K norm. Both v,w are real, true retarded maximal graph vectors; k,h are compact-scalar L² sources. They are not necessarily compact in volume. Let κ=4ad. The signed mixed Green current gives ℓ(w)=κ for

    ℓ(u)=<v,A_∞u>−<k,u>,         u∈Dom A_∞.

In particular w∈Dom A_∞ while v∉Dom A_∞. If the opposite convention for the real quadrature w is used, replace w,h by their negatives; measured positive spectral probabilities are unchanged. Define the densely defined closed symmetric restriction B=A_∞|_{ker ℓ}. It contains the original closed minimum graph because ℓ vanishes on that graph. Its deficiency dimensions are (1,1): for nonreal z, the range of B−z is the kernel of the nonzero bounded functional ℓ(A_∞−z)⁻¹, hence a closed hyperplane. The adjoint graph is exactly Dom A_∞+Cv (direct sum as vector spaces), since v is in Dom B*, lies outside Dom A_∞, and the deficiency dimension is one. More explicitly the defect vector at z is

    g_z=v−R_∞(z)(k−zv),          R_∞(z)=(A_∞−z)⁻¹.

It has nonzero coefficient one along v and (B*−z)g_z=0. Decompose any maximal graph vector as u+bv, u∈Dom A_∞. Comparing its Green form with another such decomposition shows the condition ℓ(u)=t b defines a real self-adjoint extension A_t for each real t, and b=0 yields A_∞. This is the ordinary surjective two-coordinate rank-one boundary pairing; it is a classification of the extensions of B, not an assertion that B exhausts every possible rough full-domain change.

For strict sources the family keeps U=−I at all n>1, and changes precisely the first reflected volume to

    h_−,1/h_+,1 = (t+iκ)/(iκ−t).

To verify, a strict pair with this law decomposes as a multiple b of (e₁,e₁) plus a pair matched by −I. On that matched component ℓ=−iκ times its first incoming coefficient. The above equation is exactly ℓ(u)=t b. Thus every A_t contains the corresponding strict causal subdomain; no other unknown boundary freedoms are varied. The phase factor has modulus one for real t and traverses the circle once on the extended real line. Uniform phase measure is the probability law

    dα(t)=κ dt/[π(t²+κ²)].

Both k,h are held unchanged under this phase variation. The phase ensemble is an explicit operational choice, not the conclusion that the original local action forces random phases.

## Exact true resolvent and cancellation of the unknown zero Weyl response

Use the original Hilbert convention, conjugate-first. Put m(z)=ℓ(g_z−v), holomorphic for Im z>0. Comparing the Green form of g_z with itself gives Im m(z)=Im z ||g_z||²>0. The true resolvent identity, obtained by imposing ℓ(u)=t b on R_∞(z)f+b g_z, reads

    R_t(z)f=R_∞(z)f + g_z <g_conj(z),f>/(t−m(z)).

Indeed ℓ(R_∞(z)f)=<g_conj(z),f> by the definition and resolvent adjoint. The Cauchy phase integral of (t−m)⁻¹ for Im m>0 is 1/(−iκ−m): split the rational function into partial fractions or close the contour in the lower half-plane around its one pole at −iκ. Ordinary operator resolvents have bound 1/Im z, so the average is well-defined in each matrix element. Equivalently it is the compressed resolvent formula of the dissipative boundary parameter t=−iκ in the upper half-plane. We average the **real self-adjoint** domains; no absorbing-domain spectral measure is being substituted for their actual positive measures.

For z=iε→0 let b_f(z)=ℓ(R_∞(z)f). The already proved no-zero-atom theorem implies zR_∞(z)f→0 strongly for every fixed f, so z||g_z||→0 as well. For the two indicated sources the exact resolvent identities give

    b_k(z)=−m(z)+o(1),      b_h(z)=κ+o(1),
    <k,R_∞(z)k>=r_k+m(z)+o(1),     r_k=<v,k>∈ℝ,
    <h,R_∞(z)h>=r_h+o(1),          r_h=<h,w>∈ℝ.

For example m=−ℓ(R_∞k)+zℓ(R_∞v), the final term tending to zero by the g formula; b_k=r_k+z<v,R_∞k>−<k,R_∞k>. For h use R_∞h=w+zR_∞w. Neither formula assumes that m or R_∞k has any limit. Reality makes <f,g_z>=<g_conj(z),f>=b_f(z) for real f=k,h. Therefore the sum of the phase-averaged actual resolvent responses is

    ∫ [<k,R_t(z)k>+<h,R_t(z)h>] dα(t)
      = r_k+r_h + m − (m²+κ²)/(m+iκ) + o(1)
      = r_k+r_h + iκ + o(1).

The o(1) errors remain small even when m is unbounded: |m+iκ|≥max(|m|,κ) by Im m>0, so the square numerator errors divided by the denominator are bounded by a constant times the original o(1) terms. This cancellation is of the *whole* unknown Weyl function and does not require equal positive and negative spectral densities. It treats one actual localized physical volume channel and its two quadrature probes, at all exponential slopes.

## Positive spectral average: all three ordinary regulators agree

Let ν be the finite positive measure obtained by summing the two actual spectral measures of k and h for each A_t and averaging with α. Measurability follows from the rank-one resolvent formula and bounded Borel spectral calculus (weak resolvent continuity, followed by approximating Borel indicator tests). The response proved above implies

    lim_(ε↓0) ∫ ε/(E²+ε²) dν(E) = κ.

This establishes the ordinary positive Abel group average with normalization 1/π. To obtain the sharp window and other regulator shape without illicit pointwise inversion, rescale the *folded* measure: σ_r(B)=r⁻¹ν({E: |E|/r∈B}) on [0,∞). The Abel upper bound gives ν([−t,t])≤C t for small t. Consequently every sequence r↓0 has locally vaguely convergent subsequences of positive σ_r. For fixed λ>0,

    ∫ λ/(y²+λ²) dσ_r(y)→κ.

Passing through a vague limit is justified: beyond y=R and below a fixed small-energy cutoff divided by r, doubled annuli and the linear mass bound give a tail O_λ(1/R); beyond that small-energy cutoff the original finite total ν contributes O_λ(r). This also bounds limiting tails. Every vague limit thus has the same Stieltjes transform in y² as the measure (2κ/π)dy, since ∫₀∞λ/(y²+λ²)dy=π/2. Uniqueness of the positive Stieltjes measure with finite ∫(1+y²)⁻¹ weight gives exactly that limit and hence full-sequence vague convergence. There is no atom at any finite edge of the limiting measure. It follows that

    ν([−r,r])/(2r) → κ/π,
    ∫ exp(−E²/r²) dν(E)/(√π r) → κ/π.

For the Gaussian the same doubled-annulus bound handles the exponentially small tail. This is an actual ordinary **two-sided** energy average for two unchanged compact-clock LQC preparations. It is independent of which real unknown rough completion A_∞ with the specified strict −I law was chosen. The separate positive contributions are uniformly bounded by their sum; their individual limits need not exist. One can equivalently use normalized k,h and weight the two experimentally measured probabilities by their fixed squared source norms. There is no adjustment of source normalization as r varies.

**An additional consequence at fixed phases.** For s<1/2, the linear averaged central mass bound implies ∫_{|E|≤1}|E|^(−2s)dν(E)<∞ by dyadic summation. Tonelli then gives both fixed k and fixed h in Dom |A_t|^(−s) for α-almost every phase t, for every s<1/2 simultaneously (take a countable increasing dense sequence of exponents). Thus their raw fractional inverse threshold improves beyond the general uniform compact-source s<1/4 bound, without asserting the borderline or a unique unaveraged density for either source. The main unaveraged whole-spectrum problem remains open beyond these exact positive averaged data.

Lean 4.37.1 LQCExponentialPhaseAveragedRawThreshold.lean verifies the exact complex Weyl cancellation before division, imaginary trace/determinant algebra, denominator positivity bounds, complementary real flux and cut phase normalization. Rank-one graph construction, actual spectral measures and regulator limit proof are analytic.
