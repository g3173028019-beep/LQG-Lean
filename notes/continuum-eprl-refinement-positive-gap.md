[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Quantitative nonzero complete refinement coefficient and actual physical exterior phase distinguishability

The true reflected refined twelve-cell kernel was proved positive in its actual physical cut, and its zero-exterior coefficient strictly exceeded the trivial-label vertex power, whereas the original coarse four-cell coefficient was precisely that trivial power. Give a conservative explicit positive gap uniform for gamma on any fixed compact real interval, using only the genuine spin-1/2 physical wedge beta integral and the positive integrated projection triangle. Then the exact full Gaussian boundary generating functions give an actual real-phase exterior probe distinguishing the two complete normalized amplitudes, with no assumption about a local saddle or intermediate-spin dominance.

## Uniform low-spin triangle lower bound for the original true vertex

Normalize compact Haar volume conventionally and use the curvature −1 H³ volume element 4 pi sinh² R dR. Any common positive Haar-scale constant per free group integration cancels in the final A_(1/2)/A_0 ratio. Let gamma satisfy |gamma|≤G, and fix r=min(1/16,1/[4(1+G)])>0. We give a strictly positive lower bound on the true active triangular-loop vertex A_(1/2) from the previous reflection proof, not on an arbitrary signed vertex.

At spin j=1/2, n=1, the actual normalized rank-one projective CP1 transfer in a relative Cartan chart g=diag(exp(R/2),exp(−R/2)) has diagonal entries computed directly from unit projective z. Their positive non-phase integrand, with normalized spherical measure and d=2, is
 2 |z_m|² exp(±R/2) / ||g z||³
 times the gamma carrier exp[(i gamma/2) log||g z||²].
This is the original minimal-K transfer formula: one normalized coherent spinor factor and its two projective norm denominators, not a postulated elementary boost matrix. Here exp(−R)≤||g z||²≤exp(R), and 2 integral |z_m|² dmu=1. The positive integrand factor after |z_m|² is therefore ≥exp(−2R). For R≤r the real part of the phase carrier is at least cos(GR/2)>1/2, and exp(−2R)>1/2. Each actual diagonal magnetic transfer thus has modulus at least 1/4. Compact left/right Cartan factors are unitary, so the smallest singular value of the complete physical T_(1/2)(g) is ≥1/4 whenever the actual node distance R≤r, for all |gamma|≤G. No positivity of the original integrand at larger R is used.

Recall the genuine projection representation (E_x=U(g_x)Y_{1/2}), (P_x=E_x E_x^dagger). Gauge-fix one of the two inactive j=0 nodes at x0, the other is x1. For x1 in B_r(x0) and any of the three active nodes x also in B_r(x0), the inactive link weight for that active node is
 w(x)=phi(d(x,x0)) phi(d(x,x1)) >=1/4
 because both distances are ≤2r≤1 and phi=R/sinh R≥1/2 there. Take a normalized vector psi in the actual range of E_x0. The projector expectation satisfies
 <psi,P_x psi>=||E_x^dagger E_x0 xi||² ≥1/16
 by the true minimal transfer singular bound. Thus the positive trace-class truncated operator (A_r=int_{B_r(x0)} w(x) P_x dx) obeys
 <psi,A_r psi>≥V_r/64 .
 Its true cubic trace is ≥<psi,A_r³ psi>≥(<psi,A_r psi>)³≥(V_r/64)³ by positivity and the elementary spectral Jensen inequality. Here V_r is the actual hyperbolic ball volume, with V_r=4pi int_0^r sinh²t dt≥r³. This is a uniform quantitative version of the previous exact cyclic triple projection integration. The untruncated conditional triangle integral is at least this value, by the previously justified monotone positive trace cutoff and the actual K5 dominated Fubini bound.

The remaining inactive link phi(d(x0,x1)) is at least 1/2 on that ball, and the true normalized bivalent contraction factor for the three spin-1/2 active nodes is (d^{-3/2}=2^{-3/2}>1/4). Integrating x1 on the same positive ball (not assuming anything about signs outside; the full conditional integrated trace was proved nonnegative at every x1) gives the genuine normalized whole-loop vertex lower bound
 A_(1/2) ≥ (1/4)(1/2) V_r*(V_r/64)^3
         ≥ r^12 / 2^21.
All four actual free node integrations have their same original Haar normalization.

For the comparison trivial-label vertex A_0 use the actual five-star Holder K5 bound:
 A_0 ≤ [int_H³ phi(R)^(5/2) dV]^4 .
The radial integral is (4pi int_0^infty R^{5/2}/sqrt(sinh R) dR). For R≤1 use sinh R≥R. For R≥1 use sinh R≥exp(R)/3 and hence an upper envelope 2 R³ exp(−R/2) in that integral. The elementary integral of R³ exp(−R/2) over [0,infinity) is 96. Thus the radial integral is ≤4pi(1/3+192)<3100 and A_0≤3100^4. The two estimates imply the explicit true ratio lower bound
 A_(1/2)/A_0 ≥ d_G := r^12/(2^21 3100^4)>0
for all |gamma|≤G (A_0>0 independent of gamma). Its constants are deliberately conservative; the purpose is a rigorous complete-amplitude gap, not numerical optimization.

## Strict complete physical coefficient gap, uniformly in real gamma

For zero exterior spins, the original reflected fine coefficient K_f(0) was proved bounded below by the square of the all-zero cut half amplitude
 [sum_(j≥0 half-integer) d_j^5 A_j^6]^2 .
Every term is an actual positive original half contribution in that specified cut sector. The j=0 and j=1/2 terms alone therefore imply
 K_f(0)/A_0^12 ≥ [1+32(A_(1/2)/A_0)^6]^2 ≥ 1+64 d_G^6 .
The original coarse coefficient K_c(0) equals A_0^4 exactly, since its sole inner spin is forced to zero by the actual exterior-zero invariant constraints. Thus for the complete normalized coefficients, using precisely the common per-vertex trivial scalar convention,
 K_f(0)/A_0^12 − K_c(0)/A_0^4 ≥ 64 d_G^6 >0 .
This lower bound is on the whole sewn original absolute-convergent spin sum, not a lower bound on one complex local saddle that could later cancel. The proof uses the actual physical reflection Gram positivity to prevent such cancellation in this boundary coefficient and the exact original positive active loop trace.

## Distinguish the full physical exterior amplitudes through true phase probes

Use any fixed finite positive Gaussian exterior spin envelope on the same actual physical boundary, chosen exterior normalized invariant vectors for every admissible label, and the same overall state normalization for fine/coarse (at the all-zero label the invariant vectors are the unique trivial ones). Its all-zero scalar weight g(0)>0. Earlier we established the exact whole-boundary generating functions Z_f(theta),Z_c(theta) as entire Fourier functions of the true 24 exterior spin phase tags, including all spins and original uncut vertex integrations. Normalize the same trivial per-vertex factor and form
 Delta Z(theta)=Z_f(theta)/A_0^12 − Z_c(theta)/A_0^4 .
By the true physical half-integer spin Fourier inversion over its 24 angle tori, the zero coefficient is exactly
 (4pi)^(-24) integral_(real tags on [0,4pi]^24) Delta Z(theta) dtheta
 = g(0)[K_f(0)/A_0^12 − K_c(0)/A_0^4] ≥ g(0) 64 d_G^6 .
This is a strictly positive real lower bound. Therefore the complete Gaussian-state amplitude maps are not identical: at least one actual set of real phase tags gives real part of their normalized difference at least g(0) 64 d_G^6, and its sup absolute value and normalized real-torus L² norm have the same lower bound. This is a concrete whole-physical-boundary distinguishability guarantee after explicitly fixed normalization, independent of any unresolved dominant saddle classification. The external tags are legitimate conjugate physical spin phase sources and no internal measurements/cutoffs are imposed. For a Gaussian centered at a very large spin g(0) can be very small; this is deliberately a finite physical probe and not an order-one lower bound in the separate large-exterior-spin curved vacuum limit. A different renormalization of face weights or metric measure might change the refinement comparison; no such change is adopted here.

Lean EPRLRefinementPositiveGap certifies the exact conservative factors, positivity of the ratio bound and squared-refined-gap comparison. The true low-spin Cartan integral lower, conditional positive projection trace, hyperbolic radial estimate and complete Gaussian Fourier distinction are analytic results based on the original exact transfer and prior reflection/absolute-convergence theorems.
