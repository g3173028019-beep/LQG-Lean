[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True crossed frozen-seam Lorentz tensors: uniform nonzero in a jointly growing power-separated spin range

Frozen-cross-fixed-spin.md established that the required crossed matched-side products H_e(2B,3B,2B) H_e(2B,B,2B)^dagger of the original equal-colour strip are nonzero at every fixed b>0 as a→infinity, with B=2b and at any fixed finite real gamma. We now make that result uniform in an actual growing low spin range 1<=b<=a^epsilon for some epsilon>0, with an explicit polynomial lower in b and the true high spin a. The high-edge and low stars are both the original physical spins, and the proof retains all noncompact integrations. It does NOT yet give b proportional to a or the entire macro one-band coefficient: the unequal-radial local tensor cases and the comparable-spin crossed regime still remain. A key new input is a sharp positive saturated four-leg edge-Gram limit at fixed ordinary gamma, including its full radial domination. This specializes and directly establishes the q=0 case of the earlier resonant-edge candidate in the precise maximal sector needed here.

## 1. Actual saturated four-leg Lorentz edge Gram, positive leading coefficient at ordinary gamma

For three positive half-integer spins j_1,j_2,j_3 and s=j_1+j_2+j_3, the true compact invariant for (j_1,j_2,j_3,s) is a single normalized maximally coupled singlet I. Let G be its full Lorentzian four-leg minimal-K edge Gram. Throughout take fixed finite real gamma, with ordinary rho_l=gamma*j_l, and let min(j_l)→infinity without imposing a ratio between the three smaller spins. Its exact magnetic radial expectation g(r)=<I, tensor_l T_(j_l)(r) tensor T_s(r) I> can be written

    d_s g(r) = sum_(k=0 to 2s) t_(s,s-k)(r)
         sum_(k_1+k_2+k_3=k) Prob_s(k_1,k_2,k_3|k)
                         prod_l t_(j_l,-j_l+k_l)(r).

Here Prob_s is the actual squared maximal-coupling Clebsch coefficient from the symmetric-power splitting, namely prod_l binom(2j_l,k_l)/binom(2s,k). It is an ordinary nonnegative conditional distribution summing to one (Vandermonde); the singlet signs disappear in the diagonal magnetic expectation. We will use the EXACT total offset constraint rather than approximate correlations of these binomial weights.

For every fixed r>0 and fixed k, the actual polar beta law established in the earlier real longitudinal amplitudes gives e^(-i gamma j r) t_(j,j-k)(r) -> p(r)^(k+1), where p(r)=1/(cosh r+i gamma sinh r). The opposite pole is complex conjugate with the opposite macroscopic phase by the true Cartan Weyl symmetry. Therefore for k fixed, all possible k_l are bounded by k and the high phases cancel exactly because s=sum j_l. The entire conditional product times the high coefficient tends to p^(k+1) conjugate(p)^(k+3). No approximate distribution of k_l is required: its leading product is independent of the split. The same holds conjugately for fixed 2s-k on the south pole.

The fixed-r tails in k are uniformly summable by the actual pole estimate

    |t_(s,s-k)(r)| <= u(r)^(k+1)+u(r)^(2s-k+1),
    u(r)=(2 cosh(r/2)-1)^(-1)<1.

All three smaller coefficients have the true uniform absolute C phi(r) bound, where phi(r)=r/sinh r. Hence the whole absolute sum (and its pointwise dominated limit) obeys

    |d_s g(r)| <= C phi(r)^3 * 2u(r)/(1-u(r)).

Its product with the curvature-1 radial Haar factor 4pi sinh² r is integrable, UNIFORMLY in all spin labels: at r→0 the geometric sum is O(r^-2) and is compensated by sinh² r; at infinity it is O(exp(-r/2)) and the three other spherical factors supply the needed decay. This is stronger than using a nonnegative integrand assumption for the signed invariant contraction, which would be unjustified. For each fixed r one may first take finitely many k at each pole, then its tail limit by the displayed geometric envelope. Thus

    lim d_s g(r) = 2 Re[ conjugate(p)^2 |p|²/(1-|p|²) ].

Since |p|²=1/[1+(1+gamma²)sinh² r], the true full radial integral converges by the uniform bound to

    d_s G -> [8pi/(1+gamma²)] Re integral_0^infinity p(r)^2 dr
           = 8pi/(1+gamma²)^2.

The last equality is exact: p=sech(r+i theta)/sqrt(1+gamma²), theta=arctan(gamma) in (-pi/2,pi/2); integrate sech² by tanh on that horizontal line. The real part of 1-tanh(i theta) is one. This uses the same curvature-1 H3 Haar normalization as the prior edge-Gram formula; alternate fixed normalization multiplies the positive constant. The limit is strictly positive for all finite real gamma, and extends to arbitrary sequences with all three smaller spins growing. It is an actual edge Gram, not a strong-gamma approximation or a claim about an arbitrary four-leg shape-space minimum eigenvalue.

In the two genuine crossed low sectors (b,b,4b,2b) and (b,b,4b,6b) the largest spin is respectively 4b and 6b, exactly the sum of the other three. Thus their true one-dimensional edge Gram coefficients are uniformly >=c_gamma / b for every integer b>=1: the limit proves it for all large b, and strict finite-label edge Gram positivity from the actual contact-orbit proof supplies the remaining finite minimum.

## 2. Uniform low-sector matrix symbol floor and polynomial derivative envelopes

Use the exact positive low-sector Gram K_t(p,q) of frozen-cross-fixed-spin.md with the true cap double-singlet tags, open radial r=4b, and t=2b or 6b. Its normalization from the two unit b cups is a positive factor proportional to d_b^-1 (each unit cup costs d_b^-1/2), independent of the high a. At p=q=o, the exact vector W_t projected onto the actual minimum K type of its final t carrier equals the saturated G I_t. Its full norm is at least that coefficient, now >=c/b. Its reduced K_t(o,o) is a scalar identity on V_r by the true rotation symmetry, as proved previously. Since dim V_r=8b+1 and Tr K_t(o,o) is the genuine cup-scaled ||W_t||², we obtain the uniform lower

    K_t(o,o) >= c_gamma b^-4 I_r.

We make both its small-ball continuity and the global joint-weight estimates polynomial in b. The standard unit vector in a physical minimal K spin-j carrier is a normalized coherent polynomial of degree 2j on the unit ray sphere, times the ordinary homogeneous principal-series modulus/phases. Its pointwise norm is bounded by sqrt(d_j). For a fixed order m derivative of the actual group action in any bounded identity chart, the norm on the ray sphere is at most C_(gamma,m) (1+j)^m sqrt(d_j): differentiating the normalized spinor argument finitely many times costs bounded chart constants, each symmetric-product derivative has at most O(j) choices per derivative, and the homogeneous multiplier derivatives are bounded by corresponding powers of 1+j+|rho|=O_gamma(1+j). This can equivalently be seen by the finitely many K types reached by m Lie algebra generators. In a matrix coefficient against a unit minimum-K state the ray integrand is then bounded by C(1+j)^m d_j times the ordinary principal-series modulus cocycle. Its angular integral is phi(distance). Derivatives on both factors obey the analogous polynomial bound. This gives explicit uniform growth of the earlier fixed-low-representation derivative bounds, by powers of b for each finite derivative order. Use local translated H3 charts g_center exp(xi); such right derivatives act on the normalized end vector, not on an uncontrolled remote-site frame. Thus the polynomial coefficient bound is uniform in site centers after bounded scalar phi comparisons.

In particular the actual W_t(p,q) norm is at most a constant for p,q in a fixed physical neighborhood of o by its three-phi integrable envelope and the ordinary spin-independent op bound. Its first derivatives there have norm <=C b² by the preceding one-leg derivative estimate. Partial trace of a rank-one operator has trace norm at most the product of its two vector norms, so the exact Gram K_t has first derivative op norm <=C b² (even without taking advantage of the d_b^-1 cup factor). Therefore a physical ball of radius c b^-6 around o in BOTH p and q gives K_t(p,q)>=c' b^-4 I_r. Integrate along the two true geodesic parameters in those balls to get the uniform PSD symbol lower of the actual matrix geodesic integral

    mathcal K_t(n) >= c_gamma b^-16 I_r

for each n where the symbol is finite. This is polynomial rather than an exponentially tiny fixed-b constant.

The same derivative representation argument applied to the seven low edges of the exact D/E Gram gives, for any fixed order m of joint p,q derivatives, the bound C_m b^(M_m) times the actual seven-edge scalar envelope F(p,q) of the previous proof, uniformly in all centers. Contraction of the finite V_r matrix or using its trace norm costs at most fixed additional powers of b. Thus the absolutely summable compact matrix entries' Fourier coefficients used there have norms bounded by C b^M F(i,k), even with any fixed finite requested derivative-mode costs, by choosing sufficiently many (but fixed) derivatives. M below denotes a single finite exponent enlarged to cover these finite requests. No exponentially growing arbitrary-representation sup norm is introduced in these low bounds.

## 3. Quantitative true two-projector high triangle and restoration with log-sized cell centers

We need a positive rate for the high a limit, not just qualitative dominated convergence with unspecified b-dependent constants. The existing true compact CP1 two-projector proof (matched-return-sharp-pressure-coefficient.md and vacuum-triangle-asymptotic.md) yields such a rate by its explicit local variables. We record a conservative quantitative version here.

Let n=2a, and let the smooth scalar cell weights f,g have support in normal distance <=L+C from o. The positive Hermitian group matrix H there has eigenvalues between exp(-(L+C)) and exp(L+C). In the exact unit-ray kernel let the two successive local displacement variables be t/n and v/n in the spinor affine chart. On |t|,|v|<=n^(1/20), the two normalized Gram and logarithmic norm-ratio functions used in the kernel expansion have denominators bounded below by fixed powers of exp(-L); their finite Taylor derivative bounds are <=C exp(CL). For L below a sufficiently small fixed multiple of log n, the logarithms are within a fixed nonzero neighborhood of their expansion point throughout this chart. Their Taylor remainder after multiplication by n is bounded by C exp(CL) (|t|+|v|)^2/n; the leading phase is the same explicit two-variable Fourier phase of the established CP1 law. On this domain this error is small, so replacing the actual exponent by its leading value loses at most C exp(CL) n^(2/20-1) times the finite weighted kernel norm. The normalized spinor rank-one projector replacement (with its ordinary ray phases canceled exactly as in the established two-projection proof) loses at most C n^(1/20-1/2), from the explicit coherent overlap. The local CP1 volume measure Jacobian and d_a^4/n^4 scale converge with smaller polynomial errors. Bounds on the finite support integral volumes and weight derivatives contribute only fixed powers of exp(L) and the finite C^k norms of f,g. Integrating over this two-complex-variable box costs O(n^(4/20)), leaving errors O(exp(CL)n^(-1/4)) or better.

Outside either box in the successive displacement coordinates, use the ACTUAL two-ray stabilizer IBP bound of vacuum-triangle-tail.md, C_k d_a (1+n|det(z,w)|)^(-k), with constants controlled by finite derivatives of the weights. In support distance L, the stabilizer generator divided by |det(z,w)| has chart derivatives bounded by fixed powers of exp(L); this follows directly from its explicit 2x2 inverse and from the bounded H eigenvalues. Integration by parts a fixed k times thus costs C exp(CL)||f||C^k (or g similarly), independent n after the displayed decay. Each near-ray row's outer integrated tail at |t|>n^(1/20) is O(n^(-(k-2)/20)) in rescaled measure; the affine-chart far complement has the already stated even smaller O(n^(2-k)) row bound. Use k>=12. The limiting true Fourier kernels of the compact geodesic functions have the same arbitrary fixed polynomial decay by horizontal integration by parts; their support radii and derivatives in the actual horizontal coordinates are bounded by fixed powers of exp(L) from the H coordinates. Thus their omitted tails have identical sufficient bounds. Fourier inversion on the unbounded rescaled variables supplies the exact original coefficient, not an approximation to its value.

These estimates in the trace-norm BOCHNER formula for the two-projector compression give, conservatively,

    ||d_a E_o† M_f M_g E_o - c_gamma Q_a(X_f X_g)||_1
       <= C exp(CL) ||f||C^k ||g||C^k a^(-1/10),

when L is within the stated small log range. The true integrated op factor in the compact high law is <=C exp(CL)||f||C^k||g||C^k/d_a (also for the scalar symbol), hence multiplying the HS error by sqrt(d_a) gives a bound with exponent 1/20, enlarging C if necessary. This proof is the same physical CP1 Fourier coordinate argument as the earlier qualitative limit, with the two-variable ranges and the dependence of the finite constants now kept. No uniform derivative rate in arbitrary spin labels is asserted; all a dependence remains in the explicit high-ray kernel.

Apply this to every separated Fourier factor of the actual matrix K_t on a pair of unit cells with centers within L (larger fixed compact cutoffs fit within L+C). Its mode C^k costs are absorbed in the fixed polynomial-b coefficient sums from section 2 by taking more low-sector derivatives. There are at most exp(C L) such cell pairs, and their scalar F(i,k) can be bounded by exp(C L) on this region using the true triangle-inequality comparisons with the fixed root o and the integrable seven-edge fixed-root envelope. Thus the compact region's total scaled HS error is <=C b^M exp(CL) a^-1/20, after enlarging M,C.

For the truly unbounded complement at least one actual high side cell is outside L. The earlier scaled HS absolute cell envelope was b^M F(i,k) sqrt(phi(o,i)phi(o,k)). We can weaken the two high-root spoke weights from 1/2 to 2/5 and retain all seven low-edge weights one. The actual five-site cut minimum is then 12/5>2, checked exactly by the Lean leaf. The extra factor phi^1/10 on the high-root cell outside L gives at least an exp(-cL) tail gain in the summable envelope (use phi(r)<=C(1+r)e^-r and any c<1/10). The same envelope controls the matrix L2 symbol restoration and its high coherent quantization. Therefore the complete uncut complement contributes <=C b^M exp(-cL) to the scaled HS error. The actual radial and boost integrations are not truncated; the estimate controls their full omitted-distance comparison.

Choose L=eta log a with eta>0 sufficiently small for the quantitative local proof and for C*eta<1/40. Combining both errors gives fixed finite M and delta>0 such that, as a grows, both t cases satisfy

    sqrt(d_a) || d_a² Y_t - c_gamma Q_a(mathcal K_t) ||_HS
          <= C_gamma b^M a^-delta.

All constants are now independent of simultaneous b≥1. The physical joint matrix symbol K_t remains PSD with the proved b^-16 floor. Its L2 norm, hence sqrt(d_a)||Q_a(mathcal K_t)||HS, is bounded by C b^M from the same globally summed envelope. This is the genuine noncompact matrix-valued joint limit with a concrete power-separated rate, not the unsupported replacement of a fixed-b limit by a comparable-spin statement.

## 4. True crossed product nonzero for a growing spin window

The two positive actual symbol quantizations satisfy

    Q_a(mathcal K_t) >= c b^-16 I_(V_a tensor V_r) /d_a.

Therefore d_a Tr[Q_a(mathcal K_+) Q_a(mathcal K_-)] >= c b^-32 (even a factor d_r is available but unnecessary). Cauchy-Schwarz and the uniform scaled HS errors just proved show that the actual normalized crossed overlap differs from its positive leading value by at most C b^(2M) a^-delta, up to the fixed external dual phases. Choose any sufficiently small fixed epsilon>0 with (2M+32) epsilon < delta (for instance a half of this ratio). Then for all sufficiently large a and EVERY integer 1<=b<=a^epsilon the error is less than half the leading c b^-32 lower, uniformly. Restoring the two d_a^2 scales yields

    |<Y_(6b),Y_(2b)>| >= c_gamma d_a^-5 b^-32 >0.

This is the original complete crossed local matched-side product, tested on the genuine normalized pair of separate cap singlets, in a jointly growing power-separated physical spin regime (b can and does grow without bound). It proves actual noncompact common-side overlap for the three equal-outer-radial crossed local tensors of the original frozen equal-colour seam, at any fixed finite real gamma. The constants and epsilon are existence bounds determined by a finite derivative order and the physical weighted-cut gap, not a claimed optimal power. The regime is genuinely broader than holding b fixed and taking an unspecified threshold a_b, but it does not cover b of order a. The two remaining unequal-outer-radial local nonzeros and the original fully macro one-band noncancellation remain separate. No projected radial history is identified with a whole amplitude, no change of physical triangulation or gamma, and no external paper-correction.

Verification: FrozenCrossGrowingSpin.lean records the saturated pole denominator identity and the exact weakened actual five-site cut minimum in tenth-weight units, including the polynomial Gram-floor powers. The saturated magnetic limit, uniform low-spin polynomial derivatives, quantitative true compact CP1 Fourier estimate and full noncompact tail restoration are supplied above using the established original transfer kernel bounds and three-leg scalar coefficient bounds. Stock target check pending in this read-only lane.
