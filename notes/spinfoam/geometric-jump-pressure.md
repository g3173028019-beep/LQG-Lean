[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Full EPRL geometric jump action: variation pressure, true scale response, and source removal

This is a different real geometric observable from the earlier absolute cut-area source. In the actual source-free pointwise-fixed reflective family, define the change of the six physical seam areas between consecutive cap geometries, not their absolute values. Its exponential insertion gives a true complete transfer that tracks the cumulative total variation of the seam geometry at every depth, with all shape tags, interior colors and longitudinal costs retained. The full pressure admits exact convexity, fluctuation and long-depth Laplace laws, and a conservative but fully unmeasured operator-norm stability estimate at zero source. On the actual curved growing-h matched baseline there is a concrete nonzero two-band change response even with identical initial/final geometry, with controlled microscopic versus macroscopic dimensionful scaling. The zero-source pressure is not assumed equal to the matched-bivalent diagonal, and no proper-time continuum equation is deduced.

## 1. An actual total-variation observable on band histories

Use the pointwise-mirror full EPRL channel of pointwise-mirror-full-transfer.md at any reflection-symmetric h with nonzero rho, including the genuine curved growing matched family. For fixed finite nonzero gamma set alpha=8 pi |gamma| ell_P²; the physical cut area vector is
    A_e(s)=alpha sqrt(s_e(s_e+1))
on the six actual shared slice edges e. Define the physical geometric jump
    D(t,s)=sum_(e in C) |A_e(t)-A_e(s)| >=0.
It is zero exactly when the shared six colors are identical. It reads change between actual consecutive cap states, even if they have the same absolute area sum; for example it counts any individual reshuffling of area between two seam edges. It is not a measurement of the hidden internal shapes, and does not identify areal variation with a Lorentzian proper-time increment. In spin units take alpha=1; when physical gamma is zero the conventionally scaled area vanishes and the nontrivial dimensionless reading is the spin-unit one.

The earlier full phase-adjusted amplitude Phi=F T_h F on direct_sum_s S_2(H_s) is exactly
    Phi(X)_t = sum_(s,xi) A_(t,s,xi) X_s A_(t,s,xi)^dagger.
For a nonnegative physical source kappa (units inverse area), the actual changed-area generating transfer is
    Phi_kappa(X)_t = sum_(s,xi) exp[-kappa D(t,s)]
                         A_(t,s,xi) X_s A_(t,s,xi)^dagger.     (1)
The scalar multiplies the entire physical geometric transition, not a chosen subset of radial histories or a modified local Lorentz vertex. Equivalently scale each half matrix by exp[-kappa D(t,s)/2]. The label reader D is diagonal in the joint two-end cap label resolution; every path keeps both end colors of a band specified until the actual next identity sewing. Because D is symmetric in s,t, the true weighted physical operator is still Hilbert self-adjoint in the phase-adjusted basis. The explicit seam phase F commutes with the weighting as it acts independently on input/output labels. Intermediate shared colors, all interior labels, full shape spaces and all shared radial/tag sums remain unrestricted. At kappa=0 it is precisely the completely unmarked ordinary T_h in that basis.

For a finite partial Kraus sum (1) is CP. Its positive cone value is bounded above by Phi for positive input. The same positive polar-block argument used for the proof of whole Phi bounds these partial maps uniformly on the full infinite HS direct sum by rho. Their actual coordinate limits and the positive-tail HS argument give a genuine CP limit on the whole space. Absolute fixed-radial physical majorant estimates are not worsened by multiplying by a scalar between zero and one; the previous true cutoff theorem therefore also gives compactness of Phi_kappa. Compact self-adjoint CP implies its operator norm rho_kappa is its positive spectral end, whenever nonzero. This is not the assertion that all eigenvalues are nonnegative, or that the raw weighted transfer was a trace-preserving channel.

## 2. Norm pressure and true variation fluctuations

For kappa'>kappa the difference Phi_kappa-Phi_kappa' is CP on the entire physical HS cone, since each complete rectangular Kraus coefficient of the difference is nonnegative. For a self-adjoint CP map its operator norm is the supremum of its ordinary quadratic form over PSD unit HS tuples (earlier absolute-operator argument). Hence
    0<=rho_kappa'<=rho_kappa<=rho_0 .
For the actual curved matched preparation w_0 the physical diagonal is untouched by the source, because its input/output shared geometry is identical. Thus rho_kappa>=D_h=<w_0,T_h w_0> comparable to J^-48 for every kappa>=0 in that genuine family. The full pressure remains nonzero, but this is a lower, not a full asymptotic.

For every positive unit HS tuple X, its actual quadratic form is a positive Laplace sum
    Q_X(kappa)=sum_(t,s,xi) exp[-kappa D(t,s)]
                            Tr[X_t A_(t,s,xi) X_s A_(t,s,xi)^dagger].
The nonnegative sum at zero is finite and <=rho. Ordinary scalar Holder gives logarithmic convexity of Q_X on its nonzero domain. Since rho_kappa is the supremum over exactly these unit positive X (not over spin configurations only), it follows that
    f(kappa)=log rho_kappa
is convex and nonincreasing wherever rho_kappa>0. This uses the full reflected half positivity; an argument based on multiplying two separate endpoint weights would not apply to a generic D(t,s) depending jointly on both. It is an actual full spin pressure inequality, not a formal expansion around a signed amplitude.

For kappa>0 the coefficient D exp[-kappa D] is uniformly bounded, as are all its fixed-order derivatives on compact positive subintervals of kappa. To justify differentiation in full operator norm, for a bounded real symmetric scalar weight u(t,s) one has
    ||Phi[u]|| <= rho sup |u| .
Indeed Phi[u] is self-adjoint and Hermiticity preserving; any extremal real quadratic form can be tested on Hermitian operators (decompose an arbitrary operator into Hermitian and anti-Hermitian parts). Diagonalization blockwise bounds the absolute value of the weighted Kraus quadratic form on X by sup|u| times the unweighted positive form on |X|. The complete sums extend this by the already established HS domains. Applying this bound to uniform scalar Taylor remainders proves that Phi_kappa is norm differentiable of all finite orders at positive kappa, without assuming area moment convergence at zero.

Let Y_kappa be any positive unit full HS Perron tuple of Phi_kappa at positive kappa. It defines the actual normalized one-step jump measure
    p^kappa_(t,s,xi)=rho_kappa^(-1) exp[-kappa D(t,s)]
                   Tr[(Y_kappa)_t A_(t,s,xi)(Y_kappa)_s A_(t,s,xi)^dagger].
Its total equals one and its two color marginals are the true tilted Perron weights. All positive jump moments exist for this measure at kappa>0 from exponential smoothing; they use complete noncompact half amplitudes. Holding Y_kappa fixed and varying the source gives
    f(kappa+h)-f(kappa) >= log E_(p^kappa) exp[-h D]
for h sufficiently small (at positive source). At h=0 equality holds. Consequently even at convex pressure crossings,
    -f'_+(kappa) <= E_(p^kappa) D <= -f'_-(kappa).
At every differentiable point the derivative is exactly minus the actual geometric jump expectation for every choice of positive Perron state there. At a twice differentiable positive point, expansion of the same touching inequality yields
    f''(kappa) >= Var_(p^kappa) D .
This last bound allows extra positive curvature from adjustment of the actual Perron mode; it does not pretend that the mode stays unchanged under source variation. The derivative at zero can be singular, and no finite fixed-h jump variance there is assumed. This is a physical fluctuation/pressure relation for the TRUE transported area CHANGE, not for absolute cap area.

## 3. Exact cumulative variation response in actual arbitrarily deep band gluing

Choose any faithful positive HS preparation X in the full half-label algebra (e.g. a positive square-summable diagonal with strictly positive entries in each countable physical half basis). For each positive source rho_kappa the positive Perron tuple has strictly positive overlap with X. At even depth 2k, define the physical unweighted sum over measured intermediate seam histories with initial and final test X. The individual cylinder amplitudes are nonnegative by the genuine CP map and block reader positivity. Their countable sum equals <X,Phi^(2k) X>, by actual strong resolutions of seam colors. The source insertion of (1) weights the same history by
    exp[-kappa V_(2k)],       V_(2k)=sum_(l=1)^(2k) D(s_l,s_(l-1)).
Both end seam colors are also read in this expression; summing them without a source restores the same preparation/measurement pairing. This is the cumulative total variation of the ACTUAL six physical area labels. It is not the net endpoint area difference, which can vanish for a nontrivial band excursion. Thus its normalized Laplace transform is exactly
    E_X exp[-kappa V_(2k)]
       = <X,Phi_kappa^(2k) X>/<X,Phi^(2k) X>.                 (2)
For each kappa fixed with rho_kappa>0, the spectral theorem on the actual self-adjoint operators gives positive even-depth lower >=rho_kappa^(2k) times the squared nonzero top-positive overlap with X, and upper <=rho_kappa^(2k)||X||². Hence the full long-depth pressure of cumulative total variation exists:
    lim_(k→infinity) (1/(2k)) log E_X exp[-kappa V_(2k)]
       = log(rho_kappa/rho_0).                               (3)
This is not a hypothetical path-weighted stochastic model: the entire unmarked EPRL gluing and the precise physical readout at each band give it. For example the usual exponential Markov inequality for this NONNEGATIVE actual history law yields
    limsup_(k→infty) (1/(2k)) log Pr_X(V_(2k)/(2k)<=v)
       <= kappa v+log(rho_kappa/rho_0)
for any kappa>=0. This gives true pressure control of low total variation events if a strict source pressure gap is established. We currently do not assert a uniform gap or that this rate is nontrivial for every v. Similarly it is not a continuum proper-time large-deviation formula: depth k is the genuine integer number of bands. The statement remains valid even if the full raw operator has a negative peripheral eigenvalue, precisely because the spectral bound uses even depths and the measured history probabilities are CP-nonnegative.

## 4. Quantitative full operator source removal, and exact frozen-change limit

By the genuine side tetra Gauss law |t_e-s_e|<=r_x+r_y and the six actual cut incidences, the earlier physically dimensioned area increment proof gives on every actual shared datum contributing to (1)
    D(t,s) <= 6 sqrt(3) alpha R_xi,   R_xi=max_(cut x)(2r_x+1).
At each fixed h the actual original full after-tag-contraction absolute majorant for a radial label>K has norm <=C_h K^(-delta), delta=1/400, from compact-physical-transfer-arbitrary-interior-depth.md. Restricting the actual pointwise-mirror Kraus sum to shared R_xi>K is EXACTLY the same restricted ordinary amplitude subset, with the interior radial sums on each half still present; its norm is thus bounded by this physical tail. Consequently for any PSD unit X, the unweighted positive measure
    mu_X(t,s,xi)=Tr[X_t A_(t,s,xi) X_s A_(t,s,xi)^dagger]
has total <=rho_0 and tail mu_X(R_xi>K)<=C_h K^-delta. These are now uniform over ALL positive input test operators, not just the Perron state.

The difference Phi-Phi_kappa is itself CP and self-adjoint. Evaluate its positive Rayleigh form: using the true jump bound,
    <X,(Phi-Phi_kappa)X> <= integral min(1,6 sqrt(3) kappa alpha R) dmu_X.
For kappa alpha small, set M=1/(6 sqrt(3) kappa alpha)>=1. The identity integral min(1,R/M) = integral_0^1 mu_X(R>uM)du, split at 1/M, bounds the last expression by rho_0/M + C_h M^-delta/(1-delta). Taking the full positive Rayleigh supremum therefore gives the actual whole unmeasured operator norm estimate
    ||Phi-Phi_kappa||/rho_0 <= C [1+C_h/rho_0](kappa alpha)^delta,
         delta=1/400, 0<kappa alpha<=1/(6 sqrt(3)).            (4)
This is stronger than mere continuity of individual geometry expectations. It controls all cap spin and shape input/output superpositions (not only reflected equality of their internal labels), and the effect of the true jump generating source on the full norm itself. The exponent is deliberately the previously established conservative general full-tail exponent. No use of a separated-adjacent-h bound on the matched-equal family has been made.

Whenever the nonzero normalization is used, (4) also bounds the difference of Phi/rho_0 and Phi_kappa/rho_kappa by at most twice its right hand side (use the reverse norm difference and write the normalized difference with denominator rho_0). Telescoping normalized contractions gives a true k-band error <=2k times the right side. Thus a sufficient joint jump-source removal regime is k[1+C_h/rho_0](kappa alpha)^delta→0, with no artificial intermediate seam projection. This is not claimed to be the sharp physical macroscopic source scale.

In the other direction the six colors are half-integers and A_e is strictly increasing. The discrete adjacent increment satisfies
    sqrt[(n+1)(n+3)] - sqrt[n(n+2)] >=1, n=2j>=0,
since the squared difference comparison uses sqrt[n(n+2)]<=n+1 (its square differs by +1). Hence any distinct s,t have D(t,s)>=alpha/2. The kappa-infinite map is exactly the direct sum of the blocks with t=s: in each band only an identical seam area vector is allowed, while every interior color and all full shape tags still vary. It is an honest FROZEN-CHANGE transfer, not the earlier cut-zero projection (nonzero shared colors also propagate when unchanged). Its difference from finite kappa is a CP map, bounded in positive Rayleigh form by exp[-kappa alpha/2] times the unweighted full form. Therefore
    ||Phi_kappa-Phi_infty|| <= rho_0 exp[-kappa alpha/2].
On the genuine matched curved family rho_infty>=D_h>0. This makes the variation pressure a true interpolation between unrestricted geometry changes and frozen shared area, always within the original vertex amplitudes. Strict superiority rho_0>rho_infty would require geometric coupling of a norm state of the frozen map to changing colors; we have not established that for all actual h. The next explicit prepared-boundary signal does not need such a global spectral claim.

## 5. Concrete nonzero physical SCALE response at the curved matched cap

At the actual growing curved h and fixed real conventional gamma, use the matched bivalent w_0 and its two independent fixed seam stars at vertices 3 and 12 from pointwise-mirror-geometric-excursion.md. Their output seam colors t_(b,c) have four additional labels b,b,c,c, with the two matched cut colors unchanged. Their actual geometric jump from baseline is
    D_(b,c) = 2 alpha [sqrt(b(b+1))+sqrt(c(c+1))].
For b+c>0 this is a true nonzero geometry change, even though the following physical two-band return has the SAME baseline geometry at both endpoints. The full unweighted true outgoing seam component has norm square >=c_(b,c,gamma) J^-96 at fixed b,c, from the earlier actual forced-radial crossing-vector PSD bound. The geometric jump source scales this complete component by exp[-kappa D_(b,c)]; no internal spin or shape projection has been made to obtain that fact. Since w_0 lies in just one shared seam block, self-adjointness and the ordinary norm-square identity yield the EXACT whole-amplitude return difference
    Z_2(0)-Z_2(kappa)
      = <w_0,Phi² w_0> - <w_0,Phi_kappa² w_0>
      = sum_t [1-exp(-2 kappa D(t,s_0))] ||P_t Phi w_0||²
      >= c_(b,c,gamma) J^-96 [1-exp(-2 kappa D_(b,c))].        (6)
The chosen input is in the common positive phase convention; the physical original scalar is unchanged by F. This is independent of any pressure suppression assumption. The shared matched equilibrium baseline may have macroscopic absolute seam area, but those unchanged entries do not contribute to D. Thus this tests actual geometry transport, not the static area's cost. The numerator compares two true geometrical generating amplitudes, with changed physical sources on BOTH real bands and all intermediate labels summed.

The genuine same-state single-band diagonal D_h is comparable to J^-48 from the earlier full-radial matched proof. Consequently the change in (6) divided by D_h² is bounded below by a positive J-independent number at fixed nonzero microscopic source kappa alpha and fixed nonzero b,c. If instead scale the source with a macroscopic area resolution alpha J, kappa alpha of order J^-1, the same microscopic excursion supplies a lower of order J^-1 in that relative calibration. This is a dimensionally correct distinction between a physical microscopic change and a macroscopic area reader, not an inference about proper-time or full norm normalization. We make no claim that the denominator ||Phi||² or even the complete two-band Z_2(0) is comparable to D_h².

Using additionally the earlier ANALYTICAL joint crossing vector estimate as in pointwise-mirror-geometric-excursion.md, let one modified seam star b run through [J,2J], keep the other c fixed (including c=0), and use a source kappa alpha of order J^-1. Each resulting D_(b,c) is of order alpha J; hence its bracket in (6) has a fixed strictly positive lower. The genuine distinct outgoing seam-color squared norms are at least c J^-96 d_b^-14 at fixed c, from the actual forced-radial full CP lower. Summing this physical shell gives the additional macroscopic change response
    Z_2(0)-Z_2(kappa) >= c J^-109
for such a source, i.e. >=c J^-13 in matched D_h²-relative calibration. It is merely a lower, not the dominant macroscopic variation scaling, and it inherits the earlier joint crossing asymptotic (the fixed-b microscopic result above does not need that stronger input). This shows concrete actual geometric variation contributions separated in physical scale despite identical overall exterior geometry. Neither pressure strictness at a frozen Perron state nor O(1) jointly normalized continuum change has been surreptitiously assumed.

Verification: GeometricJumpPressure.lean checks the exact squared adjacent-area lower spacing, cleared two-band and high-shell exponents and bridge factor identity. geometric-jump-pressure-replay.py independently verifies the true six-edge seam split into unchanged matched edges and the two independent star pairs, exact area increment algebra and geometric response weights. All true half pressure, cumulative history, norm stability and concrete source response are the analytic proofs above on the existing full EPRL amplitude with stated domains.
