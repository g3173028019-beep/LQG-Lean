[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Sharper heterogeneous sector spectrum and the exact common-versus-sectorwise pressure normalization tradeoff

This consequence uses the original arbitrary-external-h local inequalities, its compact all-h direct sum and actual reflected-half CP operator of all-puncture-pressure.md. It establishes a sharper true sector singular-value scale simply by using the correct ABSOLUTE spin budget, and then makes precise a normalization choice of direct relevance to any growing-h use of this original theory. It does not modify any dynamical EPRL vertex or physical shell amplitude. The sectorwise calibration below is a mathematical comparison of normalization conventions, NOT an asserted model change, a new LQG or the original raw amplitudes.

## 1. Absolute spin rank at fixed actual h; improved singular prefactors

Let A=sum_t floor(log2 d_h(t)) of the actual arbitrary 24 puncture color dimensions. At fixed h, instead of a slice budget relative to one selected common log H use the actual ordinary absolute log M_m=sum_e floor(log2 d_(m_e)). Let P_L^h retain ALL physical cap states with M_m<=L. There are only 36 varying slice colors in this one fixed h block, so for a fixed slice log tuple the number of integer slice color choices is at most C 2^{M_m}; it does NOT pay an additional J^36 of baseline colors. There are at most (1+L)^36 such log tuples. The 24 true invariant ranks are bounded in product by prod_t d_h(t)<=C 2^A, since the h is fixed. Therefore the correct genuine cap rank bound is

    rank P_L^h <= C 2^A (1+L)^36 2^L .

From the already exact local/genuine global correlated color-shell inequality of all-puncture-pressure.md we have the complete fixed-h exterior omitted-shell gain >= A/8 + (1/9) max(M_m,M_n). The independent all-log inequality gives >=(47/408)A+(2/51)M_max, so the same polynomial/geometric shell split yields the true exterior norm error

    ||T_h-P_L^h T_h P_L^h|| <= C 2^(-A/8) (1+A+L)^B 2^(-L/9).

This is the actual absolute-log tail, not merely a rephrasing of a relative H budget. It holds uniformly for all arbitrary label ratios and also if any ordinary total radial cutoff is already imposed. By singular-value finite-rank min-max, choosing L from log2(n/(C 2^A)) minus the harmless rank logarithm allowance now gives

    s_n(T_h) <= C 2^(-A/72) n^(-1/9) (1+A+log(2+n))^B1.      (1)

Indeed A/8+L/9=A/72+(A+L)/9 and A+L is the actual rank-budget leading log. For n smaller than the first such rank budget, use the true whole-sector upper rho_h<=C_epsilon 2^(-(7/24-epsilon)A)poly(A), which is stronger than the proposed RHS in that range after increasing the polynomial exponent/constants. The same calculation with the independent original radial-cross-shell margin (29/192)A+(3/32)M_m yields another valid bound

    s_n(T_h) <= C 2^(-11A/192) n^(-3/32) (1+A+log(2+n))^B2.   (2)

Their minimum is permissible throughout. All fixed-h whole spin and shape sectors are included. In the originally comparable h family with A=24 log2 J+O(1), the two prefactors are now J^-1/3 and J^-11/8 respectively, not the much weaker J^(11/3) and J² upper prefactors obtained by a relative-budget rank estimate. This is an exact use of the same tail certificates, not a new estimated decay exponent from numerical sampling.

For the actual matched h with rho_h>=c J^-48 and the fixed physical S=T_h/rho_h, set Q10=Tr |S|^10. The same proved dyadic singular-count estimate as in cyclic-pressure-near-spectrum.md, now applied to (1), gives

    Q10 <= C max(1,2^(-A/72)/rho_h)^9
                 (1+A+log(2+2^(-A/72)/rho_h))^B3
         <= C J^429 polylog J.                             (3)

Indeed the decreasing power rate is n^-1/9, p=10>9, and 2^(-A/72)/rho_h <= C J^(143/3). Raising this head count threshold to the ninth power gives 429, improving the prior 465. It follows that the true positive near-principal periodic trace concentration and cyclic pressure bracket use this stronger effective trace size. For the two absolute physical log regulators of all-puncture-pressure.md, the relative error of the actual finite fixed-h map remains bounded by

    C [J^45 (1+H+L)^B 2^(-L/9) + J^(229/5)(1+H+R)^B 2^(-4R/15)] .

Here L,R are the ABSOLUTE slice/radial log budgets. Multiplying this error by the stronger uniform trace Qbar_10 gives the largest J exponent 229/5+429=474.8. Thus the actual relative trace telescope with ten Schatten factors now permits the explicit sufficient trace budget U_trace=477H+3 log2(N+1)+A0 log2(2+H+log2(N+1)), L=ceil(9 U_trace), R=ceil(15 U_trace/4) for N>=11 and fixed sufficiently large A0 to absorb log powers. This is a further quantitative saving in worst-case regulator cost. It does not claim those finite spin matrices have already been evaluated or are computationally small.

## 2. A precise common-normalization obstruction follows from the original full h pressure

Let rho_* be the true all-puncture pressure proved in all-puncture-pressure.md. It is attained among finitely many genuine reflected diagonal label lists, with rho_*>0 due to the true vacuum sector. In any actual family h(J) whose external log sum A tends to infinity, the whole original norm rho_h tends to zero by the arbitrary heterogeneous exterior estimate. If the scaled operators T_h/a_J are to remain uniformly bounded on a collection containing both the fixed physical vacuum sector and these large-h sectors, then a_J>=c>0, because the true fixed vacuum has nonzero norm. Thus their large-h block norms necessarily vanish. Conversely a choice of a_J intended to give bounded-below large-h norms requires a_J->0, so the vacuum block norms diverge. At every k>=1 the actual normalized ordinary powers inherit these direct invariant-block norm comparisons; no selection of particular coherent states or intermediate colors enters.

Therefore a single common scalar calibration over that entire collection cannot simultaneously retain bounded fixed-low-h evolution and a nonvanishing whole large-h block. This is a genuine normalization obstruction specific to the established physical band and its true complete spectrum. It does NOT contradict the earlier results on normalizing each h by its OWN norm, and it is not a general continuum proper-time or arbitrary LQG impossibility theorem. It identifies exactly why such alternatives are mathematically different, rather than assuming every normalization is harmless.

## 3. There is an exact positive half-pressure calibration, but it changes the all-sector spectral summability

In the true countable reflected half-algebra label i runs over all possible twelve h labels of the R disk, s over common cut colors, and H_(i,s) is the actual full half Hilbert space. Each pair i,j is an independent actual full conserved puncture sector. Let rho_i=||T_(ii)|| be the genuine positive reflected-sector pressure. The actual complete mixed contraction inequality already gives ||T_(ij)||<=sqrt(rho_i rho_j). If rho_i=0, every actual half matrix element of A_i(t,s,xi) vanishes: its rank-one positive reflected pairing is the sum of squared absolute half matrix elements and equals zero. Thus all such true mixed blocks vanish too. Keep those zero blocks zero in the following definition, or restrict to nonzero half pressure labels; no division by zero occurs.

For positive rho_i form the scalar pressure calibration of each actual half operator

    B_i(t,s,xi)=A_i(t,s,xi)/sqrt(rho_i).

Every actual A_i(t,s,xi) has operator norm <=sqrt(rho_i), by the exact rank-one reflected pairing bound. Thus every B_i is bounded with norm <=1 and its countable direct sum over i is bounded. The full calibrated block map is precisely

    S_(ij) = T_(ij)/sqrt(rho_i rho_j).

This is a genuine mathematical normalization of the original already computed whole-band blocks, preserving the true reflected vectorization and common seam phase, not an alteration of the actual EPRL internal spin amplitude or a physical redefinition of unmeasured histories. Its norm on each mixed block is <=1 by the actual half-pressure Cauchy bound, and on each nonzero diagonal block its positive norm is exactly one. Hence their entire direct sum is a bounded self-adjoint map of norm one. It is also genuinely completely positive in the full half HS representation: on finite sets of half labels use the true block-diagonal B_i Kraus sums (each ordinary half A_i still contains all of its internal coherent radial histories); then exhaust the countable half label corners exactly as in the proof of all-puncture-pressure.md. Positivity at every finite amplification is closed in HS norm and the whole map is uniformly bounded. This proof does NOT require the original arbitrary per-label inverse pressure multipliers to define a bounded operator on the underlying Hilbert space independent of the true A_i.

This is the scalar calibration compatible with normalizing every reflected half sector to its own unit pressure while retaining exact maximal compatible mixed scalar factors. If the normalization is effected by multiplying each actual half amplitude A_i by a scalar alpha_i, the nonzero diagonal norm-one requirement forces |alpha_i|=1/sqrt(rho_i), so the mixed scalar magnitude is exactly 1/sqrt(rho_i rho_j), with possible label phases corresponding to a rephasing. More generally one may further multiply the calibrated mixed blocks by a positive-semidefinite label Gram matrix K_(ij) with K_(ii)=1. Such a label Schur multiplier is CP on every finite matrix corner (factor a finite Gram as inner products and use diagonal Kraus factors), preserves the actual unit diagonal pressures, and extends boundedly on these block HS spaces because |K_(ij)|<=1. This describes a sufficient family of coherent scalar calibrations. Its largest possible mixed magnitudes are already the rank-one all-ones choice. If one tried instead to normalize each nonzero mixed block by its OWN ||T_(ij)||, factors would exceed this geometric-mean scale whenever the actual mixed Cauchy pressure inequality is strict; such factors cannot in general be realized as a positive label Schur multiplier with unit normalized diagonal. We do not claim that every arbitrary per-mixed-block normalization necessarily violates CP for the particular original dynamics (that would require more information about the actual mixed amplitudes).

This compatible sectorwise calibration has a provable cost. There are infinitely many nonzero genuine reflected half label lists i: the previously proven actual matched growing h family alone has positive full reflected pressure >=c J^-48 for arbitrarily large distinct equatorial integer labels. For each such i, the calibrated diagonal compact CP map attains a positive eigenvalue exactly one. These vectors live in orthogonal actual external label sectors. Therefore the full direct sum S_cal has an INFINITE orthogonal unit eigenfamily at its positive principal end. It is not compact, cannot be Schatten of any finite exponent, and no positive integer power can be trace class on the whole countable external-color sum. In particular its positive even periodic trace is infinite; at odd depth there is no trace-class cyclic trace (no claim of a sign of an arbitrary formally reordered conditional series). This cannot be cured by choosing label phases or any unit-diagonal CP Gram multiplier of the preceding kind, since their actual diagonal blocks are unchanged. Thus the trace-summability proof of all-puncture-pressure.md belongs to the raw original physical amplitudes (or one global common scalar), not to this sectorwise unit-pressure convention.

This is a concrete tradeoff: true all-h common pressure retains compactness and makes every large-h block subperipheral; making every nonzero reflected diagonal block unit pressure with a legitimate coherent CP scalar convention preserves possible large-h pressure sectors but necessarily loses global compactness/periodic trace summability. Neither conclusion asserts a particular geometric source occupies the individual unit pressure eigenvector.

## 4. Exact interpolating criterion: exterior pressure weights

For completeness this tradeoff can be stated sharply for bounded nonnegative desired diagonal pressure weights w_i, on the positive-pressure half labels. Multiply the preceding calibrated A_i by sqrt(w_i) to produce the actual half maps with pressure weights. Then the full mixed block is

    S_(ij)^(w) = sqrt(w_i w_j) T_(ij)/sqrt(rho_i rho_j).

The same full finite-corner proof gives a bounded CP self-adjoint direct sum whose norm is sup_i w_i (mixed norm <=sqrt(w_i w_j), and each nonzero diagonal has norm w_i). This direct-sum operator is compact IF AND ONLY IF for every epsilon>0 only finitely many positive-pressure half labels have w_i>=epsilon. For necessity, infinitely many such i give orthogonal genuine diagonal eigenvectors with positive eigenvalues >=epsilon, impossible for a compact operator. For sufficiency, take a finite set I containing all w_i>=epsilon. The finite pair block restriction is compact because each original fixed-sector block is compact and is multiplied only by a fixed scalar. Every pair outside I×I has at least one w<epsilon, hence norm <=sqrt(epsilon sup_i w_i); the norm of the discarded actual direct-sum block operator is at most that. Thus the actual full direct sum is the norm limit of finite sets of complete compact sectors. This criterion is exact and independent of unknown principal geometric states. Necessarily Schatten p summability requires sum_i w_i^p finite (one positive diagonal eigenvalue per i), though that alone need not be sufficient because of other modes in each actual sector and all the mixed corners. We do not assert an unproven sufficiency.

## 5. Verification and scope

AbsoluteSpinPressureCalibration.lean verifies the exact scalar rank-budget exponent identities, norm comparison algebra for mixed sector weights and cleared effective trace exponents. The actual full absolute spin shell tail is an analytic consequence of the prior exact local Farkas inequalities; the compact all-h algebra and true Cauchy/mirror normalization were already proved on the original physical operators. These arguments identify normalization choices and their genuine operator consequences without deciding which renormalization a physical continuum limit would select. All input integrals, spin weights, genuine external conservation and half-history coherences remain the original ones before the explicit scalar comparison. No huge spin summation, new geometric variants, artificial measured transfer or external literature correction is used.
