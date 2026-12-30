[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Executable geometric specification and certified finite-compression tests of the actual Regge principal corner

This advances the physical binary dephasing criterion to a concrete, reproducible actual macro target and to a rigorous a posteriori test that can be applied to finite genuine-transfer data even without a prior proof of simplicity or a full spectral gap. We performed the exact exterior geometry, color, tag-rank and support-budget computation for the original 24-cell family at J=512. The resulting target has actual finite dimension about 7.24e56; its actual complete EPRL operator entries and numerical constants for the uniform cutoff remainder have not yet been computed. We do not simulate or invent these inputs. The companion replay includes the actual half-color masks and an exact rational certificate CHECKER for externally certified matrix and residual bounds, not an EPRL amplitude integrator. A second result improves the earlier direct cyclic spectral probe: a positive binomial average of actual unmeasured depths with a trace-class even prefix gives geometric suppression of all off-top eigenvalues when a positive spectral gap is known, including the negative peripheral mode. It does not need a repeatedly measured propagation.

## 1. Actual macro probe J=512, finite gamma=137/500

The geometry is the same original n=(2,-2,5,3), g=I-(101/4200)nn^T on the real 4-cube link. Freeze the equator as in pointwise-mirror-full-transfer.md and use the real four-spoke perturbation b on squared edges (0,13),(0,14),(2,15),(1,15). The actual boundary triangle squared areas are the exact Heron polynomial of its three squared lengths:
    A^2=(2(lm+ln+mn)-l^2-m^2-n^2)/16.
All lengths at b=0 are rational Lorentz inner products of actual real coordinate-bit vectors; each permitted spoke squared length changes by b. This boundary area formula does not involve the varied interior body diagonal q. Thus every exterior squared area is a rational quadratic in b. For every sufficiently small genuine nonzero b on the previously established curved Regge IFT branch we can use the exact same integer color block as at b=0, verified by a rational interval bound below. No claim is made that the full IFT branch exists through the entire rounding interval without its prior local geometry hypothesis.

At J=512, choose physical integer spins as nearest integers to J A (not dimension rounding and not floating approximate Heron roots). The exact replay computes each floor by integer isqrt of the rational squared value, and compares to the squared half-integer threshold for the nearest integer. Every boundary triangle has a strict rounding margin. More specifically every rounded exterior color, on both P and Q caps AND the equator, is constant throughout the exact interval |b|<=1/8192. To prove this, write its squared area p0+p1 b+p2 b^2 using three exact rational evaluations. The possible absolute squared-area variation is <=|p1|/8192+|p2|/8192^2. The two integer-spin rounding thresholds (j-1/2)^2/J^2 and (j+1/2)^2/J^2 strictly enclose this entire squared-area interval; there are no equality cases in the actual replay. This is separate from the IFT existence radius; any sufficiently small nonzero b in their intersection gives the actual curved discrete target below.

The actual R half faces (twelve) in lexicographic order and their rounded h labels are
    faces: (1,3,7),(1,3,11),(1,5,7),(1,5,13),(1,9,11),(1,9,13),
           (4,5,7),(4,5,13),(4,12,13),(8,9,11),(8,9,13),(8,12,13);
    h_R:   141,212,141,109,212,109,230,212,212,230,141,141.
The other twelve h equal their g-reflections (g swaps bits0,1). The actual shared six seam edges and the actual fifteen interior half edges are
    seam: (3,7),(3,11),(4,7),(4,12),(8,11),(8,12);
    I: (1,3),(1,5),(1,7),(1,9),(1,11),(1,13),(4,5),(4,13),
       (5,7),(5,13),(8,9),(8,13),(9,11),(9,13),(12,13).
The following lists are ordinary physical integer spins in EXACTLY those orders. For P=0 cap the true seam s and two different half-color patterns a,b (the second transported by g) are
    s: 229,320,229,109,320,109;
    a: 230,141,323,212,342,133,141,113,203,160,212,160,281,113,133;
    b: 230,141,203,212,281,133,141,225,323,298,212,298,342,225,133.
For Q=15 cap they are
    s: 109,109,320,320,229,229;
    a: 133,225,298,298,225,133,342,281,212,212,323,203,141,141,230;
    b: 133,113,160,160,113,133,281,342,212,212,203,323,141,141,230.
The actual side face color difference between edges (1,7),(2,7) is 120 at P and 138 at Q. The two intended corners are thus genuinely off-diagonal half-color corners, not a mirrored diagonal preparation. All colors are macroscopic and integer, so the ordinary Gauss parity holds identically.

Each real cap tetra carries its prescribed h and three m labels. For integer spins q1,q2,q3,q4 its exact compact invariant dimension is
    min(q1+q2,q3+q4) - max(|q1-q2|,|q3-q4|) + 1
when the nonnegative interval overlaps, as it does on EVERY actual cap tetra here. We verified dimensions from 86 through 421, and the minimum absolute signed spin sum over all tetrahedra and all independent four signs equals 2. Thus the actual discrete cap labels also preserve the strict nonresonance needed for the previous all-tag theta floor. There is no interpolation of arbitrary continuous geometric labels into nonexistent spin sectors.

For the two half spaces of the P cap the exact tag dimensions by triangle are
    a: 278,421,163,219,364,144,283,203,144,404,203,219;
    b: 283,404,163,86,364,219,278,281,219,421,281,86.
The products are respectively 32537858797206615208615354368 and 22237269140306769013381617792. Q reverses the two products by complement. Thus either actual full target corner P_ab has rank
    N_m=723553123322781789423166348152906089139822009695213715456 .
This is about 7.24e56, retaining the actual 24 full invariant tag factors, not one LS ray per tetrahedron. All 36 slice dimensions 2m_e+1 are below 2J, so BOTH target color configurations have aggregate positive log budget S_m=0 for the regulator of full-spin-hyperbolic-budget-spectral-cutoff.md (H=floor(log2 J)=9). This means they belong to the initial finite physical cutoff support even though their tag rank is already huge. It does NOT mean that the rest of the ordinary pressure is contained in that budget.

The complete original geometry/label ordering, including all 24 h and all 36 slice edges, is in the exact generated manifest regge-principal-j512-manifest.json, accompanied by ordinary Python replay. These are concrete masks A={a}, B={b}, and A union B on the true fixed seam for the three binary pressure responses, not unspecified symbolic labels. The local coherent frame's total physical incident degree is D_m=38800 for either cap. Thus the earlier explicit coherent-radius r=1/sqrt(512) frame floor equals exactly (1/513)^38800 in these actual spin blocks; this emphasizes why a purely qualitative totality proof cannot replace actual spectral computation.

## 2. A rigorous finite-operator certificate that needs no prior global simplicity or eigen-gap proof

Let T stand for the original full ordinary self-adjoint transfer (or its unitarily phase-adjusted Phi, with identical occupation). Let rho>0 be its true positive spectral norm end and E its actual positive principal projection. Let P_m be the precise target corner of section 1. The positive principal occupation is eta_m=||P_m E||^2. The following is an a posteriori physical computation certificate. It can be used with the true aggregate spin regulator and independently certified integrated vertex matrices, not only with exact analytic eigenvectors.

Suppose we have a finite-rank self-adjoint approximate transfer Ttilde, extended by zero to H, with verified ||T-Ttilde||<=eps. Use a finite approximate near-top subspace with orthogonal projection P (for example the numerically computed positive near-top cluster, with rigorously verified residual and form bounds) and Q=I-P. Use the following CERTIFIED bounds:
    rho >= L>0,
    Q Ttilde Q <= U Q, with U<L,
    ||Q Ttilde P|| <= R0,
    sigma_lo^2 P <= P P_m P <= sigma_hi^2 P,
where sigma_lo, sigma_hi lie in [0,1]. The last comparison denotes the actual form compression to ran P, not a claim about a globally positive ordering of these projections. It can be verified on a finite orthonormal cluster basis by a singular value interval for the rectangular projection into the specific macro tag block. Any lower on the original true rho can be used, e.g. a certified finite Ritz Rayleigh value minus eps or the earlier genuine matched-bivalent lower. The U estimate must include the whole complement of P in H; for a finite approximate matrix extended by zero this is a finite complement plus the trivial zero operator on other colors.

For ANY true normalized positive principal vector x, its eigenvalue equation gives
    (rho Q-Q Ttilde Q) Qx = Q Ttilde P x + Q(T-Ttilde)x.
The positive complement operator on QH is bounded below by L-U>0. Hence the exact coercive residual estimate is
    ||Qx|| <= delta := min(1,(R0+eps)/(L-U)).              (1)
This uses neither a finite approximant's exact eigenvectors nor a lower on the true spectral gap. In particular the positive principal cluster may be degenerate. There is no approximation error multiplied by the enormous target rank in this vector step.

Decompose x=Px+Qx. Then by the actual target form comparison and triangle inequality,
    ||P_m x|| >= sigma_lo ||Px||-||Qx||
             >= sigma_lo sqrt(1-delta^2)-delta
             >= sigma_lo(1-delta)-delta.
The analogous upper is ||P_m x||<=sigma_hi+delta. Consequently
    [max(0,sigma_lo(1-delta)-delta)]^2 <= eta_m
          <= min(1,(sigma_hi+delta)^2),                   (2)
and in fact the lower bound holds for EVERY normalized positive principal vector. This provides a sufficient certificate of actual positive original macro occupation if its left side is strictly positive; the upper can instead demonstrate small occupation. It is not by itself a proof of EXACT zero unless that upper is zero.

A practical choice of P is a finite computed cluster with rigorous matrix residual and diagonal complement pressure bounds. If P is the exact spectral interval projection of Ttilde for eigenvalues >=r_+ - s, where r_+ is its positive upper edge and s>eps with positive threshold, one can take R0=0, U=r_+-s, L=r_+-eps, so delta=eps/(s-eps) truncated at one. Such a certificate works without knowing which nearly degenerate numerical upper modes will split into the actual top. If the finite cluster includes unrelated vectors missing the macro corner, sigma_lo may be zero and the lower test is inconclusive; this is an honest possible failure. For exact upstream bounds from actual finite matrix data, the included Python function certify performs (1)-(2) in rational arithmetic. It does NOT validate upstream Lorentz quadrature accuracy or spectral complement bounds, and it does not silently fill in any missing input with numerical guesses. No physical certificate file for these J=512 full amplitudes exists in this packet.

We also quantify errors in the cyclic trace criterion. For a normalized S=T/rho, a self-adjoint finite approximation Stilde=Ttilde/rhotilde with its own norm, and ||T-Ttilde||<=eps<rho, the established normalization comparison gives ||S-Stilde||<=2 eps/rho. This remains true even if the approximate transfer is not CP because an aggregate radial cutoff does not preserve the exact half representation. For the fixed finite target P_m and any bounded operator difference D,
    |Tr(P_m D)|<=rank(P_m)||D|| .
For the previous F_k=(S^k+S^(k+1))/2, this gives a finite trace error at most N_m (2k+1) eps/rho on the direct target-weight test (equivalently the three combined insertions). This is exact but can be extremely conservative when N_m~7e56 at our target. The vector certificate (2) avoids this rank multiplier when a small near-top subspace can be certified.

## 3. A faster genuine unmeasured-degree principal filter at fixed h

The earlier adjacent even/odd depth average cancels a negative peripheral mode but may have an algebraic error from negative eigenvalues near -1. For the exact binary trace test it is better to use the following positive normalized polynomial in the original complete transfer S, with no intermediate projection:
    H_(p,k) = S^(2p) ((I+S)/2)^k
            = 2^(-k) sum_(l=0)^k binomial(k,l) S^(2p+l).  (3)
Choose p>=19 (2p>36). Each summand is an actual full ordinary unmeasured depth, with its SAME physical normalization rho. The additional binomial weights are a probability distribution over the diagnostic exterior depth, not a modified face measure or a changed per-step transfer operator. This construction is not a claim about continuous physical proper time.

For lambda in [-1,1], its multiplier f_(p,k)(lambda)=lambda^(2p)((1+lambda)/2)^k is nonnegative, equals one at +1 and is exactly zero at -1 for k>0. For every actual fixed-h sector S is Schatten p'>36, hence the even prefix is trace class. All operators in (3) are trace class, and H_(p,k)>=E. The multiplier is bounded by |lambda|^(2p); these powers are summable. Thus H_(p,k) converges in TRACE NORM to E as k tends to infinity, by dominated convergence of the actual compact full spectrum, without an assumed uniform or numerical spectral gap.

If there is a verified fixed-h gap g>0 in normalized units below +1, every lambda off E satisfies lambda<=1-g. As before lambda may be negative (even -1). Then
    0<=f_(p,k)(lambda)<=|lambda|^(2p)(1-g/2)^k.
This gives the rigorous geometric upper
    0<=Tr(P_m H_(p,k))-Tr(P_m E)
         <= (1-g/2)^k Tr(P_m |S|^(2p))
         <= N_m (1-g/2)^k.                               (4)
The sharper whole-spectrum bound replaces N_m by Tr(|S|^(2p)) where known; the target even-prefix trace is a genuine finite fixed-h full spectral moment, not a virtual cutoff guess. The simple top gap is not required for correctness of the limiting formula, only the indicated rate. In particular the near-negative-edge algebraic penalty of adjacent-depth averaging is removed even if negative eigenvalues approach -1.

The binary color coefficient identity (7) of binary-dephasing-principal-corner-probe.md applies to the true H_(p,k), which commutes with the actual HS adjoint symmetry. Combine with the genuine cyclic trace derivatives Z'_(A,m)(1)=2m Tr(Q_A T^m) for each m=2p+l to obtain
    R_A^(p,k) := 2^(-k) sum_(l=0)^k binomial(k,l)
           Z'_(A,2p+l)(1)/(2(2p+l)rho^(2p+l))
       = Tr(Q_A H_(p,k)).
Thus for the real J=512 A,B masks of section 1,
    Tr(P_m E)= (1/4) lim_(k->infinity)
          [ R_A^(p,k)+R_B^(p,k)-R_(A union B)^(p,k) ].      (5)
Every term on the right is the exact ordinary complete cyclic amplitude with ONE marker at unit strength (or its difference of the actual two comparison choices), and every exponent is >36 so the physical cutoff trace theorem genuinely applies. The combination at finite k is a nonnegative upper on Tr(P_m E); if a certified positive gap and trace error bound are available, (4) supplies a lower by subtraction. It remains invalid to infer nonzero principal weight from a nonzero finite upper alone. For example a color block could have nonzero subleading even returns and yet zero top weight, which was the earlier caution.

The approximation error in this new polynomial is also controlled by a true norm estimate. Both S and Stilde are self-adjoint contractions, and their lazy factors L=(I+S)/2 and Ltilde=(I+Stilde)/2 are contractions. Telescoping noncommuting products gives
    ||H_(p,k)(S)-H_(p,k)(Stilde)||
       <= (2p+k/2)||S-Stilde||
       <= (4p+k) eps/rho.
Thus the direct finite target trace comparison has error at most N_m (4p+k) eps/rho. Again the earlier vector residual certificate eliminates the rank multiplier when feasible. These are source-free full-depth estimates, not powers of compressed geometric blocks.

## 4. What numerical computation is still required, and why no result is claimed

The actual established aggregate cutoff theorem gives the complete norm remainder for compatible h as
    ||T-T_(L,R)|| <= C J^5[
        (1+H+L)^B 2^(-L/36) + (1+H+R)^B 2^(-R/18)].
Here T_(L,R) uses total positive-log budgets for all actual slice and radial colors, retains ALL allowed intertwiners, and leaves the true group integral uncut. For the actual matched growing-h family the rigorous rho>=c_gamma J^-48 yields a relative remainder bound with J^53. At J=512 the constant-free balance J^53 alone corresponds to 477 dyadic units; to make a rigorous relative error small by this proven envelope requires very large aggregate budgets (L roughly 36*477 and R roughly 18*477 BEFORE extra log and constant margins). These envelopes are intentionally conservative; they do not show that such enormous cutoffs are practically necessary if better rigorous remainder estimates can be developed. Moreover C,B and the actual matched constant need verified numerical upper/lower values before a numerical fixed-J error certificate can be issued. Big-O hypotheses alone do not supply those values.

The explicit real J=512 target already has ~7.24e56 invariant dimensions at slice budget zero. A full dense matrix and brute-force diagonalization are not a reasonable numerical test here. The existing source tree has actual local numerical Hessian/booster checks and analytic integrated bounds, not a certified finite full EPRL transfer matrix for this geometry, nor the numerical error constants needed by (1). I verified the available project artifacts rather than substituting a small sparse/toy transfer. The geometry-side manifest, masks, exact dimensions, and a posteriori certificate code have been implemented and replayed; the actual noncompact integrated matrix evaluation stage remains missing. A promising usable next step is a targeted rigorous compression/variational approximate top subspace and complementary error certificate enabling (2) without enumerating N_m shape basis vectors, or a much stronger physical complete norm scale and sharper subgroup error which reduces the large regulator budgets. Neither is asserted to have succeeded in this packet.

Verification: ActualCornerResidualProbe.lean proved the finite positive filter properties (including the genuine upper spectral-gap filter and even-prefix bound), finite coercive residual norm estimate via Cauchy, actual corner norm lower/upper from a verified subspace-to-corner comparison, and finite trace error ledger. The leaf passed stock Lean 4.37.1 against the existing coherent frame mathematics with no sorry/custom axioms. actual-regge-principal-j512-replay.py independently generates the exact geometric manifest, and checks its actual cap tags/strict margins and full rank. Its optional certificate checker operates on verified physical numerical inputs; none were supplied. The full operator spectral comparison, Schatten and polynomial filter limit, and actual integrated-error prerequisites are analytical arguments relying on the specified original transfer. No nonzero numerical principal occupation result is claimed.
