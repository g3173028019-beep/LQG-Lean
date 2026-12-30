[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual joint comparable-spin Schur shell after the endpoint pair gaps

This closes the last counting ambiguity of the exact low-geodesic network's all-tag local bounds. It treats each actual endpoint's pair resonance by summation, rather than assuming a pointwise large pair gap. The result is a real operator-norm upper bound on the **complete comparable-scale shell** of the cofinal kernel, with all its genuine shape channels and the finite radial color sum retained. It does not imply all-scale boundedness, or the original full pressure upper. The missing uniform joint estimate is now quantitative.

## 1. Actual fixed-radial block decomposition

Work in the exact limiting scaled CP kernel of FixedLowPressureLimit with the true matching-spin prefactor factored out. Fix an admissible complete assignment of the fourteen longitudinal radial labels r. The actual low exterior slice carrier is a direct sum over the 24 physical unmatched colors and their admissible half shape tags. For each actual pair of color lists m,n let K_r(n,m) denote the block between these full half shape spaces, including the true unmatched slice weights but not the fourteen radial face weights. This is a full tag-to-tag operator, not an entry coefficient. Invalid color lists and rank spaces can be extended by zero into their ordinary direct sums.

Orient all 24 flag cells by increasing inversion order. The actual local all-tag estimates of InteriorLowAllTagPressure and EndpointLowAllTagPressure are valid for precisely these orientations. Compose local operators in order, tensoring each with the as-yet unprocessed external and internal tag identities as required. At every shared side the already produced tag is retained as a live Hilbert slot until the next local operator consumes it. Internal edge orientations give an acyclic ordering, so no trace norm or separate dimension multiplicity occurs. The norm of the fixed-color block is bounded by the product of these 24 local op bounds. This is valid for arbitrary entangled half cap tags at input and output.

Use dimensions x=d_m and y=d_n, all integer and >=1. Let η=2ε in the local weights, which can be arbitrarily small. The line-pair decay contributes x^(-1+η)y^(-1+η) over an actual unmatched edge's two incident sites, and its genuine exterior normalization contributes sqrt(x y). The twenty ordinary unmatched edges each have both opposed one-leg side row gains, giving the resulting scalar weight

    W_ord(x,y)=x^(-1+η)y^(-1+η).                         (1)

At the initial endpoint's two physical unmatched edges (two D/E edges), the neighboring actual interior side has its tag incoming. Its chosen gain is x^-1/2. At that initial endpoint itself the actual two-pair stack gain is

    g(x,y;u,v)=[1+max(|x-u|,|y-v|)]^-1/2,

where u is the dimension of the genuine input-pair radial label, and v is that of the genuine output-pair radial label. Indeed |dimension difference| is exactly twice the half-integer spin difference, and the exact rank-stack bound of EndpointLowAllTagPressure applies. Thus its full edge scalar weight is

    W_init(x,y;u,v)=x^(-1+η)y^(-1/2+η)g(x,y;u,v).         (2)

At the terminal endpoint the neighboring interior side is outgoing, with chosen gain y^-1/2 and the correct terminal pair's u,v radial dimensions. Therefore

    W_term(x,y;u,v)=x^(-1/2+η)y^(-1+η)g(x,y;u,v).         (3)

The four distinct endpoint edges were verified in EndpointLowAllTagPressure. All remaining 20 have (1). In particular no hidden extra shape factor appears in these weights, and the true radial labels can coincide with either exterior spin (g=1 at the actual double resonance). The full fixed-radial color block norm is bounded by a constant times their product. The triangle admissibility inequalities and shape compatibility can only reduce this nonnegative scalar majorant relative to a sum over independent exterior dimensions.

## 2. Uniform translated gap sums, including true resonances

For any positive integer M, any arbitrary integer u, and a dyadic dimension interval I_M=[M,2M)∩N, we have

    sum_(x∈I_M) (1+|x-u|)^(-1/2) <= C sqrt(M).            (4)

The bound is independent of u, even if the interval contains u. On the half-lines x>=u and x<=u each integer distance from u occurs at most once. The exact distance fibers and intervals are verified natively. In the near set |x-u|< M there are at most two points at each nonnegative integer distance q<M, giving 2 sum_(q=0)^(M-1)(q+1)^-1/2 ≤4 sqrt(M). In the remaining interval of at most M values each term is <=M^-1/2, giving another sqrt(M). This proves (4) uniformly, without dropping the resonant point.

Fix disjoint positive dyadic exterior dimension scales M_e,N_e for source and target on each actual unmatched edge e. For fixed source x and radial colors, g <=(1+|y-v|)^-1/2 and (4) applies to the target dyadic interval; conversely for fixed target y we use g <=(1+|x-u|)^-1/2 and (4) applies to the source interval. Thus the scalar row/column bounds for an individual edge, suppressing absolute constants and writing the exponents explicitly, are

    ordinary: row <= M^(-1+η) N^η;
              col <= M^η N^(-1+η);

    initial:  row <= M^(-1+η) N^η;
              col <= M^(-1/2+η) N^(-1/2+η);

    terminal: row <= M^(-1/2+η) N^(-1/2+η);
              col <= M^η N^(-1+η).

For example, the initial row uses N^(-1/2+η) times the true translated gap sum O(sqrt(N)); its initial column uses M^(-1+η) times the corresponding O(sqrt(M)). No claim is made that a single resonant matrix entry has the typical nonresonant gap. The two different endpoint weights are genuinely averaged on whichever color index is summed.

The finite block Schur test is valid directly on the exterior direct sum of Hilbert shape spaces: use ||K_r(n,m)ψ_m||≤||K_r(n,m)|| ||ψ_m||, then the standard nonnegative scalar row/column norm estimate. With the product block norm bound of section 1 and independent enlargement of color sums, one obtains the following operator norm for the actual fixed-radial rectangular block from the source dyadic color box M to the target box N:

    ||K_r[N,M]|| <= C_η
      prod_ordinary M_e^(-1/2+η)N_e^(-1/2+η)
      prod_initial  M_e^(-3/4+η)N_e^(-1/4+η)
      prod_terminal M_e^(-1/4+η)N_e^(-3/4+η).           (5)

The constant is uniform over the complete actual radial assignment r. Equation (5) is an explicit mixed exterior hierarchy statement; it is already stronger than just a diagonal equal-color count. In particular each of the four endpoint edges contributes the very same power R^(-1+2η) as an ordinary edge whenever both its source and target dimensions are within fixed ratios of R, even if all its radial-pair differences can vanish. Endpoint resonance no longer degrades the balanced Schur upper bound.

## 3. Comparable exterior and radial scale: genuine upper, partial gap

Take all 24 source/target unmatched dimensions in [R,cR] for fixed c>1 (or fixed dyadic boxes of comparable scale). For one fixed genuine radial assignment equation (5) now gives

    ||K_r[comparable R]|| <= C_(c,η) R^(-24+48η).

The fixed-width comparable dyadic cover has a number of boxes independent of R. Retain the actual sum over all fourteen radial colors also in [R,cR]. At most C_c R^14 such assignments occur, with the actual physical product radial face weight prod d_(r_l) <= C_c R^14. Each complete fixed-radial tensor network is bounded as above without assuming positivity of individual radial terms; the triangle inequality controls their sum. Hence the norm of the real full component of the exact cofinal kernel with this joint comparable shell (including its genuine radial weight and every side/cap shape) obeys

    ||Psi_[all actual comparable R]|| <= C_(c,δ) R^(4+δ),

for any δ>0. This is an actual operator inequality, not a power-count heuristic based on scalar fixed tags. In particular the previous concern that four endpoint-edge resonances could introduce an additional dimension count on this shell is resolved. The same reasoning applies to a fixed comparable radial shell chosen without projecting any intermediate propagation state; it is a bound on a component of the genuine defining radial sum, not replacement dynamics. The exponent is not summable, and there is no lower pressure implication.

The four-power surplus comes from fourteen independent radial sums/weights (at most R^28 combined) and the proven total actual exterior color/block norm R^-24. At fixed comparable scale, a further uniform genuine gain R^(-4-ζ), ζ>0, in the radial-weighted all-tag operator shell would suffice for a summable bound on this particular comparable regime. This is only a sufficient improvement, not a claim that the four powers are sharp or that every hierarchy would then close. Other regimes of mixed dyadic exterior and radial scales remain separate. Multiplying the fixed-D/E-tag radial-min bound from JointLinePairDecay directly into (5) is not legitimate: its fixed-tag radial marginal estimate is not the needed norm on arbitrary correlated varying side tags.

Consequently this unit narrows the precise remaining whole-norm interface. The previously proved true dense jointly cofinal columns and closed positive pressure form remain valid; uniform boundedness of the cofinal operator and exchange with the original high-spin limit are still unresolved. Neither whole principal occupation of the actual nondegenerate geometry nor the full original pressure is inferred. No claim of divergence follows from a growing upper bound.

## Verification

ComparableLowShellSchur.lean verifies the actual integer gap half-line injectivity/interval-width estimates (no spurious multiplicity at resonance), the distinct endpoint row-column exponent ledger and the full comparable-shell power count. The full block operator composition, discrete translated square-root gap sum, and Hilbert direct-sum Schur estimate are the explicit analytic proof above using the previous actual five-tag flattenings of the original geodesic kernel. The pointwise limit in a holds fixed low/radial labels; no growing-label finite-a approximation is assumed.
