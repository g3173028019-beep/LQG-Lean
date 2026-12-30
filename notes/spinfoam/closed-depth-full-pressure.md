[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True periodic full EPRL partition, closed-depth observable distribution and uniform trace ideals

This is a consequence of the original **whole** matched/reflected pressure theorem in mixed-side-full-pressure.md and its actual geometry/depth corollary full-pressure-geometry-depth.md, not a finite-spin trace of a modified contraction. It supplies a genuine closed unmeasured many-band partition with true ordinary exterior colors and all radial/normal sums already in the complete fixed-h transfer. The principal pressure is now seen directly as a joint high-spin/long-period free-energy limit. It also extends the macro-geometry degeneration to the normalized trace ensemble over **all** physical cap states, rather than assuming preparation in a Perron direction.

Write S_J=Phi_J/rho_J for the complete rephased self-adjoint CP contraction, and S_inf for its compact norm-one cofinal limit in the stable charge identification. Let e_J be the actual positive-power norm error (polylogs absorbed by decreasing the exponent). Let P_(J,K) keep all actual ordinary dimensions <=K, equivalently the full low-low cut in the true half-HS vectorization; all compatible matched offsets and all admissible cap shape tags are retained.

## 1. Uniform finite-rank approximation on the entire actual cap

The true complete finite low cap has at most C K^60 orthonormal physical kets, uniformly in J, for K>=2. Indeed there are 24 actual nonnominal ordinary slice labels, each with O(K) choices. The 12 nominal matched labels are not an extra order-J integration: at either actual incident flag the compact polygon with fixed h gives |b-h|<=j+k for its two ordinary neighbors, hence O(K) shifts. Finally the genuine four-valent SU2 invariant at each of the 24 flags has a pair-coupled rank interval inside [|j-k|,j+k], of dimension at most 2 min(j,k)+1<=K. The actual cap shape product and shared colors therefore cost K^(24+12+24)=K^60, up to fixed constants. Both halves' independently chosen tags and nonshared colors are present in this count, with a shared seam color counted just once. This is an upper on the genuine full original cap rank even if some of these choices are incompatible. The same bound holds for the actual complete cofinal charged cap.

The earlier whole norm tail on low windows gives, for K<=J^lambda,

    ||(I-P_(J,K)) S_J|| <= C K^-a0 + e_J,

where a0>0 (any fixed a0<1/10 suffices) and e_J<=C J^-eta. On this range J^-eta<=K^(-eta/lambda). For K>=J^lambda the actual finite-J strict full shell bound gives, for arbitrarily small zeta>0,

    ||(I-P_(J,K)) S_J|| <= C_zeta J^zeta log^B(2+J+K) K^-c

with c>0 from the exact local strict Farkas margin and physical unique matching. Here J^zeta<=K^(zeta/lambda) and log(2+J+K)<=C_lambda log(2+K). Choose zeta<lambda c/4 and absorb the fixed logs into K^(c/4). Thus one obtains a fixed a>0, uniform for all sufficiently large J and all K>=2:

    ||(I-P_(J,K)) S_J|| <= C K^-a.                          (1)

For example take a strictly smaller than min(a0,eta/lambda,c/2). The same is directly true of S_inf by its complete cofinal norm tail. The identity is self-adjoint so the same holds on the input complement. No separate bound on arbitrary individual radial summands is used at this step.

Consequently S_J differs from P_(J,K) S_J P_(J,K), rank <=C0 K^60, by norm <=2C K^-a. For compact Hilbert operators the (N+1)-st singular value is at most the distance to any rank N operator (alternatively, restrict the min-max principle to the kernel of the finite rank approximation). Choosing K comparable to (n/(2 C0))^(1/60) yields

    s_n(S_J) <= C1 n^(-a/60),                      (2)

uniform in J and for S_inf, with finitely many small n absorbed by norm <=1. This is a genuine **whole original** uniform Schatten estimate, including all arbitrary high cap labels, charges, radial integrations and tags that the pressure theorem controlled. It does not assume the entire single-band operator is Hilbert-Schmidt or trace-class.

Fix once and for all any integer m>60/a. The exact power-series test and (2) show

    Tr |S_J|^m <= M_m < infinity,                         (3)

uniformly, and likewise for S_inf. Every integer k>=m then has ||S_J^k||_1<=M_m because the complete operator is a self-adjoint contraction. This is an existence result for a finite universal depth; the estimates are deliberately conservative and do not claim a small minimal m or a calculated one-band trace.

## 2. True closed many-band partition and joint free energy

For any integer d with 2d>=m, the actual complete periodic 2d-band partition is defined as

    Z_(J,2d) = Tr(T_h^(2d)) = rho_J^(2d) Tr(S_J^(2d)).      (4)

The trace is unitarily invariant under the exact physical seam phase F. It is the full trace of the actual composed operators in their original ordinary counting basis, not a trace over an independently chosen finite-charge sector. In any physical ON cap basis the sum of the exact diagonal 2d-band amplitudes is absolutely convergent and nonnegative because S_J^(2d) is a positive trace-class Hilbert operator. Equivalently finite-rank resolution-of-identity approximations may be inserted and then removed for the already composed trace-class powers; no retained color/tag measurement is used. This proves convergence of that actual closed partition in the original amplitude grouping. It does NOT assert absolute convergence of every simultaneous expansion of all signed radial/magnetic paths across unbounded intermediate cap colors; those paths are composed as the proved complete bounded original transfers.

There is an actual +1 eigenvector by mirror CP; hence the following are exact, uniform in J,d:

    1 <= Tr(S_J^(2d)) <= M_m.

With the original matching normalization Z_J of mixed-side-full-pressure.md (Z_J~J^48, Z_J rho_J -> p_off>0), it follows that

    (1/(2d))log Tr[(Z_J T_h)^(2d)]
       = log(Z_J rho_J)+ (1/(2d))log Tr(S_J^(2d)),
    0 <= (1/(2d))log Tr(S_J^(2d)) <= log(M_m)/(2d).         (5)

Thus every joint limit J->infinity, d->infinity, with no relative rate requirement at all, gives the genuine periodic normalized free energy log p_off. This upgrades operator pressure to a closed partition-function result for the actual fixed-h family. The periodic gluing repeats the same physical band and h; it is not a statement for independent arbitrary h histories or continuum proper time.

There is also a strong trace-norm comparison when depth is fixed or grows moderately. In the identified common cap Hilbert space let A=S_J, B=S_inf, and ||A-B||<=e_J (zero extension outside the stable charge embedding as in the complete norm proof). For any k>=m+1 telescope

    A^k-B^k = sum_(i=0)^(k-1) A^i (A-B) B^(k-1-i).

For q=k-1, Schatten Holder with exponents q/i, infinity, q/(q-i) (including an infinity endpoint when i=0 or q) gives a trace-norm bound e_J M_m on each summand: the two power norms equal (Tr |A|^q)^(i/q), (Tr |B|^q)^((q-i)/q). Here q>=m ensures (3) and these traces are <=M_m. Therefore

    ||S_J^k-S_inf^k||_1 <= k M_m e_J.                     (6)

This is genuinely stronger than operator-norm convergence for closed histories. In particular the fixed-depth normalized traces converge and the same holds for bounded block-strong physical observable insertions, by finite-rank approximation of the limiting trace-class power. The proof works with stable low-sector identifications first if desired; the omitted pieces are uniformly trace-small by (1),(2) at every k>=m+1 and the same ideal estimates.

## 3. Complete periodic observable law: macro volume vanishes, quantum volume can propagate

For any d with 2d-2>=m, use the actual positive periodic cap density

    D_(J,d)^even = S_J^(2d)/Tr S_J^(2d).

This is a normalized physical cap Hilbert-space trace density for the original closed even-depth contraction, distinct from the earlier true half-algebra KMS equilibrium density Y_J². If E is any orthogonal cap projection, its actual unmeasured periodic insertion probability is the trace of E against this density. We also use the adjacent closed partition

    L_(J,d)=(S_J^(2d)+S_J^(2d+1))/2
            = S_J^(2d-2) sandwiched by S_J with (I+S_J)/2,
    D_(J,d)^+ = L_(J,d)/Tr L_(J,d).

The adjacent average is a positive trace-class Hilbert operator, since its eigenvalue multiplier is x^(2d)(1+x)/2>=0 for |x|<=1. It is bounded above by S_J^(2d), and its trace is >=1 by the actual positive top eigenvalue. It is a weighted combination of two true unmeasured periodic depths, not a new radial or area cutoff.

For either density and any E, factor the corresponding operator A as S_J H S_J with H positive trace-class, Tr H<=M_m. For the even case H=S_J^(2d-2); for the adjacent case H=S_J^(2d-2)(I+S_J)/2. Then the exact positive trace estimate is

    Tr(E A) = ||E S_J H^(1/2)||_2²
              <= ||E S_J||² Tr H
              <= M_m ||E S_J||².

Dividing by the trace only decreases this upper. Therefore E annihilating P_(J,K) gives, simultaneously over ALL these integer depths and both actual closed trace densities,

    Prob(E)<= C K^(-2a).                                (7)

This uses the **full** true transfer, not merely that its principal vector happens to have low ordinary area.

In particular the largest actual ordinary slice dimension L on the whole cap obeys uniformly Tr(D L^p)<=C_p for every fixed 0<p<2a, by summing the dyadic tail in (7). Consequently ordinary macroscopic area/J has p-moment O(J^-p); all actual h-normalized cap volumes V/J^(3/2) obey the same bound by the true four-valent flux-triple estimate V/J^(3/2)<=C(1+L)/J. The exact fixed-block high-pair flux Gram and quantum-volume limits from full-pressure-geometry-depth.md apply also to these periodic densities. In particular every ordinary flux Gram normalized by J² tends in probability to its rank-one macro form uniformly over every d above the trace threshold; the bounded spectral event of a fixed normalized Gram discrepancy annihilates P_(J,K) for any fixed K at large J. There is no postselection on a rare actual output vector nor a Perron preparation in this conclusion. The genuine classical macro volume disappears from the normalized **entire closed trace ensemble**, for every fixed number of these sufficiently many bands and all joint large-depth limits.

The previous real spin-one shared-cut quantum-volume transition satisfies <X_V,S_J X_b>>=c0>0 for large J, with actual unit PSD rank-one cap preparations and X_V supported on its true two-tet volume >=c1 sqrt J event E_V. Thus ||S_J X_V||²>=c0². The scalar spectral-measure Jensen inequality for the nonnegative variable x² gives, for d>=1,

    <X_V,S_J^(2d) X_V> >= <X_V,S_J² X_V>^d >= c0^(2d).

Since X_V lies in the true event range and S_J^(2d) is positive, Tr(E_V S_J^(2d)) is at least this number. Similarly <X_V,S_J^(2d+1) X_V>>=0 because the rephased transfer is CP and X_V is positive in the real reflected half algebra. Therefore for each fixed d above the trace threshold, the actual periodic probability of this genuine quantum-scale volume event is bounded below by c0^(2d)/M_m for the even trace and c0^(2d)/(2M_m) for the adjacent trace. The bound can decay with depth. It proves surviving true quantum-volume fluctuations in complete periodic ensembles at fixed depth, and does NOT assert volume occupancy in every principal state or uniformly at d->infinity.

For sufficiently large d (d>=m suffices) the von Neumann entropy of these specific normalized cap trace densities is also uniformly bounded, since for 0<=u<=1 one has -u log u <=C sqrt u and Tr sqrt(D)<=Tr |S_J|^d<=M_m; adjacent positive eigenvalues are at most the even ones and the normalizing trace >=1. This is the entropy of the particular cap trace states, not an entanglement entropy of a reduced matter region.

## 4. Peripheral multiplicities in closed histories, without simplicity or uniform clock assumptions

The actual compact S_inf has finite-dimensional peripheral eigenspaces P_+, P_- at +1 and -1. P_+ is nonzero. Write r_+,r_- for their ranks and choose a fixed g>0 separating the remaining spectrum in modulus from 1. On this complement, the Schatten estimate gives directly

    ||S_inf^(2d)-(P_++P_-)||_1 <= M_m (1-g)^(2d-m),
    ||(S_inf^(2d)+S_inf^(2d+1))/2-P_+||_1
                             <= M_m (1-g)^(2d-m).         (8)

The adjacent multiplier removes the negative end exactly. With (6), for joint d->infinity and d e_J->0 the respective periodic normalized traces converge to r_++r_- and r_+, and the full normalized trace densities converge in trace norm to (P_++P_-)/(r_++r_-) and P_+/r_+. All bounded physical readouts with fixed stable block limits (including the actual quantum-scale volume law on low labels) therefore have the corresponding limiting distributions on these finite-rank genuine spectral sectors. No uniqueness is needed and no artificial trace normalization of an individual spin history is used.

For unrestricted joint depth there is still uniform support confinement though not a guaranteed maximally mixed density. For large J norm perturbation gives the true spectral projectors P_(J,+), P_(J,-) on the two separated peripheral neighborhoods, at distance O(e_J) in operator norm from P_+,P_-, respectively, by the resolvent identity and fixed isolating contours. Outside the union the absolute spectrum is <=1-g/2, so its even trace mass is <=M_m(1-g/2)^(2d-m). In the two peripheral blocks the trace mass outside ran(P_++P_-) is bounded by M_m times the squared projector distance, O(e_J²), because the positive density pieces commute with and are supported on those actual spectral projectors. Similarly the adjacent trace in the negative neighborhood has additional factor (1+x)/2<=C e_J (all eigenvalues there are within O(e_J) of -1 by the self-adjoint spectral variation bound). Thus its mass outside ran P_+ is bounded by

    C e_J + M_m(1-g/2)^(2d-m).

In these trace bounds the denominators are >=1. Consequently every arbitrary joint J,d->infinity sequence of the actual periodic density has subsequential trace-norm limits on the respective fixed finite-dimensional limiting peripheral range; positive block compactness in that range and the trace-norm gentle-compression estimate (or direct off-diagonal Hilbert factorization) suffice. Split finite-J peripheral eigenvalues may bias the weights if d e_J does not go to zero, so no universal mixture is asserted in that regime. The normalized per-band free energy still obeys the unconditional joint limit (5) and macro geometry still obeys uniform suppression (7).

## Verification boundary

ClosedDepthFullPressure.lean supplies the finite actual cap-count exponent, exact Gauss signed-offset bound, shell-budget inequalities and positive/negative adjacent multiplier guards. The compact approximation, trace ideals, positive factorization, physical readouts and arbitrary-depth trace results above are the analytic deductions from the already audited true whole operator norm theorem. We make no claim of formalized infinite spectral theory in the small Lean file, one-band trace-class, absolute convergence of a reordered all-history magnetic expansion, Perron primitivity or a continuum gravitational time law.