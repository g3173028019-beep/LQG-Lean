[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Joint radial/exterior growth: square-summable actual columns of the cofinal low-pressure kernel

FixedLowPressureLimit established the true finite scaled low matrix family; LowGeodesicPressureKernel and FixedRadialCofinalPressure controlled its two separate cutoff limits, but did not construct an actual cofinal Hilbert operator at infinite radial and output color labels. We now close a weaker but genuine joint-growth problem: EVERY FIXED physical incoming low-color/shape basis state has a square-summable entire outgoing column in the true limiting kernel, after all longitudinal histories are restored. This follows from a new two-site norm using the physical r_y Lorentz projector integral, a second complementary rectangular site estimate, and an actual output-color overlap count at the eight extreme vertices. It yields a densely defined symmetric (hence closable) actual cofinal operator, positive on its finite-supported physical HS cone, with jointly converging actual finite-column cutoffs. It still does NOT bound the whole operator norm uniformly over the incoming colors, nor identify the original entire pressure with this cofinal kernel.

## 1. Fix only the true incoming low data, not the outgoing/radial budget

Use the exact effective root-geodesic kernel from LowGeodesicPressureKernel, obtained by scaling a fixed conserved matched-color J→∞ at each genuine fixed low list. Fix an arbitrary actual admissible incoming low color list and its normalized cap tag vector; all its ordinary unmatched spins m_e are <=L0, with L0 allowed to depend on that source. Allow ALL outgoing low colors n_e and ALL true longitudinal spins r_x independently subject to the actual physical side Gauss constraints. The source sector consists of fixed high matching labels when taking the effective limit, as before. We prove estimates of the actual entire output column of this fixed source. Constants below may depend on L0, not on outgoing or longitudinal budgets.

At each real flag, root C is the actual matched side. Its low limiting geometry uses line ell_n through o, points ell_n(t),ell_n(s) for A,B, and the two genuine normals x_D,x_E for D,E. A is incoming, B outgoing. The line-symbol maps W_A,W_B,W_C are the genuine compact low-pair isometries of the previous proof. Because incoming m labels are bounded, their actual low A components can be expanded in a finite normalized magnetic basis, of constant size depending only on L0, even for arbitrary incoming tag. Each D/E side tag is now also uniformly bounded in number by the corresponding input face dimension: it carries (m,n,r_extreme,r_middle), and coupling the input/output pair gives at most 2m+1 possible ranks. This holds even when n and r grow arbitrarily. All such true side tags will be summed; no huge outgoing/longitudinal shape count is hidden here. The one unbounded matched C shape index per cell will be handled as a Hilbert vector.

For one fixed local source component abbreviate the two outgoing unmatched labels by n_D,n_E, the corresponding extreme radials by r_x,r_z, and the genuine shared D-E middle radial by k=r_y. Write d_j=2j+1. Our local bounds are on the HS tensor over the two remaining external/tag indices B and C, for every fixed input A and side D/E normalized invariant tag. They will therefore bound the genuine whole output tensor norm after all matching side sewings, rather than each outgoing tag separately.

## 2. First integrated two-site bound via a true open-radial positive projector estimate

For one D site with fixed low source magnetic component, contract its normalized actual compact invariant with that one low input magnetic slot. The remaining genuine tensor I'_D on n_D,r_x,k has each single-leg reduced density <=Id/d of that leg, since the original invariant's one-leg marginal is exactly maximally mixed and we have only selected one component of the bounded input leg. In its k flattening it therefore equals an operator C'_D of norm <=1 divided by sqrt(d_k), with actual unitary duals. There is no small-spin assumption on n_D,r_x,k.

The integrated site map M_D has the two actual compact outer transfers from ell_n(s) and o, respectively spins n_D and r_x, and open Lorentz k carrier at its x normal:

    M_D = ∫_H3 dx f_m(ell_n(t),x)
           (T_(n_D)(ell_n(s),x) tensor T_(r_x)(o,x)
                                    tensor E_x^k) I'_D .

Here f_m is the actual chosen low-source wedge matrix coefficient with bound C_L0 phi(d(ell_n(t),x)). Interpret the tensor as a Hilbert–Schmidt operator from the conjugate open Lorentz carrier to the two physical outer compact slots. Write A_D=max(d_(n_D),d_(r_x)). The genuine op bound is

    ||M_D||op <= C_L0/(d_k sqrt(A_D)).                   (1)

To see this explicitly, on the largest outer label keep its true isometric injection E_x and root-position compression, while dividing the other outer transfer by its spherical phi envelope. Then the compact tensor factor C'_D couples the three legs with op<=1. For arbitrary unit input carrier vector and output magnetic test tensor use ordinary Cauchy-Schwarz at the x integration with positive weight <=C_L0 phi(d(ell(t),x))phi(distance to the other outer anchor), hence <=C_L0 phi(d(ell(t),x)). Each of the two resulting integrals is bounded by the actual projector estimate ||∫ phi(d(anchor,x)) P_x^j dx||op<=C/d_j for its open k or largest A_D leg (the genuine global estimate of one-fixed-face-root-flattening.md, translated to that line anchor). This gives A_D^-1/2 d_k^-1/2, times the actual 1/sqrt(d_k) factor of the normalized D tensor. No auxiliary high tensor rank count is used.

For the HS bound, absorb both actual normalized outer transfer matrices (divide each by phi) into I_x and set

    g(x)=phi(d(ell(t),x)) phi(d(ell(s),x)) phi(d(o,x)).

Absorb also the bounded normalized source coefficient f_m/phi in I_x. Its norm is bounded using the true largest-leg marginal and actual normalized magnetic HS envelope:

    ||I_x||² <= C_L0 A_D^-1 (1+1_(r_A<1) r_A^-2),

where r_A is distance from that largest outer leg's line/root anchor. The normalized other outer leg has uniform op bound; no product of independent marginals is assumed. The true squared HS overlap in the open k carrier is the x,y integral with weight g(x)g(y) of the pairing of I_x,I_y through the actual T_k(x,y). Polar decomposition on this open carrier, scalar symmetric Cauchy and x,y exchange give

    ||M_D||HS²
       <= ∫ dx g(x) <I_x, B_x I_x>,
    B_x = ∫ dy g(y) (E_x^(k dagger) P_y^k E_x^k)^(1/2).

Here B_x acts only on the actual open k compact slot, so the other tensor slots in I_x carry identity. This is the same positive left/right absolute-factor device as in the earlier angular-spoke estimate; no positivity of the original signed integrand is asserted. A direct operator estimate avoids the need for a spurious independent direction average of the other two outer legs. For a unit vector u of the compact k slot, scalar Cauchy-Schwarz twice gives

    ∫ g(y) <u, sqrt(E_x^dagger P_y E_x) u> dy
       <= sqrt(∫g) sqrt(<u,E_x^dagger(∫ g P_y)E_x u>)
       <= C sqrt(∫g) / sqrt(d_k).

The last step is the actual global positive projector bound because g(y)<=phi(d(o,y)), likewise for another genuine line anchor. This proves the required operator quadratic inequality B_x<=C sqrt(∫g) d_k^-1/2 Id. It is valid also for entanglement with the other slots. Thus

    ||M_D||HS
       <= C_L0 A_D^-1/2 d_k^-1/4
              (∫g)^(1/4) [∫g(x)(1+1_(r_A<1)r_A^-2) dx]^(1/2).       (2)

This is the missing additional d_k^-1/4 gain relative to the simple three-leg site estimate. It relied on a genuine positive projector integral on the actual Lorentz carrier, not treating the two outer legs as independent.

Both x integrals in (2) decay exponentially in |t|+|s| up to a fixed polynomial. In the actual line Fermi coordinates p,u, each phi distance to 0,t,s is bounded by C polynomial times exp(-p-|u-anchor|). Their product gives e^-3p e^{-(|u|+|u-t|+|u-s|)}, integrable against the true volume density growing like e^(2p). The sum of the three absolute distances is at least (|t|+|s|)/2 and at least |u|, allowing a further uniform exponential bound after retaining enough u decay. The genuine r_A^-2 root coincidence in (2) is integrable in a unit H3 ball about that anchor; g there is comparable to g(anchor), which itself has exponential decay in the two line separations. This supplies the same uniform line decay for that integral. Thus the line integral of its fixed fractional powers is finite. No retained proof-ball cutoff is necessary.

Apply the same bounds to E with A_E=max(d_(n_E),d_(r_z)). Sew the true two D/E open k carriers by their ordinary dual, and use ||M_D M_E^T||HS<=||M_D||op ||M_E||HS. The B/C output shape-symbol projection using W_B,W_C isometries cannot increase this HS norm. Absorb the bounded incoming A expansion and integrate both line variables using the decay in (2) (the op estimate needs no line decay). This gives the local paired output/central tag HS norm bound

    ||V_eff||_(B,C) <= C_L0 d_(r_y)^(-5/4)
                                 (A_D A_E)^(-1/2).      (3)

No output B tag dimension or still-open C side tag dimension occurs in (3). Its exponent when all true output and radial labels are large comparable R is R^-9/4; the later mixed-scale proof cannot rely only on that proportional sector.

## 3. Complementary crossed high-pair bound for large extreme relative to middle

There is a distinct factorization when an extreme radial and its linked output unmatched face are high compared to the shared middle radial. Separate the genuine bounded incoming low wedges A-D,A-E and the genuine shared DE wedge r_y using the exact CP1 realization into independent ideal ray variables. At A the fixed low pair W_A(n) contraction is bounded by a fixed constant times the two ray envelopes. At D/E contract their two low legs (one fixed incoming m and the shared r_y) with those wavefunction vectors. The remaining rectangular high pair matrices between actual output n_D and radial r_x, and likewise n_E,r_z, have operator norms bounded by their corresponding one-leg marginal factor 1/sqrt(max respective high dimensions), times the norms of the contracted low ray vectors. The latter cost only one factor d_(r_y) over D and E together and constants C_L0 from m. This uses the exact CP1 addition theorem for the ray vector, including its square-root Poisson envelope, just as in the genuine fixed-radial cofinal bound. Crucially r_x,r_z are treated as the other large cross carriers, not separated as additional low radial waves.

At D the high normal matrix between the line point ℓ_n(s) and root o is exactly the compressed rectangular integral of E_x^(n_D) L E_x^(r_x dagger) against the two low ray factors. The cell R_i C_i R_i^dagger argument of FixedRadialCofinalPressure gives for it, at any fixed 0<epsilon<1/2, the two endpoint interpolated op gain of 
 b_D^(-3/2+epsilon) phi(d(ell(s),i))^epsilon phi(d(o,i))^epsilon, where here b_D=sqrt(d_(n_D)d_(r_x)); the same at E with b_E=sqrt(d_(n_E)d_(r_z)). Restore the three low ideal-ray integrals. The radial DE wire gives phi(d(x,y)), source A's two bounded wires give phi(d(ell(t),x))phi(d(ell(t),y)); the remaining four genuine compressions to B/C give the listed epsilon powers. Integrating the actual two line points and x,y is the same small-exponent Fermi convolution argument of FixedRadialCofinalPressure, now t exponent1, s and root exponent epsilon. The total transverse exponent before D-E averaging is 1+2epsilon at each node, identical to its earlier situation; the two-variable (relative angle AND footpoint) actual D-E integration supplies the remaining full e^-(p_x+p_y) up to polynomial, so every fixed positive epsilon suffices. No finite-normal cutoff remains. The line-symbol isometries make this bound an op bound between the B and C physical shapes, with fixed source and D/E tags:

    ||V_eff||_(B->C)op <= C_L0,epsilon d_(r_y)
        (d_(n_D)d_(r_x)d_(n_E)d_(r_z))^(-3/4+epsilon/2).

For the needed B/C HS norm convert using the square root of the smaller dimension. The two actual invariant dimensions are bounded by min(d_(n_D),d_(n_E)) and min(d_(r_x),d_(r_z)) respectively. Thus a second independent genuine local HS bound is

    ||V_eff||_(B,C) <= C_L0,epsilon d_(r_y)
      (d_(n_D)d_(r_x)d_(n_E)d_(r_z))^(-3/4+epsilon/2)
      min(d_(n_D),d_(n_E),d_(r_x),d_(r_z))^(1/2).        (4)

Both (3),(4) are bounds on the real fully restored effective vertex, not estimates derived by cutting off its internal low histories. The common infinite-radial sum remains to be bounded using them. The new bound (4) is designed to beat the critical extreme-only direction of (3) without forcing all radial labels comparable.

## 4. Actual outgoing overlap count on the original bipartite unmatched graph

Globally there are six rank-two middle vertices y and eight rank-one/rank-three extreme vertices x. The genuine 24 unmatched sides are bipartite between these two sets, each middle incident to four, each extreme incident to three, and every unmatched side occurs in two actual cells. All these exact graph facts are checked natively. All incoming m_e are fixed <=L0, and each actual unmatched side obeys the true Gauss constraints

    |r_x-r_y|-m_e <= n_e <= r_x+r_y+m_e,
    |r_x-n_e| <= r_y+m_e,  |r_y-n_e| <= r_x+m_e.

The integer/half-integer parities can only reduce the following counts. Denote dimension scales X=d_(r_x), Y=d_(r_y). In the actual color-sum estimate, for a fixed r_x,r_y the number of possible output n values is O_L0(min(X,Y)), and the larger of d_n and X is comparable (within fixed L0 constants) to max(X,Y). Also d_n<=C_L0 max(X,Y). Consequently

    sum_(actual n on side e=(x,y))
               d_n / max(d_n,X)^2
        <= C_L0 min(X,Y)/max(X,Y).                     (5)

This easy finite triangle estimate remains valid when one scale is bounded or when r_x,r_y nearly coincide; there is no replacement of the true admissible range by independent large colors.

After summing the bounded unmatched D/E side tags and sewing each actual matching C side by its exact normalized tag identity, the entire fixed-radial output tag vector has norm bounded by the product of all local B/C HS bounds. This is an ordinary tensor-product estimate on each disjoint matched edge sewing, since the actual B output tags on its two cells are the associated two Hilbert slots of the resulting tensor. No matching tag multiplicity has been inserted. Using (3), the actual radial face weights d_r and physical fixed-source/outgoing side weights sqrt(d_(n_e)), the resulting nonnegative majorant for the norm at a fixed outgoing color list is

    C_L0 product_(middles) Y^-4 · product_(extremes) X
       · product_(unmatched e=(x,y)) sqrt(d_(n_e))/max(d_(n_e),X),

with the true side admissibility imposed. The middle power is 4*(−5/4)+1=−4 and each low output/max factor occurs twice with exponent −1/2 per actual side incidence. The fixed high matching/effective basis factor and input low face weights are constants. We will combine this majorant with (4) by an additional factor depending only on actual radial logarithmic scales.

For fixed actual values of all six middles, regroup the remaining radial sums by the eight actual extreme vertices, since each unmatched side has a UNIQUE extreme endpoint. Their outgoing color groups (each of three incident sides) are therefore disjoint. On a dyadic bin of an extreme radial dimension X, the nonnegative outgoing function of that group's three colors for one radial r_x is the factor

    f_(r_x)(n1,n2,n3)=X_actual product_(neighbors)
               sqrt(d_n)/max(d_n,X_actual),

with its three genuine side intervals. Its squared ell² norm is <=C_L0 X² product_neighbors min(X,Y)/max(X,Y) by (5). For ANY fixed outgoing color triple, the number of r_x values in its current dyadic bin for which all three intervals hold is at most C_L0 min(X,Y_min), where Y_min is the smallest scale of its three middle neighbors. Indeed each genuine inequality |r_x-n_e|<=r_y+m_e gives such an interval; intersect it with the dyadic radial bin. Thus by actual color support overlap and finite Cauchy-Schwarz, summing the extreme radial values in this bin has ell² norm at most

    C_L0 X^(3/2) min(X,Y_min)^(1/2)
                         product_neighbors [min(X,Y)/max(X,Y)]^(1/2).   (6)

This is the essential improvement over a direct triangle sum of all extreme radial values, which would incorrectly lose an extra factor sqrt(X/min(X,Y_min)) in the large-extreme hierarchy. Positivity of our majorant suffices, and the original signed coefficient can only have smaller norm. Since the outgoing color groups are disjoint for distinct extremes, the combined ell² bound is the product of their group-wise norms. Use a triangle sum only over the middle values, retaining their actual Y^-4 weights. This procedure bounds the complete joint radial/output sum norm rather than assuming the two cutoffs commute.

Write x=log2 X, y=log2 Y for their dyadic scale indices (nonnegative). From (6), the exponent of one extreme group is

    E_x = (3/2)x + (1/2)min(x,y_min) - (1/2)sum_neighbors |x-y|
        = (1/2)min(x,y_min) - (1/2)sum_neighbors y
                                      + sum_neighbors min(x,y).

For each dyadic middle bin counting its real spin choices supplies a middle exponent -3y. Every middle has four extreme neighbors. The sum of the min(x,y) terms is at most 4 sum_y y; and sum_x min(x,y_min)<= (1/3) sum_e y= (4/3) sum_y y. Therefore the full exponent after the genuine color-overlap gain is

    E_old <= -5 sum_y y +4 sum_y y +(2/3)sum_y y
           = -(1/3)sum_y y.                             (7)

This is already a strict middle-scale bound but leaves an extreme-only critical dyadic direction. It does not yet prove full column convergence. We now use the actual alternative high-pair bound (4) precisely in that missing hierarchy.

## 5. Complementary gain yields joint coercivity in every true radial shell

At a local cell denote the two extreme logs by x,z, the middle log by y, and the two outgoing low logs by u,v. The actual three-leg polygon inequalities with fixed incoming m give up to O_L0(1) log error

    max(u,x)=max(x,y),    max(v,z)=max(z,y);

moreover when x>y by more than a fixed such constant, u=x+O_L0(1). The analogous relation holds for z,v. The first bound (3) gives negative local exponent g0=5y/4 + max(x,u)/2+max(z,v)/2 on the local B,C output tensor. The second bound (4), with epsilon=1/8, gives negative exponent

    g1=(11/16)(x+u+z+v) - y - (1/2)min(x,u,z,v).

Their difference in cleared 16th units is

    16(g1-g0)=11(x+u+z+v)-8(max(x,u)+max(z,v))
                                -36y-8 min(x,u,z,v).

For each extreme x separately this is at least 6(x-9y), up to the bounded rounding/error allowances. To check: if x>y by more than the fixed allowance, u=x+O(1), so its two high factors give 22x-8x; the last min term costs at most 8x, and the other high pair contributes nonnegatively. Hence the difference is >=6x-36y-O(1), larger than 6(x-9y) with harmless constants. If x<=y+O(1), both pair expressions contribute nonnegatively and the last min costs at most 8x; the difference is >=-44y-O(1), sufficient for the asserted lower in the only needed positive-excess regime (indeed the claimed right side is <=-48y+O(1)). The same estimate applies independently to the other extreme z. The exact cleared tropical inequalities are natively checked. Thus the gain of taking the smaller of the two valid local upper bounds, i.e. the larger of g0,g1, is at least

    (3/16)[(x-9y)_+ + (z-9y)_+] - O_L0(1).

Each real unmatched side occurs in two actual cells; summing this gain across the 24 original cells gives at least (3/8) sum_(unmatched e) (x_e-9y_e)_+ minus a fixed global constant. It depends only on actual radial scales and therefore may be factored outside the output-color Cauchy bound of section 4 on every dyadic radial shell. Combining (7) with this genuine alternative gain gives

    E_total <= -(1/3) sum_y y
                  -(3/8) sum_x (x-9 min_neighbors(y))_+.

The graph gives sum_x min_neighbors(y)<= (4/3)sum_y y because each extreme has three neighbors and each middle has four. Hence sum_x x <= 12 sum_y y + sum_x (x-9min_neighbors(y))_+. The exact cleared arithmetic implies

    E_total <= -(1/40)(sum_x x+sum_y y).                 (8)

This is a joint STRICT coercive dyadic bound, resolving the critical extreme directions of (7), with no assumption that any of the fourteen radial scales are comparable. All actual arbitrary output scales were absorbed by the genuine side polygon range and exact color-overlap count, with no separate shape dimension inflation. Every one of the finitely many exponent/graph allowances is uniform in the dyadic bins for this fixed incoming low list. Summing (8) over the fourteen actual nonnegative logs proves finite ell² norm of the entire physical output column after ALL radial terms restored. The same estimate shows the norm of the omitted region where some genuine radial spin>K decays at least a fixed inverse power (e.g. K^-1/80 with generous rounding/polynomial log allowance), since one radial log must then diverge. Likewise an actual output n>L requires one of its two radial scales to be >=c_L0 L by its actual polygon bound, giving the same type of joint tail for the omitted output colors. These tail arguments use the same joint shell majorant before summing; they are not an exchange of two nonuniform estimates.

## 6. A genuine dense cofinal physical operator, not yet a bounded cofinal pressure

The physical cofinal low-color Hilbert space is the direct sum of actual finite low exterior color/tag blocks, or equivalently after the true mirror phase the HS sum over their actual seam blocks. Fix its dense finite-supported vector domain. Section 5 proves that for every actual basis column of this domain, the COMPLETE limiting matrix of FixedLowPressureLimit, with all internal labels restored, defines a square-summable true output. By finite linearity this holds on all finite-supported vectors. Moreover for each such vector the norm limits of the simultaneous finite exterior and genuine radial-budget approximations exist independently of the order, by the explicit joint column tail just proved. This is a meaningful physical cofinal operator Psi on its natural dense domain, not only a formal consistent set of finite matrices. Its actual matrix symmetry is inherited from the genuine self-adjoint finite limiting kernels, so it is symmetric and hence closable on this domain. For positive finitely supported half HS source operators its CP positivity on finite amplifications follows by approximating the full cofinal columns with the genuine finite low-color compressions of the original scaled operator (all radial labels already restored), each of which is CP; the positive cones are closed in the HS limit. The arbitrary finite radial partial sum need not itself be CP and is not used in that positivity argument. No essential self-adjointness of the possibly unbounded cofinal operator is asserted.

The estimates depend on the FIXED incoming low labels L0 and its finite tag expansion. They do not show that the norm of this dense symmetric operator stays bounded over sources whose own colors and shape ranks grow. In particular the presently open supremum norm of the complete finite low CP compressions r_L is not replaced by the square-summability of each separately fixed source column; an unbounded symmetric operator can have every basis column square-summable. Nevertheless this solves a genuine simultaneously unbounded radial AND exterior-output sector of the pressure normalization problem, namely the physical cofinal operator's existence and joint cutoff convergence on its dense natural domain. A further uniform incoming-column/row operator estimate, or an actual sequence of diverging physical Rayleigh quotients, is still needed to decide finite/infinite sup_L r_L. The real lower liminf J^48 rho_J>=sup_L r_L from FixedLowPressureLimit remains the exact relation to the unrestricted original pressure. Even if boundedness of the new dense effective operator is later proved, the true other large-scale regimes of the original matching spin labels and the interchange of full J→∞ with unbounded exterior colors remain additional tasks. None of these open issues are hidden by the closability result.

## Verification

CofinalPhysicalColumns.lean checks the actual bipartite 3/4 unmatched incidences, exact symbolic local alternative gain in the large-extreme hierarchy, the cleared old middle margin and the final full coercive radial exponent arithmetic. The normalized integrated open-radial HS estimate, complementary high-pair line kernel, actual joint outgoing overlap-Cauchy count and dense symmetric column convergence are analytical deductions on the already established genuine low-geodesic EPRL kernel. No projected dynamical substitute, new model or alleged entire principal-pressure equality is introduced.