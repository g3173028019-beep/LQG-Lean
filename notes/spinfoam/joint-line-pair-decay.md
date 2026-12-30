[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Joint radial and all four low-cross colour decay in the exact geodesic pressure kernel

The earlier two true bounds on the low-geodesic cofinal kernel were complementary: a dimension-independent radial bound, and a low-color operator-decay bound with increasing radial prefactors. We now obtain an actual simultaneous bound on the local limiting matrix, with the same radial minimum as the dimension-independent estimate AND decay in all four exterior low-cross dimensions. The main new ingredients are the true small-ball principal-series projector bound to control coincidence singularities without losing a power of spin, and a weighted L² estimate for the actual two-leg line amplitude. It yields a polynomial pressure-growth estimate improved from L^100 to L^(52+epsilon) after the ordinary side counts, and isolates the remaining missing tag/Schur decay. It is not a proof that the entire cofinal norm is bounded or that the original global pressure has the J^-48 upper scale.

## 1. Genuine singular-weight projector estimates without spin power loss

Let P_x^j be the original minimal-K projection in the actual unitary Lorentz carrier. We use the genuine global positive projector bound

    ||∫ phi(d(o,x)) P_x^j dx||op <= C_gamma/d_j,

and the earlier physical small-ball bound of WideRegularSourcePressure

    ||∫_(B(y,R)) P_x^j dx||op <= C_gamma R/d_j     (0<R<=1).

The latter was proved by the actual scaled two-ray CP1 IBP; it is not an assumption of bounded angular moments. Both bounds hold centered at any y by the true unitary Lorentz covariance. We also have the trivial positive norm bound by hyperbolic small-ball volume C R³.

Set h(r)=1+1_(r<1)/r (its value at the one coincidence point is understood in the integrable sense). Then uniformly for every y,

    ||∫ phi(d(o,x)) h(d(x,y)) P_x^j dx||op
        <= C_gamma (1+log(2+d_j))/d_j.                  (1)

Indeed the nonsingular term is the genuine global bound. In the singular term drop the phi<=1, split the unit ball into actual dyadic annuli, and use the positive small-ball estimate and the trivial volume. The annulus q contributes <=C 2^q min(2^(-3q),2^(-q)/d_j) = C min(4^-q,d_j^-1). Summation first up to half log2 d_j and then its geometric tail gives (1). No conjectured angular independence is needed for the singular kernel, whose center can differ from the basepoint o. The same argument applies when y=o, and for j=0. Compressing the bounded positive operator by ANY actual minimal-K isometry, including a varying line point, preserves its norm. This logarithmic gain is essential: treating the singularity only by a crude ball-volume bound would lose a fractional power of d_j.

## 2. Genuine normalized two-leg line amplitude with all-colour weighted L² decay

In the actual low-geodesic kernel, let W(n) be the unit low-pair symbol state of arbitrary genuine normalized exterior tag on two low carriers u,v. Its direction dependence is the previous actual rank-symbol isometry, not an independently posited random angular measure. For a root line ell_n(t) and two arbitrary normal points x,y, define its actual line amplitude in the corresponding two outer compact slots, with the physical dual orientations as appropriate,

    F_(u,v)(x,y;n)= ∫_R dt
        [T_u(x,ell_n(t)) tensor T_v(y,ell_n(t))] W(n).

The possible opposite orientation uses the adjoints of these genuine compressions and has the identical estimates. We derive the following actual uniform bounds on its weighted Hilbert norm for either of the weights

    w_1(x,y)=phi(d(o,x)) phi(d(o,y)) h(d(x,y)),
    w_2(x,y)=phi(d(o,x)) h(d(o,x)) phi(d(o,y)) h(d(o,y)):

    ∫ dxdy w_i(x,y) ||F_(u,v)(x,y;n)||²
       <= C_(epsilon,gamma) (d_u d_v)^(-1+2epsilon).    (2)

This is uniform in ALL actual low labels u,v, direction n and arbitrary normalized input coefficient vector W(n), not just fixed low labels or a single prepared LS tag. It is a statement about the already established exact a→∞ low-geodesic kernel, not a uniform finite-a approximation in growing color.

First for fixed t let V(t)=[T_u(x,ell_t) tensor T_v(y,ell_t)] W. Its squared norm integrated with w_i is the positive operator quadratic expectation of W against the corresponding compression of P_x⊗P_y. For w_1, integrate x with y fixed. Equation (1) supplies uniformly the factor C log(2+d_u)/d_u on the first genuine compact slot, times identity on the other slot. Integrate the remaining y operator by the actual global projector bound with weight phi(d(o,y)), gaining C/d_v. This use of positive operator order does not assume independent W marginals or factorization of the actual coupled tag. The w_2 case applies (1) independently to both root weights. Thus the weighted squared norm of V(t) is bounded by

    C [log(2+d_u)log(2+d_v)]/(d_ud_v)

uniformly in t, with the extra logarithm harmless when not needed. We also need a uniform geometric decay in |t| for honest line integration.

For the ordinary positive scalar envelope the true three-dimensional radial convolution admits an elementary exact bound. For t>0,

    ∫_H3 phi(d(o,x)) phi(d(ell(t),x))² dx
     = (2pi/sinh t) ∫_0^infty dr sinh r phi(r)
                    ∫_(|t-r|)^(t+r) ds sinh s phi(s)².

This follows by the actual polar cosine law and angle-to-distance Jacobian, with curvature -1. The two radial factors are r and s²/sinh s. For t>=1 the inner integral is <=C (1+|t-r|)² exp[-|t-r|], hence the expression is <=C (1+t)^B exp(-t); for t in a bounded interval direct absolute integration gives a uniform finite bound (including t=0 where phi³ is integrable in H3). This deals with the TRUE unbounded spatial convolution of the two outer normal locations, not just a line cut.

For w_1 including a 1/r coincidence term between x and y, on its true unit ball the spatial factors phi distances at y are comparable to those at x since d(x,y)<1; integrating the actual H3 1/r coincidence singularity over this unit ball is finite. The geometric double integral is therefore bounded by the product of two of the preceding convolutions outside, and by C times one of them inside (the repeated scalar factor at x is <=1). For w_2 the root coincidence factors are separately integrable in their actual unit balls with all other distances comparable to their root values; outside, the same convolution applies. Thus in both cases a true op-independent geometric bound C poly(1+|t|) exp(-c|t|) holds on the weighted squared norm of V(t). This reasoning uses only the genuine spherical transfer op bounds and hyperbolic volume; it does not neglect the singularities when applying Cauchy.

Interpolate this geometric bound with the previous positive dimension estimate, absorbing the logarithmic factors into an arbitrarily small positive power of d_ud_v. For any fixed epsilon>0 obtain

    ∫ w_i ||V(t)||² <= C_epsilon
            (d_ud_v)^(-1+2epsilon) exp(-c_epsilon |t|)

for some c_epsilon>0. Weighted line Cauchy-Schwarz, using the actual exponential weight exp(-c_epsilon |t|/2), now bounds the squared norm of the full untruncated t integral by the integral of this bound times the inverse exponential weight and its finite total mass. This proves (2). In particular no infinite line norm or unjustified interchange with a growing-spin coherent limit has been used: (2) concerns the exact low-geodesic kernel after the high limit, and all t,x,y integrals of its physical line pair amplitudes are controlled.

## 3. Simultaneous radial and all-cross dimension gain in the actual effective local tensor

Use the exact kernel (1) of LowGeodesicPressureKernel. For fixed actual local side D/E tags and the symbol W_C(n) on the radial outer pair, regard the remaining radial contraction, at given x,y,n, as an operator B between the two outer low-slice pairs of the true source and target. Its op norm is bounded by the genuine overall tensor norm from the radial flattening. With the true D/E invariants and C unit symbol, the two independent bounds previously proved are

    ||B(x,y;n)||op <= C d_(r_y)^-1
                       phi(d(o,x))phi(d(o,y)) phi(d(x,y)) h(d(x,y)),
    ||B(x,y;n)||op <= C (d_(r_x)d_(r_z))^-1/2
                       phi(d(o,x))h(d(o,x)) phi(d(o,y))h(d(o,y))
                                                 phi(d(x,y)).

They follow from the actual open middle radial shared compression HS divided by d_(r_y), or the two outer HS marginal compressions divided by their root dimensions, respectively. All genuine radial labels may be large and different. B does not involve the line parameters t,s once the ordinary line symbols A/B are put back together. Its D/E low slots are left as the actual operator input/output slots, not summed by absolute low magnetic indices. For fixed n and arbitrary normalized local source/target tags the exact effective scalar is therefore c_gamma times

    ∫ dxdy < F_out(x,y;n), B(x,y;n) F_in(x,y;n) >

integrated over the compact line-direction sphere. This is the actual independent pair of A/B line integrals of the complete low kernel, justified by the weighted absolute integrability just proved. Here F_in uses the input colors m_D,m_E, F_out the true output n_D,n_E. Their actual low-pair W_A/W_B are directions of the genuine original shape symbols. Use phi(d(x,y))<=1, the first radial estimate and Cauchy-Schwarz with precisely w_1, or the second estimate with w_2. In both cases (2) gives the SAME true exterior dimension gain. Taking the better of the two radial estimates yields

    ||V_eff||_(A->B; fixed C,D,E)
      <= C_epsilon,gamma
         min{d_(r_y)^-1, (d_(r_x)d_(r_z))^-1/2}
         (d_(m_D)d_(m_E)d_(n_D)d_(n_E))^(-1/2+epsilon). (3)

This is an ACTUAL simultaneous uniform bound, not the product of two incompatible pointwise estimates proved in different domains. Both radial bounds were inserted INSIDE a common weighted low-line norm calculation and the singularities were controlled by the same physical projectors with at most logarithmic loss. The bound holds for arbitrary normalized exterior tag superpositions, in particular it gives the op norm between the two actual cap tag spaces with fixed genuine side C,D,E tags. For fixed exterior A/B tag vectors and D/E tags, also allow the entire C shape norm: its isometric W_C(n) is used only with unit norm, so by duality the same bound is uniform on the complete C-vector over all physical normalized C tags. This latter statement suffices to remove extra matching-side shape cardinalities in a fixed-entry full estimate. It is NOT yet an arbitrary joint five-tag flattening with every side tag varying independently across a graph partition.

Thus the dimension-independent radial exponent of LowGeodesicPressureKernel can be retained while gaining essentially all four low crossing dimensions simultaneously. No artificial interchange between the fixed-K and fixed-L estimates is involved. The result treats actual common large radial and low exterior colors at the local effective-kernel level.

## 4. Improved honest polynomial cofinal bound and exact remaining summation issue

For a fixed actual complete color pair and exterior tag matrix entry, sew the twelve true C tag identities by the complete C-vector norm just described. For every unmatched physical D/E side, the genuine number of possible compact side tags is <=min(d_m,d_n,d_rx,d_ry) (use any corresponding pair recoupling interval bound). Each such side is incident to two true cells. Thus the two local factors (3) on that side, its actual physical exterior slice weight sqrt(d_m d_n), and its finite side-tag summation yield at most

    [d_m d_n]^(-1+2epsilon) sqrt(d_m d_n)
              min(d_m,d_n,d_rx,d_ry)
       <= (d_m d_n)^(2epsilon),

since min(d_m,d_n)<=sqrt(d_m d_n). This is a true uniform cancellation of ALL the previously counted separate low exterior weight and unmatched side tag factors up to an arbitrarily small exponent, rather than a suppression estimate with all low dimensions held fixed. We have used a crude absolute side-tag sum only for the unmatched sides; each matching side is the true C-vector Hilbert pairing and costs no shape rank multiplicity.

The retained radial local factor is exactly the dimension-free minimum of the previous genuine geodesic kernel. Hence its complete uniform fixed exterior-cutoff sum is the earlier proven radial blend estimate O((1+L)^4), with root-tail K>=C(1+L) of O((1+L)^13 K^-9). For all actual exterior unmatched labels <=L, the remaining product of (d_m d_n)^(2epsilon) over the 24 true unmatched physical sides is O((1+L)^(96epsilon)). We may choose the local epsilon arbitrarily small. It follows that every scaled limiting low-block matrix entry now has the explicit bound

    <= C_epsilon (1+L)^(4+epsilon),

and its genuine root-longitudinal omitted matrix-entry sum beyond K>=C(1+L) is bounded by C_epsilon (1+L)^(13+epsilon) K^-9. The original genuine fixed matching exterior ratio prefactor remains fixed as before. Even using only the crude entire fixed-low color and exterior shape dimension bound C(1+L)^48, this gives

    r_L <= C_epsilon (1+L)^(52+epsilon),
    ||Psi_L - Psi_(L,root K)|| <=
                 C_epsilon (1+L)^(61+epsilon) K^-9.     (4)

These are honest improved cofinal controls, not a proof that r_L has a finite supremum. The remaining growth is now sharply separated from the two prior independently controlled local dimensions: after the new simultaneous estimate, the complete physical unmatched-side weights and their crude side-tag count cancel in each fixed color matrix entry up to any small exponent, but the actual exterior operator counting/true stronger all-tag flattening and joint radial coercivity are still necessary. In the uniform comparable large-scale sector the local exponent of the combined radial/low bound is three (up to epsilon), over 24 cells giving 72. Even BEFORE a separate side-tag count, the crude total large-scale output-side color and radial count with physical weights may cost 76. Thus this uniform joint local improvement is significant but still does not automatically give a summable global operator shell; genuine angular, all-tag or physical Gauss correlation gains are needed. We do not claim that crude diagnostic exponent comparison is a sharp pressure lower or an obstruction of the actual kernel.

The previously proved true dense cofinal columns, closed positive form and original whole pressure lower tests remain valid independently of these upper estimates. No uniform incoming-source bound, entire cofinal pressure boundedness or equality with the original global rho has been concluded.

## Verification

JointLinePairDecay.lean contains the cleared small-ball dyadic crossing, exact weighted finite Cauchy pairing and true equal-scale exponent ledger. The actual weighted singular Lorentz projector bound, spherical convolution and simultaneous line-pair L² argument above are analytic deductions from the real minimal-K transfers and exact effective geodesic kernel. The error estimates already refer to the complete restored original low-limit radial sums. No cutoff dynamics, full rebuild or claimed global principal normalization is introduced.