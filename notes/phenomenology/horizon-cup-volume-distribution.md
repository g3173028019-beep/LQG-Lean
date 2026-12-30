[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Full measured spherical-volume law versus the ordinary bulk triple on the same four labels

Use the Type-I area-compatible true AC vacuum cup of horizon-type-i-cup.md and its four outward area branches. On its classical support t=n.m is uniform on [−1,1], alpha in (0,pi/4], all four equal spherical face areas are 2alpha R². The results below give both actual geodesic volume and the flat tetrahedral volume associated with ordinary fluxes by a declared intertwiner identification, keeping track of the two meanings. They are not universal statements about every bulk-boundary matching.

## Exact geodesic volume on the observable support
Let delta=1−t², H=−1+2sin²(alpha)delta. The geometric Gram has complementary off-diagonals (t,−t,H). The two interior dihedral angles associated with the third pair are theta3=arccos(−H)=2asin(sin(alpha)sqrt(delta)). The other four are arccos(±t), unaffected when alpha varies at fixed t. For a positive spherical Gram the inner product of the two unit vertex vectors is Ginv_ij/sqrt(Ginv_ii Ginv_jj), since vertex rays are negative normalized duals to the outward normals; the involved edge is complementary to the face pair. From the four Hadamard eigenvalues in the previous note all inverse diagonals agree. For either varying-angle edge
 cos(ell3)=[(1−H)²−4t²−(1+H)(1−H)]/[(1−H)²−4t²+(1+H)(1−H)]
          =1−2 tan²(alpha)(1−sin²(alpha)delta),
 so ell3=2asin(tan(alpha)sqrt(1−delta sin²(alpha))). It lies in (0,pi) throughout the open physical region. The standard Schlaefli differential for unit S³ and interior angles is dV=(1/2)sum_e ell_e dtheta_e (see e.g. https://arxiv.org/pdf/hep-th/9309043, spherical-simplex volume variation). Since exactly two equal angles change, dV=ell3 dtheta3. The integration constant at alpha=0 is zero: Gram pair H tends to −1, and the spherical volume is bounded above by the two-hemisphere Gaussian probability going to zero. The actual normalized geodesic volume is therefore
 W_alpha(t)=V/R³=4sqrt(delta) integral_0^alpha
 [cos u / sqrt(1−delta sin²u)] asin[tan u sqrt(1−delta sin²u)] du.
No missing complementary chamber or independent choice of sign. At t=0 the tetrahedron is the spherical join of two orthogonal arcs of length 2alpha: the Gram splits into two 2×2 blocks, and Hopf coordinates for a uniform point on S³ give W_alpha(0)=2alpha². This proves the exact value without the variational integration. The proper volume in spin-area units is then V_join/A_j^(3/2)=sqrt(alpha/2).

W strictly increases with delta. In the integrand set z=delta sin²u, r=tan u sqrt(1−z); its delta-derivative has the sign of asin r−z r/sqrt(1−r²). Since r²<=1−z for u<=pi/4, z/sqrt(1−r²)<=sqrt z<1, proving strict positivity. Moreover asin(r)/r increases and sin(u)<=r<=tan(u). This gives the global inequality
   2alpha² sqrt(delta) <= W_alpha(t) <= C_alpha sqrt(delta),
   C_alpha=4sin(alpha) asin(tan alpha)−2 asin(tan² alpha).
The upper coefficient is the exact endpoint asymptotic lim_|t|→1 W_alpha(t)/sqrt(delta): use dominated convergence in the integral, then integrate 4 integral cos(u) asin(tan u) du by parts; the remaining primitive is asin(tan² u)/2. All stated bounds extend to alpha=pi/4 by continuity. Thus the join is the GLOBAL fixed-area volume maximum on this entire bare-zero support, but we do not use that to claim a global extremizer over unrelated shapes.

## Genuine finite measurement and limiting law
On this known prepared cross-cup state there is a simple positive finite estimator of the proper volume: measure the genuine intermediate Wilson charge h (X), set t_h=(cos²(alpha_k)−cos((h+1)theta))/sin²(alpha_k), and use R_k³ W_(alpha_k)(t_h). All t_h lie in (−1,1). This is state-adapted: on the classical support the remaining routed geometry is determined by t, and the previous finite-band moment proof confirms the concentration. Do not promote this scalar function of X to a universal unreduced quantum volume operator. The finite CDF is EXACT for this protocol: for 0<t_*<1 set M_- = number of t_h<=−t_*, M_+=number of t_h<t_*. The probability of estimator <=R_k³ W_(alpha_k)(t_*) is
 [sin²(M_- theta)+sin²(n theta)−sin²(M_+ theta)]/sin²(n theta).
It follows by summing the exact sine weights on the two channel tails. Its limiting value is 1−t_*; the p-quantile is R³ W_alpha(1−p). In particular the lower tail for unit volume v is P(W_alpha<v)~v²/(2 C_alpha²), with no inferred flat norm. In the example beta=1/2, alpha=3pi/16, directed quadrature bounds the median / V_join between .8660 and .8700; C_alpha=.7005554033645299… . The finite detector requires no incompatible simultaneous projective measurements. Volume-sign statements based on other noncommuting observables concern fresh copies or nondestructive conditioning, not first erasing the state by sharp X.

## Ordinary flat flux on the underlying four-valent intertwiner
The area band here lies below the truncation bound. Identify the actual q fusion basis h with the ordinary SU(2) recoupling channel l=h/2 on the four equal physical spins J=j/2. FIX its relative phases to the real Jacobi gauge of the previous note (the bulk oriented matrix below has negative imaginary upper off-diagonal). Applying this explicit unitary identification is an operational preparation/comparison. Equality of dimensions or the IH Gauss constraint ALONE does not select it or force a state of a general bulk region. For the ordinary raw Hermitian triple Q=J1.(J2 cross J3), the neighbouring entry connecting r−1 to r has magnitude
  B_r=r²(n²−r²)/[4 sqrt(4r²−1)],    r=1,...,n−1.
This is Bianchi–Haggard https://arxiv.org/pdf/1208.2228, Appendix A Eqs. (97),(103), specialized before inserting the 2/9 tetrahedral volume-square factor of Eq.(21). Orientation can be reversed without changing the positive volume. For example n=2 gives B_1=sqrt3/4, the true three-spin flux, not the final tetrahedral squared volume. The canonical Euclidean tetrahedral volume for fixed vertex orientation convention is V_E=(sqrt2/3)(8pi beta l_P²)^(3/2) sqrt(|Q|). An arbitrary embedded spin-network sign/overall vertex convention must be specified before calling this the ALL possible AL volume operators.

Since the exact chirp has psi_(l+1)/psi_l phase exp(2i(l+1)theta), the tridiagonal moment limit gives the normalized genuine bulk Q/(n/2)^3 the pushforward
   f_alpha(tau)=(tau/alpha)(1−tau²/(4alpha²))sin(tau), 0<tau<2alpha,
   dP=sin(tau)d tau/[2sin² alpha].
The coefficient follows by scaling 2 B_(l+1)/(n/2)^3; the sign is positive for the chosen imaginary upper entry. The matrix norm in these units is uniformly bounded by its row sums even near r=1, so one first works in compact interior intervals then removes the two endpoints using the exact sine probabilities. The limiting distribution has no atom at zero and is strictly positive elsewhere. It is very different from the corrected bare holonomy T concentrating at zero with precisely known O(1/K) RMS. The cubic first moment is the explicit integral of f_alpha against dP; integrating sin² tau gives
 [16alpha²(2alpha²+cos(4alpha))+8alpha²−12alpha sin(4alpha)−3cos(4alpha)+3]/
 [128alpha³sin² alpha].
At alpha=3pi/16 this is .34995734462212138… . The true flat volume in units A_j^(3/2) tends in distribution to (sqrt2/3)sqrt(f_alpha), since n/sqrt(n²−1)→1. No arbitrary factor has been absorbed in Q.

## Quantitative separation of two operational volume distributions
Write M_alpha=sqrt(alpha/2)=V_join/A_j^(3/2). Since sin tau<=tau,
 f_alpha<=4alpha z(1−z)<=alpha, z=(tau/(2alpha))².
Thus the limiting normalized flat volume never exceeds 2M_alpha/3. By contrast the curved readout satisfies V_s/A_j^(3/2)>=M_alpha sqrt(1−t²) throughout the support. Almost surely it is positive, spans the whole interval [0,M_alpha] continuously in support, and at least sqrt5/3 (~74.5%) of the cup's curved volumes exceed the ENTIRE limiting support of the bulk flat readout (strict inequality on |t|<sqrt5/3). A single singular projected channel, measured on separate identical preparations, suffices: neither a guessed classical volume nor unconstrained random sampling.

More strongly the CLASSICAL PAIR on the common limiting support has, for every interior t,
 V_E/V_s <= (2/3) sqrt[(sin(alpha)/alpha)^3/cos(alpha)] < .7930
 for all alpha<=pi/4, and <.6697 at alpha=3pi/16.
Indeed writing a=tau/2, one has f_alpha/(alpha delta)=(sin(alpha)/alpha)^4 (a cot a) [(alpha+a)/sin(alpha+a)] [(alpha−a)/sin(alpha−a)]. Since log(x/sin x) is convex on [0,pi/2] and a cot a<=1, the last product is bounded by 2alpha/sin(2alpha). Thus f/(alpha delta)<=(sin(alpha)/alpha)^3/cos(alpha) <=sqrt2. This is a paired-principal-symbol comparison, not a joint finite-k PVM. horizon_type_i_cup_spectrum.py checks the exact finite q and ordinary matrix rows, while horizon_cup_volume_quantiles.py certifies the directed quadrature and displayed constants. The stock source proves the routed Gram, dual-edge algebra and finite variance reductions. Measure limits, Schlaefli, reconstruction and ENPP/Bianchi input are explicit analytic arguments and are not mislabeled as Lean kernels.
