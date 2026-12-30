[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual acoustic full-frequency fourth-order Hermitian loss after complete optical and normal elimination

The native original 24-order Freudenthal EPRL branch now has exact uniform all-optical stationary elimination, leaving the ten actual acoustic squared-edge coordinates and their vertex-placement equations. We can strengthen its genuine flat-bulk acoustic Gaussian result beyond its two physical null poles. On the full Brillouin torus every non-gauge acoustic mode is controlled by a strict complex real-loss estimate, with the precise O(|q|^4) coercivity near zero momentum. This uses the true native algebraic curvature stencil and a new rank obstruction to its one apparent nonmetric exceptional curvature line. It gives an actual periodic-box inverse O(gamma^-2 n^4) away from genuine flat displacements and homogeneous flat moduli. It does NOT make the nonlinear placement gauge vanish, prove an exact nearby nonflat acoustic critical history, or control the entire original amplitude without additional saddle analysis.

## 1. The previously verified exceptional curvature line is not a Fourier curvature

Use the same native physical frame and all fifty actual signed hinge derivatives in continuum-eprl-bulk-all-curvature.md. In the full twenty algebraic Riemann columns plus five optical columns, the projected area-only normal gradient vanishes only if the map's area-only output is a genuine homogeneous metric scale. That exact augmented matrix had a unique exceptional line on the entire curvature-plus-optical space; the earlier result excluded it for scalar-flat R by appending the scalar contraction. For clarity record the exceptional line's actual curvature matrix, with its already verified coefficients in the ordered two-form pairs (01,02,03,12,13,23) and the Bianchi relation R_03,12=R_02,13−R_01,23. It is the real symmetric matrix

    [ 4192/3, -992/3, -928/3, -21,   -45,   6     ]
    [ -992/3, 3680/3, -2144/3, 3,    12,  -51     ]
    [ -928/3,-2144/3, 1888/3,  6,     9,   33     ]
    [  -21,       3,       6, 81/32,-27/32, 27/32 ]
    [  -45,      12,       9,-27/32, 81/32,-27/32 ]
    [    6,     -51,      33, 27/32,-27/32, 81/32 ] .

It accompanies the explicitly already known optical exception and nonzero scale column. We do not recompute that fifty-star column relation here. The new exact check is its matrix rank: the leading four-by-four principal minor after multiplying every entry by 96 is the integer matrix

    [134144,-31744,-29696,-2016]
    [-31744,117760,-68608,288]
    [-29696,-68608,60416,576]
    [-2016,288,576,243],

with determinant 6133342147706880 (unscaled leading-four determinant 72212480). This certifies rank at least four over both R and C; indeed the full six-by-six determinant is 91125, though the four-rank check suffices and is the one kernel-certified in the accompanying short Lean file. The determinant was independently computed in exact integer/rational arithmetic, not inferred from a floating eigensolver.

Any linearized curvature of a single continuum Fourier metric amplitude h_ab on a nonzero covector q has the actual bilinear algebraic Riemann jet

    R_abcd = (q_a q_c h_bd + q_b q_d h_ac
                        - q_a q_d h_bc - q_b q_c h_ad)/2

up to the one common Fourier sign convention. Contracting either exterior two-slot variable with a bivector in Lambda² ker(q) gives zero. Since ker(q) has dimension three, this is a three-dimensional kernel of the six-by-six two-form matrix. Thus the Fourier curvature has rank at most three, over C even for complex symmetric h. A nonzero Fourier curvature therefore cannot belong to the unique native exceptional curvature line, whose nonzero matrix rank is at least four. Also R(q,h)=0 exactly when h is a pure Fourier displacement q⊗xi+xi⊗q: choose an invertible linear frame in which q has only its nonzero time-index component, then R_0i0j is a nonzero common coefficient times h_ij and all transverse h must vanish. This is metric Fourier linearized curvature, not a restriction to scalar-flat or vacuum polarizations.

Consequently, at the native frozen homogeneous metric the real kernel-augmented rank from the prior full-curvature calculation implies a genuine new injectivity property on ALL nonzero Fourier curvatures modulo their gauge, after allowing an arbitrary COMPLEX five-component optical correction. In the notation of the original normal projection and actual zero-momentum deficit stencil,

    P_0[d_R(q,h)+D_o(0)c] = 0

cannot occur for a nonzero Fourier R(q,h), no matter what c (nor the possible common area scale) is. This holds even for longitudinal/scalar curvature modes not Ricci-flat or on the light cone. It is not implied merely by positivity of the true normal Hessian. The injectivity persists with uniform singular bound on the compact Euclidean unit covector sphere and acoustic unit sphere orthogonal to the corresponding continuum displacement space. To see the uniformity with freely complex c, the isolated five optical columns are already injectively projected at zero momentum (EPRLUniformComplexOpticalElimination); if a hypothetical near-kernel used c unbounded while q,h stayed in their unit compact sets, that optical lower bound would contradict bounded curvature columns. Otherwise extract a finite c subsequence, which would give exactly the forbidden exceptional line. The continuum curvature itself is uniformly coercive on this quotient by the explicit gauge-kernel calculation.

## 2. Full true acoustic Gaussian and exact displacement quotient

Use EPRLUniformComplexOpticalElimination: the normal response of the actual original frame/ray-reduced geometric phase is strictly coercive, and all five genuine optical squared-edge types (masks 7,11,13,14,15) have a uniformly invertible complex Schur block at EVERY real Bloch covector. The true ten acoustic coordinates are the actual single and pair primitive squared edges. One may equivalently parameterize those ten coordinates by the frozen symmetric tensor through the invertible ten-rod evaluation; the full fifteen-edge constant-metric column B and the five long-edge coordinate columns C give a fixed bounded linear coordinate chart in the centered Bloch convention. None of these is a mode projection in the original path integral. The whole optical and normal elimination is the actual stationary solution of their original complex quadratic rows.

For a given acoustic Fourier vector a let x=B a+C c be its exact lifted metric vector, where the complex optical c is solved by that original optical Schur equation. Let y be its true nonmetric stationary lift through the original spin/shape Hessian after local frame elimination. Denote z=J x+y the complete reduced spin/shape lift. The exact remaining acoustic Schur form H_A(q) then has Hermitian loss identity

    −Re[a^* H_A(q) a] = −Re[z^* Q(q) z] = y^* A(q) y,

where A=−Re_H Q is the genuine real loss, zero on the complexified metric tangent and uniformly coercive on its complement. The first equality is precisely the two sets of eliminated optical and normal rows; their contractions vanish even for complex q-lifts at real Bloch covectors. The normal lift still satisfies

    y=−i gamma (Q_N(q))^(-1) P(q) D(q) x

by the actual independent-face-gradient derivative. This identity includes every true local shared normal mode and does not insert an artificial dissipative term on the metric.

At nonzero q the true flat metric displacement map is exactly the centered edge symbol 4i sin(q·v_S/2) eta(v_S,xi). Those genuine metric displacement vectors are exact kernel vectors of the original flat linearized equations at every q. Their projection onto the ten acoustic coordinate edges is injective for q!=0, since single edges at any nontrivial primitive character and pair edges with trivial remaining characters determine all four contractions of the displacement vector, as proved in EPRLUniformComplexOpticalElimination. Thus there is a four-dimensional actual acoustic gauge image G_A(q). If a is its acoustic projection, the unique eliminated optical/normal lift is that exact flat displacement (with y=0), so H_A(q) annihilates G_A(q). The negative Hermitian real-loss operator also annihilates it by the displayed identity, hence H_A(q)^* does as well. Its Euclidean orthogonal complement is an invariant quotient block. Centered Fourier rephasings are unitary and induce the same legitimate quotient; on the original real lattice this is ordinary pairing of q and -q. No nonflat vertex-placement symmetry has been asserted.

For q separated from the origin suppose some non-gauge acoustic vector had y=0 after the true optical elimination. Then P(q)D(q)x=0. Exactly as in the all-frequency optical theorem, an area-only metric tangent at a nontrivial Bloch character must be zero (closure fixes tetra scale and shared triangles connect all), and zero true deficits imply a genuine affine developing-map displacement on the universal cover. The Bloch-equivariance adjustment by its true affine Killing field gives the genuine q displacement itself. Its acoustic projection would be a member of G_A(q), contradiction. Continuity of the actual finite Schur matrices and compactness of any separated real-frequency region gives a strictly positive uniform normal-lift lower bound on the unit quotient sphere there. Thus there is no omitted high-frequency physical zero of this original reduced acoustic Hessian.

## 3. Exact near-zero power, all six acoustic quotient modes

Let q=r qhat with r>0 and qhat on the Euclidean unit covector sphere in the actual native proper frame; compact chart changes to primitive phases are harmless. For a unit acoustic vector in the orthogonal complement of the true lattice displacement space, its limiting frozen tensor h remains uniformly away from the continuum Fourier displacement space as r->0. This follows by normalizing the exact displacement columns by r: their limits are the corresponding qhat⊗xi+xi⊗qhat tensor evaluated on the ten true primitive/pair rods, with uniformly injective displacement parameter on the unit sphere. The fixed ten-rod map is invertible. The lattice quotient projectors therefore converge uniformly to the genuine continuum gauge quotient as r shrinks, in this bounded real coordinate metric.

The true deficit symbol evaluated on the acoustic metric sample begins at r². Indeed constant and affine continuum symmetric tensor jets have zero native linearized deficits because their exact edge line-integrals are actual vertex displacement variations. Centered Fourier samples and their edge line-integrals agree through affine order. The true metric-metric block is i gamma times the actual Regge Hessian before the complex normal elimination, and its normal cross-block with the metric is i gamma times the actual projected true deficit derivative. Thus the mixed optical/acoustic effective Hessian also starts at r², and the actual uniform optical inverse gives c=O(r²)||a|| on a true acoustic input. This is an estimate on its solved complex coefficient, not a small-real-optical assumption. These identities are the same native affine-cancellation and true Schur calculation previously used for the all-direction physical null poles, but do not assume that the new tensor is a TT wave or solves the Einstein equation.

At r² the actual centered acoustic deficit stencil is the true R(qhat,h) normal-coordinate curvature jet, up to a bounded homogeneous five-optical contribution. The precise difference between the edge line-integral and midpoint samples is its genuine sinc multiplier, whose second-order correction is a constant vector of fifteen edge-type coefficients. Decompose this into the ten frozen metric and five optical columns: the frozen metric part has zero homogeneous deficit, so only the actual optical correction remains. Likewise the quadratic metric jet with given Fourier curvature and its normal-coordinate Riemann jet differ by an infinitesimal polynomial metric displacement, since their linearized curvature agrees. The exact line-integrals of that difference give a true endpoint displacement on every native rod and hence exactly zero deficit difference. This is the original argument of continuum-eprl-bulk-null-damping applied now to unrestricted Fourier tensor amplitudes. It verifies the actual native curvature column at second order, not just continuum symbol matching.

The candidate optical coefficients c/r² stay uniformly bounded by the true optical estimate. If the real-frequency normalized projected deficit of the acoustic lift divided by r² could approach zero for a unit quotient vector, one could extract a subsequence with unit qhat, a non-gauge limiting tensor h, and finite complex combined optical coefficient. The projected limit would be exactly P_0[d_R(qhat,h)+D_o(0)c_total]=0 from the preceding stencil identification, contradicting section 1 and the rank-four obstruction. Therefore

    ||P(q) D(q) x|| >= c r² ||a||,

uniformly for all sufficiently small nonzero real q and complex acoustic quotient vectors. The genuine normal inverse remains uniformly bounded above, and its operator denominator bounded above as well, so y has norm at least c' gamma r²||a||. The exact Hermitian identity of section 2 gives

    −Re_H H_A(q) >= c gamma² r^4 I

on the true quotient. The matching upper bound near zero follows from the actual affine-order cancellation, solved optic O(r²), uniformly bounded normal inverse and real-loss upper bound. Combining with section 2 away from zero proves the global quantitative statement

    −Re_H H_A(q) >= c_gamma min(|q|^4,1) I

on every nonzero real Bloch acoustic quotient, with c_gamma proportional to gamma² for sufficiently small positive gamma in the established regular normal regime. The small-q upper and lower estimates both have precisely order gamma² r^4. All original six quotient components are included: this is not only the physical propagating two-dimensional TT null plane, and it does not ignore the four constraint components. The complex principal imaginary Einstein tensor and its actual low-cone physical dispersion remain those previously recovered. This bounded real dissipation at finite lattice spacing does not claim a new physical continuum dissipative force independent of the regulator.

## 4. Periodic finite-volume physical Gaussian inverse and remaining nonlinear problem

For the actual periodic flat native four-box with primitive periods all comparable to n, the smallest nonzero dimensionless Bloch frequency is comparable to n^(-1). On the whole periodic mode decomposition remove the exact zero-momentum ten homogeneous metric moduli and the actual four Bloch displacement gauge vectors at every nonzero momentum. All other genuinely remaining acoustic modes have the operator numerical-range lower bound just obtained. Hence the actual complex acoustic Gaussian inverse on this invariant quotient is bounded by

    || H_A^(-1) || <= C gamma^(-2) n^4.

This is not the previous crude complete-box flat inverse n^24 nor an assumed real Lorentzian Einstein elliptic inverse; its strict estimate is provided by the original nonmetric area-shape loss acting on true acoustic curvature at finite spacing. It holds on this periodic flat quotient, and the separate EPRLUniformComplexOpticalElimination includes the true finite Dirichlet optical result. A uniform acoustic inverse on arbitrary variable curved metric backgrounds or every boundary condition is not inferred from the flat periodic estimate (the small-q coercive scale is not preserved merely by a fixed sup perturbation). Exact curved vertex-placement equations are still distinct from flat gauge and may lift the near-zero flat directions. Further nonlinear consistency/placement work, genuine acoustic stationary existence at nonzero physical curvature, and relative control of the full original real integration contour remain necessary.

Lean verifies the new exact integer rank-four obstruction for the unique exceptional curvature column, finite gauge/optical dimensions and fourth-power arithmetic. The true affine Bloch developing-map argument, uniform quotient Schur identity, actual native curvature/difference stencil identification and compact periodic inverse are analytical deductions from the previously verified original effective Hessians. The only newly used numerical-looking datum is the exact rational exceptional column already certified by the full native fifty-star rank, and its independent exact cleared minor above.
