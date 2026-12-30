[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual curvature obstruction yields strictly damped fourth-order bulk EPRL Gaussian graviton poles

The preceding original geometric-branch calculation yielded the Einstein principal symbol after all 335 nonmetric area/normal coordinates and five optical length modes were integrated in the true local Gaussian. Its additional complex O(q^4) term was not determined. This result proves a strictly positive leading **attenuation** on both physical null polarizations of the actual lattice along a specified proper spatial axis. It uses no new quantum action, no internal projectors and no assumption that the classical Regge pole remains real in the EPRL amplitude. The statements still concern the single consistent geometric stationary branch, not the ordinary sum over every parity and spin sector.

## A genuinely nonzero curvature obstruction modulo all optical edge adjustments

Use the same tilted lattice, exact 50 hinge stars, proper time and spatial covectors as in EPRLBulkGeometricPencil. Take physical wave covector q0=(-1,1,0,0), with metric TT polarizations h_YY=−h_ZZ and h_YZ=h_ZY. In linearized continuum curvature the leading coefficients for the Fourier waves exp(i r q0·x) are r²/2 times the two vacuum normal-coordinate curvature jets with unit plus/cross amplitudes R_uIuJ. Their normal-coordinate signed squared interval columns (using the true physical vertices v,w) are
    −[(q0·v w_Y−q0·w v_Y)^2−(q0·v w_Z−q0·w v_Z)^2]/3
and
    −2(q0·v w_Y−q0·w v_Y)(q0·v w_Z−q0·w v_Z)/3 .
These two jets are not boundary curvature stipulations in the stationary calculation; they represent the leading genuine Fourier deficit source.

Here one must account for a potential discretization ambiguity. The exact first metric variation of a flat squared geodesic interval is the integral along the original straight segment, not its midpoint value. For a Fourier mode the segment average multiplies its midpoint sample by sinc(r q0·e/2). Their difference at order r² is a translation-constant correction for each of the fifteen edge types. The [B,C_e] basis of the previous exact stencil spans all fifteen constants; the uniform metric part B has zero deficit. Also a quadratic metric jet and its Riemann normal-coordinate jet of the same linear Riemann tensor differ by an infinitesimal polynomial diffeomorphism. This can be checked by integrating the linearized connection of the difference (its linear curvature vanishes), and the variation of the straight interval under a metric diffeomorphism is precisely the vertex displacement endpoint term. Hence their *actual* discrete deficit difference vanishes. Consequently the centered acoustic D_delta,2 TT matrix is the computed vacuum normal-coordinate D matrix times 1/2, **modulo arbitrary five optical columns**. Ignoring the midpoint distinction would not have justified a rank result for the Fourier pole.

The short exact replay computes all fifty stars from the actual cyclic simplex adjacencies and oriented boost derivatives. Normalize each row by the nonzero transverse hinge area factor; this is harmless for rank. In the seven columns [plus,cross,edge shape masks 7,11,13,14,15], select the actual distinct hinge increment types
 (1,2),(1,4),(1,6),(1,8),(1,12),(1,14),(2,4).
Multiplying their true rows by the common denominator 110592 gives
 [0,682112,-39366,-39366,0,0,39366]
 [708608,-671744,-39366,0,-39366,0,39366]
 [0,299008,19683,19683,19683,-19683,-19683]
 [-372736,-1007616,0,-39366,-39366,0,39366]
 [0,-598016,19683,19683,19683,-19683,-19683]
 [0,131072,0,0,0,39366,0]
 [-1730176,1253120,-39366,0,0,-39366,39366].
The determinant before common scaling is 1178467460927375967/2305843009213693952, nonzero. All arithmetic in this result is rational; the Lean verifier independently checks exact modular pivots (not a floating SVD). Thus neither nonzero plus nor cross nor **any complex combination of the two** can have its order-r² genuine hinge deficits simultaneously canceled by *any five optical length corrections*, even if those are complex. Constant metric adjustments cannot assist because they have exactly zero homogeneous deficit.

## Consequence for the actual nonmetric complex displacement and the real loss

Use the previous full 350-coordinate Schur pencil Q, with true metric subspace T and complement C_n. Its Hermitian real part is negative semidefinite for real Bloch q and the loss is uniformly strictly positive on C_n. Choose the same axial gauge as before and treat the TT acoustic coefficients u as retained variables. For q=r q0, the jointly eliminated optical and nonmetric coordinates are O(r²) (their block is invertible and acoustic coupling starts at second order). The four remaining acoustic constraint coordinates are also O(r²) after their invertible q² block is factored out, since the principal Einstein tensor of a null TT vector vanishes on all acoustic rows. Exact flat gauge modes do not affect any deficit. The shape corrections thereby include every actual acoustic/optical/area/normal degree of freedom, not a frozen auxiliary Regge metric.

Let n_2(u) be the coefficient of r² in the eliminated nonmetric coordinate vector. Suppose n_2(u)=0 for a nonzero complex TT u. To that order the reconstructed variable is then purely metric; its leading deficit vector w is the actual D_delta,2 TT u plus the five constant optical contributions. Corrections of order r² in any acoustic metric column do not alter this leading vector, since their homogeneous (and affine) deficit is zero. With no nonmetric contribution at this order, the full original action gradient is i gamma (w,0)^T. Its C_n rows vanish by the eliminated normal equations; its five C_e rows vanish by the eliminated optical equations; all ten acoustic rows vanish by the principal null Einstein symbol. These rows, taken together at zero momentum, span the full space, including the gauge rows whose gradients vanish identically. Thus w=0, contradicting the just verified seven-hinge rank. Therefore the linear map n_2 from physical two-dimensional TT coordinates is injective.

For real q, let z(u) be the full complex stationary Schur lift of u, including all eliminated coordinates. The exact Gaussian quadratic identity gives
   −Re_H [u^* Q_TT(q) u] = z(u)^* [-Re_H Q(q)] z(u).
Its metric image contributes zero to that Hermitian form, including complex metric tangent vectors. Consequently at q=r q0
   −(Q_TT+Q_TT^*)/2 = r^4 D4 + O(r^5),   D4=n_2^* A_n(0) n_2 >0 ,
with A_n(0)=C_n^*[-Re_H Q(0)] C_n strictly positive. The injectivity was essential: mere positivity of nonmetric damping would not have proved strict damping of every physical polarization. This demonstrates a real fourth-order suppression of true Fourier curvature at finite spacing before taking the continuum limit, even though the order-r² Einstein tensor is zero on shell. No numerical damping eigenvalue is claimed from the rank certificate alone.

## The two physical Gaussian poles move off the real axis in this branch

Put q=r(-s,1,0,0) and c=−1024/729, with the consistent EPRL vertex gravitational chirality chosen in the previous note. In the retained physical basis
   Q_TT = i gamma c r²(1−s²) I + r⁴ Q4(s) + O(r^5),
and at s=1 the Hermitian real part of Q4 is −D4<0. Its Hermitian imaginary part is some actual Hermitian matrix B4, not yet explicitly computed. Scale s=1+r² ζ. The leading matrix divided by r⁴ is −2 i gamma c ζ I+Q4(1). Hence the two leading finite-spacing complex frequency shifts, counted with multiplicity, are eigenvalues of
   Q4(1)/(2 i gamma c) = (B4+i D4)/(2 gamma c).
For a right eigenvector, contraction immediately shows Im ζ = (u^*D4u)/(2 gamma c u^*u)<0, since gamma>0 and c<0. This argument needs no assumption of normality or diagonalizability. The holomorphic determinant and the argument principle give convergence of the pair of scaled shifts to that finite spectrum, even at a repeated eigenvalue. In particular for sufficiently small nonzero r, the two selected positive-frequency poles are strictly below the real s axis. By the transpose relation at the opposite full momentum the paired opposite-frequency roots are above; the chirality-conjugate branch reverses the corresponding phase prescription. At finite spacing the poles cannot all be the real Regge length-wave poles of the older classical calculation. They recover the same principal continuum light cone because the shift is O(r²). With time factor exp(−i omega t) this branch's positive-frequency displacement is the decaying sign. This does not prove a global causal prescription, unitarity, a macroscopic transition amplitude, or the dominance of that chirality among the original unmeasured branches.

The exact signed-curvature differential, seven native hinge rows and finite determinant are independently checked. Lean EPRLBulkNullDamping verifies the integer-cleared rational rank certificate and physical coefficient signs. The proof that its rank forces the genuine full Gaussian attenuation, including all nonmetric eliminated modes, is analytic; full ordinary area/shape/branch summation and simultaneous large-spin/continuum control remain open.
