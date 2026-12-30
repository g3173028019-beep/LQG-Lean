[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True Gauss-projected mesoscopic Gaussian shape state and physical face-area refinement

The prior actual proper-clock grouped-flux theorem proves a nontrivial bounded Weyl phase for the genuinely graph-dressed physical geometry, with the full quantum shape scale 1/sqrt(k). We now identify the actual initial coherent shape state at that scale by the original spin/SU(2) norm. The Gauss projection produces a Gaussian with covariance given by the exact tangent Schur complement, saturating the physical two-shape Robertson determinant. It is not assumed to be a coherent state of a new oscillator theory. On the genuine eight-cell half-length Kuhn subdivision, the area-weighted average over the four daughter cells that border a selected shared coarse face reproduces the entire parent initial mesoscopic Weyl law. The all-eight volume average does not have that same quantum normalization. This supplies a real face-local fluctuation refinement readout with the correct phase, including the actual finite proper-time phase relation under the unchanged full sources.

## 1. True spinor tensor fluctuation law before Gauss projection

Fix a regular nondegenerate four-ray unit coherent shape f_i=n_i with sum_i n_i=0 and q0=n_1 dot (n_2 cross n_3) !=0. Old spin values are the common integer k. Let u_k=tensor_i |k,n_i> be the genuine normalized unprojected product; the true physical coherent intertwiner is psi_k=P_G u_k/||P_G u_k|| with the original local SU(2) Haar projector. Our chosen rigid old graph permits this local tensor factorization in the actual positive physical inner product, by the previously proved Haar/Peter-Weyl endpoint decomposition. As before this belongs to the original selected weak-QSD/Master support sector.

Set the actual old magnetic fluctuations
    Z_i=(J_i-k n_i)/sqrt(k).
For a list of real coefficient tuples v=(v_i) in R^(12), let L(v)=sum_i v_i dot Z_i. Define
    P_i=I-n_i n_i^T,
    C(v,w)=(1/2) sum_i (P_i v_i) dot (P_i w_i),
    Omega(v,w)=sum_i n_i dot (v_i cross w_i).
Only their tangent components contribute. The actual spin-k coherent state is the normalized symmetric tensor of 2k spin-1/2 coherent spinors. Thus the expectation of any finite product of pulses exp(i L(v^r)) factorizes, spin by spin, into the 2k-th power of the corresponding spin-1/2 coherent matrix element times the explicit center phases.

For completeness the spinor expansion at one leg n is, for fixed finite pulse coefficients v^r and V=sum_r v^r,
    <n| product_r exp(i v^r dot sigma/(2 sqrt(k))) |n>
      = 1 + i (n dot V)/(2 sqrt(k))
          - |V|²/(8k)
          - i sum_(r<s) n dot (v^r cross v^s)/(4k)
          + O(k^(-3/2)).
The Pauli product identity sigma_u sigma_v=(u dot v)I+i sigma_(u cross v) gives the ordered phase. Taking the logarithm subtracts half the square of the first term, adding (n dot V)²/(8k). Raising to 2k and removing the exact scalar center exp(i sqrt(k) n dot V) gives the genuine single-leg limit
    exp[-|P V|²/4 - i sum_(r<s) n dot (v^r cross v^s)/2].
Multiplying four such factors yields
    lim_k <u_k, product_r exp(iL(v^r)) u_k>
       = exp[-C(V,V)/2 - i sum_(r<s) Omega(v^r,v^s)/2].      (1)
This is derived in the original finite magnetic representations, not from a substituted stochastic Gaussian.

## 2. Replace the actual nonlinear gauge-invariant shape pulses at the correct relative normalization

At the bare root the actual two overlapping normalized Gram scalars are
    X=(J_1/k) dot (J_2/k), Y=(J_2/k) dot (J_3/k),
    x0=n_1 dot n_2, y0=n_2 dot n_3.
The genuine mesoscopic A=sqrt(k)(X-x0), B=sqrt(k)(Y-y0) are exactly the previous total-ray probes on the bare graph, before any new endpoint is inserted. Their linear coefficients are
    v_X=(n_2,n_1,0,0),  v_Y=(0,n_3,n_2,0).
For example A=L(v_X)+k^(-1/2) Z_1 dot Z_2, and the same holds for B with the neighboring pair. More generally a pulse of any fixed real linear combination of A,B differs from the corresponding linear L(v) by a fixed quadratic rescaled magnetic expression times k^(-1/2). Every such genuine nonlinear pulse is gauge invariant. Its exact ordered product W_act therefore has on the normalized Gauss vector the expectation
    <psi_k,W_act psi_k>=<u_k,W_act P_G u_k>/<u_k,P_Gu_k>.

It is not sufficient to bound W_act-W_lin only in the ordinary unprojected norm: the denominator tends to zero as k^(-3/2). Instead use the actual weighted projection estimate proved in alm-actual-proper-time-all-angular-bounded-depth-escape.md. If N_old is the sum of the four old excitation numbers about n_i, it states
    ||P_G z||<=C k^(-3/4)||(1+N_old)^4 z||,
    ||P_G u_k||>=c k^(-3/4).
For any fixed finite collection of pulse parameters, the actual difference of the ordered pulse products and their linear approximations on the old coherent preparation is
    ||(1+N_old)^4 (W_act-W_lin)u_k||=O(k^(-1/2)).           (2)
To see this with the required weighted norm, use the exact bounded finite magnetic Duhamel identity on each pulse. Its source difference is k^(-1/2) times a fixed quadratic polynomial in Z_i. Before and after each pulse all fixed rescaled centered magnetic word norms stay uniformly bounded: the linear pulse is an actual product rotation of order k^(-1/2) and the nonlinear invariant pulse has the same sqrt(k)-scaled smooth old-coordinate generator as the finite-proper-time moment proof. For the latter, commuting it past one old centered coordinate costs 1/sqrt(k), and after multiplying each coordinate by sqrt(k) the induced finite word differential hierarchy has bounded coefficients. It propagates each fixed-order bound for any initial vector with the corresponding bounded word norms, including a polynomial in Z_i times an already pulsed vector. The exact N_old quadratic identity 2N_old+4=sum_(i,a)(Z_i^a)^2 converts these all-order bounds into weighted estimates for (1+N_old)^4 times the Duhamel integrand. Telescoping the finite pulse product gives (2); the same reasoning applies to its adjoint. This comparison involves only the graph-preserving geometric pulse operators on the original magnetic fibers, not a new source evolution.

Consequently the error in the physical normalized expectation replacing W_act by W_lin is at most
    |<P_G(W_act^*-W_lin^*)u_k,P_Gu_k>|/||P_Gu_k||²
        <= C ||(1+N_old)^4 (W_act^*-W_lin^*)u_k||
        = O(k^(-1/2)).
Here P_G was moved only as an orthogonal projector in the inner product; no assumption of exact gauge invariance for the approximate linear pulses or their products is made. This removes the potentially fatal normalization loss.

## 3. Actual Haar stationary phase and exact physical Gaussian covariance

Define the Gauss linear coefficient map G: R³->R^(12) by (G omega)_i=omega for all i (equivalently P_i omega in tangent coordinates). Its Gram covariance
    M=C(G.,G.)=(1/2) sum_i P_i
is strictly positive definite because the fixed nondegenerate directions have no common parallel axis. Exact closure sum_i n_i=0 makes the leading total rotation generator at g=exp(i omega dot sigma/(2 sqrt(k))) equal L(G omega), with no large scalar center phase.

The physical normalized expectation of the linear pulse product is the ratio
    integral_SU2 <u_k,W_lin U(g)u_k> dg
        / integral_SU2 <u_k,U(g)u_k> dg.
Only the two central neighborhoods of SU(2) contribute at leading order. Indeed the true coherent spin-k overlap of a rotation g at leg i has modulus
    (1-|n_i-Ad(g)n_i|²/4)^k.
With the fixed additional linear pulses on that leg (each actual rotation of order 1/sqrt(k)), the distance is changed by at most C/sqrt(k) before taking this overlap. The product is therefore bounded by exp(-c k delta(g)²+C), where delta(g)=max_i |n_i-Ad(g)n_i|. The same nondegenerate group geometry as before bounds delta from below by distance to the central points and away from zero on their complement. Thus in the local omega/sqrt(k) coordinates, the integrands are dominated by a common integrable Gaussian after the common k^(-3/2) Haar Jacobian. The two central contributions agree for the genuine integer spins; outside them the integral decays exponentially. This controls the genuine ratio, not merely its formal stationary expansion.

For our shape coefficients v, Omega(v,G omega)=0:
    sum_i n_i cross v_i=0
for v_X and v_Y by direct cancellation, and for their linear combinations. The product phase in (1) consequently has no cross term with the final gauge pulse. After applying dominated convergence, the denominator is the ordinary integral exp[-C(G omega,G omega)/2] over R³. The numerator for a shape-pulse list v^r, V=sum v^r, has the same integral but with exp[-C(V+G omega,V+G omega)/2] and the unchanged ordered shape phase. Completing the square of this genuine Haar Gaussian gives
    lim_k <psi_k, product_r exp(i (u_r A+v_r B)) psi_k>
       = exp[-C_phys(V,V)/2
                - i sum_(r<s) Omega(v^r,v^s)/2],            (3)
where v^r=u_r v_X+v_r v_Y and
    C_phys(v,w)=C(v,w)-C(v,G) M^(-1) C(G,w).                 (4)
All shape pulses in (3) are the original nonlinear gauge-invariant Gram pulses and use the true positive norm; section 2 justifies their replacement in the actual normalized integral. The Schur term is thus the physical Gauss-conditioned tangent covariance, not an assumed deletion of gauge variance. In particular (3) is convergence of every fixed Weyl product, specifying the physical mesoscopic initial shape state.

We stress that this is a preparation-time Gaussian. The fixed-beta actual proper-time Weyl relation persists on the full evolved states by the previous theorem, but (3) alone does not identify their subsequent covariance or imply they remain Gaussian.

## 4. The genuine two-shape minimum-uncertainty determinant

On the eight-dimensional tangent coefficient space E=direct_sum_i n_i^perp, use its ordinary Euclidean inner product and the orthogonal complex structure J_i v=n_i cross v. Then
    C(v,w)=<v,w>/2, Omega(v,w)=<Jv,w>.
The three-dimensional subspace G of projected simultaneous rotation coefficients is isotropic:
    Omega(G omega,G eta)=sum_i n_i dot (omega cross eta)=0
by exact classical closure. Hence G and JG are orthogonal, and their orthogonal complement H=(G + JG)^perp has real dimension two and is J-invariant. The gauge-invariant shape coefficients satisfy Omega(v,G)=0, so lie in (JG)^perp. Subtraction of their ordinary orthogonal G projection gives precisely their representatives v_H in H. The Schur complement (4) equals <v_H,w_H>/2. Subtracting G components does not change Omega on such gauge-invariant coefficients; it vanishes between those coefficients and G, and on G itself.

On a two-dimensional Euclidean space with J an orthogonal complex structure, for any v_H,w_H,
    ||v_H||²||w_H||²-<v_H,w_H>² = Omega(v_H,w_H)².
Here Omega(v_X,v_Y)=n_2 dot (n_1 cross n_3)=-q0, from the actual overlapping middle ray. Thus the covariance matrix for the pair (A,B) satisfies the exact minimum-uncertainty relation
    C_phys(X,X) C_phys(Y,Y) - C_phys(X,Y)² = q0²/4 > 0.       (5)
The physical Gaussian state determined by (3) is a pure minimum-uncertainty state of this limiting one-mode Weyl algebra. The determinant identity is enough for the present result; this purity concerns the limiting local shape algebra, not the purity or completeness of the full LQG physical Hilbert.

For an independent concrete regular tetra check, all distinct n_i dot n_j=-1/3, and sum_i n_i n_i^T=(4/3)I gives M=(4/3)I. Before the Gauss correction the two diagonal covariances are 8/9 and the off-diagonal is -2/9. The cross-gauge row for X is (2/3)(n_1+n_2), similarly Y has (2/3)(n_2+n_3). Their diagonal Schur contributions are 4/9 and the cross correction vanishes since (n_1+n_2) dot (n_2+n_3)=0. The true physical covariance is
    [[4/9,-2/9],[-2/9,4/9]],
whose determinant is 4/27. The oriented triple square of the regular shape is 16/27, agreeing with (5). The general proof does not assume all four faces correspond to the regular tetrahedron.

## 5. Positive physical face-area fluctuation refinement, contrasted with whole-volume averaging

For spatial refinement use the original actual congruent eight-child half-edge-scale rectangular Kuhn subdivision (not the nonexistent eight-congruent regular-tetra subdivision). Choose a generic regular nondegenerate shape with a shared face F2 distinguished by its geometric face type. In this congruent subdivision each coarse boundary face is partitioned into its real four equal subtriangles of one quarter area, belonging to four daughter cells adjacent to that face. For each actual daughter use the corresponding local face labeling for the shape probes relative to the distinguished type and its congruent shape. Prepare their normal physical coherent flux tensors so their oriented flux tuples, in their selected local frames, agree with the same coarse tuple up to a proper rotation. Such local orientation-aligned flux states exist independently at the endpoints in the established actual rigid graph physical product chart; the coherent metric is the corresponding congruent intrinsic metric. This is a local shape readout and does not independently establish a classical intercell Levi-Civita holonomy for every boundary edge. In particular an improper geometric congruence of cells does not silently reverse the signed Weyl phase: the orientation of the physical prepared flux tuples is specified as part of the local comparison.

The spin scale is k_f/k_c->1/4 as required by the actual ordinary face area. Write each daughter's naturally scaled centered pair as (A_i,B_i) with sqrt(k_f), while the parent's uses sqrt(k_c). The physically area-weighted estimator on the selected boundary face averages the same-type local shape readouts of its four actual adjacent daughters, each with physical face share 1/4. Thus, expressed in the parent's mesoscopic units, its fluctuations are
    A_face = (1/2) sum_(i adjacent to F2) A_i + o(1),
    B_face = (1/2) sum_(i adjacent to F2) B_i + o(1),
where the ratio sqrt(k_c/k_f)->2. The o(1) is in the resulting bounded Weyl statistics because the scaled local laws are tight. This is an area-weighted **shape estimator at that coarse boundary face**, not a declaration that physical local pair dot products can be substituted for exact parallel-transported total boundary flux.

On the genuine product of original independently normalized physical vertex coherent states, local geometric algebras at different daughter vertices commute exactly and their expectations factor in the established actual Haar/vertex product norm. Therefore the Weyl product formula (3) for these four coarse-face estimators is the product of four copies with every coefficient divided by two. Both the covariance and the Weyl phase are multiplied by sum_(i=1)^4(1/2)^2=1. This proves that **every fixed Weyl product of the area-face estimator has exactly the same initial limiting mesoscopic state as its coarse counterpart**, including the off-diagonal covariance and nonzero oriented phase. It is a positive shape-fluctuation comparison at correct physical area scaling, not merely a match of the two means or a hand-fitted variance.

For contrast the ordinary volume-weighted estimator over all eight congruent daughters would use coefficient (1/8)*sqrt(k_c/k_f)->1/4 in the same parent mesoscopic units. Hence its product-state covariance is one half the parent's, and its Weyl phase is also half. The latter is an algebraic property of the actual mutually commuting local shape operators and their q0 limits, not fixed by entangling children while retaining this same averaging rule and all specified sharp oriented local shapes. The volume average is still a valid classical metric estimator; it just has a different mesoscopic quantum normalization. The positive face-area choice above reproduces the actual parent's quantum shape scale without renormalizing any source or duplicating a cell.

On the true original dust finite proper-time histories, each selected child and parent obeys the full original Weyl commutation phase (10) of alm-actual-grouped-mesoscopic-shape-weyl-proper-time.md. In a finite product of the real local sectors the same combined face-area probes retain the parent phase exp(iq0uv) at every fixed original proper-time interval. The factorization is the actual product local dynamics of that rigid chart, not an assumed independent new matter source. The true state covariance over the subsequent evolutions need not remain equal: (3) proves the full state matching only at preparation, whereas the full proper-time Weyl phase matching follows using the already controlled physical trajectories. Matching all proper-time Weyl expectation functions would require a separate dynamical fluctuation theorem.

The positive area-face preparation also survives the genuine absolute matter refinement construction of alm-internal-loop-absolute-matter-refinement.md. Both the optional physical internal compensated same-ray loop isometry of the decorated parent and the true maximum-spin external parallel-link injections exactly intertwine the grouped flux algebra, hence all bounded grouped shape pulse products at preparation. Choose the same genuine decorated parent b_parent=4 b_child and actual parallel bundles on both sides. Their strict positive source-band selection succeeds with probability approaching one along the proven fixed-r then high-spin diagonal. Normalized positive filtering changes the state by norm tending to zero and so cannot change any of the bounded shape Weyl limits just established. This gives a single diagonal family with the actual leading absolute dust energy or scalar charge/volume matching and the stated area-face mesoscopic initial quantum shape law, with their actual common finite proper-time geometric calibration under the separate matter-clock dynamics. The original scalar positive sector caveat remains: its bounded spectral probes are readouts on the prepared positive packets, not a proved exact internally unitary compressed geometry algebra. No finite-color full-spectrum energy match, full nonlocal boundary-flux transport or continuum Einstein evolution follows from these local state identities.

**Verification.** ALMGaussMesoscopicFaceRefinement.lean checks the exact two-dimensional covariance determinant identity, Gaussian square completion, exact regular-tetra raw/Gauss-corrected covariance and signed triple constants, weighted quadratic covariance/phase scale, physical half-length spin ratio and four-area versus eight-volume comparison. The actual Pauli tensor coherent pulse limit, relative gauge-projection error control, Haar stationary phase and Schur complement, J-invariant tangent reduction and genuine physical graph product readout are analytic proofs above, with the previous actual source-sector and physical refinement isometries as inputs.
