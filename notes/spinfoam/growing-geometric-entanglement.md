[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True growing-dimensional geometric entanglement survives the original fully unmeasured Lorentzian EPRL finite-mesh transfer

The same-h-area-preserving link family and genuine actual NPT two-ray result of same-h-shape-protected-entanglement.md can be strengthened to a growing logical dimension, without selecting spin phases or imposing intermediate shape measurements. We use a small physical family of REAL on-shell, causally regular, equally curved reflection doubles with EXACTLY the same h targets and the SAME complete real cut geometry. At scale J choose N_J=Theta(J^(3/16)) mutually orthogonal source half-ray states and target half-ray states on that real family, each in its same common incoming or outgoing physical six-seam label block. The full unmeasured transfer between wrong geometric pairings is superalgebraically small uniformly over the growing family. The correct pairings' complete shared history Gram is, up to uniformly vanishing scaled entry errors, the sum of two actual geometric orientation phase rank-one Grams. This yields an explicit growing entanglement bound for the actual wholly unmeasured output conditioned only at the final genuine output span:

    ||rho_cond^(T_ref)||_1 >= (1/2-o(1)) N_J,
    E_N(rho_cond) >= log N_J - log 2 + o(1).

Its conditioned Schmidt number is correspondingly at least (1/2-o(1))N_J. These are genuine properties of the whole physical channel at the chosen outer states, not of a lower Kraus term and not an inference of unconditional high-fidelity propagation. The dimension is polynomially growing but not a claim of a continuum quantum gravitational Hilbert-space limit. The actual source-free whole-normalized response into this chosen output span stays small, of order J^-141/rho_h <= C J^-93 under the actual norm lower. Fixed finite 0<|gamma|<=.3, fixed small nonzero curvature, original finite mesh and ordinary weights. The noncompact/saddle evaluation is analytical with the stated established physical inputs, not a native Lean computation of the whole EPRL integral.

## 1. Exact link-level set, many physical states at one fixed h and cut metric

Use the true real twelve equator-area level set at fixed six seam-link vertices and fixed actually bent P,Q proved in same-h-shape-protected-entanglement.md. The Jacobian with respect to the sixteen coordinates of true R inner link vertices 1,5,9,13 has rank twelve (cleared actual minor det=10 modulo 11). Its analytic real local curve L(t) with explicitly certified tangent keeps all twelve R triangle areas EXACTLY unchanged, never moves any cut vertex or the two cap apices, and has nonzero derivatives of the true link (1,3) squared edge length and its P and Q cap squared triangle areas. All three remain bounded away from zero in magnitude on a sufficiently small real t interval after fixing the small nonzero normal bend. Hence each is a genuine monotone real coordinate along a sufficiently short interval. All real R embeddings stay flat and the physical reflection doubles satisfy the exact same original vacuum length force F=0, same q, same true cut-curvature (nonzero), true causal margins and nondegenerate metric shape, by the fixed cut geometry argument. The true equatorial h areas and matching/reflection equalities are fixed across the ENTIRE family, as are all six actual source and output seam triangle areas.

For each large J put

    N=floor(J^(3/16)),      t_i=i J^(-1/4),  1<=i<=N.

Then all t_i are within J^-1/16 of zero, yet distinct parameters differ by at least J^-1/4. At scale J their actual nonseam P13 and Q13 cap spin targets differ by at least c J^(3/4), and the true link squared-length differences are at least c J^-1/4. Integer rounding of the cap and the common nominal reflected h by at most O(1) spin units only affects normalized area data by O(1/J), far below these margins. The separately normalized ordinary projected coherent P rays u_i and Q rays v_i are therefore mutually orthogonal EXACTLY in each respective common genuine seam-spin block H_s or H_t, even as N grows. Choose their ordinary coherent metric normals with the cap target geometry; allowed O(1/J) closure adjustments are harmless. All these states lie on a real on-shell geometrically nondegenerate family, not Delta-function states in a nonmetric larger Hilbert space. Each has the same six shared input or output color labels as appropriate. Denote their actual N-dimensional spans by U_J and V_J.

For each correct pairing (u_i,v_i) the real exterior-only complete geometric asymptotic applies uniformly with this shrinking t interval, which retains all the same strict margins. In particular the exact original whole positive normalized LS population coefficient is Theta(J^-141), not depending on i up to positive uniform constants. For wrong pairings (u_i,v_j), i!=j, there is at the actual R triangle (1,3,7) an intrinsic shape mismatch of common link edge squared length at least c J^-1/4, although the triangle areas h are IDENTICAL. Since the mismatch shrinks, the qualitative fixed-t exclusion alone is not enough. We give the needed quantitative reconstruction and localization below.

## 2. Near a genuine regular cell, approximate matched/closed bivectors reconstruct nearby true lengths with a linear error bound

Work in small compact regular charts of the actual baseline bent geometric R half, where all cell normals have rank four, all pair normal-plane singular values are uniformly separated from the compact/coincident case, all five true tetra shapes have nonzero 3-volume, and all actual relevant normalized spins are macroscopic in fixed positive ranges. Every near-aligned coherent wedge, on the correct magnetic-sign branch, forms its actual oriented tangent area bivectors in the local tetra frames and transports them to a common finite relativistic frame. Let epsilon be an upper bound on the normed Cartan-pole angular discrepancies (including the matched signs) among the finitely many true wedge endpoints of a cell in such a chart, and c0 a bound on the normalized tetra face-vector closure defects. Because normalized spins and group boosts are bounded in the chart, the usual exact axial tangent bivector relation and its smooth finite-frame perturbation give the following standard concrete estimates: matching of the bivectors across each wedge has error O(epsilon), and each transported simple area bivector differs by O(epsilon) from a scalar multiple of the dual of the corresponding pair of time normals. This can be seen directly by replacing its two nearly aligned endpoint rays by the exact Cartan axial rays; with the correct magnetic pole sign, the exact axial tangent bivector has exact Lorentz transport equality, and the replacement errors are uniformly O(epsilon) in the bounded finite frame. No unbounded conjugation of an angular error is needed here.

Let N_i, i=0,...,4, be the actual local time normals, and choose the unique rank-four linear relation sum_i c_i N_i=0 with a fixed normalization/branch. All c_i are separated from zero in these compact real charts. Approximate transported area bivectors can be written

    B_ij = mu_ij * (N_i wedge N_j) + O(epsilon),

where * is the true Lorentz Hodge dual, mu_ij=mu_ji up to O(epsilon) in the physical orientation convention, and all fixed geometric orientation signs are those of the true matched chart. Tetra face-vector closure transported to this same frame and undoing the dual gives

    N_i wedge sum_(j!=i) mu_ij N_j = O(epsilon+c0).

At fixed i, the actual coefficient map from the four mu_ij into this exterior product space has kernel exactly the one-dimensional span of (c_j)_(j!=i): projection of the other four N onto the N_i quotient has rank three, by true rank-four normal independence. Its smallest nonzero singular value is uniformly bounded below over the compact metric charts (continuity of rank with strict nondegeneracy). Hence

    mu_ij = lambda_i c_j + O(epsilon+c0).

Approximate symmetry and nonzero all c_i now imply that the five ratios lambda_i/c_i differ by at most O(epsilon+c0). There is a common scalar lambda such that the actual transported B_ij differ at most C(epsilon+c0) from

    lambda * (Y_i wedge Y_j),       Y_i=c_i N_i,  sum Y_i=0.

All Y_i and their four-independent minors and lambda are near their nonzero true geometric critical values; lambda is separated from zero. These are EXACT geometric reciprocal simplex bivectors: choose four independent Y as Lorentz covectors dual to four real edge vectors based at the fifth vertex, using the sum-zero relation for the fifth barycentric gradient. The corresponding two-face edge wedges are the Hodge duals of the pairs of these covectors times their common nonzero volume factor, by the elementary reciprocal exterior-product identity. An overall positive real length scale adjusts their common absolute factor to |lambda|; the orientation sign is inherited from the chosen near chart. Thus a true nondegenerate real simplex is reconstructed from these exact nearby data, smoothly in these compact regular charts. The reconstruction DOES NOT require that the prescribed exterior link triangle already have a consistent metric.

At any nondegenerate tetra its ordinary face area-vector Gram determines its intrinsic edge length Gram smoothly. This is the exact double-cofactor identity of ClampedReggeMetric (or equivalently invert the three independent vector-area normals to recover the associated three edges with their fixed nonzero common volume). The true area Gram and determinant stay bounded away from singularity in the present chart, and all scales are normalized. The actual observed B and the exact reconstructed metric B thus induce intrinsic metric distances differing by O(epsilon+c0) on each prescribed exterior tetra. The reconstructed simplex has precisely ONE intrinsic metric for its common triangle xyz. Therefore any difference between the two prescribed exterior common-triangle squared lengths must satisfy

    |l²_ext,P - l²_ext,Q| <= C (epsilon+c0).

For externally rounded macroscopic coherent cap data the discrepancy between their area vectors and the continuous target is O(1/J), so in comparing actual real target triangle lengths one adds O(1/J) on the right. This gives the needed quantitative linear compatibility error bound. Crucially it is derived from the exact low-rank reciprocal reconstruction with uniform nonzero minors, rather than assuming that a qualitative absence of critical points has a useful separation exponent.

## 3. Uniform rapid wrong-pair bound at the shrinking geometry separation

The previous true exterior-only R-half localization at the fixed bent baseline has strict margins outside small neighborhoods of its two genuine homogeneous regular configurations: its cap compactification and q-readout inequalities, bounded v5 phase selection and mixed-mask local exclusion gave fixed gaps. These gaps persist uniformly as both external cap preparations tend to that baseline, even when the two actual exterior triangular metrics are not compatible. The contradiction argument from same-h-shape-protected-entanglement.md applies unchanged: any sequence outside the chosen neighborhoods with all relevant gaps vanishing and exterior data converging to baseline would produce a baseline compactified matched/inner-phase limit, excluded by the actual baseline q and sign proof. The true finite-cell angular, closure, radial phase and ten-link noncompact estimates then supply uniformly rapid complement bounds. This outer-neighborhood part needs no quantitative reconstruction for an ideal side; it uses the existing strictly separated baseline charts and the polynomially bounded whole radial tail. All t_i tend to zero uniformly so every one of the N² pairs is inside this exterior-data openness domain for all sufficiently large J.

Within those small compact regular charts all spin ratios are macro positive and group wedges have finite nonzero true rapidity bounds. In the raw physical coherent resolution the true invariant projection norm makes closure defects larger than the usual J^(1/8) sqrt(sum actual spins) threshold rapidly small, even after the polynomial label factors. On the retained portion of the regular chart the normalized c0 <= C J^(-3/8), with exterior rounding at most O(1/J). For wrong pair (i,j), i!=j, the physical exterior target mismatch in the true link (1,3) length squared at triangle (1,3,7) is at least c J^-1/4. By the quantitative compatibility bound there must be some actual aligned-ray discrepancy epsilon >= c' J^-1/4 for large J; the retained closure defect and rounding are much smaller. If an orientation sign itself is wrong the magnetic suppression is stronger. Otherwise on this bounded nonzero-rapidity regular chart the actual coherent binomial Cartan magnetic estimate for a large spin has a uniform factor

    poly(J) exp[-c J epsilon²] <= poly(J) exp[-c' J^(1/2)].

This is exactly the actual coherent magnetic-axis envelope of the earlier physical group proof at a quantitatively separated discrepancy, not a stationary-phase assertion at a false metric saddle. The finite number of actual variables and ordinary real group estimates supply only polynomial prefactors. The correct invariant-projection closure cutoff is done in the original raw coherent resolution before expanding all label/group integrals, so its rapidly small complement is estimated by the true projected norm and actual whole finite-mesh polynomial operator counts. Outside regular charts we already had uniform rapid bounds from the true noncompact baseline localization. The ordinary total radial tail can be taken to sufficiently high polynomial cutoff as before, with arbitrary inverse-power error in the true full contraction, and the 9/10 graph integrability margin retains the bad magnetic factor in the actual unbounded group domain when needed.

Thus for ALL wrong pairs i!=j, uniformly in this actual growing geometric grid,

    ||a_(i,j)||² = O_M(J^(-M)) for every fixed M.

These are the actual complete shared history vector squared norms (true whole unmeasured mirror CP populations), not a projection onto a chosen nonmetric saddle. We used a physical shrinking shape separation J^-1/4 which is much bigger than the coherent and allowed closure defects, rather than applying a fixed mismatch theorem blindly with changing constants. The growing count N is polynomial, so all the eventual aggregate error estimates below still permit arbitrary inverse-power accuracy.

## 4. Actual full correct-pair history Gram has two phase components, uniformly on the shrinking family

For the correct pair of each t_i let a_i=a_(i,i) be its genuine COMPLETE shared-index half-history vector (all inner spins, internal side shapes and actual Lorentzian vertices). The shared cut geometry and real cut phase sums of each given homogeneous orientation are identical across ALL t_i, since the actual cut vertices and both P,Q apices never change and each R half is genuinely flat inside. The full cross coherence between correct i and j therefore has the same TWO matching homogeneous half-orientation full stationary charts as in the earlier two-ray same-cut proof; the opposite matches fail at the shared real v7 phase gap, which is fixed and nonzero independent of t_i,t_j. All ordinary same-orientation flat inner phase, shape matching, spin lattice, finite closure and actual radial/noncompact localization arguments are uniform here; exterior cap shapes differ only within the actual correct matched families. Importantly cross coherence is evaluated between histories of the two respective correct pairings, not the physically wrong crossed source/output amplitude whose populations were rapid in section 3.

The true mixed full Hessian shared Schur K_i+conj K_j has real part strictly positive and uniformly bounded from zero on a small compact family, by the actual fixed-cut previous X-half Hessian and full real shared Schur proof. Both x-half determinants are likewise nonsingular with uniform margins. Therefore the complete normalized cross asymptotic has the form

    J^141 Gamma_ij
        = C_+(t_i,t_j) exp[i(phi_(i,+,J)-phi_(j,+,J))]
          + C_-(t_i,t_j) exp[i(phi_(i,-,J)-phi_(j,-,J))]
          + o(1),                                               (1)
    Gamma_ij = <a_j,a_i> .

Here phi_(i,sigma,J) is the actual real critical half phase, including the bounded integer rounding phase offset and arbitrary fixed consistent exterior ray sections, for the given actual orientation and state; its value need not have a limit. It occurs SEPARABLY as a half phase difference because the real shared geometry and phase conditions are exactly common and the full action is the half action plus its conjugate. Each C_sigma(t_i,t_j) is a smooth Gaussian prefactor including the ordinary spin/shape measure factors and true LS cap norm asymptotics. The two actual integer radial parity cosets have the same relative contribution within each matching orientation pair: their true inner flat lift/integer-step phase and genuine shared cut phase are the same between the halves, modulo the fixed continuous discrete convention inherited from baseline, so the relative shift cancels in the half/conjugate half pair. The corresponding extra fixed factor is included in C_sigma. There is no third competing branch after the complete inner-only geometric phase rejection. Bounded integer rounding offsets are subcritical in the J^-1/2 Gaussian; they change leading magnitudes by o(1), uniformly in our family, with their phase changes already included above. Uniformity of the finite-dimensional stationary-phase expansion follows from smooth compact regular charts with the strict Hessian and localization gaps of the preceding complete asymptotic, not from summing pointwise nonuniform limits. No new external angle packet is introduced.

At t_i=t_j=0 this is the genuine full diagonal squared-history stationary coefficient, so both constants C_+(0,0)=c_+>0 and C_-(0,0)=c_->0 are real and strictly positive. Since every |t_i|<=J^-1/16, uniform continuity of their smooth prefactors gives C_sigma(t_i,t_j)=c_sigma+o(1) uniformly for ALL N² pairs. Set a_i=exp(i phi_(i,+,J)), b_i=exp(i phi_(i,-,J)), each of modulus one. Then the actual correct history Gram has uniformly entrywise

    J^141 Gamma = c_+ a a† + c_- b b† + E_J,
    max_(i,j)|E_J,ij| = o(1).                                    (2)

There is NO phase alignment or integer jitter in this result. Orientation branch interference for a particular pair may be destructive. The decisive structure is instead that all correct geometries have the same true shared cut data and tend to the same regular local geometry, giving two common smooth Gaussian profiles with separable phase factors in their full Gram. A mere positive single-history test would not justify (2); the previous complete unmeasured actual stationary localization and matching-two-branch whole asymptotic are essential inputs.

## 5. Genuine many-dimensional maximally correlated output and a quantitative entanglement lower

Prepare the maximally entangled input of the actual N-dimensional physical coherent U_J with a finite untouched N-dimensional reference,

    psi = N^(-1/2) sum_i u_i tensor |i>_ref.

Act by the actual completely positive norm-calibrated original transfer S=Phi_h/rho_h on the cap, and read out V_J only at the endpoint. All actual shared and internal histories remain unobserved. Its positive finite output cap-reference matrix, before ordinary normalization, is its exact complete Choi Gram divided by N rho_h:

    C = sum_(i,j,i',j') <a_(i',j'),a_(i,j)>
                     |v_i,j><v_i',j'| .

The scalar factors will cancel from its normalized conditional density. All terms where some i!=j or i'!=j' are uniformly rapidly small by section 3 and Cauchy against an ordinary other history norm (polynomial). No such term is silently discarded in the actual channel definition. The exactly retained component C0 consists of the genuine correct history block

    C0 = sum_(i,j) Gamma_ij |v_i,i><v_j,j| ,

a positive ordinary maximally correlated matrix. As actual wrong entries are O_M(J^-M) for every fixed M and N polynomial, the trace norm of C-C0 and also of its reference partial transpose are bounded by N^4 O_M(J^-M) (sum of absolute coefficients on matrix units). This remains negligible even after dividing by the real trace scale N J^-141. The actual trace differs from Tr C0 by only the rapidly small wrong populations.

For H0=c_+ aa†+c_- bb† its ordinary Frobenius square is exactly

    ||H0||_F²=(c_+²+c_-²)N² + 2 c_+ c_- |a†b|²
                   >= (c_+²+c_-²) N² .

The error in (2) has Frobenius norm o(N), so the same squared lower with o(1) relative coefficient holds for J^141 Gamma. The maximum entry modulus of this scaled Gamma is <=c_++c_-+o(1), while its trace is (c_++c_-+o(1))N. The elementary sum inequality sum |G_ij| >= (sum |G_ij|²)/(max |G_ij|) therefore gives

    (sum_(i,j) |Gamma_ij|) / Tr Gamma
        >= [(c_+²+c_-²)/(c_++c_-)² - o(1)] N
        >= (1/2-o(1)) N .

This lower uses neither a minimum individual branch coherence nor any tuning of the external integer colors. Destructive interference of the two exact global orientation contributions cannot simultaneously suppress the entire actual many-dimensional Gram.

For the normalized ordinary maximally correlated state C0/Tr C0, its reference partial transpose has eigenvalues Gamma_ii/Tr Gamma and +/- |Gamma_ij|/Tr Gamma for i<j. This follows by the explicit action on each two-dimensional span {|v_i,j>,|v_j,i>} and its real nonnegative diagonal states. Thus its partial transpose trace norm is exactly the ratio above. The actual conditional normalized complete C/Tr C differs by a negligible reference-partial-transpose trace norm, as just bounded. Consequently the actual conditioned output rho_cond satisfies

    ||rho_cond^(T_ref)||_1 >= (1/2-o(1)) N_J ,
    negativity(rho_cond) >= (1/4-o(1)) N_J - 1/2 ,
    log-negativity(rho_cond) >= log N_J - log 2 + o(1).

The last log may be read in natural units, or in base two with a loss of at most one bit from the maximal log N scale. Also its Schmidt number is at least (1/2-o(1)) N_J: any normalized pure state of Schmidt rank at most m has partial-transpose trace norm at most m by Cauchy on its Schmidt coefficients, and convexity extends this bound to mixtures of such states. Thus the actual ordinary endpoint-conditioned channel demonstrably transmits entanglement of growing dimension at the same nominal equator h, rather than only a fixed two-level fragment or a postulated identity component. This is a property of the complete actual CP output after summing its shared and inner histories.

The true unnormalized trace of the original output of psi on the chosen logical endpoint is (Tr C)/N=(c_++c_-+o(1)) J^-141. Under the original full norm calibration it is divided by rho_h, so it is bounded above by C J^-93. This rare output normalization is explicit and cannot be hidden by treating EPRL as a trace-preserving quantum channel. The source-free whole pressure, unrestricted output mass and nonconditioned continuum limit are not determined by this entanglement theorem. The result concerns an actual many-dimensional fixed-mesh geometric subspace and external reference, and gives no order-one unconditioned quantum memory at arbitrary refinements.

Verification: GrowingGeometricEntanglement.lean verifies the elementary exponent and two-branch sum-of-squares arithmetic. The exact physical area-preserving tangent and rank, cap phase selection and whole stationary powers are the independently replayed preceding certificates. The additional substantive analytical ingredient is the explicit quantitative near-regular reciprocal local reconstruction estimate and its combination with the actual magnetic/closure bounds at shrinking J^-1/4 shape separation; the uniform mixed Gaussian Gram and partial-transpose argument then give the true growing-dimensional result. No separate particle model, selected Kraus channel in place of the complete amplitude, or intermediate measured projection was used.
