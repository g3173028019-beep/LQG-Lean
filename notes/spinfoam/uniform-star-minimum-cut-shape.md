[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact four-cut shape factorization at minimum shared cost, and a genuine degenerate-volume readout of the original transfer

This distinguishes the previously established nonzero propagation into regular global metric rays from what the actual minimum-radial-cost outgoing state resembles. At the unique true minimum shared cost R=2b of the uniform full 36-colour cap, the actual conditioned half output has TWO independent crossing-vector shape factors on the real cut cells, independent of its complete inner radial and shape sums. In full mirror vectorization these are FOUR independent genuine crossing shapes, all with submacroscopic volume in the large-area limit. We give an actual weak lower on the four-cut small-pair-spin external observation even in the original UNWEIGHTED complete fixed-colour outgoing state. As a distinct optional physical diagnostic, increasing a shared radial cost fugacity isolates this unique shared Kraus with a calculable logarithmic strength; its limiting outgoing cut-shape law is explicit. This is not a change to the original EPRL model, not a sharp geometry measurement inside the transfer, and not a claim of dominance by the minimum sector at zero source.

## 1. Exact factorization at the unique actual minimum shared datum

Use the original bivalent input u and uniform full macro output colour b with 12 matched a_e, all genuine shape tags retained. Let P be the EXTERIOR projection in the half block H_t to this complete fixed colour configuration. In uniform-star-minimal-cut.md the true shared radial minimum R=2b uniquely fixes r3=r12=b and r4=r7=r8=r11=0. All cut-side tags are then unique. Let A_min be the original complete rectangular half Kraus matrix for that datum (it contains all inner radial and shape sums). Put f=P A_min u, the fixed-colour half output vector. It is nonzero by the exact full positive paired route of uniform-middle-star-full-propagation.md.

The two actual cut matched edges (4,7),(8,11) have bivalent side tags because both outer radials vanish, and their incident middle radials r5,r9 are forced to b. In their two real half cells the local vertex is exactly the original crossed a- and b-triangle shape vector X_(a_e,b). These two factors have NO tag shared with any remaining interior cell other than the uniquely fixed nonmatched side tags. They are independent of both genuine interior radial sums r1,r13 and every matched-side shape sum in the other five paired edges. Hence there is a literal exterior tensor factorization, up to the fixed nonzero original spin weights,

    f = X_cut1 ⊗ X_cut2 ⊗ f_inner,

where f_inner is the entire other-ten-cell output shape tensor (all its actual sums still inside it). This is not a single interior radial term. Every one of its factors is nonzero. In the integer mirror convention, the physical full mirror vector of the corresponding PSD matrix Y_min=|f><f| has as local factors precisely four independent normalized X shapes (the two physical R cut cells and the two corresponding S cells, with their actual compact duals). Indeed normalization of a tensor factorization preserves the normalized factors, without making any assertion about independent shapes in f_inner.

By the earlier genuine compact crossing moment theorem in dual-middle-star-volume.md, at a_e,b both macro the pair-coupling integer ell distribution of X_norm stays tight on finite ell (with the actual joint large-spin L² crossing symbol). Consequently its ordinary tetrahedral volume divided by J^(3/2) tends to zero in probability. This is a statement about the physical quantum volume operator, not conflating a low pair spin with an exactly zero volume eigenvector. Thus these four TRUE cut tetrahedron shape factors of the exact minimum-cost conditioned outgoing ket have vanishing macroscopic volume in the actual high-area limit. The other 20 outgoing tetra and f_inner may have other shape behavior. This is perfectly compatible with a nonzero overlap of f on any generic regular globally matched LS metric ray.

The real two matched cut faces have identical equator a by their true exact h values (106/525 for the normalized area squared). Their normalized crossing finite-ell limiting distribution is therefore the same on all four cut cells, and their joint law in this conditioned vector is the product of the four true single-crossing distributions. In particular the ell=0 probability of each cut factor has a uniform positive lower at large J. One can see this directly without the full harmonic asymptotic: the ell=0 invariant is I_a/sqrt(d_a) tensor I_b/sqrt(d_b) under the true matrix identification. Its scalar overlap with the compact symbol Q(G) is integral(G)/sqrt(d_a d_b), while ||Q(G)|| is asymptotic to ||G||_L2/sqrt(d_a d_b). The true complete normalized crossing HS convergence therefore gives p_0→(integral G)^2/||G||_2²>0. There is no assertion that the ell=0 state has zero finite-spin volume.

## 2. A weak but genuinely positive unweighted external four-cut readout

Let Y_0=P Φ(|u><u|)_t P be the whole fixed-colour output PSD half matrix of the ORIGINAL full unweighted band. In actual physical vectorization its Hilbert-Schmidt norm is the norm of the complete fixed-colour full outgoing ket. The actual CP sum gives 0<=Y_min<=Y_0. Let L be the genuine orthogonal projection on this exterior HALF shape space testing ell=0 on both true cut-cell matched pair factors, with identity on all other shapes. In the full mirror cap the corresponding external measurement is L tensor conjugate(L); it acts on the physical outgoing vectorization as Y→L Y L. Thus the ordinary probability of the four true cut pair measurements all equal to zero, conditional on this complete fixed colour output (and WITHOUT measuring the shared radial datum) is

    Prob_0 = ||L Y_0 L||_HS² / ||Y_0||_HS².

True PSD order is preserved by this compression, and the Hilbert-Schmidt norm on PSD matrices is monotone. Hence its numerator is at least ||L Y_min L||_HS²=||L f||^4. By the literal factorization and p_0 bound, ||L f||² >= c ||f||². The qualified previous true minimum-half crossing product lower gives ||f||>=c_gamma J^-45 (irrespective of the unknown interior geometry). On the other hand the whole original fixed-colour transfer upper of bivalent-macro-vertex-max-norm.md gives ||Y_0||_HS<=C J^-50 polylog J. Therefore

    Prob_0 >= c_gamma J^-80 / polylog J >0.                        (1)

There is no assumption that the minimum selected Kraus is the actual output state; PSD order gives this lower on a genuine external pair-spin probability of the FULL original fixed-colour output. It is only a lower, possibly very small, and says nothing about dominance of submacroscopic volume on the original unweighted output. The four pair-spin tests are commuting physical external operators. This does not replace them by a claim about simultaneously sharp volume and all other shape variables.

## 3. A diagnostic shared-cost generating family isolates a true mechanism at logarithmic source strength

For optional source diagnosis within this actual fixed-colour output define the positive matrix family

    Y_lambda = sum_(actual shared data ξ) exp[-lambda (R_ξ-2b)]
                      P A_ξ |u><u| A_ξ† P,   lambda>=0.

This is only a generating function of the true common shared radial cost in the already established pointwise-mirror CP formula; at lambda=0 it is the original Y_0. It retains every actual compact/noncompact sum at each shared datum. The unique true minimum and integer gap proved in uniform-star-minimal-cut.md give the exact operator inequality

    0<=Y_lambda-Y_min<=exp(-lambda) Y_0

on the full fixed-colour half shape space. Hence ||Y_lambda-Y_min||_HS<=exp(-lambda)||Y_0||_HS. The same actual bounds above give ||Y_min||_HS=||f||²>=c_gamma J^-90 and ||Y_0||_HS<=C J^-50 polylog J. Their ratio therefore costs at most C J^40 polylog J. The ordinary norm triangle inequality bounds the DIFFERENCE of the two normalized physical outgoing kets by at most twice that relative error:

    || Y_lambda/||Y_lambda||_HS - Y_min/||Y_min||_HS ||_HS
       <= C_gamma exp(-lambda) J^40 polylog J.

Consequently for any fixed positive epsilon, lambda>=(40+epsilon) log J isolates the true unique minimum-cut vector in Hilbert norm. Every exterior probability, including the joint cut-cell pair-spin or scaled volume measurements, is then close to the corresponding minimum-vector probability, uniformly by the pure-state norm bound. The joint limiting finite pair-spin law at the four physical cut tetra is the product law above; all four macroscopic volume readouts converge to zero in probability in this diagnostic. It requires a cost-source strength growing at most logarithmically in J, not an infinite source before the large-area limit. The source-free case lambda=0 remains the previous unmeasured original transfer; we do not assume or infer it selects this sector. In particular no classical Regge bulk path is claimed.

Together with the independent results that every generic exact regular metric cap is reached and that the linear metric-span projection has a polynomial lower (which can be supported by degenerate boundary limits), this explicitly demonstrates the distinct roles of actual regular coherent tests, a whole geometric linear span projection, and conditional cut-cell volume behavior. All three are legitimate but different physical questions in the same original spin-foam kernel.

Verification: UniformStarMinimumCutShape.lean formalizes the squared-norm dominance scalar and exact power ledger. Stock Lean 4.37.1 check pending because read-only environment. The literal cut tensor factorization, actual original PSD order, Hilbert norm source estimate, and previously proved true crossing moment law are the analytical inputs; no full build, new EPRL numerical integral or modified unweighted model was invoked.
