[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact limiting high-triangle geodesic kernel and dimension-free local control in the physical low pressure limit

This continues FixedLowPressureLimit, specifically its open cofinal-L issue. We now identify the actual a→∞ local kernel on the entire limiting low-label matrix family as a true geodesic integral with THREE isometric low-pair symbols, valid for arbitrary finite low labels without any growing low-rank constant in the resulting local bound. In particular the full effective radial normal/label sum admits a uniform local estimate independent of all low external spins, and a sharp explicit polynomial cutoff bound in the limiting exterior low-color space. This removes the large fixed-L cross dimension constants of the previous two-loop proof IN THE LIMITING KERNEL. It does not yet prove that the cofinal pressure norms are bounded, or that any bounded low pressure equals the original whole norm. The still-missing coercivity is now isolated in the ordinary low exterior color/shape counts and actual low-cross transfer, rather than in the large-a high triangle or its noncompact restoration.

## 1. Root-geodesic exact form of the limiting high triangle

At one true matched cell use C as root o, and use the two high-a intermediate normals x_A,x_B. Its high triangle AB=AC=BC=a. The remaining physical wedge network joins A,B,C to the true two other normals x_D,x_E, plus their DE wedge, with actual low crossing labels m_D,m_E,n_D,n_E,r_x,r_z,r_y. They can be arbitrary finite spins in this discussion. We first hold these labels fixed and use the genuine scaled limit already proved to exist in FixedLowPressureLimit. There is no current uniform-in-growing-label approximation of finite a asserted.

At each A,B,C invariant, use the true high pair End(V_a) identification and the actual coupling to the two remaining low legs j,k. The compact normalized invariant of pair rank s has the actual singlet factor 1/sqrt(2s+1) between the high tensor rank-s orthonormal magnetic basis and the low pair rank-s magnetic basis. Combine that factor and the previous high triangle convention into the normalized inserted high tensor L_(s,mu)=sqrt(d_a/(2s+1)) T_(s,mu), where T is the normalized high rank tensor matrix. The overall extracted high normalizing factor is d_a^-1/2 at each of A,B,C. The previously proved fixed-rank Legendre-polynomial convergence implies that the coherent expectation of L_(s,0) on the north highest-weight vector tends to one as a→∞. Its rotated components therefore have the actual limit symbol D^s_(mu,0)(g_n), up to the ordinary tensor dual phases, for the compact rotation sending the polar direction to n. This follows from exact compact covariance of the rank-s tensors and the exact finite Legendre limiting polynomial at x=1, not an assumed large-rank formula.

For any unit invariant coefficient vector v=(v_s) the corresponding low pair symbol is consequently

    W_v(n)=sum_s v_s [rotated low pair rank-s, m=0 vector],

with the actual fixed singlet/dual phases in the rotated vectors. Different ranks s in the genuine low pair Clebsch decomposition are orthogonal, and each rotated rank vector has norm one by unitarity of its compact representation. Thus for every n this is an ISOMETRY v↦W_v(n), even if the allowed fixed low labels/rank count are arbitrarily large between evaluations of the limiting kernel. The normalized high-rank symbols have not introduced a hidden factor sqrt(d_s), and there is no low tag dimension inflation. The native finite rank_symbol_isometry lemma verifies this orthogonal-block normalization.

The prior compact two-projection kernel limit from matched-return-sharp-pressure-coefficient.md can be used with these fixed rank insertions at A and B and final bounded rank insertion at C. More precisely, after extracting the high d_a^-3/2 factor from the three actual high pair tensors, the residual high trace is a trace of L_C times the root-compressed product of the two actual inserted high projector integrals. In the original spinor CP1 representation the compact two-ray stabilizer integration-by-parts bound with exponent 2a minus a fixed number of inserted Pauli factors localizes its two nearby projective variables. The two Fourier inversions are EXACTLY those of the root-compressed high-two-projector limit, and select the geodesic through the actual root o with direction n. Along this geodesic the actual positive canonical boost is along n, so the corresponding coherent spinor direction u_z in each local normalized inserted tensor is the same ray n (possible orientation reversal only applies its fixed tensor dual); its limiting rank symbol is independent of geodesic line parameter. A detailed way to see the extension is to express each fixed-rank L in finite linear combinations of bounded normalized generator polynomials as in GrowingFullCapVolume: its exact coherent kernel is a finite sum with at most that fixed number of spinor factors replaced, all smooth compact derivatives obey the same two-ray IBP bounds, and at vanishing rescaled displacement its extra factors give the ordinary directional symbol stated above. At C the fixed bounded operator can be paired with the original trace-norm root-compressed kernel limit, and trace of its coherent quantization is the scalar coherent-symbol integral. Thus this procedure leaves the same genuine coefficient

    c_gamma=16 pi²/(1+gamma²)^2

in the conventions of the previous root-compressed triangle limit. We are evaluating the true d_a^(5/2) scaled local amplitude, whose scaled residual trace is d_a times that trace. The four boundary low rank sets are finite for this fixed-label derivation; no interchange of a growing-rank limit with the compact kernel estimate is used.

Let ell_n(t)=exp_o(t n) for t∈R. After finishing this limiting high triangle, A and B sit at ell_n(t) and ell_n(s) in the LOW carrier contraction, with their physical low pair states W_A(n),W_B(n), and C at root o with W_C(n). D and E retain their true Lorentz normals x,y and their genuine normalized four-leg invariant tags. The precise limiting local amplitude is therefore c_gamma times the integral

    ∫ dOmega(n) ∫ dt ds ∫_(H3)^2 dx dy
      [actual low tensor contraction of W_A(n), W_B(n), W_C(n),
       the genuine D,E invariants, six physical low wedge compressions
       from the three line points to x,y, and T_(r_y)(x,y)] .       (1)

All orientations, dual magnetic slots and signs are those of the original local rank-role convention. In particular the low wedges in this expression have their actual colors, not all zero. This expression follows by retaining every low magnetic component of the true amplitude during the high triangle compact Fourier limit and reconstructing their W_v sums. For each fixed label list the previous original uniform noncompact tail restores the whole limit, and the explicit independent absolute domination of (1) given below also restores its compact truncations. Thus (1) is an exact alternative physical expression of the limiting local amplitude, not a replacement model or a new cutoff of the finite-a Lorentz integrations. The new usefulness is that any rank-dependent constants used to derive it at fixed labels are absent from the normalized W isometry once the exact kernel is obtained.

## 2. Actual two radial flattening estimates without any low-label factor

At fixed n,t,s,x,y, form the low D,E network, retaining its two sets of three outer tensor slots. Its shared DE magnetic contraction is the actual T_(r_y)(x,y). Let the actual normalized D invariant be viewed as the matrix D from its shared radial leg V_(r_y) to the tensor product of its three outer slots (two low slice legs and radial r_x), with the genuine magnetic dual. Similarly E has the other radial r_z and its two low slice legs. The gauge invariant one-leg reduced density is exactly maximally mixed, hence

    D^dagger D = Id/d_(r_y),    E^dagger E = Id/d_(r_y).

Their shared contraction as a two-outer-block tensor W, restricting nothing on the outer low slots, therefore has the EXACT Hilbert–Schmidt norm

    ||W||HS = ||T_(r_y)(x,y)||HS / d_(r_y),

using the ordinary matrix trace after the actual dual/transposed contraction. Subsequent application of the six genuine outer low transfers multiplies this squared norm bound by their op bounds, and pairing against the three unit low pair states W_A,W_B,W_C cannot increase it. Since W_C depends isometrically on the chosen normalized actual C tag, the same bound is a norm bound on the entire output vector of all C tags, not just each coordinate separately. The low A,B states and the actual D,E invariant tags were arbitrary normalized choices, so this estimate has NO dependence on their low slice dimensions. The ordinary fixed-gamma minimal-K bounds give

    |integrand| or C-vector norm
      <= C / d_(r_y) · phi(d(x,y))(1+1/d(x,y))
             · phi(d(ell(t),x)) phi(d(ell(t),y))
             · phi(d(ell(s),x)) phi(d(ell(s),y))
             · phi(d(o,x)) phi(d(o,y)).                   (2)

The 1/distance singular factor can be restricted to distances <1; we use the displayed harmless larger bound. This is valid also at zero spin, with the obvious continued convention.

A complementary bound exploits the OTHER two radial reduced densities. Apply the outer genuine r_x,r_z transfers to D,E first, giving matrices D',E'. Their true squared HS norms are exactly

    ||D'||HS²=||T_(r_x)(o,x)||HS²/d_(r_x),
    ||E'||HS²=||T_(r_z)(o,y)||HS²/d_(r_z),

because the genuine individual radial-leg marginal is again Id/d. The true shared contraction satisfies ||D' M E'^T||HS<=||D'||HS ||M||op ||E'||HS (using op<=HS for the last factor; orientation duals are unitary-equivalent). Apply the remaining four slice-leg op bounds and pair the unit W states as before. This gives the entirely complementary bound

    |integrand| or C-vector norm
     <= C / sqrt(d_(r_x)d_(r_z)) · phi(d(x,y))
            · phi(d(ell(t),x)) phi(d(ell(t),y))
            · phi(d(ell(s),x)) phi(d(ell(s),y))
            · phi(d(o,x))(1+1/d(o,x))
            · phi(d(o,y))(1+1/d(o,y)).                   (3)

Both estimates retain the true low network, with arbitrary physical low labels. Neither uses their dimension-wise expansion or substitutes vacuum matrices. Every low dimension was eliminated only by unit low-pair symbol, genuine one-leg invariant marginals and true transfer op/HS inequalities. They concern the exact limiting kernel (1), not the finite-a matrix outside its fixed-label limit.

## 3. Entire geodesic and normal integrations uniformly restore both bounds

For fixed n use Fermi coordinates (p,u,phi_angle) relative to its actual geodesic through o, with p>=0 perpendicular distance to the line and u∈R the arclength footpoint parameter. The actual H3 metric gives

    cosh d(x,ell_n(t))=cosh p_x cosh(u_x-t),
    dV_x=sinh p_x cosh p_x dp_x du_x dphi_angle.

Hence uniformly d(x,ell(t)) lies between p_x+|u_x-t| minus log 4 and p_x+|u_x-t|. Using the true phi(d) comparable to (1+d)e^-d,

    phi(d(x,ell(t))) <= C(1+p_x+|u_x-t|)e^(-p_x-|u_x-t|).

Integrate t in the product for x and y. Splitting the real line between their two footpoint parameters and its two tails yields

    L_n(x,y)=∫_R phi(d(x,ell(t))) phi(d(y,ell(t))) dt
      <= C (1+p_x+p_y+|u_x-u_y|)^3
                e^(-p_x-p_y-|u_x-u_y|).

This is just the elementary convolution of the two explicit integrable polynomial-exponential bounds. Thus the two independent line integrals in (2)-(3) give L_n(x,y)^2. Multiply by the two root phi factors, each bounded by C(1+p+|u|) e^(-p-|u|). The combined integrable envelope, with harmless polynomial factors, is bounded by

    C poly(1+p_x+p_y+|u_x|+|u_y|)
      e^[-3(p_x+p_y)-|u_x|-|u_y|].

It is integrable over the two complete Fermi volume measures because each pushes at worst e^(2p). The additional phi(d(x,y)) is <=1. The only possible singularity in (2) is 1/d(x,y) near coincidence. There it is uniformly integrable in the relative H3 unit ball (radial measure sinh²r dr); the above exponential envelope at y remains comparable up to fixed polynomial factors to that at x since distance-to-line and nearest-point arclength projection are Lipschitz on a distance-one neighborhood. Outside the unit ball the singular factor is bounded. The root coincidences of (3) are likewise separately integrable in each ordinary H3 root ball; their product is integrable under the same bound. The line direction sphere is compact with ordinary finite Haar measure and all these estimates are direction independent by actual H3 isotropy. Thus (1) is absolutely convergent uniformly over all low color labels for these estimates, including escaping and coincident clusters and without a retained normal cutoff.

Combining (2),(3) after restoring the ENTIRE integration proves a new genuine dimension-independent low-label local bound on the exact d_a^(5/2) limiting C vector:

    ||V_eff||_{C-tags}
        <= C_gamma min{ d_(r_y)^-1,
                         (d_(r_x)d_(r_z))^(-1/2) }.      (4)

This is a different structural estimate from the previous uniform finite-a two-triangle result d_a^-5/2 R^-5/2 with a fixed-L constant. It is genuinely uniform in ALL low source and target colors, at the cost of a weaker radial decay and restricted to the exact effective limiting local kernel. In particular its constants do not depend on truncating the ranks in W_v or on a family of low Pauli polynomial derivative estimates.

## 4. Uniform explicit longitudinal control of the cofinal effective kernel

The ordinary scaled low-limit full matrix of FixedLowPressureLimit pairs all its actual C-tag vectors on the twelve genuine matched edges. Cauchy on each true matching identity again loses NO central tag-count power from (4). All D/E actual tag choices are kept. For a given longitudinal assignment blend the two legitimate positive upper estimates of (4) with weights 5/12 and 7/12: min(A,B)<=A^(5/12) B^(7/12). Thus each cell has the actual limiting bound

    C d_(r_y)^(-5/12) (d_(r_x)d_(r_z))^(-7/24).

The actual link rank-two vertices y have four incident cells and the eight rank-one/rank-three extremes x,z have six. Including each original true radial face weight d_r exactly once, this yields the radial summand bound

    C product_(six middles) d_r^(-2/3)
      product_(eight extremes) d_r^(-3/4).              (5)

The exponents follow from 4*(5/12)=5/3, 6*(7/24)=7/4. All of them are independent of L. The actual matched high normalization ratio factored out is the same prod_e (2 alpha_e)^-4, fixed for this h family.

Retain arbitrary bounded-exterior cutoff L for the moment as a diagnostic. The true unmatched side inequalities proved in FixedLowPressureLimit give all r vertices within 8L of genuine root r_1. Split r_1<=16L (or fixed constants when L=0) and r_1>16L. In the first case all fourteen radials <=24L, and we may upper bound the constraint sum of (5) by independent sums. Each middle contributes O((1+L)^(1/3)) and each extreme O((1+L)^(1/4)); across 6 and 8 nodes the total is O((1+L)^4), with strictly elementary positive partial-power sums. In the second case all dimensions comparable to 1+r_1 by absolute constants. There are at most C(1+L)^13 possible offsets for the other labels (actual half-integer spacing), and (5) then behaves as (1+r_1)^-10: equivalently the 24 cell factors give power -24 and actual fourteen radial face weights give +14. Summing over root r_1>16L yields another O((1+L)^(13-9))=O((1+L)^4). For a genuine root-tail K>=C(1+L) this second regime gives the uniform estimate

    sum_(actual longitudinal labels) of (5) <= C(1+L)^4,
    sum_(actual root r_1>K) of (5)
                      <= C(1+L)^13 (1+K)^-9.             (6)

These are true uniform radial estimates in the exact limiting kernel, with COMPLETE actual radial assignments, not a convergence conjecture for physical high-spin loops. This directly addresses one possible divergence mechanism of the cofinal limit.

For clarity, a conservative explicit total bound on the finite low-block limit follows. For each allowed color pair, D/E side tag choices are at most C(1+L)^24 across the actual 24 unmatched physical sides. The ordinary low exterior physical normalization is at most C(1+L)^24 (the 24 unmatched faces each contribute sqrt(d_m d_n)). With (6) the limiting scalar matrix entries are bounded by C(1+L)^52 uniformly in all choices. The entire finite ordinary low cap dimension has at most C(1+L)^24 color lists and each list at most C(1+L)^24 exterior shape basis kets (one bounded low-pair rank interval per tetra). Thus the finite cofinal pressure r_L=||Psi_L|| obeys

    r_L <= C (1+L)^100,
    ||Psi_L - Psi_(L, root K)|| <= C (1+L)^109 (1+K)^-9
                      for K>=C(1+L).                    (7)

The second is the ordinary matrix diagnostic truncation error, not a radial projection that defines the limiting model or its powers. The exponents are intentionally conservative; their value lies in explicit dependence and complete control of the actual noncompact/radial sums. They are stronger than retaining unspecified C_L (and dramatically smaller than a crude full expansion of all low magnetic indices). In particular the cofinal kernel has at least a polynomial upper-growth control, not an uncontrolled family of unrelated finite effective pressures. They do not prove uniform boundedness in L. No additional low exterior spin suppression was extracted in (2)-(3); their unit isometries remove low dimension factors from the local norm but do not cancel the physical face counting, color density and remaining true unmatched tag summations.

The concrete remaining task for the cofinal physical pressure is therefore a genuine low-slice-color/shape operator estimate on this geodesic low-network kernel, sufficient to overcome that counting without changing its exactly retained exterior physical normalization. A plausible place to look is angular/collinear localization in its six genuine low crossing carriers and the m=0 line-axis low-pair constraints; neither dimension-free op bounds nor the present radial blend suffice alone. We do not declare a bounded cofinal limit from (7), nor deduce equality with the whole original pressure. Even if that cofinal low norm becomes bounded, actual high matching deviations and growing exterior hierarchy remain separate parts of the full original operator. The normalization lower and cofinal pressure criterion of FixedLowPressureLimit still hold, now with the exact effective kernel and explicit uniform radial controls available to any further actual proof.

## Verification

LowGeodesicPressureKernel.lean verifies the normalized rank-symbol direct-sum isometry and cleared true valence/radial/polynomial dimension accounting in stock Lean. The noncompact line kernel formula uses the actual compact CP1 Fourier limit of the earlier physical high triangle extended by fixed normalized generators and restored as stated; the dimension-free low carrier flattening, Fermi-distance bound and uniform full limiting radial sums are analytic deductions. The frame limits are not used beyond their proved fixed-label domain at finite a. No assumption of a solved global pressure, no intermediate measurement and no alternate model is introduced.