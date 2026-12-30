[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Uniform cofinal low-colored norm at every genuine radial budget

This advances the exact effective low geodesic kernel from LowGeodesicPressureKernel toward its cofinal norm question. Holding ANY finite physical budget K on all its original fourteen longitudinal spins (only as a diagnostic partial sum of the genuine a→∞ kernel), we prove that the ENTIRE unbounded remaining low slice-color/tag matrix has a bounded compact operator extension, uniformly as the exterior low-color cutoff L→∞. This uses new decay of the two low cross-spin pairs per flag, in the actual line-kernel operator norm between the source/target tag spaces, with no exterior tag-count loss. Together with the previous uniform-in-L local radial estimate it distinguishes both individually controlled scaling limits from the unresolved JOINT growth. We do not infer finiteness of the original cofinal pressure from these two individually controlled limits.

## 1. Exact cofinal line kernel and actual crossed-side high-pair integration

Use the exact d_a^(5/2) scaled local kernel derived in LowGeodesicPressureKernel: fix actual root C at o, choose oriented root geodesic ell_n, place the true A and B low pair states W_A(n), W_B(n) at its points ell_n(t), ell_n(s), and the true C radial pair W_C(n) at o. They are maps from physical corresponding invariant rank coefficient spaces into the respective two low carrier spaces, and are ISOMETRIES for every n. D,E retain the genuine normalized invariant of four actual spins, with true normals x,y wholly unbounded. Here take all three physical longitudinal labels r_x,r_y,r_z<=K, while both pairs of low cross labels m_D,n_D and m_E,n_E may be arbitrarily large finite half-integers. We work in the exact limiting kernel (proved for each fixed color list), not in an unproved finite-a uniform approximation.

Factor the three true radial wedges C-D,C-E,D-E by their actual unitary ray realization as inner products of normalized minimal-K wavefunction vectors on CP1. This is their COMPLETELY integrated existing physical wedge, not a vacuum substitution. For any spin j, its magnetic vector of wavefunctions at normal x and ideal ray omega has Euclidean norm sqrt(d_j) p_omega(x) (the compact-type addition theorem, plus the modulus of the principal-series norm cocycle). Each of these ray factors is thus bounded by sqrt of the corresponding true spin dimension times the positive square root Poisson density. The actual finite compact dual conventions do not affect these exact modulus bounds. At C the W_C(n) contraction with its two ray vectors has modulus <=sqrt(d_(r_x)d_(r_z)), since p_omega(o)=1. At D the two radial ray factors contract the corresponding two radial legs of its normalized true invariant, leaving a rectangular matrix between its remaining true cross pair (m_D,n_D). If u is any unit vector on either of those two cross legs, and M_mu are the rectangular tensor components with the radial indices collected as mu, the exact one-leg marginal gives

    sum_mu ||M_mu u||² = 1/d_(chosen leg).

Hence Cauchy applied to contracting their radial ray component vector bounds the remaining rectangular matrix op norm by the norm of that component vector divided by sqrt(d_(chosen leg)). We can choose the larger of the two dimensions for this denominator, since the true one-leg marginal applies on either leg and op norms are invariant under adjoint. Define b_D=sqrt(d_(m_D)d_(n_D)). The normalization is thus <=b_D^-1/2 times sqrt(d_(r_x)d_(r_y)) p_(omega_x)(x) p_(omega_y)(x). This extracts a normalized high-pair insertion of op norm <=1. At E the same argument uses b_E=sqrt(d_(m_E)d_(n_E)), with corresponding radial factors. This contraction does not expand the potentially large exterior low pair magnetic indices: the TRUE normalized invariant controls its rectangular operator norm. The product of the three radial dimension prefactors at C,D,E is d_(r_x)d_(r_y)d_(r_z).

With the independent ideal-ray variables for those three radius wedges, integrate D and E normals separately. Partition each into the true positive fixed-radius cells i used in the previous estimates. At cell i on the D side, with scalar bounded radial ray weight/partition and bounded normalized rectangular insertion, its genuine integrated operator between the two cross carriers is of the form N_i=R_i^(m_D) C_i (R_i^(n_D))^dagger, exactly as in FixedLowPressureLimit; C_i is a multiplication operator of op norm <=1. Let M_i be a positive bound of the product of the two ray factors at the cell center. On the actual geodesic line endpoints the effective low pair matrix is E_(ell(t))^(m_D dagger) N_i E_(ell(s))^(n_D), with the extracted physical b_D^-1/2 normalization still to be included. Each true compressed factor satisfies two bounds valid for every spin j:

    ||E_(ell(t))^(j dagger) R_i^j||op
       <= C sqrt(M_i/d_j),
    ||E_(ell(t))^(j dagger) R_i^j||op
       <= ||E_(ell(t))^(j dagger) R_i^j||HS
       <= C sqrt(M_i) phi(d(ell(t),i)).

The first is the genuine centered-cell projector norm, the second the actual physical integrated HS bound for that normal pair, uniformly with its local integrable coincidence. Interpolate the minimum of these two true inequalities with a fixed 0<epsilon<1/2. The product of the two endpoint factors and normalized insertion at D, with the real tensor normalization, is bounded by

    C M_i b_D^(-3/2+epsilon)
          phi(d(ell(t),i))^epsilon
          phi(d(ell(s),i))^epsilon.                    (1)

This uses d_m^[-(1-epsilon)/2] d_n^[-(1-epsilon)/2] from the endpoint factors and b_D^-1/2 already extracted. It applies without assuming m,n comparable, including zeros. The identical estimate holds on E with b_E and its cell j. Crucially the actual A/B line pair embeddings are unit isometries W_A,W_B. For fixed C,D,E tags, the remaining bilinear expression in the entire A and B original compact shape spaces is W_A^dagger times the tensor product of these two effective rectangular side matrices times W_B. Its OPERATOR NORM between the actual whole cap-tag spaces is bounded by their product. There is no dimension factor from choosing a tag basis or summing arbitrary A/B superpositions.

Restore the three actual radial ray integrals now in the positive bound. Their p_omega factors at the cells and root yield exactly phi(o,i) phi(o,j) phi(i,j). The entire actual local limiting tag-to-tag operator for fixed C,D,E tags is therefore bounded by d_(r_x)d_(r_y)d_(r_z) (b_D b_E)^(-3/2+epsilon) times a geometric line/normal integral with these three phi factors and the four true line-to-cell phi^epsilon factors in (1). We now show this integral finite for EVERY fixed positive epsilon, not just large enough epsilon to discard the D-E connecting weight. This is needed for the genuine dimensional gain.

## 2. Small-exponent geodesic normal integrability with two-variable angular coincidence

Use actual H3 Fermi coordinates (p,u,varphi) about the root geodesic ell_n, with p transverse distance and u footpoint arclength. As proved in LowGeodesicPressureKernel, with the actual phi envelope,

    ∫dt phi(d(ell(t),x))^epsilon phi(d(ell(t),y))^epsilon
     <= C_epsilon poly(1+p_x+p_y+|u_x-u_y|)
                       exp[-epsilon(p_x+p_y+|u_x-u_y|)].

The same convolution proof holds for every positive epsilon. Squaring for t,s and multiplying by the two genuine root spherical factors, each bounded by polynomial times exp[-p-|u|], leaves after multiplying Fermi volume growth <=e^(2p) the exponential factor exp[(1-2epsilon)(p_x+p_y)-|u_x|-|u_y|], times harmless polynomials. The remaining physical D-E spherical edge is indispensable; dropping it would indeed require epsilon>1/2. We retain it and exploit the actual relative angular and footpoint variables jointly.

The exact Fermi relative distance identity gives

    cosh d(x,y) =
       cosh(p_x-p_y)
       + cosh p_x cosh p_y (cosh Delta_u-1)
       + sinh p_x sinh p_y (1-cos Delta_varphi),

where Delta_u=u_x-u_y and Delta_varphi is the principal angular difference in [-pi,pi]. If p_x,p_y>=1, put P=p_x+p_y. The formula bounds cosh d below by c e^P [cosh Delta_u-1+1-cos Delta_varphi]. On |Delta_u|<=1 the bracket is at least c'(Delta_u²+Delta_varphi²). Since exp(-d)<=1 and <=1/cosh d, it follows that

    exp[-d(x,y)] <= C min(1, e^-P/(Delta_u²+Delta_varphi²)).

Its integral over |Delta_u|<=1 and angles [-pi,pi] is <=C(1+P)e^-P, by the ordinary two-dimensional polar-area integral split at radius e^(-P/2). This is why the two available relative variables matter: integrating only the angle would lose half of the needed exponential. On |Delta_u|>1 the exact cosh lower instead gives <=C e^-P e^(-|Delta_u|), also summable. The prefactor 1+d in phi is bounded by a fixed polynomial of P+|Delta_u| using the true path via the line. The integration over the common u coordinate is harmless: for fixed Delta_u, the polynomially weighted integral of exp[-|u_x|-|u_y|] du_x is at most a polynomial in |Delta_u| times exp(-|Delta_u|). The angular overall rotation is finite. Thus the remaining relative D-E average supplies the full extra e^-P factor up to polynomials, leaving exp(-2epsilon P) entirely integrable. If either p_x or p_y<=1, then d(x,y)>=|p_x-p_y| by the distance-to-line Lipschitz property, giving the same required decay of the other transverse variable; bounded p contributes finite measure, and the root footpoint factors are already integrable. All polynomial factors have fixed finite degrees and the constants may depend on epsilon. This proves the claimed full normal integral for any epsilon>0, including escaping clusters with x,y together far from the line. Actual fixed-radius net cell centers can be restored to these integral bounds by ordinary phi comparability and bounded overlap; no imposed normal truncation appears.

Consequently the actual limiting local tensor, as an operator from the entire original low A tag space to the low B tag space for EACH fixed C,D,E side tag choice, satisfies the uniform low-color decay estimate

    ||V_eff||_(A->B)
        <= C_epsilon,gamma d_(r_x)d_(r_y)d_(r_z)
                  (b_D b_E)^(-3/2+epsilon).              (2)

This is distinct from the previous dimension-free radial lower-scale flattening (which was a whole C vector estimate but no low crossing decay). Here all exterior low shapes enter by actual isometries, so no extra source/output tag dimensions appear in (2). The price of the stronger crossing decay is the displayed genuine radial dimension factor. We have not combined (2) with the previous local radial estimate at a strength sufficient to control the full cofinal BOTH-variable sum.

## 3. Uniform exterior-color operator norm and actual compactness at fixed physical radial budget

Define a partial sum Psi^[K] of the actual limiting kernel of FixedLowPressureLimit by retaining genuine radial spins ALL <=K. This is a diagnostic finite radial budget in the already obtained limiting kernel, not an inserted intermediate projection or a new physical model; we do not need a CP assertion for this radial partial sum. Its matrix coefficients on every fixed finite low exterior color block are the corresponding actual terms of the limit. We now show it defines a bounded compact operator on the entire cofinal low-color Hilbert direct sum, with all genuine low external tags included and no exterior upper bound.

For each genuine input/output low color list, and fixed radial assignment and all actual side tags, the tensor product over the original 24 vertex maps in (2) is an ordinary actual operator between the two full exterior shape tensor spaces. Its op norm is bounded by the product of (2), so exterior shape dimensions are not counted. Every actual unmatched side is incident to two actual tetra, and its common dimension b_e=sqrt(d_(m_e)d_(n_e)) therefore enters with b_e^(-3+2epsilon). The genuine physical unmatched slice face weight is exactly b_e. The matched high ratio prefactor is fixed as before. Thus the final low color-pair decay of this product is prod_(24 unmatched sides) b_e^(-2+2epsilon).

All actual side compact tag spaces, including C, are now bounded in dimension by C(1+K), because their genuine small radial pair obeys that rank bound, irrespective of arbitrarily high cross labels. Sum the true 36 side tag identities with that crude finite count. There are <=C(1+K)^14 true radial lists and their true face weights give <=C(1+K)^14. The radial dimensional factor of (2) costs at most C(1+K)^72 over 24 cells, three such factors per cell. Hence every limiting full exterior-color block has the uniform operator bound

    ||Psi^[K]_(n,m)||op <= C_epsilon (1+K)^136
                             prod_(unmatched e) b_e^(-2+2epsilon).     (3)

Every genuine unmatched four-leg side also forces |m_e-n_e|<=r_x+r_z<=2K, independent of the high pair area sizes. Thus for each actual input low color, the number of POSSIBLE output colors is <=C(1+K)^24 (and vice versa), with no exterior upper bound. Summing (3) in either block-row or block-column gives bounded Schur norm

    ||Psi^[K]|| <= C_epsilon (1+K)^160.                 (4)

This uses the actual direct sum of shape Hilbert spaces, not a scalar count of all exterior tags. All cases of inadmissibility only reduce the true count. The bound applies to every finite exterior compression uniformly, hence yields the bounded unique extension of this actual radial-budget kernel on the full cofinal low-color space.

Moreover if a color block pair has an input OR output low label >L with L>=4K+1, the same actual side polygon inequality forces the two labels on that very side to exceed L/2. Its b_e is thus >=c L. The corresponding factor of (3) gives at least L^(-2+2epsilon) relative to the uniform crude row bound; all other factors <=1. Each row/column still has the fixed K-dependent number of allowed color neighbors. Consequently the actual exterior cutoff diagnostic has the uniform norm tail

    ||Psi^[K] - P_L Psi^[K] P_L||
        <= C_epsilon (1+K)^160 L^(-2+2epsilon),  L>=4K+1.            (5)

The retained low exterior projection P_L has finite physical dimension, so (5) proves compactness of this actual cofinal radial-budget kernel. This is strict uniform-in-exterior-L control, at every fixed K. It is not a proof of compactness or boundedness of the full unbounded-radial low kernel.

## 4. Exact remaining joint scale issue

The previous actual dimension-free radial estimate, after full noncompact restoration of the effective kernel, already gave at fixed L the genuine root-longitudinal tail ≤C L^109 K^-9 in matrix norm for K>=CL, with fixed sharp orientation/shape graph and no arbitrary exterior tag suppression assumption. An all-vertices cutoff is equivalent up to O(L) shift of the root cutoff by the real unmatched connectivity. The new theorem instead gives genuine exterior cofinality at fixed radial budget, with explicit (5). Thus BOTH individual directions of the limiting original low matrix are now rigorously controlled, with no unknown fixed-L constants in one regime and no low shape extrapolation in the other. The exact unresolved possibility is their simultaneous growth.

Indeed these two conservative norm tails cannot simply be combined to claim a bounded cofinal pressure: using L~M^p and K~M^q would require 109p<9q from the radial tail and 160q<(2-2epsilon)p from the exterior tail, which are incompatible for p>0 (already with 2 in place of 2-2epsilon). The native cleared arithmetic checks this explicitly. This is NOT a no-go for the cofinal kernel: it states only that these two proven partial estimates are insufficient to exchange both cutoffs. A joint sharper low/radial integration estimate must exploit the actual correlations of the high-spin cross-pair color weights, finite Gauss side constraints and side tag normalization when all these spins scale together. The needed additional result cannot be supplied by separately controlling large radial with all low labels fixed, or large low labels with all radial labels fixed.

In particular the common geodesic effective representation now gives a clear physical analytic target, with actual all-tag operator decay on each low high-pair wedge and normalized light radial frame. The previously established true cofinal lower liminf J^48 rho_J>=sup_L r_L remains valid. The new result supplies rigorously controlled compact approximations in the radial-budget order, but we have still not shown the full cofinal scaling operator uniform in both budgets, or its equality with the true unrestricted original pressure including arbitrary matching deviations and exterior scale regimes. No physical suppression or impossibility of macroscopic geometry is inferred from these incomplete uniform estimates.

## Verification

FixedRadialCofinalPressure.lean proves the exact side color-band implications, omitted-block large-color relation and conservative true exponent/count ledgers including the incompatibility of simply combining the two available tails. The actual local two-variable Fermi integral, complete radial CP1 separation and high-pair compressed operator bound, all exterior tag op reasoning and Schur compact extension are analytical, applied to the genuine original limiting kernel established in the prior proof. No additional model, full build, optimizer certificate or unverified global pressure claim is used.