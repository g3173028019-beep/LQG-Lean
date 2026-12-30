[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Full mixed-scale EPRL cofinal operator is compact, before the finite-matching-spin interchange

**Claim and scope.** For the previously derived *actual* limiting low-geodesic kernel in its fixed matching-spin scaling sector, the complete operator sum over all fourteen radial colour bins and both sets of 24 external colour bins converges absolutely **in operator norm at the bin level**, with all genuine shape indices intact. Its cofinal pressure p_* is finite, and the operator on the whole previously defined low Hilbert space is compact. This closes the mixed-hierarchy gap left by the one-sided and comparable estimates. It is not yet an upper bound on the unrestricted original finite-matching-spin transfer: the local limiting kernel was derived first at fixed low labels, and other growing-label configurations of the original high-spin operator have not been uniformly dominated.

The physical gain is from jointly retaining the two axial line correlations and both complementary compact pair-rank channels. We route the real tags by parity, then average the actual Gauss radial strips and all magnetic-line resonances together. We give all details because an independent multiplication of the old fixed-tag and all-tag inequalities, or a shell estimate uniform at fixed radial assignment followed by a naive radial count, would not prove this statement.

## 1. Both genuine pair-rank suppressions on every unmatched side

Each physical flag (a,c,b) of a singleton, a rank-two subset and a triple corresponds to the ordering of the four singleton differences. Crossing any shared side permutes two adjacent positions, reversing parity. Orient ALL side tags from the twelve even flags to the twelve odd flags. This two-layer construction is acyclic. A pointwise product bound on the norm of the 24 individual full shape maps therefore bounds the fixed-colour block, even on entangled exterior tag vectors. At each shared side the two local recoupling bases may differ: the actual gluing is a unitary between the two normalized side bases and costs one in operator norm.

In the routing of AllTagRadialExteriorTail an even C-pair sink has the shared D–E Hilbert transfer as a source; an odd C-pair source has the opposite HS sink. Each unchanged true unmatched side e connects its middle radial c to an extreme radial u (either singleton a or triple b). The shared DE radial is c at both cells, and the outer radial is u. Thus the two true normalized stack norms on e have complementary physical bounds

    g_1 ≤ [1+max(|x_e−r_u|, |y_e−r_c|)]^(-1/2),
    g_2 ≤ [1+max(|x_e−r_c|, |y_e−r_u|)]^(-1/2)

up to interchanging the names of the two incident flags. Here and henceforth r,x,y denote **dimensions** 2j+1; the shift is exactly the one in the original pair rank gap 1+2 max |j_i−j_k|. They imply

    g_1 g_2 ≤ ∏_{z=x_e,y_e} ∏_{v=u,c} <z−r_v>^(-1/4),
    with <t>=1+|t|.                                      (1)

There is no unspecified mixing of fixed and varying tags here. The true C–D,C–E wires are in their original spherical norm, the shared DE transfer has the true HS spherical-coincidence bound, so the weighted actual A/B line operator bounds of AxialPairComparablePressure apply before and after this intermediate network, respectively, including arbitrary side spectator tags. They contribute one gap per flag in each exterior slice and the established four-cross normalization. The resulting scalar block majorant at fixed radial list is consequently separable. In sight of the true sqrt(x_e y_e) slice weights, define

    U_r(z)=∏_e z_e^(-1/2+η)
            ∏_{e,v∈e}<z_e−r_v>^(-1/4)
            ∏_flags t <z_D(t)−z_E(t)>^(-1/4).            (2)

The actual block op norm is at most C_η U_r(x)U_r(y); η>0 arbitrarily small. Invalid physical tag/colour lists contribute zero. The norm of a matrix of Hilbert blocks is bounded by the norm of its scalar matrix of block op norms; the separable scalar upper has norm ||U_r(source)||₂ ||U_r(target)||₂. This is not the Hilbert–Schmidt norm of the full shape operator, and introduces no shape cardinality.

## 2. Simultaneous dyadic averaging, including actual radial bands

Write K_v, M_e, N_e for positive dyadic scales of the physical radial dimensions, source and target, respectively, and B_e=max(M_e,N_e). Each coordinate ranges over its independent full integer interval [A,2A); discarding admissibility is only done for an upper. Two necessary facts are kept:

* Whenever the bin block is nonzero, at each physical side e=uv the largest of K_u,K_v,M_e,N_e is at most six times the second largest; the largest doubled spin in an invariant cannot exceed the sum of the other three.
* Fixing source/target bins, every contributing radial assignment satisfies |r_u−r_v|≤x_e+y_e−2≤4B_e from the true Gauss coupling. Let J_B(r) be the indicator of all these (enlarged) bands.

Set Q=max of all 62 bin scales. On either exterior slice T=M or N, let W(r,z) be the product of the last two gap products in (2) **squared** (every incidence or angular edge exponent 1/2). Normalizing independent counting to probabilities on the bins, the factors z_e^(-1/2) in (2) pay their exact square root bin counts. Sum the genuine signed radial operators by the triangle inequality and Cauchy in the actual radial list with its positive physical weight ≤2^14 ∏K_v. This gives for the norm of the entire selected 62-coordinate box

    ≤ C_η (∏K_v²) (∏_e(M_e N_e)^η)
       ∏_{T=M,N} [ E_{r,z∈T} J_B(r) W(r,z) ]^(1/2).   (3)

The expectation is over the same radial bins in both factors but independently written after Cauchy; their band constraints are still present in BOTH. There is no unproved radial independence inside these expectations.

On a single slice the comparison graph has 38 variables: 14 original r_v and one z_e per original unmatched side. Its 48 incidence edges are r_u—z_e—r_v, and its 24 angular edges are z_D(t)—z_E(t). An incidence or angular edge contributes <difference>^(-1/2). If R_e=max(K_u,K_v)≥16B_e, a nonempty band forces the two radial scales comparable (within factor four), and BOTH incidence edges from z_e to its large radial endpoints are pointwise O(max(T_e,K_v)^(-1/2)), for T=M or N. Remove them, retaining their powers, and insert the SINGLE band edge between r_u and r_v, with kernel 1_{|r_u−r_v|≤4B_e}. The same eligible edges are shortcut in both slices. Other bands may safely be dropped. If an eligible band's radial bins are not comparable the original box is simply zero.

**Two genuine forests, stable under every subset of shortcuts.** First colour the original unmatched graph edges using the three middles {01,12,23} on the four singleton indices, a Hamiltonian path in K4. In colour A take the lower singleton–middle edges at these three middles and the upper middle–triple edges at the remaining three; all other edges are colour B. Both are forests: each has 14 vertices, two connected components and twelve edges (two subdivided paths), kernel-checked on the real subsets. Assign both arms r_u—z_e—r_v to the colour of e, except that a shortcut instead leaves the direct original edge r_u—r_v in the same colour, with z_e detached. Subdivision or the direct original edge never creates a cycle.

At each middle, its four axial links on z_e form a square alternating between the two forest colours. Orient its square cyclically; assign each angular link to its tail's forest colour. Its head has the opposite primary colour, hence is an isolated vertex of this forest before adding angular links and receives exactly ONE angular link there. The head's outgoing link belongs to the other forest. Thus these links add only foreign leaves in either forest. A shortcut that detached a primary z_e cannot spoil this property. The exact 24 angular links, directed cycle incidence and foreign-colour leaf condition are checked natively. Remaining scale-separated non-band edges may also be removed at their pointwise decay cost without affecting acyclicity.

Apply Cauchy to the two forest products on the independent bin variables. In each forest separately a remaining squared ordinary kernel has exponent 1: integrating a leaf in a bin of scale S against a fixed neighbour costs ≤C log(2+Q)/S by the translated harmonic sum. Its neighbour is at a comparable scale; when the two bin scales differ by ≥4 the pointwise bound was already used instead. The squared band indicator equals itself and its leaf cost is ≤C B_e/R_e. Integrate leaves until one uncharged root remains per connected component. A detached variable costs 1. Taking the two square roots therefore gives the **simultaneous** full expectation bound

    E J_B W ≤ C log(2+Q)^C
      ∏_{e,v∈e} max(T_e,K_v)^(-1/2)
      ∏_flags max(T_D,T_E)^(-1/2)
      ∏_e min(1,B_e/R_e)^(1/2).                          (4)

For R_e<16B_e inserting the last factor costs at most a fixed constant. All radial singularities, exact colour resonances and repeated incidence of a shared colour are allowed. In particular no part of the proof replaces a resonant endpoint gap by its typical value pointwise. Combining (3),(4) gives an exponent 1/4 per ordinary edge **per slice**, and a total 1/2 per true radial-band ratio across both slices.

## 3. Strict decay on every unbounded hierarchy

Write each box scale as 2^s. The logarithm of every max in (3),(4) is the sum over integer thresholds l=1,...,log2 Q of the indicator that either endpoint's scale is active (≥2^l). The band improvement contributes 1/2 when at least one radial is active on e and neither exterior colour is. Factors from logs and arbitrarily small η are kept to the end. There can be a threshold where just the largest of the four side scales is active, but the largest/second ratio ≤6 implies at most three such thresholds at each nonzero side. Across all 24 sides omit their union (≤72 thresholds); the true exponent on each of these is bounded by an absolute constant, so omission costs only a fixed factor independent of all labels.

At a remaining threshold put i=number of active radial endpoints on a particular side (0,1,2) and k=number of active source/target colours on it (0,1,2). There are no singly active sides: i+k≠1. The incidence gain in quarter-power units on this edge is i(2−k)+2k, counting all four genuine radial/exterior incidences. Globally the true angular gain is at least another k quarter-power units per side: on each slice the maximum active indicator in a flag is at least the mean of its two indicators and each side belongs to exactly two flags. The band improvement adds two such units if i>0 and k=0. In total the available credit in fourths is at least

    c4(i,k)=i(2−k)+2k+k+2·1_{i>0,k=0}.                  (5)

The following exact allocation holds for every allowed case, verified by four-bit enumeration: this credit is at least 20/28 for the extreme radial endpoint if active plus 15/28 for the middle radial endpoint if active (namely 7 c4≥20 I_ext+15 I_mid). To see the tightest mixed case by hand, i=k=1 has 3/4 from the two complementary incidence stacks and 1/4 from the true line gaps, enough for either endpoint. For i=2,k=0 the real Gauss strip matters: 1 from the incidence stacks and another 1/2 from the band, enough for both. When i=2,k=1 we have precisely 5/4, the sum of both endpoint credits.

The actual graph has degree three at each of its eight extremes and degree four at each of its six middles (CofinalPhysicalColumns). Each active radial thereby receives 60/28 in decay, paying its 56/28 contribution from weight and summation in ∏K_v² and leaving **1/7**. If no radial is active there must still be an active exterior somewhere at this threshold; at that side k=2, yielding 3/2 in decay with zero radial cost. Thus each nonempty good threshold gives at least 1/7 decay. This argument applies to every hierarchy of all 62 scales, not just equal exponents or a finite selection of cones.

The absolutely summed shell at max dimension Q has at most (1+log2 Q)^62 dyadic boxes. The harmonic logarithms in (4) and ∏(M_eN_e)^η≤Q^(48η) may be absorbed using arbitrarily small η. Consequently the sum of the operator norms of all boxes with max scale at least Q≥2 satisfies, for every δ>0,

    ∑_{max bin scale ≥Q} ||Psi_box|| ≤ C_δ Q^(-1/7+δ).  (6)

For convergence use 0<δ<1/7. This is an operator-norm sum of physical dyadic blocks (not a claim that the sum of every scalar entry or every single-radius norm over every ungrouped label converges). Each finite box is a finite-rank operator on the previous low Hilbert space. For fixed matrix entries this dyadic construction agrees with the previously restored genuine radial sum; density hence identifies the norm limit with a compact bounded extension T of the actual cofinal kernel. It follows that

    p_* = sup_L ||M_L|| = ||T|| < ∞,

and the earlier strict finite nonbivalent lower makes it nonzero. The bounded symmetric closure is self-adjoint; the physical closed norm form has bounded generator T†T. Genuine finite-bin low-colour/radial truncations converge in norm with (6), up to the harmless dyadic boundary factor. Arbitrary partial exterior bins are restrictions of the same bound; truncating a radial bin to any subset only decreases the positive operator majorants used here. This is much stronger than prior strong convergence on each fixed incoming vector.

**What remains:** the original scaled finite-matching pressure still only satisfies the prior liminf lower ≥p_*. Nothing here supplies a uniform finite-matching approximation for growing low labels, excludes new matching deviations, proves a whole-pressure coefficient J^48 rho_J → p_*, or identifies the geometry of an original dominant eigenstate. Also no explicit numerical value for p_* is claimed. These are not limitations of the just-completed cofinal boundedness result; they are distinct subsequent steps in the original problem.

## Verification scope

CofinalMixedForestPressure.lean checks bipartite routing on the true flag complex, both actual primary forests and their 24 angular leaves, the exhaustive edge-credit allocation and exact strict dyadic margin. The external-carrier and compact-symbol formulas are the prior EPRL constructions. The Hölder/forest integration, dyadic summation and functional-analytic conclusion are the explicit analytical argument above; they are not represented as machine-checked infinite-dimensional theorems.
