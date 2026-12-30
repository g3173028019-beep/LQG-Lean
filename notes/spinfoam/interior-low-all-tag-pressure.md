[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True nonendpoint all-tag flattening of the cofinal low line kernel

This establishes a joint all-tag local operator estimate for the ACTUAL nonendpoint vertex orientations of the cofinal physical low-geodesic network. It removes the genuine unmatched side shape-tag dimension count there, rather than bounding every scalar independently. It uses the actual zero-magnetic axis symbol (with a stronger three-slot contraction property than mere isometry), exact SU2 side multiplicity row isometries, the genuine weighted line decay of JointLinePairDecay, and the original physical flag ordering. This is a substantial partial all-tag bound, not yet the entire norm estimate: the two endpoint orientations, radial cofactors and the sufficiently sharp joint radial/low color Schur count still require additional control. We state its exact uniform low-color exponents and real physical orientations rather than extrapolate to the whole pressure.

## 1. The actual low-pair symbol is a contraction in EVERY three-slot split

In the high-a limit at any one of the line sites A,B,C, the physical low-pair symbol W(n) maps normalized coupled rank coefficients s to the corresponding rotated total magnetic zero low-pair vectors (previous LowGeodesicPressureKernel). In the exact compact magnetic basis along n its three-slot tensor is

    W_(m,m',s) = delta_(m+m'=0) U_(m,s),

up to the harmless actual dual phases. The allowed m are the common magnetic range of the two low spins, and their number equals the number of physically allowed total ranks s (for this high-pair limiting invariant space, which includes every allowed integer low rank). U is the actual change of orthonormal basis from coupled m_total=0 to the corresponding product magnetic basis. It is unitary. The rotation n relative to fixed axes acts unitarily on the two carrier slots.

The usual W:s→(m,m') map is therefore an isometry. A stronger property is useful here. The flattening from (s,m) to m' is ALSO an op contraction: its rows have disjoint m-support, and each row norm squared is exactly sum_s |U_(-m',s)|²=1. The symmetric flattening from (s,m') to m likewise has orthonormal rows. All three adjoint orientations have the same op norm bound. These facts are exact finite properties of the actual normalized zero-magnetic symbol, independent of how large any fixed low spin/rank is in this limiting kernel. They do not require the symbol to be a product state or a positive coherent probability distribution. This is the significant difference from a generic isometry whose other flattenings could grow with tag dimension. Cleared sparse-row orthogonality and normalization are checked natively.

Thus the C radial-pair symbol may, at any given n, be used as an operator from one outer radial magnetic leg and its actual C tag to the other radial magnetic leg, or vice versa, or as creation/annihilation of its two radial legs, with op norm <=1 in all these orientations. The A and B exterior cap symbols in the ordinary transfer remain respectively its natural tag-to-pair and pair-to-tag maps.

## 2. Actual side-tag multiplicity gives exact row isometries

At either real unmatched side D/E with its genuine normalized SU2 invariant tensor basis I_alpha, choose any ONE of its four physical legs j. Under the actual magnetic dual this identifies I_alpha with the unique normalized intertwiner C_alpha from V_j to the other three actual legs, divided by sqrt(d_j). Distinct orthonormal invariant tags alpha correspond to the distinct spin-j multiplicity isometries; their ranges are orthonormal copies. Therefore the entire row

    [ C_alpha ]_(alpha) :
       tag_space tensor V_j -> tensor(other three true legs)

is an isometry (on the physical admissible tag subspace). In particular the actual joint row of original normalized side tensors has norm 1/sqrt(d_j). Its adjoint or the equivalent transpose/dual orientation has the same norm. This is the same true Clebsch direct-sum multiplicity used in full-macro-area-window-operator-bound.md, now explicitly used in the exact low line limit. No sum over side-tag count is made here. The chosen leg can be any of the four actual labels, and the statement is uniform, including zero and saturated spins.

## 3. Exact nonendpoint interior orientation bound after the genuine line-pair integrations

Each physical flag cell t has three true adjacent side tetra C,D,E and actual external source A and target B. A tag always enters as input and B as output. Orient the three shared internal side-tag legs according to any nonendpoint vertex split with one or two incoming side tags. Define for each of D,E the actual selected exterior slice dimension

    d_D^* = d_(m_D) if D tag is incoming, otherwise d_(n_D),
    d_E^* = d_(m_E) if E tag is incoming, otherwise d_(n_E).

Here m is the true source low spin and n the target low spin. Then the following is a genuine operator norm of the effective five-tag tensor flattened according to THIS split, including arbitrary correlated input tag vectors and arbitrary correlated output tag tests:

    ||V_eff||_(A + incoming sides -> B + outgoing sides)
       <= C_epsilon,gamma (d_D^* d_E^*)^-1/2
              (d_(m_D)d_(m_E)d_(n_D)d_(n_E))^(-1/2+epsilon).    (1)

There is no separate radial side-tag multiplicity factor in (1). We explain the actual wiring and integration to justify this jointly all-tag estimate, rather than infer it from a scalar bound.

At fixed line direction n and low normal pair x,y, restore the two independent actual line integrals as the source-line amplitude map F_m(x,y) from A tag to its two low compact D/E cells, and the adjoint target F_n(x,y)^dagger to B tag. These are EXACTLY the physical integrated two-leg amplitudes of JointLinePairDecay, using the genuine original low-geodesic kernel. That weighted L² theorem already proves, for any unit external A source vector, the norm bound of its F_m output; equivalently the positive operator integral of F_m^dagger F_m on the actual tag space has norm <=C_epsilon (d_(m_D)d_(m_E))^(-1+2epsilon), and similarly for F_n. It remains valid tensored with any spectator input/output side-tag slots because this is a true positive operator inequality, not a single ray estimate. The needed weights are the root spherical factors phi(o,x)phi(o,y), optionally multiplied by the actual H3 coincidence 1+d(x,y)^-1 from the D-E HS transfer. These are precisely the uniform singular-weight bounds already proved (the new small-ball projector R/d argument), so arbitrary low labels and all line integration tails are covered.

The intermediate low tensor network at this fixed x,y connects the two low A outputs to D/E, D/E to the two low B inputs, C to D/E on the radial r_x,r_z slots, and D-E on the genuine shared radial r_y. We use only the original actual low transfer matrices and the two row isometries just stated. The wiring has the following EXACT cases.

* D tag incoming, E tag outgoing (or the reversed case). Regard the D tensor as the normalized op map from (D tag, m_D leg) into (n_D,r_x,r_y). Send its n_D towards B, its r_x through the genuine root radial transfer and C symbol to r_z, and its r_y through the true D-E transfer. Along with m_E arriving from A, these are the three input legs of E; E is the normalized adjoint row map into (E tag,n_E), with n_E then towards B. The C symbol lies on this wire either taking C tag as input or releasing it as output, with norm <=1 in either partial flattening by section 1. This is an actual acyclic operator composition after A's two-leg line source and before B's adjoint line target. The possibly correlated input tags and output tags are handled by ordinary operator products and identity spectators. Its intermediate norm is at most

      C (d_(m_D)d_(n_E))^-1/2 phi(d(o,x)) phi(d(o,y)) phi(d(x,y)),

  using the two single-leg side row op norms and the three actual radial transfer op bounds. The reverse D/E orientation exchanges the choices as stated.

* Both D and E tags incoming (the two incoming internal sides, so C tag outgoing in a nonendpoint cell). A supplies both low m legs. Apply both true rows (D/E tag, corresponding m leg) to produce n_D,n_E,r_x,r_z and the two k=r_y slots. Their genuine k contraction is a Hilbert vector with norm ||T_k(x,y)||HS <=C phi(d(x,y))(1+1/d(x,y)); no additional trace of a putative tag index is used. C symbol consumes the two root-compressed radial outer slots and yields C tag with op<=1. B consumes the two n slots. The corresponding actual intermediate op is therefore at most

      C (d_(m_D)d_(m_E))^-1/2 phi(d(o,x))phi(d(o,y))
                                    phi(d(x,y))(1+1/d(x,y)).

* Both D and E tags outgoing (so C incoming in a nonendpoint cell). The reversed composition uses C symbol as source of the two radial outer slots and the genuine k link as a Hilbert vector, then the two adjoint side rows into (D tag,n_D),(E tag,n_E). A provides its m slots and B consumes the outgoing n slots. The same bound holds with chosen dimensions n_D,n_E.

All radial operators appearing in these three cases are the actual compressed low principal-series transfers, not a compact identity or a scalar truncation. We may drop phi(d(x,y))<=1 in these op bounds, retaining the shared coincidence weight in the same-direction case. Apply ordinary input/output Hilbert Cauchy-Schwarz in the complete normal integral, using each weighted F_m/F_n norm squared estimate with its input or output spectator identities. The compact line direction measure is finite and all constants are direction-uniform. The product of their square-root bounds is exactly the four dimension gains in (1). Thus (1) is a genuine all-tag operator flattening of the effective integrated vertex for each nonendpoint orientation, not an entrywise inequality treated as an operator norm. It avoids the previous unmatched tag counts in these positions independent of all seven low/radial scales.

## 4. True original ordering and how the local gains enter global pressure arithmetic

Order the actual 24 link flags by the inversion count of their four successive coordinate increments. The three original side neighbors correspond to the three adjacent coordinate transpositions: E (rank-two/three side) swaps the first two entries, C (rank-one/three matching side) the middle two, D (rank-one/two) the last two. An incoming side is precisely a descent. Each real side is incoming at exactly ONE of its two true incident cells. The increasing and decreasing permutations are the two and only two endpoint flags (0/3 incoming internal sides); the other 22 have one or two incoming. These exact finite statements are independently verified in InteriorLowAllTagPressure.lean on the actual flag list and actual edge incidences.

For each interior vertex (1) is therefore applicable to the genuine operator tensor contraction ordering of the complete low-limit cap, not a hypothetical favorable split of the physical network. On a true unmatched side connecting two NONENDPOINT cells, the extra selected dimension in (1) is its m spin at one end and its n spin at the other. This is exact actual orientation accounting: side-tag direction is reversed at the neighbor. Along with the four-cross decay on each incidence and the original exterior sqrt(d_m d_n) weight, the resulting factor of this physical edge is

    d_m^(-1+2epsilon) d_n^(-1+2epsilon),

with no independent unmatched side tag count there. This is stronger than using the separate fixed-side-tag scalar bound and then absolutely summing all side tags. It is a new genuine dimensional input to the pressure norm problem. The endpoints and the radial dimensions still need their true complete weighted estimates: at uniform joint large low/radial scale (1) alone gives local exponent three, and even a hypothetical uniform use of that exponent at all24 cells without side shape count would yield 72 against the conservative physical radial/color count and weights 76. This arithmetic is NOT an obstruction or pressure lower, but it shows exactly why the new estimate alone cannot be promoted to an all-scale norm upper. One must still gain actual radial/shape/angle or true color-count correlation in the remaining joint sector; the two genuine endpoint tensor orientations need their own treatment as well. The earlier fixed-input dense operator column result and radial-budget compact estimates remain valid and do not imply the required uniform incoming control.

For an endpoint with all three side tags output (and conversely input), one can choose the actual D/E pair recouplings across their two input magnetic slots and remaining two slots plus tag; the direct stack norm is bounded by 1/sqrt(d_smin) with s_min the smallest allowed pair-coupling rank. This follows from the true orthogonal rank-singlet matrices of the two pairs, just as in the prior original root-tag flattening proofs, and can exploit actual large pair spin differences. We do not yet use it as an all-scale completed endpoint estimate: the min rank can be zero at resonance and the actual whole radial norm comparison must account for it. Likewise (1) by itself discards radial dimension decay, so cannot replace the complementary limiting radial estimates in the entire cofinal pressure argument. This precise operator-level partial result distinguishes the newly removed true joint unmatched-tag count on the 22 actual interior sites from the still unresolved joint pressure gap.

## Verification

InteriorLowAllTagPressure.lean checks the exact 24-cell order with two endpoints and genuine opposite internal side orientations, and the sparse low symbol row norm/orthogonality for the third-slot flattenings. The complete operator factorization in the three actual nonendpoint cases and weighted-line integration use the previous true low-geodesic and joint line pair bounds, with normalized compact multiplicity isometries. No substitute dynamics, extra projector, numerical pressure fit or claim that the entire original rho has been determined is made.