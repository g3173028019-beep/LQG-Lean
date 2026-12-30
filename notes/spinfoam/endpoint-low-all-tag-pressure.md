[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual all-tag endpoint flattenings of the cofinal low-pressure network

InteriorLowAllTagPressure proved the true all-tag local operator norm for the 22 nonendpoint flag orientations. The two endpoints require different side-tag recouplings: one has all internal side tags outgoing, the other all incoming. We now close both genuine endpoint local flattenings by a two-pair compact rank stack, with exact pair-difference gains. Thus an all-tag local operator bound is available at all 24 actual vertices, without a dimension factor for summing a side tag. This is a local/global tensor-network ingredient, not yet the missing joint radial/low-color pressure upper.

## 1. The physical pair-rank stack, normalized across a whole variable side tag

Let a genuine normalized four-leg invariant at a physical unmatched side have two specified magnetic legs with labels a,b on one side of a partition and two with labels c,d on the other. Its full physical normalized invariant basis is indexed by the common allowed intermediate pair spin s. For each s let C_(a,b;s),C_(c,d;s) be the true compact pair CG isometric injections of V_s into their two carrier tensor products. The actual normalized singlet across the two pairs is

    I_s = (C_(a,b;s) tensor C_(c,d;s)) epsilon_s / sqrt(d_s)

in the appropriate real invariant dual convention. It is read as a linear map from the first pair magnetic slots to the second pair with the true compact dual. If the physical tag s is itself kept as an output, the complete stack

    M : V_a tensor V_b -> (V_c tensor V_d) tensor H_tag

has, on its s block, the map C_(c,d;s) epsilon_s C_(a,b;s)^dagger/sqrt(d_s) and the normalized tag ket |s>. The pair ranges for different s are orthogonal and the tag slots are orthogonal as well. Thus the entire stacked op norm is exactly max_(admissible s) d_s^-1/2, not its Hilbert–Schmidt norm multiplied by a fresh tag dimension. The adjoint orientation (tag input) has the same bound. If the invariant space is zero that actual side configuration contributes nothing.

The true compact triangle intervals imply s>=max(|a-b|,|c-d|), hence

    ||M||op <= [1+2 max(|a-b|,|c-d|)]^-1/2.              (1)

All labels here are in the ordinary physical half-integer spin units. The normalized orthogonal-pair stack inequality is proved natively; the doubled-spin cleared gap exactly yields this dimension bound. Note that the gain allows s_min=0 at genuine pair resonance; no fictitious nonzero gap is imposed.

## 2. The initial actual flag endpoint: all internal side tags OUT

At the initial vertex of the ordinary flag inversion ordering all side tags C,D,E are outputs; A cap tag is input and B cap tag output. The actual limiting line kernel uses A and B pair line amplitudes F_m and F_n, with the same true root geodesic, and C low radial symbol at the fixed root. Treat the genuine shared D-E radial transfer T_(r_y)(x,y) as an input Hilbert tensor on its two compact magnetic slots (with the physical dual), of norm <=C phi(d(x,y))(1+1/d(x,y)). At D the input magnetic pair is (m_D,r_y) (one supplied by A's line amplitude, the other by this k tensor). Its outputs are (n_D,r_x,actual D tag). This is exactly the stack of section 1 for

    (a,b;c,d)=(m_D,r_y;n_D,r_x).

At E the analogous input pair is (m_E,r_y) and output pair (n_E,r_z). The true n_D,n_E slots go to the adjoint target line amplitude B. The true r_x,r_z outputs after their actual root compressions go to the C symbol in its pair-to-tag orientation, an op contraction by the previously established symbol isometry. This is an acyclic tensor contraction with the shared k transfer as an input Hilbert tensor. All three outgoing side-tag spaces are actual external output slots of this local map, with no separate cardinality factor.

Define

    delta_D^out = max(|m_D-r_y|, |n_D-r_x|),
    delta_E^out = max(|m_E-r_y|, |n_E-r_z|).

The op norm of the intermediate network at fixed actual normals is at most

    C phi(d(o,x)) phi(d(o,y)) phi(d(x,y))(1+1/d(x,y))
        [(1+2delta_D^out)(1+2delta_E^out)]^-1/2.

The radial root transfers contribute their real op spherical weights; the shared DE transfer is in its Hilbert tensor norm, whose true coincidence singularity is retained. The actual source and target integrated line maps each obey the weighted L² positive-operator inequality of JointLinePairDecay including the DE inverse-distance weight. Use the same full bilinear Cauchy-Schwarz with spectator tag slots as in the nonendpoint proof. No input to a line map is made artificially normal dependent: A is at the start and B at the target of this DAG. The true initial endpoint operator bound is therefore

    ||V_eff||_(A -> B,C,D,E)
      <= C_epsilon [(1+2delta_D^out)(1+2delta_E^out)]^-1/2
                   (d_(m_D)d_(m_E)d_(n_D)d_(n_E))^(-1/2+epsilon).

This is an actual all-tag op bound over arbitrary output side-tag superpositions. It includes all genuine effective local normal integrations, not just a coherently tested tag tuple.

## 3. The terminal actual flag endpoint: all internal side tags IN

At the terminal flag all C,D,E tags are inputs together with A. C's genuine symbol now generates the root r_x,r_z magnetic pair. At D the two magnetic input slots accompanying its tag are (m_D,r_x), so the output magnetic slots are (n_D,r_y). Use the adjoint two-pair stack of section 1 with those pair labels. At E similarly (m_E,r_z) input and (n_E,r_y) output. The two outgoing r_y slots contract against their actual DE Hilbert tensor; n_D,n_E go to B's line amplitude. This is again the real acyclic transfer, now with the k tensor as the final contraction. Define

    delta_D^in = max(|m_D-r_x|, |n_D-r_y|),
    delta_E^in = max(|m_E-r_z|, |n_E-r_y|).

The same genuine weighted-line and intermediate radial op/HS norms give exactly

    ||V_eff||_(A,C,D,E -> B)
      <= C_epsilon [(1+2delta_D^in)(1+2delta_E^in)]^-1/2
                   (d_(m_D)d_(m_E)d_(n_D)d_(n_E))^(-1/2+epsilon).

Thus both actual endpoints now have a true whole-side-tag flattening, in addition to all 22 nonendpoint bounds. No extra factor of sqrt(side tag dimension) is necessary at an endpoint. The endpoint gain is determined by actual local pair spin differences; if those differences vanish the bound is honest and gives no positive power there.

## 4. What remains for the actual entire cofinal pressure

Use the genuine flag ordering originally checked: every actual internal side is outgoing at one flag and incoming at its neighbor, with exactly one initial and one terminal flag. The finite graph replay in the new Lean target also verifies exactly four unmatched edges touch these two endpoints, two each and with no common edge. For all other twenty actual unmatched color edges, the nonendpoint choice of extra legs gives one gain d_m^-1/2 and one gain d_n^-1/2, since the opposite side orientations are real. Combining these gains with their two occurrences of low line cross decay and actual slice sqrt(d_m d_n) weights yields d_m^(-1+2epsilon)d_n^(-1+2epsilon) and no unmatched side tag count. For the four endpoint-incident low-color edges the missing half-dimension is replaced by the corresponding actual pair-difference factor from the endpoint stack. Thus there is now an all-tag contraction bound at EVERY original vertex with no separate side dimension multiplicity, using only genuine normalized invariant identities and the actual low line kernel. This closes the endpoint local all-tag issue.

It does NOT close the unrestricted low pressure. The new endpoint pair gap can vanish in resonant high joint sectors. The nonendpoint direct full-color-tag factor also lacks an additional radial-spin decay that would be needed for a uniform joint all-scale Schur norm bound. The earlier dimension-independent radial minimum is valid for fixed genuine side tag data and has not been proved to multiply this all-tag bound without losing radial/side dimensions. Doing so by merely combining two unrelated favorable flattenings would be invalid. In the true collinear-resonant regime all relevant dimension differences can be small; one must exploit the actual number of such color lists and/or additional radial/line angular estimates. The compact genuine small-volume filters, CP half positivity, fixed-source dense cofinal columns and closed positive pressure form all remain valid. The cofinal norm supremum and comparison to the entire original rho remain genuine open steps. These endpoint results provide the actual needed normalized local input to any further pressure ledger, not a claim that it has already closed.

## Verification

EndpointLowAllTagPressure.lean verifies the exact cleared intermediate pair-spin lower, the orthogonal-rank stack norm inequality, and the actual four endpoint unmatched edge incidences. The two true endpoint operator wirings and their weighted low line/normal estimates are analytical deductions from the established genuine side tag identities and physical low-geodesic kernel. No artificial reweighting, intermediate geometry measurement, or entire-pressure equality is asserted.