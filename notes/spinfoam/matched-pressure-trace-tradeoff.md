[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Quantified common-to-sector pressure calibration tradeoff from seven actual matched puncture colors

The original complete all-h transfer has positive finite common pressure rho_* attained at finitely many reflected external label sectors (all-puncture-pressure.md). The original sector bounds are now strong enough to derive a precise obstruction in a JOINT scale/depth calibration comparison. Consider the exact scalar family between the ordinary common-pressure calibration and the unit half-pressure calibration, as characterized in absolute-spin-pressure-calibration.md and periodic-cross-trace-gram.md. For that specific CP-compatible family, any nonvanishing true growing-h band response at a jointly growing unmeasured depth forces unbounded whole all-puncture even periodic trace. Conversely a bounded entire even-period trace forces explicit polynomial suppression of ALL such growing-h responses. This is an actual normalization tradeoff, not a proposed change of EPRL dynamics, new geometric branch, or exclusion of arbitrary alternative h-dependent weight laws. It uses only genuine original positive bivalent returns and the established true whole-sector estimates.

## 1. Seven independent actual matched reflected half-color choices

Use the original physical rank-1/rank-3 matched edges of the actual 24-triangle link; every actual triangle is incident on exactly one such matched edge. Under the real pointwise reflection that interchanges coordinate bits 0,1, the R disk consists of flags introducing bit 0 before bit 1. In terms of the actual three chain vertices a flag is in R exactly when at least one of them contains bit 0 and does not contain bit 1. The opposite disk is its genuine reflection.

There are exactly five physical matching edges with both adjacent triangles in R:

    (1,7), (1,11), (1,13), (4,13), (8,13).

There are five reflected edges with both triangles in S, and exactly two genuine common seam matching edges

    (4,7), (8,11),

each with one incident triangle in each half. This exhausts all twelve true matching edges. The exact native incidence check in MatchedPressureTraceTradeoff enumerates the original flag complex and actual matched subset, counts both disks and their pair/cut edges, and verifies each R triangle is in exactly one of these seven half groups. Its corresponding real reconstruction is also just the actual 24 permutations of the four link bits.

Choose independently a nonnegative integer spin a_e in the integer interval [J,2J] at each of the five original R paired groups and at each of the two seam matching groups. On the two incident R triangles of an internal matched edge set their external color equal to its group spin, and on the one R triangle of each seam matching edge assign its chosen spin. Reflect this entire actual half-label list to S, giving an actual full diagonal reflected h. Each of its twelve matching edges now has equal h at its two genuinely adjacent triangles. These are ordinary external QUANTUM spin-color choices, not assumed to be a 7-dimensional family of classical on-shell area data. They all define actual admissible physical sectors: set the matching slice color equal to that group's h value, all unmatched slice colors zero, and use the unique normalized bivalent compact invariant at every cap tetra. Distinct group choices give different actual half h lists, since every R triangle belongs to exactly one specified group and each group occurs on at least one such triangle.

Thus there are exactly (J+1)^7 distinct true reflected matched half label indices in this chosen box (for positive integer J), comprising actual sectors with all puncture dimensions of order J with uniform ratios. Every one of them has the SAME ordinary whole positive bivalent return lower

    rho_i >= c_gamma J^-48,                                  (1)

with a fixed uniform constant. To justify this lower without an extra classical geometry hypothesis, use the original signed matching-pair analysis of growing-h-nonmacro-matched-return.md. Its true spin combinatorics and all-radial positive return argument require only equality of the two actual h labels across each matching edge, not the earlier special classical preparation of those h values. All unmatched slice labels vanish, so the unique actual side cups force all fourteen radial spins to equal the same free j. At each actual matched side the two cells of its real matched pair have the same labels and role-order, and their true shared-tag identity contraction is the squared norm of the two-loop amplitude. The physical wedge reversals cancel across each pair and all radial parities cancel globally; no negative radial term can cancel the positive j=0 history. That history gives the same positive product prod_(12 matched e) d_a U_a², with the true ordinary single-cycle U_a~c_gamma d_a^-5/2. The asymptotic bound is uniform for all a in the stated box as their minimum tends to infinity. This proves (1) in EVERY new quantum choice, independently of any arbitrary-shape geometry construction or numerical sampling.

The previously proven full comparable-h estimate also applies to all these and ALL other comparable-h choices (including unequal halves):

    rho_i <= C_(epsilon,gamma) J^(-7+epsilon), polylog absorbed
                                                               (2)
after increasing epsilon slightly. No specific principal tag occupancy is presumed. In particular the chosen true bivalent return is used only as a lower on the complete reflected pressure.

## 2. The actual common-to-half-pressure scalar family (normalization not an alternate dynamics)

For any two half indices with nonzero true reflected pressures rho_i,rho_j and 0<=theta<=1, define for the existing conserved physical sectors

    S_theta,ij = rho_*^(-theta)
                  T_(ij) / (sqrt(rho_i rho_j))^(1-theta).

Zero-pressure cases give zero (their actual mixed blocks vanish). This is exactly the previously distinguished compatible half-scalar calibration with half weights (rho_i/rho_*)^theta. The raw original transfer before scalar calibration is unaltered: theta=1 is the one true common normalization T_all/rho_*, and theta=0 is the genuine unit half-pressure calibration. Every finite family of its ordinary shared half operators is obtained by multiplying each original full half amplitude A_i by the single positive scalar rho_*^(-theta/2) rho_i^(-(1-theta)/2), hence the full direct sum is a bounded CP normalized map in the true reflected half representation. Its common norm is one, attained at the actual raw maximizing reflected sectors. This comparison does not assert that a physical continuum limit should choose any theta; it only assesses their exact normative tradeoff.

By the true complete mixed pressure Cauchy inequality, for actual i,j

    ||S_theta,ij|| <= [(sqrt(rho_i rho_j))/rho_*]^theta.

For any full h sector with ALL its actual equator dimensions comparable to J, both its actual reflected completions have gauge h labels of the same comparable order and their norm upper (2). It follows that for any integer k>=1

    || S_theta,ij^k || <= [C_epsilon J^(-7+epsilon)]^(theta k).    (3)

This is the true complete operator norm after k ordinary unmeasured layers, with every radial, color and tag history included. A nonzero normalized matrix element between any particular actual geometry rays is bounded by the same norm. If theta is allowed to depend on J in this comparison, the same theta is used in every sector and at every one of those k layers; no silently changing normalization along histories is permitted. No claim about arbitrary independent label pressure weights is made: other weighting laws need not respect this scalar interpolation.

## 3. Nonvanishing macro response forces divergence of the true all-label even periodic spectral trace

Suppose there is a sequence J->infty, integer unmeasured depths k=k(J)>=1, theta=theta(J) in [0,1] and actual comparable-macro puncture sectors such that the calibrated full norm or the magnitude of a true normalized direct depth-k response is at least a fixed delta>0. Take for example exponent 6 in (3) (absorb the fixed logarithm into epsilon). Then for all sufficiently large J,

    delta <= (C J^-6)^(theta k),

so theta k (6 log J-log C)<=-log delta. This implies

    theta k log J <= B_delta                                  (4)

for a finite fixed constant independent of J, because the bracket is at least 3 log J for large J. This necessity uses the actual newly proven complete pressure upper only, not the assumption of some desired principal geometry.

Now test at the actual whole even periodic depth d=2k. On each of the (J+1)^7 true reflected matched quantum-color sectors from section 1, the normalized actual diagonal block has positive eigenvalue (rho_i/rho_*)^theta (its true pressure). Since rho_i/rho_*>=c J^-48 uniformly on the box, its strictly positive contribution to that full even periodic spectral trace is at least

    (rho_i/rho_*)^(2 theta k) >= (c J^-48)^(2 theta k).

After replacing c by min(1,c), (4) bounds this below by a strictly positive constant depending on delta and gamma but NOT on J: its negative log is at most 96 B_delta +2 B_delta |log c|/log J. All these actual external h blocks are orthogonal parts of the same true full operator. Since even power of the actual self-adjoint transfer is positive as a Hilbert operator, no signed contributions from other sectors can cancel this genuine eigenvalue count. Thus its true full even-depth trace (understood as extended nonnegative trace when not trace-class) satisfies

    Tr(S_theta,all^(2k)) >= c_delta (J+1)^7.                  (5)

This uses only genuine spectral contributions, not a replacement by a classical sector partition function. In the regime where the trace-class sewing limit was proved, this IS the complete ordinary periodic trace with the indicated scalar weights. If the trace is not finite, the obstruction of course holds as well. When an additional one-time standard external face product prod_t d_h(t) is included in that sum, each of the chosen true sectors weighs at least c J^24. The same positive eigenvalue test then yields

    once-weighted periodic trace >= c_delta J^31.

Hence throughout this exact CP-compatible one-scalar family the desired nonvanishing growing-h response at any jointly increasing band depth and uniformly bounded all-puncture true even-periodic trace are incompatible. This strengthens the mere endpoint observation that unit-per-sector pressure normalization is noncompact: even an interpolation parameter tending gradually to zero cannot evade the joint trace obstruction while keeping the stated macroscopic norm response. The original raw EPRL amplitudes have not been changed by this mathematical comparison.

## 4. Converse: explicit power suppression if the global true periodic trace is bounded

In fact the same argument gives a quantitative decay from the bounded-trace assumption. Suppose for a sequence J,k,theta the full true ordinary even spectral trace at depth 2k is at most C0. It is finite on that sequence. The (J+1)^7 actual matched reflected block lower gives

    C0 >= (J+1)^7 (c J^-48)^(2 theta k).

Taking ordinary logs with 0<c<=1 yields

    theta k >= [7 log J-log C0]/[96 log J +2 |log c|].

Consequently liminf theta k >=7/96. Substituting in the exact upper (3), for ANY actual macroscopically comparable h-sector yields

    limsup_(J->infty) log ||S_theta,ij^k|| / log J <= -49/96.   (6)

For clarity, take any fixed epsilon>0 in (3); when J is large its base is decreasing below one. The above lower on theta k then bounds its log by (7/96-o(1)) [log C_epsilon-(7-epsilon)log J]. Divide by log J and send epsilon->0. This argument remains valid if theta k diverges, since the base is less than one. Zero norm means an even stronger suppression. The same upper applies to any specified physical unit cap-to-cap response at that depth. There is no arbitrary phase assumption.

If instead the actual once-face-weighted global true even trace is bounded, replace 7 by 31 in the same lower count and get liminf theta k>=31/96, hence the corresponding macro norm upper exponent -217/96 in place of -49/96. These are rigorously sufficient suppression powers forced by bounded actual traces in this scalar comparison family, not sharp asymptotic values for any specific pressure. In particular the proof makes no claim that a geometry ray ever achieves the macro block norm or that there is a uniquely selected physically correct normalization law. It establishes which features two natural global scalar-normalization aims cannot simultaneously possess for the complete genuinely defined spin band.

## 5. Verification

MatchedPressureTraceTradeoff.lean checks the actual original R/S/seam matching incidence, exactly seven independent half groups and the cleared exponent ledgers. The genuine shared-tag pair-square noncancellation, fixed real gamma triangle asymptotic and complete pressure-theory bounds are those already established for the original full transfer; their extension to these arbitrary matching-equal actual quantum h labels is explicitly justified above. The trace lower counts actual distinct orthogonal sector eigenvalues, and the elementary logarithmic comparison yields the stated joint scale/depth limits. No new dynamical model or high-cost numerical trace evaluation is used.
