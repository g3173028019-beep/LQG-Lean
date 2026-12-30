[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Three ideal side normals exclude every crossed reset; exact surviving middle-cell readout

This continues the actual 72-cell low-SU(2)-excess problem of uncut-threshold-collinear-reset-sieve.md, without adding a bound on rapidity. Its nine candidate limiting radial patterns per flagged triple reduce to only THREE: the vertex x charged on the first band must be the SAME vertex charged on the last. Jointly the two disjoint measured flags allow at most 3×3 patterns instead of 9×9. In a surviving middle layer exactly the other two normalized radial budgets are macroscopic; the one on x tends to zero. All other bands, cells, spins and real groups are unrestricted on the prescribed cost window. This is a candidate genuine integral upper bound on the excluded region, not evidence that any of the nine global possibilities has a positive coefficient.

We can nevertheless exhibit something that actually survives WITHOUT phase cancellation in a well-defined **local** problem: fix compatible half-integer exactly collinear tensors and set the one middle r_x=0 exactly. The actual five normalized intertwiners have an explicit positive flat-group readout. A true H³ ball of individual normal radii c/√J, including the full compact fibers and the genuine zero-spin Lorentz wedge, has a two-sided polynomial weight of order J^(−15/2) when the other nine spins grow proportionally to J. This is for ONE middle-cell vertex, those particular boundary tensors and that small geometric subdomain. It is not the unrestricted vertex integral, a sum over the 72 curved cells, or a lower bound for slightly nonsaturated labels.

## 1. A triangle test for collinear coherent EPRL wedges

Write N_v for the five future unit normals. At a completely collinear node choose either orientation e_v of its limiting spatial axis and write the actual outward coherent ray on a macrospin wedge vw as ε_vw e_v. An individual sign can change under reversing e_v, but for a triangle ijk the product

    T_ijk = (ε_ij ε_ji)(ε_jk ε_kj)(ε_ki ε_ik)

is independent of all three choices. Along any diverging wedge the two outward rays have equal signs relative to their respective geodesic directions towards the other endpoint, as in the signed single-link proof of the prior packet. Along a bounded wedge the two area rays are opposite after the true finite matching (including zero rapidity).

If any edge ij stays bounded, such a triangle NECESSARILY has T=−1. When all three normals stay mutually bounded, the three finite, matched oriented bivectors identify the axis bivectors up to the minus endpoint sign on each of three edges, giving T=−1 even if one or more normals coincide. If instead k escapes, anchor i at o. The two finite nodes i,j identify their axial area planes by the ij wedge. Pick the common oriented spatial axes at i,j by parallel transport along their connecting geodesic, or by the limiting compact frames if coincident. The ij incidence pair then has sign product −1. The single ideal point K_k is the SAME one of the two axial null normals at both finite nodes: oriented axial boost preserves both future null rays individually, not exchanging them. The two directions back towards i,j also coalesce at k. The matched signs on ik and jk consequently have the same pair product in these frames, and again T=−1. No unbounded Lorentz transformation of a small bivector discrepancy is involved.

If all three edges tend to infinite length, hyperbolic triangle angles approach 0 or π because all incident macrospin ray LINES at each vertex are collinear. T is the product of the three signs for agreement vs opposition of the geodesic directions there. At most one angle can tend to π. Thus **T=+1 forces all three distances infinite AND all three angles zero.** One can normalize such a triangle by a common Lorentz isometry so that its three points tend to three DISTINCT ideal points. For example center its hyperbolic circumvisual configuration on the incenter of the geodesic triangle and align the plane/first side. By the hyperbolic angle law the inradius tends to that of the ideal triangle, the three vertices escape, and the three sides/vertices limit to a nondegenerate ideal triangle (equivalently use the Poincaré disk or intersect an ideal triangle by its near-ideal geodesic vertices). Conversely three normals converging to distinct ideal points have all three angles tending to zero, hence T=+1 if the wedge tests are passed. These statements are about proper H³ geometry, not a linear-bivector transport estimate with a divergent norm.

## 2. The actual signs forbid different end vertices

Use side-node indices i in {x,z,w} to denote the tetra on the edge OPPOSITE vertex i of the link triangle. At the two collinear middle slice nodes A,B orient each local axis along its h ray. If the first charged vertex is x and the last is z, closure gives ε_Ai=+ precisely for i=x and ε_Bi=+ precisely for i=z. At a saturated side node orient the axis along its OLD ray, so the incidence to A is positive, that to B is negative and every positive radial incidence is positive. Traversing the complementary flag backwards may instead reverse all side/radial conventions; interchanging A,B and aligning to the increasing true area restores the same invariant-sign table. The edge pair products are

    AB:+,    Ai:(+ if i=x, otherwise −),
    Bi:(− if i=z, otherwise +),    side i,j:+ whenever r_other>0.

When x≠z ALL three middle radial spins are macroscopic: r_x=q_x, r_z=p_z, r_w=R_w are strictly positive by the precise earlier budgets. The three-side triangle has T=+1. Center it so the three distinct ideal points are K_x,K_z,K_w. Neither A nor B can remain bounded: from a bounded point, three distinct ideal points are three distinct directions, whereas its three positive side rays must all lie on one line, with at most TWO directions.

Take ideal limits for A,B. The two negative triangles (A,x,z) and (A,x,w) force K_A to equal K_x, since a triangle with three distinct ideal points has positive signature. Similarly the negative triangles (B,z,x) and (B,z,w) force K_B=K_z. Then (A,B,w) consists of THREE distinct ideal limits and must have T=+1. Its measured sign is instead (−)(+)(+)=−1. Contradiction. All bounded, distinct ideal and nested/coincident ideal configurations were allowed before centering. By the same compactness and true wedge/Gauss plus integrable spherical majorant argument as the preceding packet, any fixed neighborhood separated from the three same-x patterns is suppressed by poly(J)exp(−cJ) on E≤δJ, with δ chosen for that separation and fixed prepared boundary. This statement does not require every small sub-macroscopic r to vanish. It applies separately on either physical triple, whose time orientations are opposite.

## 3. Exactly saturated, aligned residual middle: true normalized finite kernel

Suppose x=z, r_x=0 exactly and the half-integer labels obey their exact saturated equalities. Denote the other two vertices by y,z' and their opposite side nodes X,Y,Z in order x,y,z'. The radial links YZ,XZ,XY then carry spins 0,r_y,r_z respectively (dropping the prime on the second radial index). Write a_X,a_Y,a_Z for old slice spins and a'_i for new. We have h+a_X=a_Y+a_Z, a'_X=a_X+r_y+r_z, a'_Y=a_Y+r_z, a'_Z=a_Z+r_y. These admit positive integer roundings at any comparable target spin ratios by rounding h,a_Y,a_Z,r_y,r_z and defining the remaining labels by the equalities; this is a local assignment, not proof of a full global gluing.

Choose the normalized Gauss-projected collinear coherent intertwiners at each node. After a choice of frame and the usual dual leg phases the positive edges can be directed as the conserved spin flow

    A→B : h,     A→X : a_X,     X→B : a'_X,
    B→Y : a'_Y,   B→Z : a'_Z,
    Y→A : a_Y,    Y→X : r_z,
    Z→A : a_Z,    Z→X : r_y.

Let W_v be the sum of the OUTGOING ordinary spins (equal to the incoming sum) and d_W=2W+1. At each node the normalized tensor, viewed as an operator, is exactly

    I_v=d_Wv^(−1/2) C_out C_in†,

where C embeds the unique maximal spin W_v into the tensor product of its group of legs. This follows either by projecting |W,W>_out and the dual extremal incoming vector onto the normalized singlet, or by the SU(2) coherent Haar integral. It is not an assumed probability amplitude. Cut the two outgoing lines of B. The remaining graph is a direct composition from Y,Z to A, then X, then B, with NO directed cycle; Y and Z act independently on their incoming lines. The total number of fundamental symmetric spinor strands at every transverse cut is 2W_B. Every maximal-spin inclusion/recombination is exactly identity on the completely symmetric spin-W_B subspace of those strands, with magnetic highest vector fixed (and hence, by lowering, the whole representation). Closing with the actual B tensor gives the true compact-fiber-contracted EPRL integrand at coincident normals, in the phase convention of positive flat readout,

    F(o,o,o,o,o) = d_WB / sqrt(∏_v d_Wv).

It is of order J^(−3/2), NOT exponentially small on the specified proportional spins. ideal-tripod-middle-magnetic.py gives an independent exact magnetic enumeration: each directed edge e contributes binom(2j_e,k_e), each node a denominator binom(2W_v,K_v) with conserved down-strand count K_v. On every magnetic level at B the unnormalized sum is exactly one; e.g. true normalized squares 5/108, 1/112, 11/1792 and 11/1728 in four different half-integer examples. These are spin-network readouts, not decimal Lorentz-integral fits.

## 4. A nonzero local H³ integral, and exactly which lower claim is justified

At arbitrary genuine group normals put the actual minimal principal-series compression T_j(g_v^−1 g_w)=Y_j†π_j(g_v^−1g_w)Y_j on the directed edge; reversing its original orientation gives the equivalent dual operator. The missing magnetic-spin YZ link is NOT simply deleted from the true vertex: its factor is φ(d_YZ)=d_YZ/sinh(d_YZ), equal to one at coincidence and bounded by one everywhere. Every positive-edge map has norm ≤1. The directed acyclic composition above still works, with these contractions interleaved. Consequently |F(g)|≤F(o) POINTWISE, by bounding the trace on dimension d_WB. This bound alone is not a substitute for an integrable large-rapidity envelope.

In a ball take canonical boost representatives g_v=exp(u_v·K), |u_v|≤d with one gauge root fixed. There is a single SU(2) rotation k(u) whose generator is the conventional signed γ times u·J, uniform across incident spins, such that

    ||π_j(g_v)Y_j−Y_j D_j(k(u_v))|| ≤ C_γ sqrt(j+1)|u_v|.

Indeed the true minimum K block gives Y†K_aY=β_j J_a, β_j=±γ j/(j+1) in the project's ρ=γj convention. The discrepancy from the common signed γ J_a has norm ≤|γ|. The discarded part satisfies Σ_a Y†K_a(1−YY†)K_aY=(1+β_j²)(j+1)I, by the two actual principal-series Casimirs (also physical-normal-diffusion.md), so EACH off-block norm is bounded by C_γ sqrt(j+1), including j=0. Duhamel on unitary one-parameter groups yields the stated estimate on this finite-dimensional smooth K-type. It follows that the true edge maps are within 2C_γ sqrt(J)d of the node-factored pure rotations in operator norm. Those compact rotations cancel from the ENTIRE gauge-invariant contracted network exactly. Telescoping the bounded operators in the directed composition bounds |F(g)−F(o)| by C'_γ sqrt(J)d ×F(o); the scalar zero-spin factor obeys the same estimate.

Fix d=c/√J with c>0 small enough. Over the four independent H³ balls the real part of the true normalized integrand is at least F(o)/2 in the once-fixed phase. The hyperbolic volume is comparable to d^12. The integral over THIS specified normal domain has real part between c₁J^(−15/2) and c₂J^(−15/2), uniform at fixed positive spin ratios, with all four compact fibers already taken exactly. No synthetic regulator cancels a noncompact sign outside the domain. The unrestricted integral or the coherent sum with all neighboring cells could still cancel completely. Thus this is an actual local lower/upper of a specified middle-cell sector, NOT the long-sought polynomial lower for the full 72-cell curved-boundary amplitude.

IdealTripodMiddle.lean certifies the polarity table, logic of distinct ideal endpoints and dimension/flow arithmetic; the magnetic script replays the finite readout independently. The ideal-triangle and genuine group-integral bounds are analytic proof candidates for independent checking.
