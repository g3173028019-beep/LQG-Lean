[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True axial line decorrelation closes the jointly comparable EPRL shell

In the original limiting low-geodesic kernel of CP16, we bound the **actual A/B line fields**, including their magnetic correlations at two different rapidities. It gives a factor depending on the difference between the two real exterior spins meeting that cap. Summing these factors with the genuine C/D/E tag operators, without multiplying incompatible radial and angular bounds, takes the entire comparable shell from O(R^(4+δ)) to **O(R^(-2+δ))**. This shell is consequently summable in operator norm. We also obtain a uniform rectangular dyadic estimate below. This is not yet the unrestricted cofinal norm or an interchange of the high-spin and exterior cutoffs.

## Axial boost affinity of a true minimal-K magnetic vector

Use any axial frame n and rapidity normalized by diag(exp(t/2),exp(-t/2)). The normalized principal-series minimal-K magnetic vector of spin j and magnetic number p has, in the CP1 radial coordinate v (squared modulus of its affine complex coordinate), probability proportional to v^(a-1)(1+v)^(-a-b) dv, with a=j+p+1, b=j-p+1; reversing coordinates merely interchanges them. This is exactly the actual magnetic monomial normalization (MagneticBeta), not a coherent-state replacement. In log v=z the normalized density is

    f(z) = e^(a z)/(1+e^z)^(a+b) / B(a,b).

Azimuth is uniform in modulus. Axial boost translates z by 2t; the remaining transported phase (including γ) has modulus one, and the principal-series modulus includes the square root Radon–Nikodym Jacobian. Thus the actual diagonal magnetic return coefficient c(j,p;t) satisfies

    |c(j,p;t)| ≤ h(a,b;t) := ∫ sqrt(f(z-t)f(z+t)) dz ≤ 1.

Changing variables z-t,z+t, with Jacobian 2, gives by positive Tonelli the exact total affinity

    ∫ h(a,b;t) dt = (1/2) B(a/2,b/2)^2/B(a,b)
       = sqrt(π) Γ(a/2)/Γ((a+1)/2) Γ(b/2)/Γ((b+1)/2)
                    Γ((a+b+1)/2)/Γ((a+b)/2)
       ≤ C sqrt((a+b)/(ab)) ≤ C'/sqrt(1+j-|p|).           (1)

For the ratio bound no asymptotic uniformity in a/b is required: log convexity gives Γ(x+1/2)/Γ(x) ≤ sqrt(x) and, applying that bound at x+1/2 and the recurrence, Γ(x+1/2)/Γ(x) ≥ x/sqrt(x+1/2). Here x≥1/2 throughout. In particular (1) remains valid for a highest-weight leg; it does not incorrectly give decay there.

At A or B the exact zero-magnetic line symbol has expansion W=Σ_p |j,p;k,-p>⊗w_p with Σ||w_p||²=||W||², allowing arbitrary Hilbert spectator coefficients. Boosts commute with axial rotations on each magnetic leg so a two-time overlap is diagonal in p. The actual line point family, in a collinear standard section, is V(t)=(U_j(t)E_o^j⊗U_k(t)E_o^k)W in the two **full unitary Lorentz carriers** (or their physical duals). A backwards or conjugate wedge leaves the modulus bound unchanged. The Gram coefficient averaged over p is bounded by the product of two magnetic affinities. Use ≤1 on one leg and (1) on the larger spin: |p|≤min(j,k), hence

    ∫_R |<V(0),V(u)>| du ≤ C (1+|j-k|)^(-1/2)||W||².

Pair stationarity gives, for T≥1,

    ||∫_{-T}^T V(t) dt||² ≤ 2CT (1+|j-k|)^(-1/2)||W||².  (2)

This finite integral is taken before the normal projections; its full-carrier norm over an untruncated line is *not* asserted finite. The mechanism is rapidity dephasing in the true axial magnetic distribution, not new radial-tag independence.

## Compress (2) on exactly the same correlated normal fields as the all-tag proof

Write E_x^j for the isometry into the transported minimal-K space and P_x^j=E_x^j E_x^{j†}. The truncated physical A/B line amplitude is exactly F_T(x,y)=(E_x^{j†}⊗E_y^{k†}) ∫_{-T}^T V(t)dt, since the x,y output frame does not depend on t. For either of the positive weights w of JointLinePairDecay§2,

    0 ≤ ∫ w(x,y) P_x^j⊗P_y^k dxdy
       ≤ C log(2+d_j)log(2+d_k)/(d_j d_k) I              (3)

in quadratic-form order on the whole tensor of the two full Lorentz carriers. For w=φ(ox)φ(oy)h(xy), integrate the first positive projector at fixed y using the uniform translated singular bound, then the other global projector. The separable root-singular version uses the two one-slot bounds. This is just the pre-compression positive operator proof in JointLinePairDecay; it does not assume that Lorentz-boosted superpositions live in a single minimal-K space. Tensoring with spectators costs nothing. Combining (2) and (3) bounds the weighted squared norm on |t|≤T. On the complementary line tails the existing **spin-uniform** weighted geometric bound for the single-time physical projected vector is C(1+|t|)^b exp(-c|t|) in squared norm, independent of the magnetic offset. By Minkowski these tails have exponentially small weighted norm. Choose T=A log(2+d_jd_k) with a fixed A large enough that the tails alone are smaller than (d_jd_k)^(-1)(1+|j-k|)^(-1/2) in squared norm; such A exists since 1+|j-k|≤d_j d_k. Absorb the logarithms including T in an arbitrary positive power. For the actual untruncated line,

    ||F_{j,k}||_(tag→weighted L²)
       ≤ C_ε (d_j d_k)^(-1/2+ε)(1+|j-k|)^(-1/4).         (4)

All orientation, side-slot and direction-uniformity hypotheses required in InteriorLowAllTagPressure and EndpointLowAllTagPressure are preserved. In their true five-tag operator DAG use (4) on source and adjoint target fields with their original fixed-normal bounded intermediate wiring. Each of their 24 sitewise bounds is multiplied by **exactly two** gap factors, one on the source pair and one on the target pair. No fixed-tag radial-decay inequality has been multiplied into the varying-tag all-site bound. The original endpoint translated pair-rank factors are still present, even at exact resonance.

## Joint Schur estimate on the physical colour-incidence squares

Dimensions differ from spins by the harmless factor two in the gap. For each exterior side of the slice assign independent dyadic source/target dimension intervals of scales M_e,N_e. The 24 unordered gap pairs at the sites, on a single slice, form **six disjoint simple four-cycles** on the 24 true unmatched colour edges. One square per rank-two subset c of {1,2,3,4}: its edges-as-colours are (a,c) for the two singletons a<c and (c,b) for the two rank-three supersets c<b. The four physical flags (a,c,b) compare one colour on each side; hence a K_(2,2), with *no repeated physical pair*. The Lean guard checks these actual incidences, not a model graph. Source and target slices have the same incidence graph.

In a row summing target colours discard the source-only line-gap factors (≤1); in a column discard the target-only factors. The old four endpoint rank-stack factors are bounded by their translated one-sided version on the summed colours. To justify averaging them **simultaneously** with the new line factors, normalize counting on each dimension interval to a probability. Use conjugate Hölder exponents p=5/3 for the four endpoint factors and q=5/2 for all site factors. Each endpoint involves a distinct summed colour, hence its p-th moment yields O(M_e^(-p/2)) uniformly in its radial dimension translate, by summing the genuine one-dimensional distance power p/2=5/6<1 (analogously N_e). For the q-th moment, on each gap edge the power is q/4=5/8.

Here is a uniform mixed-box proof of the required square moment. For neighbouring colour scales A,B with max(A,B)≥4min(A,B), the gap bound is pointwise ≤C max(A,B)^(-5/8). Delete these edges first. In every remaining component of one square the scales are mutually comparable within an absolute constant, since connected paths have length at most three. If it is a path, integrate its leaves: for each parent colour the normalized leaf gap sum of exponent 5/8 is O(R^(-5/8)) on its scale R. If it is the whole cycle, write the product of its four gap kernels as the geometric mean of the four products on the paths formed by deleting each edge once, increasing the path exponent by 4/3. Hölder then reduces the full-cycle expectation to four tree sums, each with leaf singularity exponent (5/8)(4/3)=5/6<1. Each deleted-edge tree has three edges and yields O(R^(-5/2)); taking the geometric mean preserves this bound. Isolated vertices cost nothing. Different middle-set squares are independent in the enlarged sums; physical admissibility only removes nonnegative summands. Taking the final 1/q power supplies (max(A,B))^(-1/4) per gap, *while preserving* the earlier translated endpoint average.

Let O_old(M,N) denote the uniform actual fixed-radial rectangular bound (5) of ComparableLowShellSchur, including its arbitrarily small losses and all endpoint roles. For every true fixed admissible radial assignment r, the actual block Schur estimate is now

    ||K_r[N,M]|| ≤ C_ε O_old(M,N)
      ∏_physical flags t
      [ max(M_D(t),M_E(t)) max(N_D(t),N_E(t)) ]^(-1/8).   (5)

The square roots in Schur are important: the 24 new row powers and 24 new column powers yield six net powers in the balanced regime, not twelve. Equation (5) is valid when every box scale is different as well; only summing all such boxes with the fourteen true longitudinal weights is still open.

For all exterior dimensions in [R,cR], fixed c, (5) gives O(R^(-30+δ)) uniformly in the complete radial assignment. For all fourteen radial dimensions ≤cR the total count *times physical weights* is O(R^28), hence

    ||Psi_{all exterior comparable R; all radial ≤ cR}||
        ≤ C_{c,δ} R^(-2+δ).                               (6)

Thus even arbitrary smaller radial dimensions are included, not merely the diagonal radial shell. For any θ<15/14 the same proof on radial budget K≤C R^θ gives O(R^(-30+28θ+δ)). Dyadic summation in R converges in norm for a sufficiently small δ; the single comparable regime which previously missed four powers is no longer a gap. This component is of the true limiting operator with every physical shape retained and all the true radial assignments at that budget, not a modified evolution.

Unresolved: mixed exterior hierarchies, large radial budget relative to the exterior colours in intermediate sectors, finite-a uniformity when the low labels grow, and upper comparison to the unrestricted original transfer pressure. Previously proved independent extreme-region tails and dense-domain cofinal conclusions are unchanged. No full-scale upper, divergence, or geometric principal phase selection is inferred here.

## Verification scope

AxialPairComparablePressure.lean kernel-checks magnetic-offset arithmetic, the normalized magnetic mixture, the true six-square incidence, the four-deleted-path multiplicity, and the corrected physical count. The Lorentz/Beta integrals, weighted finite-window removal and full Schur bound are the analytical proof above, not claims of an already machine-checked infinite-dimensional integral. No full rebuild.
