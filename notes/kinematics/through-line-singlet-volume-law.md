[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The genuine volume law inside the zero natural-heat space

At the same six-valent smooth-line crossing as smooth-line-vacuum-and-true-volume.md, take equal nonzero spins j and the product of the three opposite-pair singlets. This is an EXACT zero mode of the natural analytic-arc heat operator at every j. It is not a closed-intertwiner LS state with normals prescribed. Let C=j(j+1), K_i=J_{i+}−J_{i−}, T=ε_abc K₁ᵃ K₂ᵇ K₃ᶜ (strip the same spatial/Planck prefactors throughout).

## Sharp at half spin, fluctuating at every larger spin: an all-j test

Identify each pair with End(V_j) in normalized trace Hilbert space. Its singlet is I; K_a(O)=J_a O+O J_a. This retains repeated grasp ordering after leaving the singlet; replacing all K by 2J throughout a repeated moment would be wrong. One pair has rotationally invariant
M_abcd=〈K_aK_bK_cK_d〉=Aδ_abδ_cd+B(δ_acδ_bd+δ_adδ_bc).
Indeed K_aK_b I=2{J_a,J_b}; the two outer pairs are each symmetric. The contracted double trace is 16C² and M_zzzz=16C(3C−1)/15 by the exact sum over m⁴, m=−j,...,j. Hence
    A=8C(2C+1)/15,  B=4C(4C−3)/15.
Contracting four ε tensors with these three independent M tensors has weights 36,12,6 if the three pairings of four indices are all identical, exactly two coincide, or all differ; permutation of the four grasps and of the three legs proves these are the only cases. Consequently
    〈T²〉=128 C³/9,
    〈T⁴〉=512 C³(64C³−64C²+38C−7)/75,
    Var(T²)=512 C³(4C−3)²(58C−21)/2025.
The actual positive volume √|T| is sharp precisely at j=0,1/2 among equal-spin singlets, and genuinely fluctuates already at j=1 and for all larger j. At 1/2 the exact equality 〈T⁴〉=36=〈T²〉² recovers the previous two-state block.

## Semiclassical: the three internal axes are independent, not a classical cubic frame

Write t_a=J_a/j; ||t_a||≤1, ||[t_a,t_b]||≤1/j. A fixed word in K/(2j) acting on I is a finite mean of left/right orderings of the t_a's. Swapping any neighbours changes it by O(1/j) in norm, so its normalized trace agrees with its symmetrization to O(1/j) for any fixed degree. The moments of a single axis follow from the discrete uniform weight spectrum m/j→uniform[−1,1]. Rotational covariance and polarization now identify all symmetrized moments with those of one uniform unit vector on S². The three independent line singlets supply three independent vectors n₁,n₂,n₃. Uniform bounds on the grasp operators (the scaled triple is a sum of six bounded products) allow polynomial approximation on a common compact interval, so these are weak spectral-law statements, not just leading means.

Then D_j=T/(8j³) tends in its prepared state's spectral law to D=det(n₁,n₂,n₃). With X=n₁·n₂ uniform[−1,1] and Z the independent uniform cosine of n₃ against n₁×n₂, D=√(1−X²)Z. It has density
    p_D(d)=½ arccos|d|,  −1<d<1.
The normalized volume V_j=√|D_j| instead has p_V(v)=2v arccos(v²), 0<v<1. Even as j→∞ the single vertex does NOT concentrate on orthogonal axes or any single volume. Useful checks:
    ED²=2/9; ED⁴=8/75; EV²=π/8;
    EV=√π Γ(5/4)/[3 Γ(7/4)].
The probability of landing near the maximal regular-cube value tends, in the limiting law, to Pr(V>1−ε)~(8/3) ε^(3/2). This is an ordered limit, not a uniform small-tail statement at all j.

One genuine local area can probe the nontrivial correlation. Choose a plane through the vertex containing the third coordinate line and transversely cutting the other two with matching side signs. Its squared AL area (up to the specified fixed factors) gives a_j=|K₁+K₂|²/(4j²). In the same limit a=2+2X is uniform on [0,4] and D at a given a is uniform on [−√(a−a²/4),+√(a−a²/4)]. In particular E[D²|a]=(a−a²/4)/3, maximal at a=2 and zero at the endpoints. The finite-spin operators need not commute. A precise operational statement is convergence of ordered moments and, for interval bins with zero-boundary limiting probability, the sequential outcomes with the area measured first. For continuous f,g, 〈f(a_j)g(D_j)f(a_j)〉 tends to E[f(a)²g(D)] by the preceding reordering/polynomial approximation; approximate bin projectors in the state's limiting spectral norm (then on the conditioned state) to get the joint bin probabilities.

## Many sites: a sharp extensive total does not imply local semiclassical geometry

On the fixed-spin periodic n³ lattice the normalized product of all j-character analytic-through lines has the tensor product of the three-pair singlets in the actual vertex intertwiner spaces. Different local volume observables act on different vertices in this Gauss spin block, despite shared edges. Hence their joint measured distribution is exactly an independent product at finite j and n, not an unverified decorrelation ansatz for neighbouring cells. For fixed j≥1 the mean per site concentrates and the centered normalized total has the usual independent bounded-variable Gaussian limit; the half-spin exception has zero variance instead. For any j_n→∞, n→∞, the triangular-array CLT still holds after centering at the actual finite-j mean, because normalized volumes are uniformly bounded and their single-site variance tends to π/8−(EV)²>0. Do not silently replace the centering by the limiting mean at arbitrary joint rates. The macroscopic volume can therefore be sharply reproducible while essentially no individual node is a regular classical cube. Spatial graph symmetrization of this already symmetric preparation preserves its invariant total-volume histogram, not arbitrary coordinate-labelled point measurements.

**Receipt boundary.** ALCrossingVolumeFourthMoment (6ba3965bc458363e1c65d10dc84c3ba9841a740e548e0bae704733ac797e3b66) checks the actual four-epsilon contraction sums, invariant magnetic tensor coefficients, exact positive-polynomial variance factor and the physical area-conditioned moment identity. It verifies 〈T²〉,〈T⁴〉 consistency at half spin, not an uncompiled continuous spectral measure. The true Haar recoupling, weak limiting density and probability limit arguments above are analytic. Reuses geometry/cubical-volume-krylov.md only for the independent highest-component comparison, not to assume prescribed classical normals here.
