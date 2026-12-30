[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact all-clock positive AL volume in the original four-ray dust sector

There is a stronger result than the narrow-shell positive-probability estimate: in the original signed nonrotating dust realization the exact zero-volume space is fixed by the full source Hamiltonian. In a true four-ray tetrahedral surrounding-star chart, the nonzero AL volume spectrum has a uniform strictly positive lower bound over ALL finite special-loop histories and ALL their magnetic intertwiners. Hence the nonzero-volume part is a reducing sector with a genuine physical volume lower bound for every original proper time. This result does not use the leading graph-word dynamics or any long-scaled-clock limit.

## 1. The actual four total rays remain four under arbitrary source histories

Use the original ALM signed dust Hamiltonian of arXiv:1702.01688 I.16–I.19 on the selected fixed-old-integer-color common QSD/Master sector. The actual finite source core has the local factor s W B W with W=sqrt(V^+) the prescribed positive square root of the inverse AL volume (zero on its kernel), and B the original symmetric Euclidean plus Lorentzian expression of alm-massless-scalar-positive-square-root-clock-and-all-contact-response.md. Use exactly the fixed allowed spin-two special loops with their original contact rule. On the chosen old noncoplanar tetrahedral star all appended loop ends are tangent to one of the four original outgoing direction groups: increasing contact order with a germ preserves its direction. Thus arbitrarily many additions/deletions using even previously inserted loop germs still have four tangent rays; no assumption about an upper loop count is needed.

On each genuine fixed finite graph let J_i denote the sum of all outgoing magnetic endpoint generators on ray i, including the original old generator. All terms with two equal-ray tangents vanish in the oriented AL cubic. Sums of the remaining triple products are precisely the products of the J_i, since factors on distinct rays commute. On Gauss-invariant vectors the total J_1+J_2+J_3+J_4 vanishes. Write Q_ijk=epsilon_abc J_i^a J_j^b J_k^c for distinct rays. Eliminating ray 4 in Q_124 using closure on its right gives Q_124=-Q_123: the repeated terms with J_1 and J_2 cancel because Q_121=-i J_1 dot J_2 and Q_122=+i J_1 dot J_2. Similarly Q_134=+Q_123, Q_234=-Q_123. Hence the actual oriented sum is sigma Q_123 with

    sigma = epsilon_123 - epsilon_124 + epsilon_134 - epsilon_234,

where the four epsilon are the fixed signs of the genuine tangent determinants. On a surrounding tetrahedral choice sigma is nonzero. All conventional nonzero normalization and this absolute orientation factor may be absorbed into the fixed positive volume prefactor nu, so V=nu sqrt(|Q_123|).

Decompose each ray magnetic product into its actual SU(2) irreducibles V_(j_i) tensored with multiplicity spaces. Total ray generators act as the irreducible generators and identity on those multiplicities. The local gauge-invariant intertwiner is thus an orthogonal sum of ordinary four-spin invariant spaces times the multiplicities, with possibly very different total j_i even when the four old spins remain fixed. This is an exact reduction on every true finite history, not a substitution of old flux for total flux. If an effective ray spin is zero, the corresponding invariant cubic is zero; it does not contribute a new positive small-volume eigenvalue. If sigma were zero all volumes would be zero; that different orientation group is excluded here.

## 2. A uniform independent lower bound on all nonzero four-spin roots

The existing general magnetic Heron formula, also represented in FourSpinLabelGap.lean and HeronPhysicalGap.lean, gives the actual tridiagonal matrix of x=4Q_123 up to unitary diagonal phase in the intermediate recoupling-spin channel. We give a separate elementary weaker gap, so no recovery build of the older large proof closure is required.

For four total spins j_1,...,j_4 let
    L=max(|j_1-j_2|,|j_3-j_4|),  U=min(j_1+j_2,j_3+j_4).
A nonempty invariant channel exists only with compatible parity and L<=U. The channels are L,L+1,...,U, so n=U-L is a nonnegative integer. For a=L+s, 1<=s<=n, the off-diagonal bond h(a)>0 has squared value exactly

    h(a)^2 = T_12(a) T_34(a)/(4a^2-1),
    T_ij(a) = [(j_i+j_j+1)^2-a^2][a^2-(j_i-j_j)^2].

At n=0 the invariant matrix is zero. In all other cases a>=1 and the denominator is positive. Every pair obeys j_i+j_j+1>=U+1 and |j_i-j_j|<=L. Its four affine factors therefore give

    T_ij(a) >= (U+1-a)(U+1+a)(a-L)a.

Using sqrt(4a²-1)<=2a yields

    h(L+s) >= (U+1) s(n+1-s)/2.                         (1)

For convenience label h_s=h(L+s). Split the phased real tridiagonal matrix into parity blocks (0,B;B^T,0). The B block has positive diagonal h_1,h_3,... and adjacent subdiagonal h_2,h_4,... . When the total dimension is even this is square lower bidiagonal. Its inverse entries for i>=j (indices start at zero) are, in absolute value,

    |(B^-1)_ij| = 1/h_(2j+1) product_(p=j+1)^i h_(2p)/h_(2p+1)
      = [h_(2i+1) h_(2j+1)]^(-1/2)
           product_(p=j+1)^i h_(2p)/sqrt(h_(2p-1)h_(2p+1)).       (2)

All other entries vanish. In odd total dimension B has one extra row. Drop its last row to obtain the same square leading bidiagonal block B0; since ||Bv||>=||B0v||, the same smallest-singular-value lower bound applies to its entire nonzero spectrum. In each case all nonzero eigenvalues of the full tridiagonal matrix are the positive and negative singular values of B; the odd case also has one exact zero.

To bound the ratio product in (2), write h(a) as the square root of the product of eight positive affine numerator factors divided by the two positive factors 2a-1 and 2a+1. For a positive affine factor f, at an interior center a with both neighboring transitions valid, let d be the distance to its root. Then

    f(a)/sqrt(f(a-1)f(a+1)) = (1-d^(-2))^(-1/2).

The two denominator factors contribute a ratio <=1 and may be omitted from an UPPER bound on the h ratio product. Every numerator factor has distance at least one from its root at every actual transition, and at least two at a center with both neighbors in the transition list. Along a fixed parity of such centers these positive distances are spaced by 2, increasing or decreasing, since all roots lie outside the transition interval. Thus their squared reciprocal sum is at most sum_(m>=1)(2m)^(-2)<=1/2, using sum_(m>=1)m^-2<=2 by the elementary telescoping bound after the first term. For d>=2,

    -log(1-d^(-2)) <= (4/3)d^(-2).

Each numerator factor enters the logarithm of the h ratio with coefficient 1/4. Consequently each factor contributes at most 1/6 to the logarithm of ANY product of the indicated parity-center ratios, and all eight contribute at most 4/3. In particular with C=exp(4/3) the product in (2) is <=C for every cut and every i,j. No asymptotic regularity of the spin ratios is used, including collinear endpoints.

Bound the operator norm of this inverse by the positive rank-one entry envelope in (2). Equation (1) gives

    ||B0^-1|| <= C sum_(odd s) 1/h_s
       <= [2C/(U+1)] sum_(s=1)^n 1/[s(n+1-s)]
       = [4C/(U+1)] H_n/(n+1)
       <= 4C/(U+1).

This proves for every nonzero genuine four-spin orientation eigenvalue

    |4Q_123| >= (U+1)/(4C),
    |Q_123| >= (U+1)/(16C).

In particular since U>=0 there is a single physical volume lower bound

    V >= g := nu/(4 sqrt(C)) >0

on the nonzero spectrum. The stronger archived gap cited above is not needed for this independent bound. The lower scale is the fixed AL quantum-volume unit, not the macroscopic k^(3/2) volume; growing local loops can change the effective total-spin labels and the normalized large-color scale. Direct summation over ALL finite graph histories and their multiplicity spaces preserves the explicit spectral gap (0,g). There is no issue of accumulating arbitrarily small positive volume through the closure of that direct sum.

## 3. The exact zero-volume kernel is fixed by every chosen source extension

Let Z=1_{V=0} be the genuine local AL volume zero projection on the selected physical sector. Each finite graph/spin intertwiner block is finite dimensional and the volume preserves it. Thus finite-support zero-volume vectors are dense in Z's range and belong to the actual finite spin-network source core. For every such vector z the rightmost W in H_D=s W B W annihilates it, so H_D z=0 exactly; no inverse-volume domain estimate or commutation with B is required. Approximate an arbitrary z in ran Z by those finite vectors. Their pairs in the source graph converge to (z,0). Hence every z is in the domain of the graph closure, and every self-adjoint extension of the chosen original local source on this sector annihilates z.

The genuine full proper-time unitary consequently fixes ran Z pointwise. It also leaves its orthogonal complement invariant: if psi is orthogonal to ran Z then for all z in that range, <z,U(t)psi>=<U(-t)z,psi>=<z,psi>=0. Both subspaces reduce U(t). In particular for arbitrary normal states, including superpositions or mixtures of the two parts,

    Pr_t[V=0] = Pr_0[V=0]      for all true proper times t.

No bound on the actual graph depth, no small time, no perturbative expansion, and no assumption of essential self-adjointness is used. This does not claim that H_D and V commute: they need only share this zero/nonzero spectral partition. True positive-volume values can change.

Combining this invariance with the actual four-ray spectral gap gives probability one for V>=g at EVERY proper time whenever the initial state lies in the positive-volume complement. From the original large-spin coherent nondegenerate packet, projection onto that complement changes its norm by an amount tending to zero, so this is a natural normal physical preparation of the exact point sector. Alternatively any nonzero-frequency dust spectral band is automatically in the complement, since H_D is zero on ran Z. This includes strictly positive dust energy where desired. For a multi-star true product-local realization the individual kernels are each reducing; any possibly entangled state in all the positive complements has actual additive AL volume at least sum_v g_v with probability one, uniformly for every original clock time. There is no law-of-large-numbers penalty in this quantum-scale result.

## 4. Ordered finite matter readout and boundaries

All negative powers of the genuine AL volume on this positive-volume complement are bounded: ||V^(-s)||<=g^(-s) for s>0. This holds uniformly at every time and over arbitrary histories in this chart, not solely on fixed finite-word coherent states. For a strictly positive dust-energy band 0<E0<=H_D<=E1 on its prepared state, this gives the exact operational positive quadratic-form bound

    ||V^(-1/2) H_D^(1/2) U(t)psi||² <= E1/g ||psi||².

Here H_D^(1/2) on a positive band means the positive spectral square root restricted to that band; the actual energy constraint remains the original signed one. The indicated ordered energy-per-volume readout is a well-defined bounded quadratic form on the chosen energy-band space; it is not an assertion of a unique quantization of local dust density or of [H_D,V]=0. Its finite bound at every proper time follows directly from the genuine inverse-volume gap and the true conserved positive energy spectrum. The original matter source, geometry and norm are unchanged.

This gives strict local zero-volume avoidance for the stated original four-ray dust regularization and self-adjoint sector, not resolution of a classical spacetime curvature singularity. The scalar clock's different unsandwiched source B need not annihilate ran Z, so the reduction theorem is not transferred to that different quantization. Further incident tangent directions are also not covered by the four-spin gap proof. The previously obtained rare-shell macroscopic-volume lower probability for either clock, and the major open issue of coherent macroscopic normalized interior geometry and its Einstein dynamics, remain separate.

**Verification.** ALMDustPositiveVolumeInvariant.lean checks the actual affine Heron-factor lower bound, bond inequality, cut coordinates, affine second differences, elementary inverse-ratio algebra and additive positive-volume bound. The true four-ray group and Gauss reduction, exact physical Heron matrix input (as in the prior project source), inverse-bidiagonal norm proof, convergence of the zero-volume operator graph, and physical unitary/density conclusions are analytic above. This module has its own stock-Lean verification independent of rebuilding the prior generic strong-gap dependency tree.
