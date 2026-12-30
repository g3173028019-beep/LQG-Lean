[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A genuinely unbounded matched-charge region of the cofinal pressure, up to local exterior powers below one third

We remove the fixed matched-offset budget from the charged cofinal result on a substantial, specified region of the **original limiting coefficient matrix**. At either exterior slice, the true matched edge e joins two flags t,t'. Write U_t=max of the two physical unmatched dimensions at t and q_e for the signed deviation of the actual matched colour from its conserved equatorial reference. Keep precisely the allowed external states satisfying

    |q_e| ≤ C_0 min(U_t,U_t')^κ on each of the twelve matched sides.

For every fixed C_0<∞ and 0≤κ<1/3 the resulting actual cofinal compression, including all off-diagonal coupling between these matching sectors, is a compact operator. All fourteen radials and 48 exterior unmatched colour boxes are unrestricted, and the charge offsets may now grow *without bound*. The joint operator tail above any maximum low/radial dimension Q is ≤C_δ Q^(-(1−3κ)/7+δ). A fixed arbitrarily chosen sequence of charge values is not being substituted for the actual sums. This is a precise partial completion of the unbounded-charge question; it is not a whole-pressure upper across the remaining fast-growing offsets or at finite J.

## 1. A charge-uniform true magnetic line estimate on its resonant rays

In the charged low line state the two axial weights p,p' have p+p'=q up to the known orientation sign. Set l_1=j−|p|, l_2=k−|p'|. Choose signed axial poles εj, ε'k according to the signs of p,p'. Then

    dist(q, {±j±k}) ≤ |q−εj−ε'k| ≤ l_1+l_2.

Thus one of the two genuine magnetic legs has offset at least half this distance from its pole. Using its true Beta-affinity L¹ bound and the unit bound for the other leg in the two-time axial Gram gives the bound (4) of AxialPairComparablePressure with the factor

    [1+dist(q,{±j±k})]^(-1/4)

instead of [1+|j−k|]^(-1/4). The true longitudinal character exp(−iγqt) has modulus one and does not interfere with the stationarity argument; the weights of a general magnetic mixture have total mass one. This retains important information lost in the earlier crude prefactor (1+|q|)^(1/4). True poor decay at one of the four pole sums is allowed.

For each fixed actual charge assignment in a dyadic box the new cap gap is bounded from above by a sum of four signed, translated one-dimensional kernels. In integer dimension variables these are C<±x_D±x_E−b>^(-1/4), with b=±2q plus a uniformly bounded shift from d_j=2j+1. Squaring a sum of four costs at most a constant times the sum of squares; all 24 flags give a finite number of sign choices independent of scale. On comparable colour bins the forest leaf translates may be **arbitrary**, because the normalised harmonic estimate Σ_{x∈I_R}<±x−b'>^-1/R ≤ C log(2+R)/R holds for every fixed b'. If two adjacent dyadic scales differ by at least four, their maximal dimension scale A dominates the smaller physical doubled spin. The stipulated charge is at most C' A^κ. For A above a constant depending only on C_0,κ this is less than a fixed small fraction of A, so every signed translated pole gap is ≥cA. For bounded A the lost factor is only another constant. This is why an uncontrolled linear-size charge translation cannot simply be inserted into the old scale-separated pointwise bound.

The complete two-forest proof with both genuine Gauss-band shortcuts in CofinalMixedForestPressure now applies, for every such fixed charge list, with the **same uniform dyadic estimate (3),(4) and NO dimension power in the charge**. The predecessor uses only positivity and a bounded-degree incidence graph: signs and translations of the angular-edge differences do not change its two forest decompositions or the leaf integral. The C-pair is still a true charge-restricted isometry, including its coupling between the source and target offsets.

## 2. Paying the actual shared exterior charges without restoring a new four-power surplus

For each fixed set of dyadic exterior colour bins, the actual largest possible input charge on a matched side e is ≤C min(A_t,A_t')^κ, now using U_t≤2 A_t and A_t=max(M_D,M_E). There are O(1+min(A_t,A_t')^κ) integer/half-integer values. All combinations need not be admissible, but enlarging them in a nonnegative upper is harmless. Each fixed pair of input and output **full charge lists** has the same shape-block op bound from §1. Actual source/target direct sums thus cost at most the square root of the number of possible lists on each end, not a charge count at every tetrahedron. Across all twelve genuine matching sides one input costs at most

    C ∏_{matched e=tt'} min(A_t,A_t')^(κ/2)
      ≤ C ∏_{all 24 flags t} A_t^(κ/4).

Here a single input charge is shared by both its adjacent flags and each flag has exactly one matched side. The target cost is the same expression with its own dyadic scales. The physical charge cutoff at individual colour coordinates need not be constant inside a dyadic box: keep the corresponding orthogonal projection within each fixed-charge block, which cannot increase its norm.

Accordingly the only power loss in the complete box proof is that the retained per-flag, per-slice angular exponent changes from 1/4 to (1−κ)/4. The radial-incidence and band factors and all original physical weights are unchanged. At a nonexceptional logarithmic threshold, if i radial endpoints and k exterior colours of one unmatched side are active, the available decay in fourths is now

    i(2−k)+2k+(1−κ)k + 2·1_{i>0,k=0}.

Again i+k≠1 from Gauss. In ordinary powers each active extreme can be allocated (5−κ)/7 on that incident side and each active middle 3(5−κ)/28. For example when i=2,k=1 their total (5−κ)/4 is the precise allowed credit. At i=k=1 there is one genuine large incidence/nonresonant pair fraction plus the remaining line allowance; 1−κ/4 suffices for either radial role. When i=2,k=0 the Gauss-band term again supplies more than enough. When i=0,k=2 this side yields (3−κ)/2 without a radial cost. The exact finite cases are in the companion guard.

By the original 3/4 radial vertex degrees, at each active radial the received power is 3(5−κ)/7=(15−3κ)/7 against actual weight and count 2. Thus every nonempty good threshold has at least (1−3κ)/7 strict net decay, positive for κ<1/3. As before at most 72 exceptional thresholds per nonzero box may be discarded at fixed cost; angular/radial logs, the 62 bin counts and arbitrarily small line-normalisation losses are absorbed in δ. This proves

    ∑_{max bin ≥ Q} ||true charge-summed box||
      ≤ C_(κ,C0,δ) Q^(-(1−3κ)/7+δ).

Finite boxes now contain finitely many *actual* charges as well, so norm summation gives compactness of this infinite-charge compression and a finite pressure norm. All its matrix entries are the actual fixed-offset scaling limits verified by the previous charged high-triangle calculation; all source/target mixing on the stated region is included. One can take e.g. κ=1/4, obtaining every allowed matching deviation up to the local fourth root and a uniform tail Q^(-1/28+δ). There is no numerical truncation or assumption that these are the only significant offsets. The threshold κ=1/3 is a sufficient limit of this particular credit proof, **not** a physical critical exponent or a demonstrated divergence at larger power.

## Verification scope

GrowingMatchedChargeCofinalPressure.lean verifies the signed extremal magnetic distance, the true signed scale-separation guard and the exhaustive modified radial credit for every rational κ=d/p<1/3; the same finite inequalities over reals follow directly (or by rational approximation with an arbitrarily small loss). The magnetic, forest and infinite-operator steps are the explicit analytical proof here, not formalized integral claims.
