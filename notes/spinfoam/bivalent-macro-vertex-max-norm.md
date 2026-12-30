[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Full normalized one-band macro-star weight actually vanishes in the uniform 36/36 family; stronger sitewise K5 gain

The previous paired shape-contraction bound can be improved from J^-42 to **J^-50 per complete fixed macro colour block**, with all shape tags, all radial labels and the whole noncompact integral. The improvement is elementary but consequential: retain the true maximum of the two rim dimensions at EVERY site in the actual integrated K5 opposite-matching norm estimate, rather than replacing their product by the coarser product over rim edges. This now proves an actual **relative suppression** on the new physical uniform-star family using the already proved full bivalent diagonal, without assuming an unknown global pressure rate. Our strict lower for the very same regular 36/36 metric family is unchanged; the result separates mathematical transmission from its large-area one-band weight.

## 1. Exact sitewise exponents on the bivalent-to-macro local matrices

Use the same labels and entire shape pair contraction as bivalent-macro-matched-pair-norm.md: A input bivalent; B outgoing cap and C matched side are the only two free normalized tag indices, the other two D,E are the unique genuine nonmatching trivalent invariants. Fixed macro wedge logs AB=AC=BC=BD=BE=H+O(1), vacuum AD=AE=0, CD=p, CE=q, DE=t, for outer/middle radial logs p,t,q. Root at A as before. The original all-tag integrated norm theorem actually reads C polylog/(d_u d_v √(A₁A₂A₃A₄)), where A_i is the LARGER dimension of its two actual rim links. Its root matrix factor in the op case below is exact: the root A is a normalized a,a bivalent singlet, and across a+vacuum | a+vacuum its op norm is d_a^-1/2, not a dimension lost by a further sum.

For HS on B,C, use true opposite matching BC,DE. The four true rim maxima (at B,C,D,E) are

    H, max(p,q), max(H,p), max(H,q).

The two matching logs are H,t; A root factor has norm one. Therefore

    G_HS ≥ H+t+[H+max(p,q)+max(H,p)+max(H,q)]/2.

For operator norm B versus C, use matching BD,CE, putting the unique D tag with B, E fixed on the other side. The four actual maxima at B,C,D,E are

    H, max(H,p), max(p,t), max(H,t).

The matching logs are H,q and the genuine root bivalent gives the additional H/2. Thus

    G_op ≥ 3H/2+q+[H+max(H,p)+max(p,t)+max(H,t)]/2,

and the swapped p,q formula. The previously established true 12 matched-edge pair norm allows their per-cell geometric-mean gain G=(G_HS+G_op)/2; the local counting cost is exactly the same as in the preceding note, including true low-neighbor width bounds. No local shape or radial term is projected individually.

For all moderate radial labels O(J), clip logs at H with only uniform O(1) loss. The real SU2 triangle alternatives give the following two exact ideal cases, with all formulas stable under bounded log errors:

* If t≤H, p=q=H, then G_HS≥3H+t and G_op≥9H/2. The local cost is 4H/3+5t/6. Hence G−C≥29H/12−t/3≥25H/12.
* If t=H, p,q≤H, write M=max(p,q), m=min(p,q). Then G_HS≥7H/2+M/2, G_op≥7H/2+M. The cost is 5H/4+(p+q)/3+m/4. Hence G−C≥9H/4+(5/12)M−(7/12)m≥25H/12.

All of the actual 24 cells satisfy this, so the total gain is 50H. The extreme high hierarchy remains fully summable: by true graph connectivity all radial logs there are R+O(1), R>H. Retaining maxima gives G_HS≥3H/2+5R/2, G_op≥2H+5R/2. The independent full radial count plus face weights cost H+7R/6, hence

    G−C_independent ≥ 25H/12 +(4/3)(R−H).

The 24-cell tail gain is 50H+32(R−H); the complete unbounded dyadic sum and fixed log prefactors give a polylog correction only. Thus the already audited full radial and shape norm summation proves

    ||P_m T_h u₀|| ≤ C J^(-50) polylog J                     (1)

for EVERY fixed macro outgoing colour block m in the given boxes, all invariant tags retained. No claim is made about the pressure of the whole unrestricted sector by this upper.

## 2. Physical normalized one-band consequence, not only an absolute number

Orthogonality of output colour blocks gives the entire 36-parameter macro exterior rectangle upper J^-32 polylog (all tags included). For any family of N_J complete fixed macro colourings, its whole outgoing block norm is at most C sqrt(N_J) J^-50 polylog. In particular the exact uniform middle-star family m_b of uniform-middle-star-full-propagation.md contains Θ(J) physical colourings for integer b in [J/128,J/96], so

    ||P_star T_h u₀|| ≤ C J^(-99/2) polylog J.

Here P_star is only an exterior colour projector, not a measured restriction of the evolution. Our previous actual full diagonal bivalent return is comparable to J^-48 (pointwise-mirror-geometric-excursion.md and the genuine full radial matched return), in precisely the same h family, and in particular both ||T_h u₀|| and ρ_h exceed c_gamma J^-48. Therefore the actual complete normalized one-band outgoing vector ψ=T_h u₀/||T_h u₀|| obeys

    ||P_star ψ||² ≤ C_gamma J^(-3) polylog J → 0.             (2)

The same bound holds for the squared norm of P_star T_h u₀/ρ_h. On any one fixed macro colour block it is even ≤C_gamma J^-4 polylog. More generally any macroscopically resolved family of O(J^d) such complete colourings, d<4, has relative total weight O(J^(d−4) polylog) tending to zero. These are unmeasured original one-way amplitudes with all internal radial configurations, noncompact labels/angles and shape histories included. As the new positive lower proved, actual regular full metric cap configurations inside this star family are certainly reachable at every finite sufficiently large J; (2) concerns total probability, not exact zeros. It gives no conclusion about accumulation over arbitrarily many unmeasured bands, top principal spectral occupation, arbitrary all-colour macro families with larger count, or continuum dynamics. In particular it does not change the previous genuine multi-band positive common spectral bridge.

Verification: BivalentMacroVertexMaxNorm.lean verifies the exact local sitewise maximum arithmetic in both moderate alternatives, the stronger high hierarchy gain and the normalized total-colour exponent ledger; the prior paired graph and dyadic counting proof applies verbatim. The independent exact root-A K4 replay checks all actual four-site rim maxima and scalar exponents with representative values. Both upper and lower refer to the same original normalization, not different radial restrictions.
