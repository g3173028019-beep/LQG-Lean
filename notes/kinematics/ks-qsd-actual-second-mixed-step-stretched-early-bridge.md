[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A second genuine original mixed Euclidean transition along the near-stretched balancing route

The exact first mixed wedge from the old stretched (j,j,j,3j) zero-volume root was nonzero, but that alone did not establish successive original operator moves toward balanced geometry. Here prove an actual SECOND mixed Euclidean step at high spin directly on the first-step output's central intertwiner, without re-preparing a chosen regular shape. The two real wedges share the large ray, so their actual radial order is unique and their intermediate spin labels remain visible in the final graph. Hence this is a nonzero selected two-successive-E component of the genuine full ordinary symmetric H squared, not just independent kinematic availability of each step. The result is a genuine finite-depth high-spin early-bridge result; it does not prove an order-j autonomous route to nondegenerate geometry.

## Actual first output as the D=1 source

Write n=2j. The earlier exact first mixed arc attached to small ray 0 and large ray 3, taking current colors to the doubled tuple (n+1,n,n,3n−1). The first-three maximal-spin lowering deficit is D=1. The previous exact highest-weight coefficients of the SELECTED genuine output have zero row-0 defect and opposite row-1 / row-2 one-defect coefficients. After the real plus/minus radial recouplings, its normalized central highest intertwiner is therefore proportional to

    u = e_(0,1,0)−e_(0,0,1),

in the genuine rational basis of these three current spins. The previous outer radial endpoint multiplicity stays fixed. This uses the actual first output, not a new chosen coherent shape. Its first-three highest spin is L=(3n−1)/2, equal to the new big ray's spin.

The unnormalized source highest weight has physical squared norm 2/n. Coupling to the fourth current spin L to make the genuine singlet therefore gives total unnormalized squared norm (2/n)(2L+1)=6. Its exact rational tensor coefficients are obtained by genuine collective lowering. If k0,k1,k2 are the first-three small carrier lowering indices, s=k0+k1+k2−1, and the fourth index measured UP from its bottom equals s, then the old coefficient is

    (-1)^s binomial(n+1,k0)
        [ binomial(n−1,k1−1) binomial(n,k2)
          −binomial(n,k1) binomial(n−1,k2−1) ],

and otherwise zero. This follows by applying the total lowering polynomial to the two highest one-defect terms; the binomial factors are the actual rational spin ladder coefficients. Divide by sqrt(6) for the normalized input.

Select the next genuine wedge between small ray 1 and large ray 3, with the same balancing choice: ray 1 spin up by 1/2, ray 3 down by 1/2. The temporary complementary germs are now 0 and 2. Both remain entire genuine original spin factors, including the auxiliary open fundamental. The target tuple is (n+1,n+1,n,3n−2) in doubled spins; its first-three defect is D=2. This is again a non-erasing target.

## Controlled interpolation of the TRUE temporary AL volume, not a numerical spectrum fit

For either actual single-spinor temporary complement in the D=1 source, the allowable open total-spin g=1/2 branches have first-three defects from {0,1,2}. The near-stretched spectral theorem and its genuine temporary zero-cluster refinement give the following spectrum of Q_temp²/n^4: exact zero levels plus nonzero values at O(n^−1/2) distance from 3 or 12. This follows from the actual closed cubic ladder 4ω(2p−D_L), ω/n²→sqrt(3)/4, and the genuine actual open correction of O(n^(3/2)) on these fixed defects. The possible single-spinor small zero cluster stays EXACTLY zero (not merely small), as already proved from true multiplicity and parity. These estimates are uniform on the actual bounded-multiplicity intermediate carrier.

Consequently an ordinary Hermite interpolation polynomial of x^(1/4) at the two nonzero LIMITING poles gives a true absolute volume approximation of error O(1), enough to retain the genuine nonzero amplitude of order sqrt(n). Set

    P(x)=A(x)+sqrt(2) B(x),
    A(x)=(52/81)x−(10/81)x²+(7/972)x³−x⁴/8748,
    B(x)=(53/1296)x−(155/5184)x²+(49/7776)x³−(41/139968)x⁴.

The exact checked identities are P(0)=0, P(3)=1, P'(3)=1/12, P(12)=sqrt(2), P'(12)=sqrt(2)/48. Thus 3^(1/4) P(x) matches both value and derivative of x^(1/4) at 3 and 12. A fixed-neighborhood twice differentiable remainder gives error O((x−3)²) or O((x−12)²) on each corresponding true nonzero spectral piece. The actual near-zero spectral cluster is exactly zero, where both functions are zero. The genuine functional calculus therefore gives

    sqrt(|Q_temp|) = n * 3^(1/4) P(Q_temp²/n^4) + O(1)

in operator norm on the relevant actual auxiliary g=1/2 carrier. This is not a replacement of the original AL volume by a low-mode interpolation fitted to random numerical data. Its error is controlled by the actual prior temporary spectral estimates, and the polynomial matches the actual exact zero level. The normalized old source tensor, the spinor trace contractions, and the actual target spin projectors are bounded operations of fixed norm. Hence the genuine projected Euclidean volume coefficient vector differs in physical norm by only O(1) from the polynomial-evaluated coefficient (conventional physical eta factors/ordinary nonzero prefactors suppressed throughout).

## Exact polynomial row certificate for a selected target component

Write R=64 Q_temp² with the same genuine integer tensor action as the earlier exact source computations. For complements 0 and 2 take the actual difference with the wedge orientation sign. For each p=1,2,3,4 form the full true coefficient from R_0^p−R_2^p, performing the spinor transpose and tracefree contraction, then the exact plus ray-1 projection and minus large-ray-3 projection. The latter projection denominators on this current tuple are 2(n+1) and 6n, respectively, before the common half trace and normalized old-source factor sqrt(6).

In the actual final target first-three highest magnetic weight L'=(3n−2)/2, choose one raw tensor coordinate with old small-ray indices (0,2,0), fourth old index at its bottom, first new dual spinor up and second new spinor up. Its true physical magnetic weight is 1/binomial(n,2) in the rational basis. The companion polynomial code evaluates every actual neighboring tensor row required for this coordinate, over exact integer polynomial arrays with a common factorial denominator (NOT numeric n samples, not a numerical spectral fit). Required small end indices are at most 11, so the symbolic row formulas are valid for all sufficiently large integer n (n>=12 suffices). After the two genuine projections, the resulting coefficient polynomials U_p have degree 4p+2 with the exact leading coefficients, divided by 64^p, respectively

    -96, -1152, -13824, -165888 = -8 * (12,12²,12³,12⁴).

The highest coefficient depends on actual old intertwiner lowering amplitudes and both complementary volume insertions. The exact array code checks these leading integer values. Thus after the true spectral factor n 3^(1/4) P(R/(64n^4)) and the required projection denominators, the leading numerator is governed by

    sum_(p=1..4) (-8*12^p) [coefficient of x^p in P]
       = -8 P(12)=-8 sqrt(2).

This is independently checked in Lean using exact rational parts of A and B. In particular the true selected rational-coordinate coefficient of the polynomial-evaluated projected vector is

    c_n = -n/3^(5/4)+O(1).

Here the common nonzero Euclidean/Haar prefactors are suppressed as before; the coefficient includes the normalized current old source sqrt(6), trace factor 1/2 and both ray projection denominators.

## Actual high-spin nonzero second-step norm and genuine two-step word

The polynomial-evaluated output is a genuine Gauss singlet after the actual invariant trace and color projections. Its first-three total spin is L'=(3n−2)/2, coupled to the final large ray with that spin. The above single highest-magnetic tensor coordinate alone gives the physical squared norm lower bound

    (2L'+1) |c_n|² / binomial(n,2).

There are precisely 2L'+1=3n−1 equal-norm magnetic weights of the true singlet pairing. Thus the selected polynomial-vector norm squared divided by n has positive lower limit at least 2/3^(3/2). The genuine original Euclidean selected output differs in norm by O(1), from the rigorous temporary-volume Hermite approximation. It follows that

    liminf_(n→∞) ||actual second Euclidean selected output||² / n
         >= 2/3^(3/2) >0

in these reduced volume-insertion units. Restoring the ordinary physical Euclidean scale sqrt(eta) gives a nonzero genuine second-step amplitude of the natural order sqrt(eta n) (at least in this channel). We have not claimed its complete norm constant or a uniform arbitrary-D extension. This is a proof of actual nonzero behavior, not a fitted test of a few high-spin values.

Most importantly, the selected first-step intermediate ray labels and arc order are physically retained in the SECOND actual graph: the previously raised ray 0 is not touched by the second wedge; the previous inner large-ray segment now lies between the two real nested arcs and retains its exact first-step color. The two wedges (0,3) and (1,3) share the same actual large germ, so their order is not identified by disjoint-wedge commutation. Thus the selected final actual two-arc graph and its intermediate ray colors distinguish the exact first-step channel rather than allowing a different first-step spin branch to contribute and cancel it. The computed second actual volume source is precisely the selected first-step intertwiner, with its actual older radial multiplicity untouched, not an independently re-prepared state. Hence the corresponding bare-source to two-arc matrix element of the actual sequential original E E word is nonzero. For the full ordinary symmetric H on this compatible retained chart, its H² bare-to-two-arc grade component can only come from E E: true E changes grade±1, T changes±2, and no grade-zero factor exists here. Other E ordering or spin branches do not contribute to this chosen radial ordered target. Thus this is also a genuine nonzero two-arc component of the FULL ordinary H² action.

With a fixed genuine positive-volume spectator, the common density Θ=−2 W H W also has a nonzero selected TWO-step Θ² matrix component: the initial zero-local-volume source has positive total V from that spectator; the fixed selected intermediate D=1 local output has one actual nonzero volume eigenvalue (two-dimensional signed spectrum ± with equal absolute values), so the genuine intermediate V factor in Θ² is a common strictly positive multiplier on this selected channel. The final total-volume W factor is injective there because the spectator volume remains positive. This does not identify the corresponding positive spectral K evolution or prove long-time propagation, but the shared-volume graph-changing matrix itself genuinely supports two consecutive moves through this early balancing bridge.

This result advances the actual original dynamics from a single exact zero-volume departure to a genuine two-step high-spin original word on its real first-step output. Later near-stretched defect transitions and full finite proper-time recovery are still independent tasks; the controlled regular portion of the route was proved separately. Lean checks the exact Hermite values and derivatives and the leading rational/radical coefficient combination; the actual parameter-polynomial row certificate is exact Python integer polynomial arithmetic, and the temporary spectrum bound, volume approximation, norm lower bound and genuine graph-grade interpretation are analytical.

