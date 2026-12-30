[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# All-high-spin ordinary QSD zero-volume departure on the genuine stretched four-ray sector

The earlier small spin (1/2,1/2,1/2,3/2) certified original ordinary QSD Euclidean transition from exactly zero magnetic AL volume to strictly positive volume. Here extend that specific result analytically to the whole stretched old-spin family (j,j,j,3j), n=2j>=4 (the earlier exact n=1 case is consistent). This is not an extrapolation of a small-spin numerical fit. Exact symbolic polynomial evaluation of finitely many near-stretched tensor components, together with the actual angular-momentum multiplicity and one-defect cubic spectrum, gives the physical transition norm and its high-spin scale in closed form. The selected original one-arc branch keeps all old radial segments nonzero. No nonzero regular-volume condition is imposed on the source; its zero volume is exact at every j. No claim is made about every zero-volume source or full erasure sectors.

## Exact normalized stretched source at arbitrary n

Choose old surrounding tetrahedral oriented signs +,−,+,− as in the previous actual QSD I wedge witness, with spins (j,j,j,3j), n=2j. First three spin-j factors have unique fully stretched total spin 3j, coupled to the fourth spin 3j for the unique Gauss singlet. In the same rational basis ||e_k||²=1/binomial(2j,k), the unnormalized true root coefficients on the four old factors are

    u(k0,k1,k2,k3)=(-1)^s binomial(n,k0)binomial(n,k1)binomial(n,k2),
         s=k0+k1+k2, k3=3n−s,

and zero otherwise. This follows either by repeated exact total lowering of the fully stretched highest vector or the real maximal-spin Clebsch coefficients. Its squared physical norm is 3n+1: for each s, Vandermonde sum of the three binomial factors equals binomial(3n,s), which cancels the fourth factor's inverse weight. Thus ψ=u/sqrt(3n+1). Since the actual oriented cubic is imaginary antisymmetric in a real spin-coupled Gauss invariant basis and this singlet multiplicity is one, the genuine old AL volume is zero identically. This is a magnetic degeneracy of a nondegenerate surrounding tangent chart, not a planar vertex.

## Temporary volume spectra from actual multiplicities and symmetry

Select the actual Euclidean wedge 0,1 as before; complementary temporary spinor insertions are at germs 2 and 3 with opposite oriented contributions. First consider germ 2, actual total ray j±1/2 after the temporary fundamental insertion. The auxiliary input belongs to total spin G=1/2 of the extended source because the original root is a Gauss singlet. The actual oriented AL cubic preserves total G and the current total spin label of each genuine ray.

For ray 2 with j+1/2, the largest sum of the first three coupled spins is 3j+1/2. Its coupling to the unchanged fourth spin 3j for total G=1/2 permits precisely the largest first-three representation L=3j+1/2 (multiplicity one) and the one-unit-below representation L=3j−1/2 (multiplicity two). The latter multiplicity follows from the three one-defect highest-magnetic vectors modulo the single lowering of the stretched maximal-spin vector, since each of these spin labels is positive. Thus the multiplicity of total G=1/2 in this combined-ray branch is exactly three. In the ray 2 j−1/2 branch, only the maximal first-three spin 3j−1/2 is permitted and the multiplicity is one. As an actual scalar under total rotations, the oriented Q acts on these multiplicity spaces by an imaginary antisymmetric matrix in a normalized real spin-coupled basis. Its three-dimensional block therefore has at most one paired nonzero magnitude q_*, and its one-dimensional block is zero. Consequently Q_temp² on the nonzero part of this total G=1/2 input has a SINGLE positive value λ_n, without a need to diagonalize a large high-spin tensor matrix.

For the temporary germ 3 insertion (old 3j), the first three equal-spin factors remain permutation symmetric on the old source. In this G=1/2 sector the allowable first-three spins are 3j and possibly 3j−1, depending on the combined fourth ray label 3j±1/2. The maximal first-three representation has symmetric multiplicity, the one-below one has exactly the standard two-dimensional representation of S3 (one-defect highest-magnetic vector quotient of the three-dimensional permutation representation). Neither has a sign-representation copy. The genuine alternating four-ray cubic transforms by the sign under a permutation of the three unchanged first germs. Therefore its action on the permutation-symmetric input would have to produce a sign-representation component, which is absent. The entire temporary-germ-3 cubic annihilates this source, giving zero AL volume insertion there for all n in the family. This is an exact symmetry argument, not a large-j approximation.

## Exact symbolic row evaluation for arbitrary n>=4

The companion exact script operates on a fixed finite collection of near-stretched coordinates, not a truncated spin dynamics. Use index tuple (k0,k1,k2,m3,a,b) with the fourth old index written k3=3n−m3 from its bottom, and auxiliary fundamental indices a,b. The required actual cubic row actions use the rational spin basis 2J_x=J_++J_-, (2J_y)/i=J_-−J_+, 2J_z=2J_z, and the true signed four-triple convention. Moving the actual temporary spinor into germ 2 makes the same additional triple terms as in the earlier small-spin matrix. Each coordinate action has at most two nonzero neighboring entries for x,y, and the z action is diagonal. All rows needed for the following polynomial calculation have old indices from their respective ends at most 4 (the script checks this explicitly). Their validity therefore holds for every integer n>=4. The symbolic coefficients are genuine polynomials in n over the rationals, computed from these actual tensor actions with the root binomial factors, not interpolated sampled values.

Write R=64 Q_temp,2²=−A². The chosen auxiliary input column's fixed coordinate (0,0,0,m3=0,a=0,b=0) has exact coefficient after R and R² respectively

    r2(n)=16 n(2n+1),
    r4(n)=64 n²(2n+1)(48n³+88n²+43n+4).

Since r2 is nonzero and the genuine multiplicity analysis already proved the UNIQUE nonzero pair magnitude in this sector, we may take the exact ratio. It gives the physical signed-cubic square pole

    λ_n = r4/(64 r2)= n(48n³+88n²+43n+4)/16.

On actual source columns sqrt(|Q_temp,2|) equals R/[64 λ_n^(3/4)]. This functional calculus result does not require numerical diagonalization or guessing whether other eigenvalues occur in the high-spin carrier; the actual multiplicity and total-spin restriction supplied the relevant block.

Form the genuine fresh fundamental angular coefficient from that volume column matrix, transpose the spinor indices, subtract its scalar trace half, and project both actual incident new inner rays onto total spin j+1/2 using the exact projection

    P_+ = [(n+2) I + 4 J·S]/[2(n+1)].

The first new angular endpoint spinor is dual as in the earlier source/target transition (generator −S^T), and the second is ordinary S. The script evaluates the resulting five highest-target-magnetic-vector coefficients for fourth old magnetic index m=-3j, with the common denominator 512(n+1)^2 λ_n^(3/4) sqrt(3n+1) (overall ordinary QSD and Haar factors still suppressed). Their numerators, in the three one-old-defect rows and two zero-old-defect angular rows respectively, are

    u1=u2(first two rows)=−64 n³(n+1)(2n+1)(4n+1),
    u3(third row)=128 n²(n+1)²(2n+1)(4n+1),
    u4=64 n²(n+1)(2n+1)(4n+1), u5=−u4.

For example the first two rows have old k0=1 or k1=1, other old small-spin indices zero, both new endpoint magnetic values +1/2, fourth old index bottom. The third row instead has k2=1. The final two rows have no old small-spin lowering and the two new angular indices carry opposite physical magnetic values. These exhaust the possible components at this total magnetic weight in the projected target. All are computed by exact row propagation; at least one is nonzero for every integer n>=4. The original Euclidean wedge thus has a nonzero selected target where both incident total inner ray spins are j+1/2, so no old source radial segment is erased in that target.

## Actual target volume and transition norm

The projected true outgoing first three ray spins are l0=l1=j+1/2, l2=j, fourth still 3j, and the output is a genuine Gauss singlet by the actual invariant Euclidean contraction and ray projection. Thus their first-three total L is exactly 3j, one unit below their sum Jmax=3j+1. In the normalized one-lowering basis |i> of the three first rays, the scalar cubic q012=J0·(J1×J2) has off-diagonal elements

    (q012)_(i,j) = −i epsilon_ijk l_k sqrt(l_i l_j),

with the conventional choice of overall orientation sign. Its real antisymmetric vector is proportional to (sqrt(l0),sqrt(l1),sqrt(l2)), the unique lowered vector from the maximal-spin representation. Therefore the two-dimensional actual one-defect multiplicity has q012²=l0 l1 l2 Jmax. At the true four-ray singlet the oriented total cubic is Q=4 q012 by Gauss closure. The selected actual target spectrum is exactly

    Q_out²=16 l0 l1 l2 Jmax = n(n+1)²(3n+2)>0.

No assertion that every component of the full Euclidean output has that volume is needed; the chosen non-erasing spin tuple has this exact volume.

In the five highest-magnetic coefficients above, the first three carry physical rational spin weight 1/n and the other two have weight one. The exact weighted numerator squared is consequently

    W_high = [2 (-64 n³(n+1)(2n+1)(4n+1))²
                +(128 n²(n+1)²(2n+1)(4n+1))²]/n
                 +2 (64 n²(n+1)(2n+1)(4n+1))²
           =8192 n³(n+1)³(2n+1)²(3n+2)(4n+1)².

Gauss invariance couples this first-three spin L=3j to the old last spin 3j, distributing the total squared norm equally among its 3n+1 magnetic weights. Hence multiplication by 3n+1 converts the highest component's weight to the full output's squared norm, cancelling exactly the 3n+1 normalization of the old root. With the displayed temporary and projector denominators, the reduced true selected Euclidean amplitude (common nonzero ordinary QSD and Haar factors suppressed) has squared norm

    N_n = n³(2n+1)²(3n+2)(4n+1)² / [32(n+1) λ_n^(3/2)].

At n=1 this agrees exactly with the earlier independent small-spin result (1125/64)/(183/16)^(3/2). For arbitrary n>=4 the derivation is parameter-symbolic, not inferred from that agreement.

## Physically significant high-spin scale

Since λ_n~3 n^4 and the numerator/remaining denominator has leading coefficient 6 n^7,

    N_n/n -> 2/sqrt(3)>0.

Restore the original ordinary Euclidean factor eta^(-1) times the AL volume factor eta^(3/2), giving sqrt(eta) times the computed dimensionless amplitude up to a fixed nonzero orientation/normalization. Thus the selected original zero-volume departure amplitude has norm of order sqrt(eta n), the SAME old-spin scaling order as the usual nondegenerate Euclidean coframe word (ell=sqrt(eta j)). It is not suppressed by an additional inverse old-spin factor merely because the initial volume equals zero. The selected positive target volume has order eta^(3/2) (Q_out²)^(1/4) ~ eta^(3/2) n. Relative to the regular physical ell³ it is of order n^−1/2. It therefore leaves exact zero volume but remains in a low-volume, nearly degenerate sector in the high-spin limit. This provides a genuine original-dynamics low-volume channel even when old spins are arbitrarily large, with all old radial segments retained in the selected output. The ordinary symmetric full E/T generator still cannot cancel the one-arc output with its two-arc Lorentzian contribution from the bare source.

This is not a general bound on probability of actual smooth physical trajectories reaching such a stretched zero-volume sector; nor does it establish a macroscopic proper time for its propagation. It does show why replacing low volume by a dynamically silent local projector would not be legitimate in the original ordinary operator, even at high spin. The companion exact symbolic Python certificate checks actual near-edge tensor row coefficients over QQ[n], including the validity bounds for n>=4; the Lean leaf kernel checks the resultant polynomial factorizations, exact pole/norm identities and nonzero sign. The representation-theoretic multiplicities, S3 argument, one-defect AL cubic, physical weights and asymptotic transition are analytical. No external paper claim is being overturned.

