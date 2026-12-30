[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual near-stretched zero-ladder leading Schur cancellation and fourth temporary volume insertion

The true open cross-L perturbation was shown to be O(√j d^(3/2)) and its low signed cluster O(d³/j), with all actual equal-current-small-color zeros protected by exchange. For the actual equal-LEADING-small-color family, including bounded or growing unequal shifts produced by original mixed wedge histories, we can go further: the apparent leading cross-L Schur matrix at order j^-1 cancels in the real transverse oscillator charge pairs. This controls the true low fractional volume at the next order, even without exact exchange symmetry of the current colors. The result is particularly useful for the first potentially nonzero full ordinary Lorentzian trace coefficient, whose computation otherwise would have to keep a leading j^-1/2 true low-volume correction.

## Actual cross-L leading matrix on the normalized true highest carriers

As before put k_i=j+δ_i for the three small rays, with |δ_i|≤Cd along the actual non-erasing original path, and admissible defects D_L≤Cd. Take d=o(√j) here so the old true/oscillator comparison O(d²/j) tends to zero. Write the full Q=A'+E_cross, where A'=4q012+E_parallel is the exact L-preserving reference of the previous result. It has an EXACT isolated zero in every even defect block, none in odd blocks, and the true high spectral gap ≥c j². The L-preserving correction is retained; it is not discarded in the real operator.

On the degree-D normalized first-three highest occupation sector the actual identity for T_- gives, after division by √j,

    T_-/√j = i√2 R_δ + O(d³/j),

where projection to the next true highest spin L−1 is understood. Here on the limiting two transverse Fock modes

    R_δ = sum_i a_i† (δ_(other2)−δ_(other1)
                             +N_(other1)−N_(other2)),

with the cyclic indices as in the exact T_- identity. The old three-mode a_i are projected to the real equal collective transverse plane; explicitly the cubic terms mean a_i† a_l† a_l on this transverse space. Collective components created by the formal product vanish under the final highest-kernel projection. The estimate follows from the exact longitudinal differences and actual HP ladder comparison: normalized J_i^-/√j differs from √2 a_i† by O(d^(3/2)/j), times the true O(d) longitudinal bound; the true old/new highest-kernel isometries differ from the equal transverse inclusions by O(d^(3/2)/j), giving at most O(d³/j) after multiplying by ||R_δ||=O(d^(3/2)). These are estimates on the actual highest multiplicity spaces, not freezing the coupled magnetic carrier.

For a genuine fixed allowed total open spin g and fourth spin, the cross-L scalar entry of T·G is a fixed Wigner--Eckart recoupling scalar times this highest T_- block. Indeed the rank-one first-three vector coupling L→L−1 has spin multiplicity one, and coupling each L to the fourth ray for this actual g also has multiplicity one; the remaining central multiplicity map is therefore exactly the same highest T_- map with a single scalar. This scalar is uniformly bounded by C_g: the stacked transition norm ∑ T_a*P_(L−1)T_a is determined by the single highest lowering component, and the true G generators have bounded norm g. Any fixed phase convention for the scalar can be used. No explicit numerical recurrence for the scalar is required for the cancellation, which holds for arbitrary values of the two adjoining recoupling scalars.

After the actual highest identification, A'/j² differs from the leading transverse oscillator charge operator A∞=ν(N_+−N_-), ν=4√3, by O(d²/j). This includes the actual E_parallel/j²=O(d/j). Thus the true even-defect zero vector is within O(d²/j) of its normalized leading zero vector z_D, using the uniform nonzero scaled gap and compatible real zero-vector phases. On an odd-defect block the actual inverse (A'/j²)^(-1) differs in norm from A∞^(-1) by O(d²/j); there the old and true perturbed operators are invertible. The leading charge-zero z_(2r) in the real transverse modes b1,b2 is the normalized radial vector

    z_(2r) proportional to (b1†²+b2†²)^r |0>.

These are standard exact transverse oscillator vectors of the proven actual contraction, with m=0 and no collective occupation. They are real and invariant under all transverse orthogonal rotations/reflections.

## The limiting Schur coefficient cancels in two independent charge pairs

The true zero-block effective matrix is

    L_eff=−P' E_cross R' (A'_(R'))^(-1) R' E_cross P',

where P' is the real exact zero projection of A'. By the previously proved actual tridiagonal/imaginary-antisymmetric structure its diagonal vanishes, and an entry between distinct even D,D+2 uses ONLY the odd middle defect D+1. Multiply that entry by j. In the above normalized true-to-leading maps its candidate leading coefficient is a product of the two actual bounded recoupling scalars and, up to the immaterial i factors, the transverse expression

    < R_δ* z_(D+2), A∞_(D+1)^(-1) R_δ z_D >.

The R_δ here raises degree by one; its adjoint lowers degree by one. We now prove that this expression is EXACTLY zero for every fixed shift tuple δ and every even D, at the level of the leading oscillator matrices. This is not a cancellation of the whole actual finite-j Schur matrix.

Split R_δ=R_lin+R_cub. The first is the real linear transverse creation direction r_δ·b† from the δ differences. On a radial z_D it produces only signed charges ±1. Its adjoint on z_(D+2) is proportional to the very SAME real vector: for the unnormalized radial polynomials, ordinary annihilation gives

    b_i (b1†²+b2†²)^(r+1)|0>
          =2(r+1) b_i† (b1†²+b2†²)^r|0>.

Normalization only changes the real proportionality factor. Thus the two linear-channel intermediate vectors are real proportional within the ±1 charge pair.

The cubic part is the real operator sum_i a_i†(N_(other1)−N_(other2)), projected to the transverse modes. It is invariant under the genuine cyclic permutation of the three equal-leading ray directions, and odd under a transposition. These statements follow by permuting the exact cyclic formula. This permutation action on the real transverse plane is a rotation by ±2π/3 or a reflection. The cubic operator consists of two creation and one annihilation factors, hence can carry only rotation charges ±1 or ±3. Acting on radial charge zero, cyclic invariance excludes ±1. Therefore R_cub z_D belongs to the charge pair ±3, and is odd under reflection. Likewise R_cub* z_(D+2) belongs to that same odd pair. The ±3 real charge-pair plane has a one-dimensional reflection-odd real line (or is absent at low degree), so these two real vectors are proportional there as well. No assertion about their individual coefficient being nonzero is needed.

The actual limiting inverse A∞^(-1) preserves each absolute nonzero charge pair and is imaginary antisymmetric in its real two-mode basis; the ±1 and ±3 pairs are orthogonal. Its contraction between two real proportional vectors in either pair is identically zero. The cross terms between the two pairs vanish by orthogonality. This proves the full displayed leading Schur cancellation. The actual unequal current colors are represented by δ in the LINEAR channel, rather than being replaced by exact equality, and their contribution cancels separately.

## Quantitative actual small-cluster improvement

The normalized actual compared cross matrices have norms O(d^(3/2)) and errors O(d³/j). The actual zero vectors and normalized odd inverse have errors O(d²/j). Replacing all those factors in j times the genuine effective entry therefore costs at most

    C [d³/j * d^(3/2) + (d²/j)d³]
        ≤ C d^5/j.

All candidate leading terms vanish as just proved, including for the actual bounded recoupling scalar values (which need not converge). Thus the true effective signed low matrix has norm ≤C d^5/j², since it remains a fixed bounded-g nearest-neighbor ladder and its actual diagonal is zero. The true invariant graph compression remainder is controlled by the previous cross-L Schur error

    O(||E_cross||³/j^4)=O(d^(9/2)/j^(5/2)),

smaller than the displayed bound. We conclude for the true complete ordinary temporary cubic in this near-stretched family

    |λ_low|≤C d^5/j²,
    ||v_low||≤ C d^(5/2)/j,

uniformly for d=o(√j) with fixed bounded open spin. This improves the preceding true low volume O(d^(3/2)/√j) by d/√j and in particular gives O(1/j) at fixed defect. Equal CURRENT three small colors still have exact true zero by the independent exchange index; the new bound is for real unequal small shifts along the original balancing histories and their finite temporary carriers. It need not hold for macroscopically unequal small colors.

## Genuine fourth volume insertion bound

For up to FOUR actual bounded auxiliary spinor insertions on the common non-erasing carrier, all the true corner cubics satisfy this new low-volume estimate. The signed cubic mixed differences of orders one, two, three and four cost respectively O(j^(3/2)√d), O(j), O(1), and exactly zero, by expanding the true alternating triple distinct-ray polynomial. The fourth mixed difference of a degree-three polynomial is identically zero, including any repeated ray assignments.

For the smooth high-volume f(A) with A=Q/j², all first FOUR uniform operator derivatives are available from the same Fourier representation. In the four-variable corner interpolation, the normalized first, second and third derivatives carry O(√(d/j)), O(1/j), O(1/j²). The integrated fourth derivative chain rule consists only of their partitions of four: four first derivatives; one second and two first; two second; one third and one first (no fourth derivative of A). Restoring the volume factor j gives a high-volume fourth difference at most

    C j[(d/j)^2 + (d/j)/j + 1/j² + √(d/j)/j²]
      ≤ C d²/j.

Each of the sixteen true corner low pieces has norm ≤C d^(5/2)/j and must still be retained. Thus the complete genuine dimensionless fourth insertion difference satisfies

    ||Δ⁴ v||≤ C d^(5/2)/j

on the same actual common bounded-open-spin chart, including its real Clebsch channels. At fixed defect this is O(1/j), while the earlier true third difference was O(j^-1/2). The smooth high derivative estimates can therefore be used to third order in the auxiliary perturbations at fixed defect without a low cluster term of that same j^-1/2 scale. This narrows the required actual leading Lorentzian coefficient computation: its first surviving longitudinal trace terms can be obtained from genuine smooth corner expansions to that order, although this packet does not compute that full exterior coefficient or show a realized positive-frequency resonance.

The Lean leaf checks the possible cubic rotation charge/parity, disjoint charge pairs, and the exact proportional skew-pair cancellation over a general commutative ring, plus the scale arithmetic. The true Wigner--Eckart reduction, real oscillator radial/reflection representations, uniform actual Schur remainder and higher insertion estimates are analytic.

