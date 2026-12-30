[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Smooth cutoff intertwiners remove the raw polynomial loss from actual positive-frequency trajectory comparison

The previous direct true-frequency comparison demanded unusually strong geometric leakage, an integrated O(o(j^−6)) norm for the ordinary original Lorentzian raw bound O(j^5) and the j factor of physical scalar evolution. That bound applied the raw original operator to the unregular part of a reference vector. Here avoid applying it there altogether: use a smooth regular spectral cutoff as an approximate rectangular intertwiner between the bounded reference and the true raw physical operator. On its range the actual original word agrees to arbitrary order with the reference; all other errors are commutators of the bounded reference, one of which is naturally O(j^−1) on slow magnetic variables. The physical j time factor cancels that loss exactly. **At each fixed physical mesh the sufficient trajectory regularity condition is now only integral of its actual geometric leakage tending to zero, with no old-spin inverse power rate required.** This applies to every earlier original-space self-adjoint extension and actual generalized infinite unit-lapse rigging dilation. Genuine full graph action outside the chosen chart need not be evaluated to compare, provided it agrees on the selected high-spin original core. The latter condition outside the previously identified compatible graph sectors is not asserted to hold automatically.

## Three genuinely separated magnetic collars

Let A be the actual normalized squared frequency of the original ordinary QSD I E/T words plus the selected homogeneous scalar. Let B be the bounded smooth reference of the earlier genuine old-middle chart. On a fixed mesh with j high, B's actual full local word has bounded ad_(j O_i)^r B for all prescribed finite r, where O_i are the genuine normalized current innermost spin Casimirs and signed AL cubic on each old star, on the full regular-capped history Hilbert. They commute within their guard family and with true graph degree (the signed cubic preserves current spin labels). These are the same verified commutator inputs used in the earlier direct physical trajectory estimate.

Choose inner sharp regular Q_0, larger sharp regular Q_1, and an outer regular band P with nested fixed positive spectral margins. Define C as the product over all those actual slow variables of fixed smooth real spectral cutoffs with values in [0,1], identically one on Q_1 and supported strictly in P. In particular C Q_1=Q_1 and the entire range of C lies in P, the inner part of the previously established true raw/regular word agreement. The separation allows all the fixed fundamental spin shifts/short nested E/T words.

The previous proof of bounded [j O_i,B] and its higher versions immediately gives

    ||[B,C]|| <= C_mesh/j.

For each individual smooth scalar cutoff this follows from the ordinary Fourier commutator integral, ||[B,f(O_i)]||<=const_f ||[B,O_i]||; sum the finitely many product terms. No unbounded O_i norm enters. The uniform bound is over all actual depth cutoffs, as before. More strongly, on Q_1 strictly separated from the complement of C=1, the true reference connecting these slow spectral intervals is superpolynomially small by its bounded higher ad_(j O_i) B. Thus

    ||[B,C] Q_middle|| <= C_(mesh,N) j^−N

for a sharp intermediate Q_middle containing Q_0 with an additional positive margin and strictly inside the C=1 region (choose the initial nested intervals wide enough). This uses the exact identity [B,C] Q_middle=(1−C)B Q_middle. There is no derivative of a hard projector required. Similarly the bounded functional calculus of any fixed compact smooth h gives ||[h(B),C]||<=C_h/j.

Choose actual finite depth box D=P_R with R_i sufficiently beyond the previous true physical proxy cone, of size O_mesh,T(j), where the constants include the physical mesh/elapsed interval. The actual graph degrees commute with C. The reference B has finite graph shifts, so [B,D] acts only near the true depth box boundary, has bounded norm, and is applied below only to vectors whose true depth-norm exterior near that boundary is already superpolynomially small. We retain ALL actual magnetic labels in this depth box. The product C D is not a selected angular-mode compression.

## Exact rectangular approximate intertwiner

Let A_ext be any actual self-adjoint extension on the original infinite chart, or A_tilde in any of the actual generalized unit-lapse dilations. In the latter case J is the original-gravity isometry; in the former J=I. Define bounded T=J C D. Its range is supported at finite depth in the original genuine high-spin volume collar. Hence it lies entirely in the true finite-history core of the extended operator and

    A_ext T= J A C D.

This follows from the earlier equality on the original raw core, including all compatible actual parent contributions. For a still larger original full graph operator it holds IF its genuine core word agrees here: a non-erasing high-spin active segment cannot be removed or restored from zero by a fixed fundamental shift, and the previous parent recognition theorem covers the selected compatible nested sectors. The present result does not by itself construct a self-adjoint erased-graph operator or establish absence of every possible external parent in an unrestricted chart.

Now use the exact identity

    A_ext T−T B
       = J [(A−B) C D + [B,C] D + C [B,D]].

The first term is applied ONLY in the original regular range P. There the previous true raw/regular word comparison gives operator norm O_N(j^−N), with ample cutoff separation. In particular the original unbounded raw O(j^5) estimate is never multiplied by a geometric leakage norm. The other two terms are bounded reference commutators, including the actual depth cutoff contribution. Neither requires any domain information for arbitrary unregular raw reference vectors: T always sends them to a valid finite original core.

For z not real, on the full reference space the exact rectangular resolvent identity is

    (z−A_ext)^−1 T−T(z−B)^−1
       = (z−A_ext)^−1 (A_ext T−T B)(z−B)^−1.

The actual target resolvent has norm at most 1/|Im z| for every self-adjoint extension or rigging dilation, independent of its behavior outside the chosen chart. Apply this to the initial genuine finite-history regular u, or the actual bounded-reference positive spectral wave y_B(φ) with the previous established depth cone and resolvent tail estimates.

For the depth commutator term the existing separated-depth resolvent result gives arbitrary inverse powers of j times a finite inverse imaginary power, because its nonzero inputs are near the boundary O_mesh,T(j), far outside the wave's genuine local graph-degree cone. For the magnetic term split D R_B(z) ξ at Q_middle. The interior commutator action is O_N(j^−N); the outside norm is controlled by the previous separated-resolvent bound between Q_0 and the wider Q_middle:

    ||(1−Q_middle) R_B(z) ξ||
        <= C_N j^−N |Im z|^−m + |Im z|^−1 ||(1−Q_0) ξ||.

D commutes with these actual magnetic spectral projectors, and ||[B,C]||<=C/j. Therefore the only non-superpolynomial error in the rectangular resolvent comparison is

    C/j |Im z|^−2 ||(1−Q_0) ξ||.

Integrating any sufficiently high-order almost-analytic extension of a fixed compact smooth h in z (all other inverse imaginary powers are finite fixed orders) gives

    ||h(A_ext) T ξ−T h(B) ξ||
        <= C_(mesh,T,h,N) j^−N + C_(mesh,h) j^−1 ||(1−Q_0) ξ||.

This is the key difference with the earlier direct intertwiner J: the true unbounded raw operator is never allowed to act on escaped magnetic amplitudes, and the reference cutoff costs a genuine slow-variable derivative instead of raw polynomial growth.

## Physical time evolution now needs only vanishing integrated leakage

Use the actual positive filter f and real compact g equal to sqrt on its support. Define as before

    y_ext(φ)=exp(−ij φ g(A_ext)) f(A_ext) J u,
    y_B(φ)=exp(−ij φ g(B)) f(B) u.

For actual generalized unit-lapse rigging, this is the very same negative-p preparation with auxiliary sqrt(|p|)f(p²/ell^4) profile established already. The genuine initial raw/proxy wave is compared through T:

    ||f(A_ext) J u−T f(B)u||
       <= ||f||∞ ||(1−C D)u||
                    + O_N(j^−N) + C j^−1 ||(1−Q_0)u||.

The preparation has finite old-history budget and initially guarded norm (arbitrary moment localization in previous examples), so this tends to zero. Rectangular physical unitary Duhamel gives

    ||y_ext(φ)−T y_B(φ)||
       <= initial error + j integral_0^|φ| ||(g(A_ext)T−T g(B))y_B(±s)|| ds
       <= o_j(1)+C_mesh integral_(−T)^T ||(1−Q_0)y_B(s)|| ds.

The physical-time j multiplier has canceled exactly the j^−1 smooth-cutoff commutator. No j^5 raw growth factor and no other factor of j survive in this main leakage term.

We must also compare the cutoff target T y_B to the actual J y_B and not only show closeness after discarding a large component. Depth loss is uniformly superpolynomially small from the previous actual proxy depth cone. Let F(φ)=||(1−C)y_B(φ)||. Since C=1 on Q_0, F(φ)<=||(1−Q_0)y_B(φ)||. Moreover F is uniformly Lipschitz in physical scalar time, independently of j on the fixed mesh: conjugate (1−C) by the reference physical unitary and use

    ||d/dφ [exp(ijφg(B)) C exp(−ijφg(B))]||
          <= j ||[g(B),C]|| <= C_mesh.

The input norm is bounded, so the same holds for F. If its integral tends to zero on a fixed compact nonzero interval, its maximum on that interval tends to zero: a nonzero peak consumes a triangular area of width bounded below by its height divided by the common Lipschitz constant (one-sided at endpoints if needed). This bound uses the smooth cutoff norm, not an unjustified Lipschitz estimate for a sharp spectral leakage. Thus

    integral_(−T)^T ||(1−Q_0)y_B(s)|| ds ->0

alone suffices for uniform ||y_ext(φ)−J y_B(φ)||→0, for all the genuine original self-adjoint extensions and generalized unit-lapse riggings. The actual positive filter normalization succeeds at each fixed mesh as before. Pointwise in-time convergence of the bounded leakage at almost every s is now sufficient by dominated convergence, without having to track any inverse-j convergence rate. In a simultaneous spatial refinement the finite C_mesh constants still have to be included; in the previous sequential mesh/high-spin scheme the old-spin choice can be made after each physical mesh. The old demand integral=o(j^−6) has been replaced with ordinary vanishing geometric escape probability integrated in norm.

This weakens the genuinely remaining physical problem by six old-spin powers. It does not prove actual proxy geometric regularity over the required fixed nonuniform physical T; rather, a realistic concentration-in-probability result will now suffice instead of super-high moment control. All bounded actual geometric measurements and the explicit original-range failure probability in generalized rigging follow the resulting norm convergence. The independent self-consistent reference trajectory comparison remains another route. Lean checks approximate cutoff intertwining, resolvent identity, separated error and exact j cancellation; smooth reference commutators, depth/volume spectral analysis, almost-analytic and finite physical-time comparison are analytic.

