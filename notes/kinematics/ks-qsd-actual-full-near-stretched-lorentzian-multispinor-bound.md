[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual full ordinary QSD Lorentzian upper bound through near-stretched multiple temporary spinors

The preceding direct ordinary Euclidean source bound used the genuine single auxiliary spinor, with its exact zero cluster. The subsequent effective low-cluster result also controls all fixed bounded multiple temporary spinors in the original nested Lorentzian word. Here combine the high/low pieces to bound ACTUAL full ordinary E and T actions near stretched old colors, without smoothing away any actual small eigenvalue. This is an upper bound, not an assertion that T attains it or that E alone determines the full trajectory.

## Genuine multidirectional temporary spectral differences

Fix a comparable-spin near-stretched old local chart, with old three small spins of order j and the compensating fourth of order j. Let d≥1 bound the old defect plus a fixed allowance for all finite spin shifts in one ordinary E/T word. On a true inner-history cap m=o(j), one can take d=C(1+m) with fixed C, since each non-erasing true arc changes each ray by a bounded spin. All actual intermediate auxiliary total-spin g are bounded by a fixed constant depending only on this finite original word, not j or m. At any such intermediate block, Q=A+E with A the corresponding first-three signed cubic and ||E||≤C j^(3/2)√d. Its true signed spectrum consists of the high part |Q|≥c j² and a low part |Q|≤C j d; the low estimate follows from PEP=0 and the effective graph compression, and holds even if the low eigenvalues are not exact zeros.

For any one true added auxiliary spinor, compare the old and temporarily augmented ray generators in the common tensor carrier, retaining every irreducible current-spin block and the bounded magnetic labels. The old Q includes the identity on the newly inserted spinor; the new Q replaces the actual selected ray by its combined old+auxiliary generator. The difference is the true finite-spin shift times cross products of the remaining old ray generators. The previous near-stretched angular estimates give its norm ≤C j^(3/2)√d on this common carrier. For cross products involving the fourth ray use J3=G−J0−J1−J2, where G is a bounded actual total-spin generator on every fixed temporary sector. Ordered self terms have norm O(j) and are included in this bound. Both old and new spectral claims above apply on the common carrier, by decomposition into their own actual bounded total-spin and current-ray-spin labels. They need not have the same low projections.

Choose a smooth real f vanishing on a fixed neighborhood of zero and exactly sqrt|x| above the gap margin |x|≥c/2 in scaled units. For large j, define the dimensionless actual volume v(Q)=sqrt|Q| as

    v_hi(Q)=j f(Q/j²),
    v_lo(Q)=sqrt|Q| 1_(|Q|<c j²)(Q).

Here c is chosen smaller than the common high gap. Both pieces sum to the EXACT actual volume; d=o(j) guarantees all true low levels are in the vanishing region of f. The dimension-free smooth Lipschitz estimate from the previous Fourier derivative argument and the true spectral low bound give

    ||v_hi(Q_new)−v_hi(Q_old)|| ≤ C √(j d),
    ||v_lo(Q_new)||+||v_lo(Q_old)|| ≤ C √(j d).

Thus the complete true ordinary temporary insertion difference, including its unsmoothed low-volume piece, obeys

    ||v(Q_new)−v(Q_old)|| ≤ C √(j d).

The same estimate holds in the rectangular graph description after contracting with any fixed genuine spinor/holonomy matrix implementing the insertion, since this contraction has fixed norm and the true graph-channel neighbor counts of the fixed word are bounded. This generalizes the earlier direct single-spinor estimate to real bounded larger temporary spin, without claiming differentiability of the larger low cluster. It also applies separately at the finite number of intermediate steps inside one original K word. The full actual volume norm on all these near-stretched local blocks remains ||v||≤C j√d by the signed cubic bound.

## Full nested original word estimate

Use the established original normalization and definitions from ks-qsd-full-raw-lorentzian-nested-holder-growth-and-guard. In dimensionless angular units, the complete ordinary E forward block e is the finite sum of true volume insertion differences and bounded fresh angular factors, so ||e||≤C √(j d), now also on all bounded temporary source blocks needed by K. Its true inner K block is k=[v,e], up to the fixed normalization; do not replace either endpoint volume with a scalar. The triangle inequality and the actual volume norm on the shifted true target/source fibers give

    ||k||≤C (j√d)√(j d)=C j^(3/2)d.

This is already an improvement over the earlier unrestricted O(j²) estimate at fixed defect. Each true outer K-insertion difference can be bounded by the two genuine K norms, because exterior temporary spinor/segment multipliers have fixed norm and all involved shifted spin blocks obey the same near-stretched bounds. Thus each costs at most O(j^(3/2)d). The third ordinary exterior factor is a true volume insertion difference of norm O(√(j d)), not O(j√d). For the full ordinary two-arc Lorentzian forward word t this proves

    ||t||≤C j^(7/2)d^(5/2).

This estimate retains ALL actual original Lorentzian wedge terms, and all their magnetic channels, before summing fixed word coefficients; it does not assume that the low effective Schur coefficients vanish. The symmetrized actual reverse actions satisfy the same bound on true input/output blocks with d increased by a fixed constant; finite no-erasing history row/column neighbor counts give the corresponding local grade-block operator estimate including orthogonal radial multiplicities.

Restoring physical units v_phys=eta^(3/2)v, E_phys=√eta e, K_phys=eta k and the original exterior factor eta^(-3) gives

    ||H_E||≤C√(eta j d),
    ||H_T||≤C√eta j^(7/2)d^(5/2).

At fixed defect and fixed ell=√(eta j), the real full ordinary near-stretched H=E+T satisfies ||H||/ell≤C(1+j³), improving the prior unrestricted O(j^(9/2)). The new T-bound is superior to the unrestricted one when d=o(j^(3/5)), and does not improve it for every sublinear d. One may take the minimum of the two valid bounds. None of this proves that the Lorentzian dynamics remains large or that it remains small on the actual physical near-stretched packet: further genuine K-insertion cancellations are not controlled by these triangle inequalities. No assertion of a uniform macro-time evolution, essential self-adjointness of the full T word, or restoration of the stretched sector from Euclidean-only propagation is made.

The Lean leaf verifies exact rectangular high/low subtraction, expansion of the two-sided K difference, and doubled angular power arithmetic. The genuine multi-spinor spectral difference and full physical norm estimates are analytic, using the real AL temporary volume and bounded open-spin structure from the preceding packets.

