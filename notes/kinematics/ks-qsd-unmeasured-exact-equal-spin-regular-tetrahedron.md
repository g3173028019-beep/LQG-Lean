[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# All 3j original arcs: a genuine unmeasured regular equal-area tetrahedron at terminal proper time

**What changes.** The small fixed ε order-j result can be extended to **exactly 3j**. For every fixed positive Immirzi β and all sufficiently large integer j, a finite complete retained original ordinary E/T chart with a genuine autonomous positive-clock preparation takes the tagged bare stretched (j,j,j,3j) zero-volume cell to a strictly positive terminal probability of the selected 3j-arc history and either highest signed cubic state of the **exactly equal** inner spins (3j/2)^4. There is no action/measurement after the initial preparation until the specified proper-time readout. On success the six normalized pair angles concentrate at cos=−1/3, the four areas are equal, and the calibrated AL volume tends to ℓ³/3^(1/4) at ℓ²=ηj, so this is a genuinely regular semiclassical tetrahedral endpoint, not a thin cell made detectable by a large number of copies. The prescribed initial clock/background resources and the terminal probability are not controlled uniformly in j; the unconditioned state need not concentrate on this outcome. This does not settle unrestricted exterior dynamics, sustained classical motion, or Einstein recovery.

The prior CP16 regular tetrahedron required successful intermediate measurements. The current original coupled evolution is unmeasured. The new ingredients are true global spectral interlacing of consecutive terminal prefixes and the clean-prefix/clock mechanism of the preceding two CP17 Kinematics notes. Nothing here claims a nonzero coefficient of the *uncontrolled bare h^(3j) moment* for every β.

## 1. Exact strict monotonicity all the way to equal colors

At step n=3p+t<3j, 0≤t≤2, cyclically choose a least-raised small spin a=j+p/2; the current large spin is b=3j−n/2. The difference v=b−a=2(j−p)−t/2 is at least **one**, including the final move. Couple precisely this small and large pair, and let c,d be the two true unchanged complementary rays. The move a→a+1/2, b→b−1/2 keeps a+b fixed and replaces v by v−1. The genuine old/new common pair cut R is in the same lattice, with every allowed old cut site still allowed after the move: the first pair lower triangle bound decreases, both upper bounds and the entire complementary pair are unchanged. On each actual OLD adjacent link its squared Heron bond has exactly one changing factor,

    R²−v² → R²−(v−1)² > R²−v².

All other factors and the denominator are strictly positive and unchanged on this link. Work in the phased cut bases making all links positive. Embed the old top eigenvector by its same normalized coefficients on common sites and zero on added sites. For n≥1 its entries are strictly positive by irreducible Jacobi positivity; the new Rayleigh quotient is strictly larger term by term than the old one. At n=0 the old single vertex has value zero and the new link is strictly positive. Hence the actual largest signed eigenvalue λ_n, also the largest absolute value, is **strictly increasing at every finite step**, with no semiclassical error. This exact proof matters at n≈3j: the leading top slope vanishes as the faces become equal.

To forbid skipping a prefix it remains to show λ_n lies above every non-top absolute level of prefix n+1. The earlier small-ε note already did this at n/j small, including n fixed. Here establish a uniform margin through all macroscopic fractions, even sequences approaching n/j=3.

## 2. Classical optimal cubic from the shifted exact Heron bond

Fix any sequence n/j→ρ with ρ in a compact subset of (0,3], and n<3j. Denote the limiting three equal small/large spin lengths in units j by a=1+ρ/6 and b=3−ρ/2. In this section lowercase a,b are the balanced *limiting scaled* lengths, not the raw individual spin labels in §1. The exact cut bond at a finite fiber with raw labels k_0,…,k_3 factors using the **four shifted lengths** A_i=k_i+1/2. For a given cut R in the small/large versus small/small pairing the maximum absolute classical *four-times-triple* cubic on fixed closed vectors of lengths A_i with that cut is

    C_A(R)=sqrt[ ((A_0+A_3)²−R²)(R²−(A_3−A_0)²)
                   ((A_1+A_2)²−R²)(R²−(A_1−A_2)²) ] / R.

Indeed the two paired triangles have their pair cross magnitude equal to one half the square root of their two Heron factors, and aligning their bending angle at π/2 yields 4 times their product divided by R. The actual signed Jacobi bond obeys the exact relation

    2 h(R)=C_A(R) / sqrt(1−1/(4R²))

on every allowed link. At the relevant interior peak R≍j, this multiplicative correction is 1+O(j^-2), an absolute O(j) in cubic units. Let Φ(A)=max_R C_A(R); it is symmetric in all four lengths because it optimizes the absolute triple on closed vectors without a prescribed cut, and all four triples on closure have the same magnitude. It is homogeneous of degree 3.

For scaled lengths (a,a,a,b), write x=R/j in direct normalized variables, y=x². The squared profile simplifies exactly to

    C(x)²=f(y)=(U−y)(y−B)(H−y),
    U=(a+b)²,   B=(b−a)²,   H=4a².

On the allowed interval y∈(B,H) it is positive, with a single nondegenerate maximum: log f is strictly concave there, and the stationary point is y*=a²+b²/3 (direct substitution in f'). At ρ=3, U=H and B=0, still with a unique strictly interior positive maximum. Explicitly

    Φ(a,a,a,b)=2b(9a²−b²)/(3√3),
    f''(y*)=−2(3a²+b²).

The optimum remains separated from the endpoints and from R=0, uniformly over the stated compact ρ range. For actual labels within O(1/j) of this balanced scaled family, the smooth nondegenerate interior maximum persists by the implicit function theorem, and no endpoint maximum competes. At the equal-spin lower endpoint, including the possible approach R/j→0, the true grid bonds separately satisfy h(R)≤Cj²R for R≥1: both lower triangle factors are ≤R² and 4R²−1≥3R². The small-R portion is therefore uniformly below the interior maximum in j³ units. All actual links have R≥1. At the upper endpoint use the vanishing upper triangle factor and R≍j. These bounds also justify choosing the exact *continuous interior* maximum h_n^* and using it for the quadratic-form energy defect, without treating an unphysical rational-form pole below the first bond as a maximum. The rounding from a continuous interior optimum to the nearest grid bond is O(j) by the second derivative bound, smaller than j². Thus

    2 h_n^* = Φ(A_actual) + O(j).

All bounds and the smooth derivatives of the normalized Φ are uniform on a neighborhood of the balanced compact family.

There is a useful cancellation in comparing *adjacent finite* peaks. The three shifted small lengths average to s_n=j+n/6+1/2; each differs from it by O(1), with the three deviations summing exactly to zero. The single shifted large length is B_n=3j−n/2+1/2. By permutation symmetry all first partial derivatives of Φ with respect to the three small entries coincide at (s_n,s_n,s_n,B_n). Their linear deviation vanishes. Its Hessian on the unscaled family is O(j) by smoothness and degree-3 homogeneity. Consequently, uniformly over the cyclic steps,

    2 h_n^* = Φ(s_n,s_n,s_n,B_n)+O(j)
            = 2 B_n(9s_n²−B_n²)/(3√3)+O(j).

It is essential to retain the common half shift rather than assume an unknown O(j²) correction cancels. The explicit polynomial mean-length expansion has the form j³G(n/j)+j²G₁(n/j)+O(j), smooth in n/j, where

    G(ρ)=4√3 ρ (1−ρ/6),    G'(ρ)=4√3(1−ρ/3).

Thus [2h_(n+1)^*−2h_n^*]/j²→G'(ρ) for any sequence in the above compact range, including ρ=3. This is a statement about adjacent *scalar maxima*, before subtracting the actual quantum top energy defect.

## 3. True top-two gap and strict no-skip throughout the remaining interval

Apply the same two-eigenstate compactness/min-max argument as in the preceding `ks-qsd-unmeasured-clean-prefix-order-j-nondegenerate-geometry.md`, now in the scaled cut x=R/j instead of the thin-collar variable. The exact normalized profile h(jx)/j³ near its smooth interior maximum tends with all needed derivatives to F(x)=C(x)/2. The limiting potential quadratically traps there and is uniformly separated on the other physical grid sites, including the small-R/upper boundaries by §2. With ξ=(R−R_peak)/√j the two lowest eigenvalues of (2h_n^*−Q_n)/j² converge to E and 3E, E=√(F(x*)[−F''(x*)]). Indeed the kinetic term of the exact tridiagonal form tends to F(x*)∫|ψ'|², the trap to −F''(x*)∫ξ²|ψ|², and the second variational test remains orthogonal to the limiting normalized Gaussian by strong L² convergence. Neighboring balanced prefixes at n and n+1 have the *same* limiting E, including when ρ=3. Thus the true adjacent top increment divided by j² still converges to G'(ρ), whereas the true top-to-second signed gap of prefix n+1 divided by j² tends to 2E.

From the explicit stationary cubic f,

    (2E)² = C(x*) [−C''(x*)] = −2y* f''(y*)
           = (4/3)(3a²+b²)²,
    2E = 2(3a²+b²)/√3.

Since 3a²+b²=9+(ρ−3)²/3, the **minimum** of this gap over [0,3] is 6√3, strictly greater than the **maximum** possible increment limit G'(ρ)≤4√3. Hence throughout the macroscopic fraction range, for sufficiently large j, the actual increase is strictly **smaller** than the actual top-to-second gap (fixed j² margin). Its strict positivity, which this limit alone could not ensure right at the terminal steps, was proved exactly in §1. For a growing graph the simple reflection-symmetric signed Jacobi spectrum has paired ± levels, so the second highest signed level is the second largest distinct absolute level. Combining with the small-ρ argument and the fixed-n calculation by subsequences gives for every 1≤n<3j,

    second distinct |Q| at prefix n+1 < λ_n < λ_(n+1).

No claim that unrelated graphs, or all pairs of nonconsecutive prefixes, have disjoint spectra is necessary.

## 4. Consequence for the actual full E/T dynamics and what has not been shown

The clean-prefix argument now rules out any competing contribution to the algebraic terminal witness up to n=3j. At the first h action giving birth to two arcs that permanently survive, both before and after this action the graph must be a clean prefix, since any still-temporary two-ray arc would be blocked on a germ by one of these two permanent arcs. The prior prefix cannot lag the expected one because its top would be strictly too small, and advancing one prefix too far cannot pass the central unsigned-volume selector by the proved strict interlacing. Without any double-permanent birth each of the 3j actions must create exactly one permanent arc, with no removals and no temporary additions; these are exactly the actual cyclic E moves. This witness uses top **absolute** cubic doublets, never a fictitious signed-volume coupling.

In the small and intermediate regimes the genuine E 2×2 block through these true top unsigned doublets has the uniformly nonzero diagonals and small opposite-sign entries verified in the preceding notes. At n/j in any fixed compact subset of (0,3], its signed λ is of order j³ by §2, and the true regular signed-source bound in `ks-qsd-actual-regular-signed-eigenstate-exact-mixed-endpoint-transition.md` gives the same centered output norm ≤Cℓj². The opposite-sign overlap is therefore O(ℓ/j); the same-sign true E entry stays ≥cℓ by CP16's real pair-map/adjacent Gaussian result. The actual doublet map remains nonsingular at every step including the last. Its real-up-to-phase matrix action on the bare state and real unsigned spectral projectors imply equal nonzero algebraic projections on the two conjugate signs at the end. This supplies a nonzero word in the *actual* local h,v algebra into the regular endpoint for every fixed β>0.

Finally use the initial-clock jet construction of `ks-qsd-fixed-beta-autonomous-growing-extreme-volume-clock-jets.md`: a nonzero h,v word yields a finite nonzero derivative polynomial. A finite set of genuinely evolving, distinct-gap driver stars with real high-pair AL coherence and conserved e(0)<0 realizes a nonempty open set of the requisite proper jets by its **initial** data. No subsequent control schedule or local intermediate measurement is carried out. Choosing a successful initial preparation gives an analytic terminal transition with positive mean-square on any prescribed bounded nonempty later proper interval. Finite positive-frequency collective preparation and proper-POVM errors can be made arbitrarily small versus this strictly positive signal after each choice of β,j, finite chart and bin. As in CP16, at these depths unrelated branches can erase old radial segments: the construction is on the **specified complete retained non-erasing local chart**, not a claim of negligible arbitrary erasing/exterior branches of full LQG. One can enlarge the finite depth cap; the low-word algebraic witness remains exact, but the clock construction and its probabilities need not have a common limit under that enlargement.

The actual resulting top signed equal-color eigenline has precisely the semiclassical endpoint geometry previously characterized only on a measured route. For s=3j/2 the face area is η√(s(s+1)) and each mean J_l·J_m=−s(s+1)/3; normalized individual variances tend to zero by Jacobi peak localization and tetrahedral symmetry. Thus all six cosines concentrate at −1/3 and |Q|/j³→G(3)=6√3, with no independent regular-state preparation. In the project's tetrahedral calibration V_AL²=η³ |Q|/18, one gets

    V_AL² → ℓ⁶/√3,        V_AL → ℓ³/3^(1/4).

This is the **conditional geometry of a genuine single terminal outcome**. Neither its probability nor the time spent there is shown to have a positive spin-independent lower bound. It is not a GR dynamical solution or a statement that a typical closed universe reconstructs a regular tetrahedron. A preassigned ordinary h alone, a preassigned or bounded-size clock, and a true unconfined large-spin proper trajectory remain different, stronger questions.

**Verification boundary.** `LQG.Kinematics.KSQSDCleanPrefixEqualFaces` kernel-checks the last-spin margin, Heron bond inequality, stationary root, optimal cubic, gap curvature and uniform slack polynomials. The high-spin variational analysis, true spin-network argument, and positive clock dynamics are analytical, using the stated narrowly scoped prior results; the whole theorem is not represented as a single Lean kernel proof.
