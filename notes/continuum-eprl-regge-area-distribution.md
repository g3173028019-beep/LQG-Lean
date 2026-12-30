[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The entire supra-geometric area sector up to any finite critical multiple has a normalized logarithmic distribution

Continue the original balanced four-vertex Lorentzian EPRL ball. With ALL physical shape identities and no area source, fix any constant 0<C<infinity and sum EVERY integer hinge spin n≤h≤C n^(3/2). There are no omitted endpoint layers, no smooth area taper, and no lower/upper normalizing exponents held artificially away from their transition. The result is
   sum Z_n(h) ~ phase_n (A/10) n^(−137/2)(log n)^5,
   sum |Z_n(h)| ~ (A/10) n^(−137/2)(log n)^5,
  A/10=0.0000357232815483558 at gamma=4/3.
Thus this entire sector is asymptotically coherent in total-variation units and the leading coefficient is independent of which finite positive multiple of the critical spin sqrt(T)=n^(3/2) is used. This closes substantially more than a single polynomially bounded subinterval. It does not assert that the entire SU(2)-admissible domain, which continues up to order n³, has been summed at zero source.

Conditioned on this physical sector, normalize its nonnegative absolute amplitude weights to a measure (not to a Born probability). The random coordinate alpha=log(h/n)/log n converges weakly to the density
    10 (1−2alpha)^4 d alpha   on 0≤alpha≤1/2.
The same weak limit holds for its complex signed amplitude after dividing by its ordinary signed sum. The median is (1−2^(−1/5))/2≈0.0647247 and mean 1/12. In particular any fixed geometrical-area-ratio neighborhood contributes a vanishing fraction to this sector; its contributing log-spins are also not piled up at the critical endpoint.

## Uniform bound through the crossover and proof of no missing mass at the two endpoints

For n≤h≤C sqrt(T) there is a constant B_C independent of h,n such that
   |Z_n(h)|≤B_C n^(−137/2)(1+log n)^4/h.
This bound need not identify the individual h=critical-multiple amplitude. The following verifies its uniformity precisely where the fixed-alpha signed formula did not apply.

All s_i/h≤0.64 for sufficiently large n and h≥n. Thus the positive lower factor |h−s_i|/h in the full two-light null annulus is uniform on this ENTIRE range. The coherent magnetic-to-singular argument excludes middle infinity with fixed constants using the true nonparallel adjacent external faces. The bounded middle charts and compact hemisphere margins in the exact Haar-fiber proof do not shrink at either endpoint. For the opposite-pole frame, the exact ratio product gives
   exp(−B'_C) ≤ (2J+1)g_l ≤1 for every |h−s|≤l≤h+s≤C sqrt(T)+O(n).
For example sum log[(T+1−r)/(T+1+r)]≥−const sum r/T≥−B'_C for all such r≤T/2. Consequently the two polar corrections after their scalar √(2J+1) factors have uniformly bounded norms. They need NOT tend to identity at the upper endpoint; no such approximation is required for a modulus/trace bound.

Take once small fixed eta,delta>0. For the spectral high common-boost removal one may use min r>max(0,log(√T/h))+eta log n. The heavy tested momentum moments above the fixed multiple of h are then super-polynomially small uniformly since H=n^delta/√T, with delta<eta/4; all matrix dimensions and remaining integration cutoffs cost only uniform powers of n. In the remaining same-sign charts e≤C_C n^(eta+delta)/h at the middle off-diagonals, including the case h≥sqrt(T); the opposite-sign tubes are smaller. Make eta+delta<1/4. Then h e²=o(1) and n e²=o(1) uniformly. Thus the two coherent-to-magnetic n^(-1/4) Gaussian bounds survive and the projected hinge compression has the additional exp(−c h(t_V−t_W)²) norm bound uniformly. At the lower endpoint, where s/h need not be <1/4, choose e.g. |k|≤0.8h as the central singular band: a small fixed tilt sends the |m|≤0.64h space into it up to an exponentially small operator error, and the centered beta bound there has a fixed positive Gaussian constant. This recovers the extra sqrt(n/h) per vertex, no gap between fixed-x and growing-h estimates.

The same true angular volumes and radial Haar estimates now bound one full matrix in operator norm by B_C n^(−71/4) sqrt(n/h)(1+log n) and trace norm by B_C sqrt(n) times this. Merely bounded polar factors suffice for both estimates. Taking the cyclic product, using one trace norm and three operator norms, then the real 2h+1 face factor gives the asserted B_C bound.

On closed interior alpha intervals use the established uniform complex equivalent A S_n(1−2alpha)^4/h with S_n=n^(−137/2)(log n)^4. The above *independent* endpoint bound ensures that the lower alpha strip [0,p] and upper strip [1/2−p,1/2]+O_C(1/log n) each have normalized mass ≤B_C p+o(1) in S_n log n units. Let p→0 after the n limit, and int_0^(1/2)(1−2alpha)^4 d alpha=1/10. The same steps with bounded continuous weights give the two weak convergence assertions. The mean follows directly from beta(1,5) after setting t=2alpha. This proof does not interchange a fixed-alpha little-o with the critical layer without domination.

## Physical area-source response on this whole sector and a consequence for the full source

If theta_n=lambda n^(−1−beta), fixed lambda≠0 and 0<beta<1/2, its exact signed sector sum obeys the same equivalent multiplied by
   1−(1−2beta)^5.
Indeed below beta−epsilon the phase exp(i h theta_n) tends uniformly to one, whereas above beta+epsilon summation by parts kills the leading slowly varying positive harmonic weights. The partial exponential sums are ≤2/|1−exp(i theta_n)|=O(n^(1+beta)); the upper-band inverse h supplies O(n^(−epsilon)) even before division by log n. The derivative/total variation of (1−2alpha)^4/h is bounded by a constant times the initial inverse h on each interior interval. All signed-equivalent errors can be estimated in absolute variation there; endpoint and transition strips are controlled as above. The endpoint responses are zero fraction at beta=0 and full fraction at beta=1/2 by the same strip argument. The source phase is not identified with an externally proved Regge deficit.

For the generating function F_n(theta) of the ENTIRE physically allowed h range, use the earlier bounded-L1 smooth Fourier filter K_(sqrt T)−K_n. Its multiplier is supported in n≤h≤2 sqrt T, equals one on 2n≤h≤sqrt T, and is between zero and one. By the just-proven endpoint bound its transition weights affect only O(S_n), not the leading (A/10) S_n log n. Its normalized angular integral against the full F_n therefore has that same positive leading complex coefficient after removing the common outer phase. The Schwartz tail and polynomial bound on sup |F_n| again localize to |theta|≤n^(−1+epsilon) for any fixed epsilon>0, now with the explicit larger bandwidth; the kernel L1 norm remains bounded independently of both n and sqrt T. It follows that the maximum of the complete ALL-h signed |F_n| in that shrinking interval is at least c n^(−137/2)(log n)^5 for some fixed c>0 and all large n (the L1 norm prevents setting c=A/10 itself). This is quantitative even if the still-unresolved very hard spins change the value at zero source. The Lean file certifies normalization, CDF and moment algebra; full-domain semiclassical bounds and distribution convergence are analytic.
