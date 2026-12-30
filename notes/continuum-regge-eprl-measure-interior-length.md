[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# From the real quantum transition to the retuned interior metric length itself

On the 24-vertex, one-dynamical-edge sector from `continuum-regge-eprl-14face-interior-edge.md`, the leading **phase** of the actual 14-spin response also carries the previously unknown interior area scale and hence the solved squared length s_*. This shows how to resolve the explicit O(h⁴) Schwarzschild retuning in that *quantum transition*, not just in an external classical Newton calculation. All earlier qualifications remain: bounded nondegenerate tetra shape effects and one mesoscopically wide area window, time/orientation calibration on the boundary, both actual spin parity cosets retained, not the bare arbitrary-geometry universe.

Only x_ref from the boundary-only one-trial-face-flat calibration is used to choose the demodulation. Never input the unknown x_* or its Newton coefficient. Set
 A_ref=A(x_ref),  mu=sqrt(J)[A(x_*)−A_ref],  xi=σ gamma sqrt(J) epsilon(x_*),  L=K^(-1)=D+iE.
The reference x_ref−x_*=O(h²), so mu and xi remain bounded in the window sqrt(J) h²=O(1). Use the **unitary internal face insertion** U_eta=exp[i eta·(j−J A_ref)/sqrt(J)]. Its extra phase depends only on the premeasured/calibrated reference. The actual integer and joint-half-integer coset stationary contributions have the same leading normalized response
 Q(eta)=exp[i eta·mu−etaᵀ L xi−etaᵀ L eta/2]+O(J^(-1/2))
on bounded sources. This follows from the source-shifted Gaussian with the formerly discarded constant phase restored, not by differentiating the unknown phase of a lone amplitude.

This complex Q can be measured using **only intensities of real experimental preparations**. In addition to 1 and U, insert (1+U)/2 and (1+iU)/2 on the same summed spins; these are contractions, not postulated products of expectations. For each repeat with and without the common parity twist. Polarization of the squared magnitudes then reads
 Gamma(eta,0)=Z_eta conjugate(Z_0)+Z_eta^tw conjugate(Z_0^tw)
             =2[Z_eta,int conjugate(Z_0,int)+Z_eta,half conjugate(Z_0,half)].
No relative phase between cosets enters; expanding the squared moduli of the two superposed sources gives exactly the real and imaginary parts. In particular Q_measured=Gamma(eta,0)/Gamma(0,0)=Q(eta) to O(J^(-1/2)), regardless of a node or cancellation in the untwisted amplitude. The demodulation is physically relevant here: without it an O(sqrt(J)) unknown linear phase would wrap many times at a fixed source spacing. With finite bounded mu,xi,K choose fixed d>0 small enough that all indicated near-zero phases lie in (−π/2,π/2); then a single-valued complex logarithm centered at Q(0)=1 is stable. This is a theoretical fixed-compact-window count, not a claim of feasible sampling at any fixed experimental precision.

Use the same 120 source coordinates 0,±d e_i, d(e_i+e_k). Complex second differences of q=log Q yield the full complex L, not just its singular real part: e.g. L_ii=−(q(+i)+q(−i)−2q(0))/d² and L_ik=−(q(+i+k)−q(+i)−q(+k)+q(0))/d². The odd differences give
 r_i=[q(+i)−q(−i)]/(2d)=i mu_i−(L xi)_i+O(J^(-1/2)).
Recover xi from minus Re r=D xi with the actual local metric stationarity row t_ref·xi=O(J^(-1/2)), exactly as in the preceding note. Then
   mu_hat=Im r + (Im L_hat) xi_hat = mu + O(J^(-1/2)),
   A_hat=A_ref+mu_hat/sqrt(J)=A(x_*)+O(1/J).
On a clock face with A_c' bounded away from zero, invert this explicit elementary triangle area at fixed exterior side lengths on the reference branch:
   x_hat=x_*+O(1/J),         s_hat=h² x_hat=s_*+O(h²/J).

The procedure requires the coarse derivative t_ref and geometric fact F=0, but not the previously calculated coefficient 69568/19683 or the actual unknown root. Indeed the free-center ambiguity is real: Kt=iBt implies D(Bt)=0 and E(Bt)=−t. Shifting a hypothetical xi by delta Bt and simultaneously mu by −delta t leaves **the entire leading complex normalized visibility** invariant. The stationarity equation fixes that freedom since t·Bt≠0; merely claiming that 'the phase supplies a fourteenth intensity eigenvalue' would be wrong. What the phase supplies *after* fixing the physical length stationarity is the displaced mean area coordinate.

Compare the result against the independent actual Schwarzschild length geometry: s_*−s_geo=(69568/19683)(M/R³) h⁴+O(h⁵). Throughout J h²→∞ one has h²/J=o(h⁴). Hence this phase-sensitive, parity-resolved, genuine geometric-sector transition can **resolve the finite Regge bias in the interior squared length**, and not simply the much larger leading O(h²) length. It involves distinct source/interference settings on identically prepared boundary and internal sectors; it is not the assertion of a single-shot sharp quantum length. No unconstrained all-region EPRL continuum measure or Han double-box noncollapse follows.

Stock scalar certificate `LQG.Continuum.ReggeEPRLInteriorLengthResponse` compiled-source SHA256 `948ddd9c9daa6998743d08dee4400a6f8503e6712922ab2928cf9adadccdea25`: exact complex polarization from actual source additions, cross-visibility twirl for the two spin cosets, scalar paired-shift ambiguity. Gaussian/geometry/phase-unwrapping and inverse estimates given analytically, not fully checked end-to-end by the Lean kernel.
