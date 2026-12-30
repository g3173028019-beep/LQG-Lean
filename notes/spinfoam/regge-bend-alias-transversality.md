[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True Regge bending removes all orientation phase alias restrictions at arbitrary fixed nonzero real gamma

The complete unmeasured direct fixed-nominal-h causal curved propagation of fixed-h-causal-mirror-transport.md and its same-source three-dimensional output fan used a convenient initial |gamma|<=.3 restriction to avoid nonzero integer phase aliases by a uniform bound on total boosts. We now remove this restriction for **every fixed finite nonzero real gamma**, without invoking a different vertex, changing the nominal h, or assuming that a resonance can never occur for special real Immirzi values. We prove an exact local transversality of all nontrivial orientation masks along the actual length-stationary Regge family itself. It is the real physical bending, not a phase cutoff, that removes possible aliases.

## 1. Orientation residuals and their exact real derivatives

Use exactly the genuine twelve R flags with bit 0 preceding bit 1 in the original real Lorentzian geometry of the fixed-h proof. Keep all fourteen link points fixed. Let the two apices be P=P0+alpha nu and Q=Q0+beta(alpha) nu, with beta'(0)=-1 obtained from the two exact reflected force derivatives -101/28. The ordinary true full internal LENGTH force vanishes on this analytic branch. The R interior four radial vertices remain truly flat; the actual six cut radial vertices carry nonzero real half bending. This family preserves real causality and shape margins.

For each subset F of the twelve physical R cells, define at each incident true R radial vertex v the signed real boost sum

    S_(F,v)(alpha) = sum_(cell in F, incident v) theta_(cell,v)(alpha),

where theta is the original real Regge convention (same actual true projected-normal Gram as the prior fixed-h proof). These are analytic functions near zero, since all involved spacelike tetrahedra and hyperbolic-angle signs remain regular. Flipping the local chosen orientation on F shifts the actual radial spin step phase by 2 gamma S_(F,v), with the fixed discrete thin/thick phases unchanged. At each of the four unshared radial v this is compared to the genuine flat integer-spin resonance; at the six shared radial v it is compared to the genuine selected half cut angle test phase. Thus a competing orientation pattern can survive the actual sums and packets only if

    gamma S_(F,v)(alpha) is in pi Z for ALL ten real radial vertices.

That is the full alias condition relevant to the one chosen homogeneous target orientation; no assumption of a physical unwrapped boost measurement is made.

The preceding rational certificate gave exact real angle response derivatives from each true cell Gram. We now use those individual derivatives rather than just their sums over all incident cells. Each normalized single-cell derivative at a fixed v is converted to the real rapidity derivative by the SAME strictly positive hinge Gram factor for every cell incident there, including for signed orientation. This follows directly from the projected Gram determinant identity (a b - m^2) det(H_hinge) = -1/100 at the reference; the true derivative is proportional to [dm - m(da/a+db/b)/2] divided by sqrt(m^2-ab). The same fixed det(H_hinge) appears at that v for all cells. Consequently multiplying by this factor cannot alter zero/nonzero of the sum of normalized derivatives over any subset.

For the normal P variation the only nonzero first squared-length derivatives are the four R inner spokes to P (each -2), and for Q analogously. The physical IFT derivative beta'=-1 gives the difference of these two genuine single-cell derivative lists. The exact independent Fraction replay enumerates each F subset of all twelve original R cells, sums that difference at all ten actual R radial vertices and computes its maximum absolute value. Among all 4096 masks:

* F empty is the only pattern whose ten derivative sums all vanish.
* Every nonempty F (including the homogeneous all-flipped one) has at least one actual vertex with nonzero normalized derivative.
* The exact minimum of those maxima over the 4095 nonempty F is 1821232/4088675 > 2/5.

These are strict rational checks on the original per-cell real metric Gram responses; no floating rapidity derivative or numerical near-zero classification is involved.

## 2. Avoid aliases for every fixed finite nonzero real gamma

Fix any such gamma. For each nonempty F choose one certified actual radial vertex v(F) with S'_(F,v(F))(0) !=0. If gamma S_(F,v(F))(0) is not on the lattice pi Z, then by continuity it remains off that closed discrete lattice for all sufficiently small alpha. If instead gamma S_(F,v(F))(0) is exactly pi k for some integer k, then its derivative at zero is nonzero since gamma!=0. On a sufficiently small punctured interval about zero it differs from that lattice point by a nonzero amount strictly smaller than pi/2, and hence lies off the entire lattice. In either case there is an epsilon_F(gamma)>0 such that for every 0<|alpha|<epsilon_F this actual phase constraint excludes the corresponding nontrivial orientation mask. Take the minimum over the FINITE 4095 masks, further restricted by the true geometric causal/shape/curvature margins. Therefore for ANY chosen fixed sufficiently small nonzero alpha still independent of J, all competing orientation masks are excluded, even when at gamma the original unbent reference had exact phase alias(es). No number-theoretic special case, bound on gamma, or assumption of generic gamma is needed.

The actual positive target orientation remains stationary in the four unshared radial spins because the R interior geometry is genuinely flat and its discrete flat integer-step resonance is preserved. Its six shared radial observation phases are its actual own real half phases. All other actual orientation masks fail at least one of the real physical phase conditions by a strictly positive margin at the selected alpha and gamma. This suffices for the exact same stationary phase and discrete nonstationary-spin/angle-packet suppression as in fixed-h-causal-mirror-transport.md; large fixed gamma may change the constants but changes neither the geometry nor the count of variables, full domain, or J exponents.

Since the competing margins are strict at this fixed nonzero alpha, their lower bounds persist on a small fixed compact three-dimensional tangential output box U of fixed-source-causal-regge-fan.md, whose real exact area Jacobian is unchanged at the reference and remains invertible nearby. Thus all its genuine source-fixed, whole-input-output fan results continue verbatim for this gamma. In particular for its Theta(J^3) exact distinct integer output seam-colour rays,

    B_k = <Y_k,Phi_h X_J> >= c_gamma J^(-375/2)

after the actual split weights and shared-test norm gains, and the true full positive common spectral scale with the normalized outgoing fan is >=c_gamma J^-186. The same real h is fixed to the nominal matched/reflected rounded equatorial reference; the curvature is fixed and genuinely nonzero, not of vanishing normalized width. The final amplitude is the original full unmeasured EPRL with no retained angle test and all histories. The resulting bounds are gamma-dependent; no uniform rate for gamma tending to infinity or zero is implied.

One modest uniformity statement follows from the same argument. For gamma in any fixed compact real set avoiding zero, at each gamma choose one sufficiently small fixed nonzero bending and then a compact output box. The strict geometric and orientation gaps and stationary coefficients remain valid in a neighborhood in gamma; the family of such neighborhoods covers the compact set, so finitely many choices of bending and output boxes suffice. Taking the minimum of their finitely many positive constants makes the scale and full-output norm lower uniform over this compact gamma set, with the physical input preparation allowed to depend on which one of those finite charts is used. This does not supply one gamma-independent geometric ray with all possible aliases excluded simultaneously.

Verification: regge-bend-alias-transversality-replay.py includes the exact original R flags, metric Gram, previous orientation-product and physical force certificates, then replays every subset's actual individual-cell derivative sums. It gives exactly the 4095 nonzero derivatives and the stated minimum; ReggeBendAliasTransversality.lean checks the cleared finite arithmetic of the certificate. The analytic IFT continuation, alias avoidance and resulting complete half stationary phase are analytic inputs and consequences explicitly described above. No full build or new numerical noncompact test.
