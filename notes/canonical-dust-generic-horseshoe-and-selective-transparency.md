[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# HLL gravitational shear chaos is not a fine-tuned β effect; one branch nevertheless has a genuine exact transparency parameter

The previous paper trail used β²=3/13 so that three wall geometries have the same potential maximum. That degeneracy is *not needed* for the nonlinear saddle-center mechanism. For every β² in an open dense subset of (0,9/7), and in particular at the independently verified value β=19/80, both primary gravitational corridors carry nonlinear transverse intersections in the averaged physical flow. There are exceptional parameters: in a strictly certified narrow interval one route transmits a transverse oscillation without any leading mixing, while the other squeezes it by a nonzero amount. This is an actual sector-specific scattering statement, not a universal preferred value for the Immirzi parameter.

## General physical saddle and exact two corridors

Use the complete three-axis resonance of the regular fixed-negative-Λ [HLL physical graph Hamiltonians](https://arxiv.org/abs/2005.00883), not a refit of the special-value Hill equation. Write B=β², L=|Λ|, c=cos(3u). On q=(u+v,u−v,−2u), v=0,
    16 U=−8B+(3−13B)c+3(1+B)c²,
    32 U_vv=−16+48B+(−22+10B)c−16(1+B)c² .
For 0<B<9/7 the pair of saddle candidates at c=d=(13B−3)/(6(1+B)) is strictly inside the cosine interval. Its transverse Hessian is
    U_vv(d)=−(7B−9)²/[288(1+B)]<0,
so both saddles really do retain an oscillatory center. Their hyperbolic wall rate squared is L H with H=(9−7B)(19B+3)/(128(1+B)). Their quadratic center energy and saddle height agree by reflection, even when aligned A and antipodal M well minima no longer agree. The transverse/angular saddle frequency ratio is
    κ²=(9−7B)/(9(19B+3))=(1−d)/(9(1+d))>0.

Scale x=√(LH)τ. Completing the wall energy square at its barrier gives (d(3u)/dτ)²=(9L(1+B)/32)(cos(3u)−d)². Using tan(3u/2) on the A route and the corresponding π-centered variable on M gives exactly
    c_σ(x)=d+σ(1−d²)/(cosh x+σd),           σ=+1 (A), −1 (M).
The full actual transverse equation there is v_xx+[κ²+V_σ(x)]v=0, with
    V_σ(x)=σ(5d+4)/(9(cosh x+σd))+4(1−d²)/(9(cosh x+σd)²).
At d=0 these reduce to the two previously validated pulses. The linear scaling and both terms in V vary with β. Substituting a new B just in the old kinetic frequency would give a different scattering problem.

## Generic status and the explicit physical test

For each real B in this open interval, define the outgoing right Jost solution f of the equation above, F=f(0), G=f′(0), and the real mixing index r_σ(B)=Re(F conj G)/κ; β_scattering=−i r_σ. Exponential decay of V, smooth potential denominator bounded below on compact parameter intervals and κ>0 imply r_σ is real analytic on (0,9/7). For example use the half-line Volterra integral or the free-rotation interaction frame; shrinking to a complex neighborhood keeps the exponential decay against exp(2|Im κ|x), all Volterra iterates are normally convergent and the real-part combination on the real interval is real analytic. Neither branch is identically zero by the exact d=0 test. The union of their zero sets is locally finite. On the complement both routes therefore give four simple transverse cylinder intersections per primary crossing for every sufficiently small excess energy, by the same equal-center-energy ellipse argument. The reversible cycle yields nonlinear slow shear horseshoes. No count of the zeros over the entire interval, nor their absence at either endpoint, is assumed.

At the explicit project comparison parameter β=19/80, B=361/6400, the included signed Jost certificate gives
    |r_A|=0.36970… (enclosed well away from zero),
    |r_M|=0.07832748… (also nonzero).
The reduced horseshoe thus does not rely on the special triple-well equality; neither an approximate numerical fit nor a genericity assumption is needed at this particular point.

## An actual direction-selective zero with a certified bracket

The standard-library replay performs exact arithmetic in ℚ(iκ) using pairs (a,b) representing a+iκb with rational κ²; κ is never rounded in the sign checks. The same rational Jost residual enclosure as before applies on y=p/(1+p), p=e^(−x), now with denominator D_y=1−2(1−σd)y(1−y). At degree 138 the exact signs of Re(F conj G) on the M route are
    B=122309233/10⁹:   +8.73912·10⁻¹⁰, error <6.1·10⁻²³;
    B=122309235/10⁹:   −8.66003·10⁻¹⁰, error <6.1·10⁻²³.
At B₀=122309234/10⁹ the A route instead has |r_A|>0.34, including the certificate error. Thus the intermediate value theorem gives a real B* inside the displayed bracket with r_M(B*)=0. We do not claim uniqueness from the sign test.

To certify that A remains nontransparent **at the same unknown B***, not merely at the midpoint, the following deliberately coarse derivative bound suffices. On 0.12≤B≤0.125, −1/4<d<−1/5, 2/5<κ<1/2, |d′|<8/3, |κ′|<2. Use cosh x+σd≥(3/4)cosh x for x≥0. Then |V|≤(16/27)sech x+(64/81)sech²x. Hence M=∫|V|/κ<5 and ∫x|V|/κ<5 (use π/2 for the first sech integral, and sech x≤2 exp(−x) for the first moments). Differentiating the displayed rational potential also gives |∂_dV|≤5 sech x. Thus ∫|∂_B(V/κ)|<80. Rotating the first-order system for (f,f′/κ) into the free frame, the derivative with respect to B of its coefficient has L¹ norm at most 80+2|κ′|∫x|V|/κ<100. The Volterra fundamental matrices on adjacent subintervals cost at most exp(M) when multiplied; the unit incoming data have norm √2. Differentiating r gives |r′|≤2 exp(2M)·100 <1.2·10⁷. The distance to B₀ is at most 10⁻⁹; hence |r_A(B*)|>0.328. This bound proves simultaneous selectivity even with the intentionally loose derivative constant.

At B*≈0.122309234 (β≈0.34972737), for the *entire isolated M separatrix pulse* every incoming transverse phase leaves with its original action: the symplectic transfer is exactly a rotation. On A the action ellipse still differs strictly from a circle and the four transverse leading intersections persist. The A route combined with its velocity reversal already supplies a transverse cycle between the two saddle-center periodic orbits. This says neither that the M potential vanishes nor that finite-distance-to-barrier M orbits cannot have thinner instabilities or higher-order nonlinear splitting. At the transparent branch the preceding leading nondegenerate ellipse test is simply silent. Elsewhere the equal-energy four-combination Floquet table of the tuned triple point is not carried over automatically: the two wells now have different internal clocks.

**Validation boundary.** CubicDustSelectiveTransparency checks the full general saddle transverse Hessian, frequency and geometric wall identities. The separate included rational residual script was replayed at the two sign endpoints, matching midpoint and β=19/80. Its checks use the certified exponent bound and rational residual magnitudes, not printed floating-point comparisons. The real-analytic parameter argument, selected zero and nonlinear consequences are analytic; finite passages rather than a fixed-j infinite-time invariant horseshoe can be transferred to the original full physical dynamics.
