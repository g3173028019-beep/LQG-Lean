[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Positive near-flat physical expansion on the actual original fixed-Planck finite mesh

The CP17 regular local scalar-kernel exclusion concerns exact normalizable zeros. It need not preclude actual evolution of nondegenerate states on the nearby strictly positive dust branch. There is an explicit constructive diagonal limit of the two original physical clocks with arbitrarily small normalized curvature and order-one normalized volume change, on ONE fixed finite cubic graph at fixed microscopic Planck constant. It does not give a finite-volume exact physical vacuum or uniform passage through a zero of the local clock root.

Use the actual original zero-Λ HLL homogeneous isotropic phase-space family with β>0, N=n³ sites, n≥3, flux scale p>0 and axis link angle θ. The exact homogeneous principal diagonal formula already used in `canonical-dust-fixed-planck-actual-cosmo-clock-phase-revival.md` (with the cosmological term removed) gives
$$
 e=\frac{\kappa H}{6N}=\sqrt p F(\theta),\qquad
 F(\theta)=\frac{\sin^2\theta[(1+\beta^2)\cos^2\theta-\beta^2]}{\beta^2}.
$$
Here the signs are those of the ordinary negative signed scalar for sufficiently small positive θ, hence the positive physical mass. The material vector vanishes exactly on this symmetric classical submanifold by the proper half turns. At D=0 and C<0 the full Brown and Gaussian roots agree also to first differential order; thus their Hamilton equations restricted to this submanifold coincide. Translation and proper cubic symmetry preserve the submanifold under the full classical graph evolution. This is not a symmetry-reduced quantum truncation. With the original isotropic symplectic calibration (the common p and θ are each repeated three times in the diagonal formula), in normalized time τ,
$$
 \frac{dp}{d\tau}=\beta\sqrt p F'(\theta),\qquad
 \frac{d\theta}{d\tau}=-\frac{\beta}{2\sqrt p}F(\theta).
$$
For β>0 these equations make the ordinary small positive branch expand.

Fix p(0)=p_0>0, θ(0)=ε>0 and set slow time s=ετ and x=θ/ε. The exact ordinary equations become
$$
 \frac{dp}{ds}=\beta\sqrt p\frac{F'(\epsilon x)}{\epsilon},\qquad
 \frac{dx}{ds}=-\frac{\beta}{2\sqrt p}\frac{F(\epsilon x)}{\epsilon^2}.
$$
Since F(z)=z²/β²+O(z⁴) is analytic and even, the right sides extend regularly to ε=0 and converge in C¹ on every compact regular positive p,x domain, at rate O(ε²). The limiting equations are p_s=2√p x/β, x_s=−x²/(2β√p), with conserved √p x²=√p_0. Their explicit solution is
$$
 p(s)^{3/4}=p_0^{3/4}+\frac{3p_0^{1/4}}{2\beta}s,\qquad
 x(s)=(p_0/p(s))^{1/4}.
$$
For any fixed forward interval 0≤s≤S, these data stay in a compact strictly positive ordinary domain. Standard finite-dimensional smooth ODE continuity gives uniform O_S(ε²) convergence of the genuine rescaled flow and its first derivative there. In particular θ(s)=O_S(ε)>0 and p stays nondegenerate and bounded away from zero. At each ε the exact original energy is conserved and strictly positive; at fixed ε the original physical local root has a uniform positive principal margin on the trajectory. The spatial metric is flat homogeneous and isotropic; the actual elementary connection holonomies approach I and the based plaquette trace is 1−2sin⁴(θ/2), with defect O(ε⁴). The homogeneous normalized AL volume is proportional to Np³/². Therefore its ratio V(s)/V(0) tends to
$$
 \left(1+\frac{3s}{2\beta\sqrt{p_0}}\right)^2.
$$
There is finite normalized volume growth on this slow interval, not merely static closeness to flat zero constraint data.

## Actual original quantum evolution, with no intervening truncation

At each fixed ε>0, the interval 0≤τ≤S/ε is finite and the above strictly positive nondegenerate original phase trajectory lies on a compact ordinary collar. A sufficiently small common initial thickening satisfies the conditions of `canonical-dust-microlocal-original-flow.md` for both original positive represented Hamiltonians. Its size may depend on ε. That result applies on the full actual Gauss graph Hilbert space, with physical microscopic ħ₀ fixed, physical high-spin scale L→∞ and physical time t=√L τ. The exact full physical unitary, not the auxiliary smooth-proxy operator, transports bounded normalized regular geometry observables in localized operator norm. Select actual Gauss localized packets at the initial homogeneous phase point. For each ε, true normalized volume and connection readouts along each entire interval converge to the genuine classical orbit, including their variances, using broad bounded regular detectors and the true probability collars. If a volume readout is bounded by a cap for the norm argument, the true probability of its difference from original normalized AL volume tends to zero by these same regular collars. Both clocks can use the same initial packets; their exact quantum output states need not coincide.

Now take ε→0 along any sequence and select common L=L(ε) sufficiently large at each member to make the needed finitely many localized probability, norm and variance errors arbitrarily small for both true clocks. This diagonal choice requires no unproved uniform semiclassical calculus close to a root zero. At the physical times t=√L(ε)s/ε, the observed normalized volume ratio approaches the explicit law above, while the original link/curvature and normalized geometry stay arbitrarily close to regular flat homogeneous data. One can also make the angle/loop comparison errors o(ε^4) by choosing L separately at each member, without committing to a growth exponent. This is a genuinely evolving class of original fixed-Planck finite-mesh states, positive rather than an exact joint zero sector.

The normalized principal total mass is O(ε²); the physical total mass center has scale √L ε² at fixed microscopic ħ₀, whereas physical volume scales L³/². The corresponding physical principal density is O(ε²/L). Because L(ε) has been chosen only diagonally, no decreasing **absolute** physical mass is established by this argument, nor unbounded physical proper-volume means outside the bounded readout proof. It is not the absolute low-energy family of `canonical-dust-common-low-spectrum.md`. Physical volume and observation times grow, the graph is fixed, the dust branch is strictly positive at every approximating member, and this says nothing about finite absolute volume, exact normalizable vacuum, arbitrary nonuniform mesh refinement or source-independent compact vacuum motion. The genuine CP17 fixed-graph high-spin exact-kernel exclusion and the strict singular-output inverse-domain obstruction remain intact.

**Verification boundary:** this is an analytical corollary of the exact previously documented original homogeneous scalar and symplectic formula, the exact symmetry statement and the full original regular positive-root quantum localized Egorov result. No new Lean leaf, full build or separate changed dynamics is asserted.
