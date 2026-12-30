[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact finite graph SU(2) Wilson/transported flux pulse after original propagation, including fixed physical scale at increasing age

This construction uses the actual Wilson loop in the original gauge configuration and the actual physical flux derivation, without a small-angle expansion of the pulse or a finite-spin assumption. The free Hamiltonian remains the original HLL positive root. The additional operation is an explicitly resolved geometrical probe at the final proper-time slice.

## Actual gauge-invariant surface probe

Choose an oriented material path L on the graph, closing at vertex o, and a small open dual surface patch S intersecting the loop in exactly one positively oriented edge e. The open patch is important: there is no contradiction with a closed contractible loop. Use h_e→g_s h_e g_t^{-1} and p_e→Ad(g_s)p_e for physical source flux; in the corresponding units the one-link bracket is {p_e^a,h_e}=ξτ_a h_e, with fixed nonzero coefficient ξ (choose the patch orientation such that ξ>0). Here τ_a=−iσ_a/2. For an inverse link the derivative is −ξh_e^{-1}τ_a. We do not rescale the physical source flux by cell area when defining this probe; ξ is the corresponding fixed HLL symplectic coefficient.

Write the product along L as h_L=W I+2v^aτ_a, W=Tr(h_L)/2, v^a=−Tr(τ_a h_L). These smooth real axis components obey |v|²=1−W², including at the central elements. For each edge meeting S, choose a path P_e of holonomies transporting its source frame to o. At the unique L-crossing, take EXACTLY the prefix along L preceding e. Define the physical flux control

    F = Σ_(e crossing S) ε_e v·Ad(P_e) p_e.

The internal reference axis is the loop itself; F is invariant under all vertex gauge transformations, with no choice of an external internal direction. Each fixed path can overlap other paths, since only multiplication coefficients occur. Orientation signs use the corresponding actual source tangent/transport convention. The one contributing derivative of h_L is ξ(P_e τ_a P_e^{-1})h_L. Its trace is −ξ/2 times the corresponding transported component of v, so

    {F,W} = −ξ(1−W²)/2.

The bracket of holonomy coefficients with W vanishes, and all other surface terms do not differentiate W. This is an identity on the full finite graph phase space, with arbitrary spectator graph data, not merely a semiclassical mean-value equation.

## Exact quantum operation on the physical graph

Use the actual compact product SU(2)^E holonomy representation and physical flux derivatives. On smooth functions, symmetrically order F as one half the sum of c_e^a p_e^a+p_e^a c_e^a with c_e^a=ε_e Ad(P_e)^{-1}v. W is bounded multiplication. Because the c's commute with W, the commutator on the smooth core is EXACTLY

    [Fhat,What]=−i ħ ξ (1−What²)/2.

The real vector field defined by these smooth coefficients on SU(2)^E is complete. Its half-density transport along the classical diffeomorphism flow supplies a strongly continuous unitary preserving Haar L² norm (include the square root Jacobian). Its infinitesimal generator on smooth functions is precisely the symmetric first-order operator above; the smooth core is invariant under the flow and a core for the generator by smooth flow averaging and density. Gauge invariance and Haar-preserving gauge action imply that the unitary commutes with Gauss projection and restricts to the gauge invariant Hilbert space. No singular inverse of v and no division by W is required, even at W=±1.

With U_s=exp(−is Fhat/ħ) and the indicated orientation, U_s^* What U_s solves the scalar multiplication-field differential equation W'=ξ(1−W²)/2. Its exact solution is

    U_s^* What U_s = (What+t)/(1+t What),     t=tanh(ξ s/2).

For finite s, |t|<1 and the denominator is uniformly nonzero. This is also the functional calculus proof on the full Hilbert space, not an expansion with an ambiguous remainder or a claim involving an unbounded second commutator. The endpoints W=±1 are fixed. For any interior W and s>0, the increase equals t(1−W²)/(1+tW)>0. Applying first s then s' gives the same Möbius map at s+s', with t parameters added by the hyperbolic tangent formula. The entire transformed Born law is the pushforward of the original W probability law. This pulse preserves Gauss exactly at any nonzero ħ and graph thickness; it is a deliberately applied geometry probe, not free evolution or a claim about dynamical propagation at fixed ħ under arbitrary refinement.

## Resolved finite time and fixed physical loop at logarithmically increasing time

At fixed regular positive proper time in the actual nonuniform Gaussian HLL comparison, choose a rectilinear material L and dual surface patch S with piecewise smooth boundaries. Holonomy products of the actually evolved link connections converge to the path-ordered continuum holonomy: a telescoping unitary norm bound sums the consistent local segment errors over the bounded physical path. At each surface crossing, transport the physical flux at its actual source. A bounded-length rectilinear family of P_e gives the corresponding surface Riemann sum, with any piecewise-defined prescription seams of measure zero. Thus F is derived from a transported densitized-triad flux rather than an area substitute; its action on the bounded Wilson requires no independent concentration of the unbounded F.

There is an even sharper large-age test. In the actual nonlinear general positive-Λ family, q=a²γ, a=e^(ht), h=√(Λ/3), and in a convergent smooth co-triad gauge the normalized AB connection A_i/a tends to B_i=β h e_i(γ_∞). The compatible Γ_i/a vanishes and Θ tends to hI. Pick a material label x₀, two different coordinate directions i,j, and positive fixed side parameters ℓ_i,ℓ_j. At the true increasing epoch T_μ=c log(1/μ), use a rectangle of material lengths ℓ_i/a, ℓ_j/a starting at the nearest graph vertex. Its physical sides have finite nonzero limiting lengths ℓ_i |e_i(γ_∞)(x₀)|, ℓ_j |e_j(γ_∞)(x₀)|, which can be specified via the asymptotic coframe. The number of edges per side is the nearest integer to ℓ_i/(μ a) and ℓ_j/(μ a), diverging in the proved comparison window d=μa→0. All points on the rectangle shrink to x₀ in material coordinates. Along each side the actual normalized connection converges to the constant B_i(x₀) or B_j(x₀) uniformly, with summed physical length bounded; telescoping unitary products therefore converge to exp(ℓ_i B_i), exp(ℓ_j B_j), and inverses. This is not a large material winding holonomy whose accumulated angle might fail to converge.

The limiting loop is their SU(2) group commutator. If θ_i=ℓ_i |B_i|/2 and θ_j=ℓ_j |B_j|/2 in vector-generator conventions, its half trace is

    W_* = 1−2 sin²θ_i sin²θ_j [1−(B_i·B_j/(|B_i||B_j|))²].

The two coframe directions are independent; β h≠0 and sufficiently small fixed nonzero sides give −1<W_*<1. A similarly fixed small physical patch with normal along one of the sides crosses precisely that side but not the return side. Its mesh areas are O(d²); normalized flux and holonomy transports in its finite physical support have ordinary Riemann convergence. Choose its crossing prefix as above and the remaining transports from a piecewise rectilinear prescription, of bounded total physical length.

On each graph launch the already constructed exact-Gauss packet at its real nonuniform classical initial datum, and let it propagate freely for the entire T_μ by the positive-root Hamiltonian. For the bounded Wilson W_μ at that epoch, the established fixed-mesh regular quantum propagation, followed by a sufficiently small diagonal ħ_μ, yields concentration on the actual graph W_μ and so on W_*. Unlike an approximate commutator requiring a derivative uniform in ħ and mesh, the bounded Möbius identity holds exactly for EVERY graph and ħ. Applying the terminal probe consequently yields concentration on the different fixed real number (W_*+t)/(1+t W_*). The change is nonzero even as d→0 and the cosmological proper age diverges. This probes a spatially local finite physical holonomy/flux response of the real original propagated quantum geometry. It does not claim a finite-graph photon dynamics, commuting fluxes, or uniform fixed-ħ continuum states.

**Proof scope:** stock Lean checks the exact rational polynomial SU(2) trace-axis contraction, its norm and the strict interior Möbius response/composition without denominator omissions. The full product-group symplectic derivative, half-density completion, quantum functional calculus and original evolving-geometric refinements are established analytically above.
