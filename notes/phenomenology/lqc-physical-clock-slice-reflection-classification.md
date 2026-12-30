[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Which full, matched physical theories admit a position clock at a specified time?

This result is about the physical **two-sign** subspace of the original coupled negative-exponential lattice, not its pure-sign component considered separately. At finite scalar time t write S_±(t)=E_±(t)D^{-1/2}, mapping flux-coordinate K isomorphically to position K_{1/2}. For a reality-compatible regular endpoint unitary U and incident flux x the matched physical position is

    q_U(t;x)=S_+(t)x+S_-(t)Ux=S_-(t)[U−U_D(t)]x,

where U_D(t) is the [unique nodal reflection](lqc-domain-selected-exact-finite-clock-node.md). This is an equality of the actual original wave, not a choice of auxiliary spectral chart. Thus W=U_D(t)* U determines the full same-slice question:

* If 1∉σ(W), position at precisely t determines every physical flux state with bounded inverse onto K_{1/2}. Momentum at that slice is the corresponding bounded K_{1/2}→K_{−1/2} map, symmetric in the canonical pairing by the zero Wronskian of two matched states.
* If 1 is an eigenvalue, precisely ker(W−I) is missing from that instantaneous detector. A whole, finite-dimensional, or other allowed nullspace must not be interpreted as loss of an original Cauchy solution.
* If 1 is in continuous spectrum but not point spectrum, a single position measurement as complex data is injective with dense, nonclosed range. Normalized states can have arbitrarily small position clocks there; reconstruction is not stable. This is the ordinary normal-unitary spectral alternative, applied to the actual physical map. Any nonempty finite clock interval recovers stable observability of the two complete weak traces as previously established, with a different clock norm.

The pointwise statement is not an assertion of an open interval of uniform invertibility: infinitely many large-volume frequencies can obstruct operator-norm time continuity.

## All three alternatives realized with real physical domains, including a strictly unstable clock with no exact node

The global sign change U=−U_D gives W=−I and the full node U=U_D gives W=I. For the less immediate examples let C be volume component conjugation and J=U_D* C, an antiunitary involution preserving the graph K_{1/2}. For a unitary W, the condition J W J=W* is exactly what makes U_D W reality compatible. A J-real unit vector f∈K_{1/2} exists by taking the J-real or J-imaginary part of a nonzero smooth vector. Its orthogonal projection P_f preserves the graph scale. Then W=P_f−(I−P_f) gives exactly the one-dimensional nodal subspace spanned by f and stable response on its orthogonal complement. Finite prescribed J-real subspaces work in the same way.

For a clock with *no* nodal state but no stable inverse choose

    B=ε [D⁻¹ + J D⁻¹ J]/2,          W=exp(i B),

with ε>0 small enough that ||B||<π. B is positive, compact, injective on the whole infinite-dimensional K, commutes with J in the antiunitary sense, and its spectrum accumulates at zero. Both B and its bounded exponential preserve K_{1/2}; J W J=W*. Thus 1 is a limit point of σ(W) but no eigenvector has phase one, so the predicted precise instability actually occurs in the original permitted real self-adjoint family. These examples do not claim that ordinary geometric volume *probabilities* alone determine a complex position vector.

## The nodal reflection moves with a positive, geometric phase speed

There is also a dynamical relation among U_D(t) for different specified clock times. This compares the different fixed self-adjoint domains producing those nodes; no cosmic evolution is postulated to change its endpoint boundary condition. For smooth incident x let y=U_D(t)x and p_x be its actual scalar momentum at the node, with the coefficients x,y held fixed when calculating p_x. Against a negative-only wave with flux g, the conserved Wronskian at the finite slice and at the right end gives

    <p_x,S_-g>=2ia <y,g>,            S_-* p_x=−2ia y.

The minus sign on the second equality uses conjugate-linearity in the first slot. Differentiating the zero identity as a family in the *selected node clock* gives p_x+S_-(t) U_D'(t)x=0. Consequently on smooth vectors,

    −i U_D'(t) U_D(t)* = 2a G_-(t)⁻¹,       G_-(t)=S_-(t)* S_-(t),
    <y,[−i U_D' U_D*]y> = ||p_x||²/(2a).

The inverse on the right is an unbounded positive operator with its usual spectral domain; the form identity on the regular core, equivalently in its form closure, does not apply unrestricted derivatives to arbitrary flux vectors. Indeed S_- is an isomorphism K→K_{1/2} as well as K_s→K_{s+1/2} on higher scales. Smooth vectors are a core of the inverse Gram by those same-scale estimates and the corresponding dual isomorphisms, or one may use the natural dense inverse-graph core G_-(smooth vectors). The compact embedding K_{1/2}→K gives eigenvalues of G_- comparable to 1/j at fixed t by the variational principle. Thus there is no bounded all-volume instantaneous angular-speed generator.

At large τ=exp(at) the estimate is more specific. F=√τ E_- differs in K→K norm by O(τ⁻¹) from the odd positive-mode geometric-optics map. Its two angle diffeomorphisms are translations up to O_Cᵏ(τ⁻²), its amplitude is 1+O_Cᵏ(τ⁻²), and its forbidden-frequency alias is O(τ⁻²). The positive-mode homogeneous H^{1/2} norm itself is preserved by these compositions up to a relative O(τ⁻²): the two-variable Gagliardo kernel for homogeneous H^{1/2} changes by a factor 1+O(τ⁻²) under a uniformly near-isometric circle diffeomorphism, while constant modes do not affect this norm. Thus F*F=I+O(τ⁻¹) **in operator norm**, even though F need not be operator-norm close to pure free evolution at all high volumes. This gives (1−C/τ)D⁻¹/τ ≤ G_- ≤(1+C/τ)D⁻¹/τ. The ordered positive eigenvalues of 2aG_-⁻¹ obey

    λ_j/[2ad τ j]=1+O(τ⁻¹),       uniformly for j≥1.

This is a property of the actual original geometric count and its nonlinear wave transport, not the eigenphases of a prescribed finite matrix. The local crossing speed equals the coefficient controlling the previously constructed cubic scalar-window response. Resolving U in nature or asserting that every raw scalar group average exists remain outside these results.

Lean 4.37.1 LQCExponentialPhysicalClockSliceClassification.lean checks the arbitrary-input nodal kernel and subtraction law, correspondence of the squared momentum with the outgoing Gram, and positivity of the phase speed. Hilbert-space classification, admissible graph-regular domains, spectral asymptotics and physical wave propagation are analytic.
