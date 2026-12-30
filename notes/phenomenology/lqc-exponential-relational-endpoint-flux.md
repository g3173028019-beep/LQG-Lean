[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exactly prescribed volume reflection in actual zero solutions of the full coupled exponential LQC constraint

**Result.** Fix one incoming nonzero orientation-even volume j. At the scalar right endpoint of the original negative-exponential constraint there are reality-preserving self-adjoint realizations giving *any prescribed outgoing normalized volume-flux distribution (pₙ) with finite first moment*, with exactly the same unit incoming channel. This includes an exact outgoing vol j in one realization but an arbitrarily prescribed different vol m in another. This is a zero-constraint, volume-resolved *endpoint* statement, not a common preparation on the left asymptotic end or an assertion about group-averaged Born probabilities.

The model, true operators and auxiliary norm are as in the [right-endpoint wave-operator proof](lqc-full-exponential-right-endpoint-scattering.md), based on [Ashtekar–Singh, (2.45),(4.22)](https://arxiv.org/pdf/1108.0893) and [Cailleteau et al., (3)](https://arxiv.org/pdf/0808.0190). In particular the difference couplings between all nonzero volumes in Θ are not switched off in the actual equation. This is not a boundary unitary imposed on the free uncoupled surrogate.

## Exact trace and implementable self-adjoint domains

Write the exact zero solution as Ψ=τ^(−1/2)u, D=dN, and let x=D^(1/2)h₊, y=D^(1/2)h₋ in the geometric Hilbert space K. In a real orthonormal volume basis eₙ, D eₙ=d n eₙ. The finite-energy trace space for each x and y is T=Dom D^(1/2); its Hilbert completion for the **flux** norm is K. For any x,y∈T the genuine coupled propagator constructs a unique finite-energy solution on each right half-line, with these asymptotic data. The conserved full boundary form for pairs of cutoff solutions reads

    B(ζΨ(x,y),ζΨ(z,w))=2ia(〈x,z〉−〈y,w〉).                 (1)

Take U unitary on K, with U and U* preserving T boundedly in its graph norm, and U conjugate(U)=I in the real volume basis (equivalently symmetric transpose). Begin with the minimal domain plus all ζΨ(x,Ux) for x∈T. These cutoff vectors are in the true maximal adjoint domain even without smooth data: on the right tail their full constraint vanishes weakly, they are square-integrable there, and the product-rule source −ζ''Ψ−2ζ'∂φΨ lies in the auxiliary Hilbert space on the fixed finite scalar transition slab by energy continuity. Formula (1) extends by continuity from smooth data; it makes the enlarged dense operator symmetric by unitarity. Complex conjugation of the trace (x,Ux) is (conjugate(Ux),conjugate(x)); the condition U conjugate(U)=I returns it to the same graph. Consequently this symmetric operator admits a conjugation-preserving self-adjoint extension A_U by matched conjugate defect bases. No completeness of trace data on the entire maximal domain is assumed.

For **every finite-energy pair** one then has the equivalence

    ζΨ(x,y)∈Dom A_U       ⇔       y=U x.                     (2)

The reverse implication is built into the domain. For the forward implication pair against ζΨ(z,Uz) for all z∈T: vanishing of (1) implies x=U*y by density. What the extension does on more singular trace data cannot change (2). The cutoff itself is immaterial: the difference of two fully right-equal scalar cutoffs applied to the same finite-energy solution lies in the minimal domain. To see this first approximate both asymptotic coefficient vectors in T by smooth ones; the cutoff solutions and cutoff sources converge on the intervening compact slab by the energy bound. For smooth data, higher-energy estimates give arbitrarily fast decay in n there, so truncation of the actual order-n² neighboring-volume links introduces vanishing graph error. Compact-scalar mollification recovers the original compact smooth finite-volume core.

## The observable and construction

At large but finite scalar clock φ the two amplitudes are read using the true Cauchy pair of the solution, not an externally supplied volume label:

    b_±(τ)=(1/2)e^(∓iDτ)D^(1/2)[u(τ) ± (iD)^−1 u'(τ)].

By the two *strong* right-endpoint asymptotics these converge in K to x,y respectively. The on-shell incident and reflected normalized flux fractions for |ν|/(4λ) in a set M are ||1_M(N)x||²/||x||² and ||1_M(N)y||²/||y||², with equal total magnitudes by (1). The relative signs are the signs in that Klein–Gordon form. Both individually positive flux fractions can be read from the whole clock-dependent wave and its canonical derivative near the endpoint; the signed total of a standing wave is zero. They are not probabilities obtained by declaring the auxiliary equal-scalar wavefunction norm to be the Dirac physical norm.

Given Σpₙ=1, pₙ≥0, Σ n pₙ<∞, put e=e_j and y=Σ√pₙ eₙ. Both are real unit vectors of T. If y=e use U=I. Otherwise v=(e−y)/||e−y|| is real, belongs to T, and the actual boundary matrix

    U=I−2|v〉〈v|

is a real symmetric unitary involution with U e=y; this follows from ||e−y||²=2(1−〈e,y〉). It preserves T, with graph-norm boundedness because v∈T. Equations (1)–(2) hence give an actual realization with the requested profile for the exact zero solution. The moment hypothesis is just the physical finite-Cauchy-energy trace requirement: for flux amplitudes yₙ, the outgoing Cauchy energy is proportional to ||D^(1/2)y||²=d Σ n pₙ. It is necessary and sufficient in this class, not an artificial dimension cutoff. Setting pₘ=1 shows that the limiting reflected |ν| can be exactly 4λm for any chosen m with fixed preparation x=e_j; selecting j,m>1 tests original non-boundary links just as well as j=1.

The existence of such domains neither supplies a complete global physical Hilbert space nor demonstrates that the standard quantization postulates *require* volume-mixing extension conditions. Locality restrictions, short-distance physics or a chosen completion might select a strict subclass. For a distinct comparison using the same compact **scalar-slab source** on both sides, rather than the same incident flux, see the [zero Green Ward identity](lqc-negative-exponential-physical-zero-green-ward.md).

Lean leaf: `LQG.Phenomenology.LQCExponentialRelationalFluxReflection` checks the actual two-amplitude reconstruction, finite multi-channel Householder inner-product isometry, involution and prescribed unit column, as well as the volume-frequency/energy normalization. The full coupled wave operator, domain and infinite moment criterion are analytic.
