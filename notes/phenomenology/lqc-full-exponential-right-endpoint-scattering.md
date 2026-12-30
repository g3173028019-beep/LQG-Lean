[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual full-volume scalar-endpoint scattering at the physical constraint value

This is for the canonical, unbounded negative exponential matter of [Cailleteau et al. (2008)](https://arxiv.org/pdf/0808.0190) in the original flat densitized ordering of [Ashtekar–Singh, (2.45), (4.22)](https://arxiv.org/pdf/1108.0893). The result holds for **every positive exponential slope**, including the illustrated value. CP13 had cut off separate fixed-volume Bessel functions; although their adjoint boundary form was correct, their tails had a nonzero uncoupled residual in the *full* equation. The functions below solve the full infinite-volume equation exactly to the right of a compact scalar slab. The source resulting from cutting them off is consequently supported in that slab.

## 1. The correct time variable makes a *relative*, unbounded perturbation integrable

On the orientation-even nonzero volume Hilbert space let N be multiplication by n≥1, Q=qN², Θ the nonnegative real difference operator with link weights n±1/2 in CP14's escape-cone note, and C=−∂φ²−Θ−Q exp(2aφ). All geometric factors of 12πG are included in Θ. The auxiliary volume norm is proportional to Σ |u_n|²/n. Set

    τ=exp(aφ),    Ψ(φ)=τ^(-1/2) u(τ),
    D=√Q/a=dN,   B=Θ/a²+1/4 .

The exact zero constraint, **not** a φ-dependent positive-frequency factorization, is

    u'' +(D²+τ^-2 B)u=0.                           (1)

The +1/4 is from the rescaling. For a real spectral value E in CΨ=EΨ the same formula would add (E/a²)I to B; here E=0, so B is positive. We prove complete free-oscillator asymptotics for finite-energy Cauchy data of (1) at any fixed τ₀>0, using the *original* unbounded geometric coupling.

By symmetry of Θ's real links the form of Θ is a positive multiple of Σ(n+1/2)|u_{n+1}−u_n|² (including the source end at n=1). Consequently 0≤〈Bu,u〉≤C||Nu||². The exact action also gives ||Bu||≤C||N²u||. Indeed each of the two shifts with order n² coefficient maps D(N²) boundedly into the auxiliary space; neighboring weights 1/(n±1) and 1/n are comparable away from the finite lower end. For every integer j≥1,

    ||[N^j,B]u|| ≤ C_j ||N^(j+1)u||,

because |(n±1)^j−n^j|≤C_j n^(j−1). These form and graph inequalities also hold, with the same constants, for projections onto n≤M applied on both sides; no inferred property of a finite spectrum is used.

For data in the energy space X=D(N)⊕H_geom with norm equivalent to ||Du||+||u'||, the true squared energy

    2 E(τ) = ||u'||²+||Du||²+τ^-2〈Bu,u〉

is uniformly equivalent to the X norm squared on τ≥τ₀ and satisfies E'=−τ^-3〈Bu,u〉. In particular the true propagator is bounded *both ways* by a constant depending only on τ₀ and fixed model parameters: the backward bound follows from |E'|≤C τ^-3 E and ∫_{τ₀}^∞τ^-3 dτ<∞. For an inhomogeneous source g the same argument gives an energy-norm Duhamel bound by the integral of ||g||. For w=N^j u the extra inhomogeneity τ^-2[B,N^j]u costs at most C_j τ^-2 ||Nw||; Grönwall gives the same uniform two-sided bounds in every integer higher energy norm X_j. Thus the argument does not treat B as bounded on X.

For precision these estimates also construct the exact propagator without presupposing a scalar boundary condition. Start from finite-support data and compressed symmetric B_M=P_M B P_M on n≤M. All the preceding bounds are uniform. Extended by zero, a smooth solution of this finite system has only the true missing boundary link as residual; for any prescribed power K its X source norm on a finite τ interval is O(M^-K), by uniform X_j bounds with sufficiently high j and the true order-n² coefficient. The inhomogeneous estimate applied in a larger finite space makes the sequence strongly Cauchy in X, likewise for X_j using higher regularity. Limits agree, give the weak full equation and uniqueness by the energy inequality/density (equivalently the bounded positive time-dependent forms have fixed domain D(N)). Density extends the reversible evolution from finite-support data to X, and it preserves all X_j for smooth data. This limiting argument is an exhaustion of the actual operator with vanishing residuals, not a physical cutoff.

## 2. Complete asymptotic oscillator data on the scalar end

Let U(τ,s) be that propagator on Cauchy pairs and U_D the unitary one for u''+D²u=0. For finite-support free data y at any reference time, the exact norm difference between transporting the comparison data back from two times τ'>τ>τ₀ obeys

    || U(τ₀,τ')U_D(τ',0)y − U(τ₀,τ)U_D(τ,0)y ||_X
        ≤ C ∫_τ^τ' s^-2 ||B u_free(s)|| ds = O_y(1/τ).

Here B u_free includes all actual neighboring-volume terms and its finite-support norm is bounded independently of s. Conversely for exact smooth initial data x, ||Bu(s)||≤C||N²u(s)|| is uniformly bounded by the X_1 estimate; free back-transport of the interacting solution is strongly Cauchy, again with O_x(1/τ) tail. Uniform bounds in both directions give the two limits by density on all of X; multiplying the finite-time inverses and taking strong limits proves that the limits are inverse continuous bijections. The high-energy-space estimates give regularity in X_j and the rate there for finite-support asymptotic data (use j+1 in the inverse estimate). Hence the exact Cauchy data are in one-to-one correspondence with

    u(τ) = e^(iDτ) h_+ + e^(−iDτ) h_- + o_{D(N)}(1),
    u'(τ)= iD e^(iDτ) h_+ − iD e^(−iDτ) h_- + o_H(1),

where h_±∈D(N) are arbitrary. This is complete within finite-energy *scalar-end* Cauchy dynamics of the full coupled difference equation, not a completeness theorem for the auxiliary group-averaging wave operator or an assertion that all generalized zero-energy states are finite-energy Cauchy solutions. In particular it does not replace the interval by separate volume Bessel equations: the full original coupling determines the map from asymptotic coefficients to finite φ.

Every such zero solution is square integrable in the auxiliary norm **on the right half-line**: ∫||Ψ||² dφ=(1/a)∫τ^-2||u||²dτ<∞. For two solutions the exact Wronskian is preserved:

    W_φ(Ψ,Φ)=a (〈u,v'〉−〈u',v〉)
      = 2ia(〈D^(1/2)h_+,D^(1/2)g_+〉−〈D^(1/2)h_-,D^(1/2)g_-〉).

The oscillatory cross terms cancel because D is self-adjoint; the energy remainders tend to zero. We use conjugate-linear first argument. For real cosine and sine tails in one actual normalized channel e_n, W=a d n. These flux and normalization factors depend explicitly on true volume. They are not assigned by analogy to a fixed-volume proper-time Hamiltonian.

## 3. Every countable diagonal phase choice is attainable on this finite-energy trace sector

Choose any real sequence χ_n mod π, with no convergence assumption. Let U_n be the full zero-energy solution with free tail cos(d n τ−χ_n)e_n, V_n the full solution with free tail sin(d n τ−χ_n)e_n. Both have arbitrarily high X_j regularity for τ≥τ₀ and may be evolved over any finite scalar interval. Choose a fixed smooth real scalar cutoff ζ equal to zero to the left of φ₀ and one to the right of φ₁>φ₀. Set f_n=ζU_n, g_n=ζV_n (U_n,V_n here denote the unrescaled Ψ). Then f_n,g_n∈Dom C_min*: they are square-integrable, and their formal images are exactly −ζ''U_n−2ζ'∂φ U_n and its sine counterpart, smooth and supported in the finite scalar slab [φ₀,φ₁]. This follows by integration against the original compact smooth finite-volume core. No off-diagonal tail remains. A cutoff sharp in volume is **not** needed and generally would add a residual. These sources have rapidly decreasing tails in n in the sense of all polynomially weighted volume norms on this slab.

The true boundary form satisfies B(f_n,g_m)=a d n δ_nm up to the fixed sign of the boundary convention, B(f_n,f_m)=B(g_n,g_m)=0. Form the restriction of C_min* to Dom C_min plus the finite complex span of the **entire countable family** f_n. It is densely defined symmetric and invariant under ordinary conjugation, hence closable, with equal positive/negative defect dimensions for its closure. It has a conjugation-preserving self-adjoint extension: pick an orthonormal basis in the plus defect space, map it complex linearly to its conjugate basis in the minus space, and use von Neumann's domain formula. This extension contains every chosen f_n simultaneously yet excludes the corresponding g_n. The orientation-even gauge is already enforced. Finite energy gives summability of Wronskians; this statement neither assumes a boundary triple for the whole maximal graph domain nor that these trace functions exhaust it.

This extends the earlier finite assignment for Bessel cutoff witnesses to simultaneously prescribed reflection phases in *all* actual volume channels of the genuine **coupled zero equation**. The existence argument does not pick the physically correct phases, or exclude more general, volume-mixing boundary data.

The finite Lean companion verifies the scalar rescaling and Wronskian algebra, genuine neighboring shift commutator, link-form cancellation, energy derivative algebra and rotation of the flux pairing. The propagator, unbounded estimates, scattering completeness on X and von Neumann construction are analytic, not machine-checked Hilbert-space theorems.
