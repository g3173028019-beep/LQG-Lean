[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The genuine scalar-clock Hamiltonian of a pure incident branch and its dynamical number metric

This concerns the original negative-exponential LQC lattice, not the instantaneous frozen operator or independent Bessel oscillators. For a globally matched reflecting state the two temporal traces are linked and both are generally populated. This result gives the actual first-order evolution of **one propagated component** that enters those physical waves. It does not silently replace the full self-adjoint constraint by a positive-frequency square root.

In original scalar time t=φ denote by E(t) the actual position value of the free-negative-sign right scattering wave, with tail Ψ∼τ^{-1/2}exp(−iDτ)h, D=dN, τ=exp(at). The [finite-clock sign-isomorphism theorem](lqc-domain-selected-exact-finite-clock-node.md) proves E(t):K_s→K_s is invertible for each finite t and s≥0. Put

    H(t)=i ∂_t E(t) E(t)⁻¹,                   U(t,s)=E(t)E(s)⁻¹.
    i ∂_t Ψ=H(t) Ψ,       H(t)²+i ∂_t H(t)=Θ+q exp(2at)N².

The first equality is exact on the domain of the differentiated transition: H:K_s→K_{s−1} and the second identity holds on smooth data, for example as K₂→K identifications after the required time derivatives. To justify derivatives of the inverse, on finite collars use the local uniform boundedness of the sign parametrices and their inverse: on the half-scale the conserved one-sign flux bounds the inverse by the uniform derivative-position propagator bound, and on higher scales the uniformly bounded smoothing parametrices bootstrap that estimate. At scale zero use a parametrix with compact errors and compactness of the gain on a finite collar: a sequence of normalized near-kernel vectors at t_n→t₀ is precompact from the uniform regularizing remainder and strongly continuous parametrix, contradicting the zero kernel at t₀. Thus difference quotients on smooth profiles may be taken with one derivative lost, the clock equation supplies the second derivative, and differentiating E E⁻¹=I gives the Riccati equation above. One may equivalently differentiate the equation on actual smooth trajectories; invertibility of the sign map means these test all smooth positions. U(t,s) obeys the exact chronological composition law. An instantaneous replacement H=(Θ+q exp(2at)N²)^{1/2} would omit i ∂_t H and generically does not satisfy the equation.

## The positive metric and the meaning of self-adjointness at a clock

With conjugate-first pairing, the conserved actual Wronskian on two negative-sign waves is −2ia<D^{1/2}h,D^{1/2}g>. At a finite slice it is −i[<q,Hq'>+<Hq,q'>]. Consequently

    R(t)=(H+H†)/2 = a (D^{1/2} E(t)⁻¹)* (D^{1/2} E(t)⁻¹)

as a positive closed form with domain K_{1/2}; † in the identities on the Hilbert scale is the form adjoint. Its form norm is equivalent to the physical number-half-derivative norm at each fixed t. In particular U(t,s) is **unitary between the different positive clock metrics** R(s) and R(t). It is not generally unitary for the unweighted geometric-number K norm, and R is not a universal scalar norm for a general reflecting standing wave; two matched signs have canceling signed flux. The positive evolution here is the split incoming component, whose actual position can be recombined with the reflected component.

The mixed-clock Wronskian of a pure positive-sign and pure negative-sign wave vanishes. It gives H_+=−H† for H_+=i E_+' E_+⁻¹. Reality of the original evolution gives H_+=−conj H. Thus H†=conj H; in the real volume basis one may write H=R+iS with symmetric real R,S on the smooth scale. Real and imaginary parts of the Riccati equation and metric conservation read

    Θ+q exp(2at)N²=R²−S²−S',           R'+RS+SR=0.

There is an *anticommutator*, not a commutator, in the second identity. These are scale identities, not an assumption of a common self-adjoint unbounded-operator domain for all t. They identify which inner product the original scalar propagation conserves.

## First actual geometric corrections in the late-clock Hamiltonian

For each fixed finite-support original volume vector y, in K (also in any fixed finite higher volume norm at fixed y),

    H(t)y/a = [τD − (i/2)I + τ⁻¹K + iτ⁻²L]y + O_y(τ⁻³),
    DK+KD=B,     DL+LD=2K,    B=Θ/a²+¼I.

Thus K_{mn}=B_{mn}/[d(m+n)] and L_{mn}=2K_{mn}/[d(m+n)]. These are actual tridiagonal correction matrices, not a λ-dependent guessed potential. In the genuine orthonormal number basis

    K_nn=(2κ n²+¼)/(2dn),          κ=c²/a²,
    K_{n+1,n}=K_{n,n+1}=−κ√[n(n+1)]/(2d),
    L_{n+1,n}=−κ√[n(n+1)]/[d²(2n+1)].

Here the sum of frequencies in the Riccati Sylvester coefficient differs from the squared-frequency detuning used for a measured sideband. The ordinary leading amplification/damping is Im H≈−a/2, while the conserved metric has R≈aτD. In particular the genuine branch has an imaginary scalar squeezing term even arbitrarily late, rather than simply the positive self-adjoint frozen square root. The approximation is for fixed finite support, not the operator-norm asymptotic of the unbounded H on arbitrary high-volume states.

For control of the expansion, put F(τ)=√τ E(t) and use the [true all-order finite-support right expansion](lqc-sharp-late-finite-volume-leakage.md) to write F≈P(τ) exp(−iDτ), P=I+τ⁻¹P₁+⋯. Each coefficient acts by a genuinely finite-band matrix on a fixed finite test. The expansion and its first τ derivative have arbitrarily high inverse powers of accuracy in every prescribed finite Sobolev norm for fixed input support, by zero-terminal forced correction and the corresponding higher-energy estimates. To invert it here one also needs F⁻¹ uniformly bounded at late clocks. From the finite-clock proof, Q=b+constant+O_Cᵏ(τ⁻²), A=1+O_Cᵏ(τ⁻²); full-circle pullbacks and inverses are uniformly bounded. Their wrong-sign-frequency block is O(τ⁻²) in any fixed Sobolev norm: differentiate the Fourier coefficient along Q=b+constant+s p, ||p||_Cᵏ≤Cτ⁻²; integration by parts in jQ+mb gives C_k τ⁻² j(j+m)^{-k}, summable with any fixed weights by taking k large. The inverse has the same bound. The subprincipal-clock remainder of the full F costs O(1/τ) in the operator norm here. The two-sided parametrix therefore inverts by a Neumann estimate uniformly for large τ.

Now take any desired finite number of terms of the formal polynomial inverse of P on y. Its coefficient vectors have finite support independent of τ; their phases exp(iDτ) do not change their finite bounds. Applying F and the uniform true inverse shows this inverse series gives the same accuracy on y for F⁻¹, even though P-I need not be small in operator norm on the full volume space. Multiplying by the true derivative F' costs at most one volume degree. The generator expansion is therefore given on the tests by iτP'P⁻¹+τPDP⁻¹−iI/2, and it obeys the formal Riccati hierarchy by the original wave recursion to every required order. The leading-order τ terms fix the constant correction −iI/2. Matching the real constant and then the imaginary τ⁻¹ coefficients gives the displayed two Sylvester equations; D has strictly positive spectrum so the entrywise solution is unique. This argument does not differentiate an uncontrolled high-volume asymptotic or invert a fictitious finite matrix. For other constraint energies E in a fixed bounded positive band, only the additional diagonal E/a² enters the first B coefficient.

Lean 4.37.1 LQCExponentialTrueScalarClockGenerator.lean checks the noncommuting real/imaginary Riccati algebra, the physical Sylvester sum and explicit gravitational link, leading metric transport, and exact composition. Hilbert-scale differentiability, flux, inverse asymptotics and the original time-evolution representation are analytic.
