[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Full signed massive hybrid constraint: every Hilbert zero atom has a necessary dressed ultraviolet energy singularity

For the same actual full noncommuting normalized signed longitudinal graph S_n and unnormalized S_o, fixed UV prescription and m>0 as in `hybrid-inflaton-original-signed-uv-rigidity.md`, write H₀=Σ_m ω_m N_m for the true free Fock energy in the **linearly dressed coordinates** of the project and U=exp(i a⊗K). The background factor is never compressed or restricted in this result. Define H_s with norm ||(1+H₀)^s·||, and H_−s as its Hilbert dual. The physical torus has a positive lowest nonzero frequency and three-dimensional lattice counting with both real sine/cos degrees retained. The source is the quadratic model of [Fernández-Méndez, Mena Marugán & Olmedo, arXiv:1307.5222v2](https://arxiv.org/abs/1307.5222v2) with the project's specified, not independently assumed physical, renormalization prescription.

**Spectral theorem for this source.** If S_n*F=zF with F≠0 and z∈C (in particular z=0 or ±i), then U*F is outside H_(9/2), including the endpoint. No compact homogeneous spectral support, scalar smoothness or exact finite last excited frequency is required. For S_o* f=z f the same conclusion holds in the corresponding prepared coordinates φ=U*M^(1/2)f whenever M^(1/2)f is Hilbert. If it is not Hilbert, no such prepared Sobolev statement is made about that f. Equivalently each original nonzero normalizable eigenstate must either have infinite ⟨M⟩ (M is comparable to V^(2/3) at large volume), or its prepared vector must have an infinite ninth free-energy moment. Any actual signed self-adjoint extension lies inside the appropriate adjoint. The obstruction includes the endpoint; sharpness of the exponent among genuine eigenstates is not asserted.

**Fixed-probe zero window.** For any chosen self-adjoint normalized realization A, if P₀f=1_{\{0\}}(A) f≠0 then

    lim_(δ↓0) ||(1+H₀)^(9/2) U* 1_[−δ,δ](A)f|| = +∞

as an extended norm (∞ outside its domain). A uniform finite bound, even along one sequence of shrinking windows, certifies that this *particular* probe has no zero atom. This is a test of an actual signed spectral measure but does not determine the ordinary **continuous** zero-shell density. The following proof of the UV condition is independent of any self-adjoint extension selection.

## 1. The true adjoint's bare row test is continuous in a negative free-energy Sobolev space

For a fixed finite bare row r and η=χ(a)η₀, with χ smooth compact and η₀ finite volume × scalar Schwartz, use the actual graph tests h_J=U_(>J)(η⊗r) (J larger than its occupied frequencies). By the preceding note these tests belong to the genuine minimal graph, h_J→η⊗r in H, and in ordinary norm

    U* S_n h_J = U_(≤J)* D_J(η⊗r) + o_H(1).

The possibly divergent leading source terms were treated *exactly* in this equality. D_J retains all true background coefficients and the counterterm a²k_J. The same statement with any fixed extra power of a on the output follows by using a sufficiently high original polynomial background graph on the compact-spectral test: each a^j L, for L a source coefficient, is still a true finite-shift polynomial differential operator bounded by such a background graph, and a commutes with the conditional squeeze. This is the actual compact-spectral graph construction, not an assumption that all full solutions have such background moments.

Here sharpen the convergence after U* from a selected finite-vacuum projection to the entire H_−s for each s>1/2. Other than the large leading pair and its subtraction, all terms acting on this fixed bare test are either finite (the occupied-mode number terms), absolutely convergent scalars, or ℓ² sums of created pairs O(ω^−2) and O(ω^−3). They converge ordinarily after U_(≤J)*; these unitaries converge strongly and source coefficients act on the fixed tested η. For unoccupied high m≤J set Θ_J=U_(≤J)* (η⊗r), T_m=tanh(a/ω_m²), c_m=sech(a/ω_m²). At fixed background spectral value the true squeezed vacuum obeys

    U_(≤J)* (b_m†)² (η⊗r) = c_m² (b_m†)² Θ_J − T_m Θ_J.

Indeed its annihilator equation is b_m Θ_J=T_m b_m†Θ_J, and (cosh t b_m†−sinh t b_m) acting once gives sech t b_m†Θ_J; a second application yields the displayed scalar commutator and pair. This is an operator-spectral identity on the compact test.

The dangerous part of U_(≤J)*D_J now becomes

    Σ_(m unoccupied, high≤J) (a/ω_m)c_m² (b_m†)² Θ_J
     + Σ_(m unoccupied, high≤J) [a²/ω_m³−(a/ω_m)T_m] Θ_J .

The second sum is the already absolutely convergent scalar B₀(a), on compact spectral support. The first has a Hilbert *distribution* limit; it need not converge in H. For an arbitrary family of Fock ket vectors v_m, the exact weighted creation bound for finite sums is

    ||(1+H₀)^(-s) Σ_m (b_m†)² v_m||²
        ≤ Σ_m (1+2ω_m)^(-2s) ||(N+2) v_m||².

Move the energy weight through each creation pair; on an output occupation ν of total number n+2, Cauchy–Schwarz bounds the squared row by Σ_m ν_m(ν_m−1)≤(n+2)² times the sum of the squared corresponding weighted input components. Summing ν then each fixed particle sector gives the inequality. In the present application v_m=(a/ω_m)c_m² Θ_J, and ||(N+2)a^q Θ_J|| is bounded uniformly in J for each q, with convergence in these moment norms to Θ=U*(η⊗r). This follows also directly from the compact-range conditional squeeze: the off-diagonal ℓ² sequence sinh(ξ/ω²) on a compact ξ interval gives uniform higher number bounds on every fixed number sector and convergence there (finite product, ℓ² tail, or the known conditional-vector graph bound). For complete detail, conjugating N by this squeeze gives a bounded number multiple, scalar Σsinh² and pair generators with ℓ² coefficients, all uniformly (N+1)-bounded; the same argument iterated controls N² on finite input states, and strong convergence plus that higher moment bound implies convergence in N graph. This proof is independent of *which labels* the finitely many input particles occupy.

The required tail is bounded by Σ ω^(−2−2s)<∞ precisely for s>1/2 in three dimensions. Finite subsets converge strongly, and the uniform weighted tail vanishes. Thus

    B_r(η) := lim_(J→∞) U* S_n h_J   exists in H_−s, with
    a^q B_r(η) ∈ H_−s for every fixed q.

For the test r+2m containing one additional high pair, the same bounds for all terms are uniform except for the actual free row energy, which grows by 2ω_m. Treat the tagged oscillator itself separately in the pair calculation if it is occupied; its non-free coefficients on this fixed finite occupation are uniformly bounded and the particle-number estimates do not depend on its label. In particular

    ||B_(r+2m)(η)||_(−s) ≤ C_(s,r,η)(1+ω_m).          (3)

No cancellation is being assumed of the one actual free tagged energy, and there is no positive-energy bounds assumption on the background. There is an important improvement specifically on the *occupied tagged mode*, needed below. B_(r+2m)(η) is 2ω_m U*(η⊗(r+2m)) plus a vector bounded in H_−1 independently of m. Indeed the above construction bounded every non-free term uniformly with the fixed total number bound; the finite part of the free energy of the other r quanta is bounded as well. The finite-J/free-spectator embeddings converge strongly at fixed m. The projection Π_m=1−P_(vac,m) commutes with H₀, and H₀≥ω_m on its range. Hence the potentially growing term, *even though its squeezed vector has no assumed frequency support*, satisfies ||(1+H₀)^−1 Π_m 2ω_m U*(η⊗(r+2m))||≤2||η||. Consequently

    ||Π_m B_(r+2m)(η)||_−1 ≤ C_(r,η), uniformly in m.              (3′)

The projection here is in the dressed coordinates of the tests. It cannot be dropped from this sharper bound.

If F=Uφ with φ∈H_s and S_n*F=F′, the adjoint identity on h_J passes to

    ⟨B_r(η),φ⟩_(−s,s) = ⟨η,F′_r⟩ .

For S_o* M^(−1/2)F=M^(−1/2)F′, genuine tests M^(−1/2)h_J give the right side ⟨M^−1η,F′_r⟩. The statement is for the full signed adjoint, not inferred by fitting cutoff eigenvalues or a Rayleigh quotient. Write D=I or M^−1 respectively below.

## 2. Finite dressed energy already smooths every fixed bare row in the unbounded background a

Let φ∈H_s, s>1/2, not necessarily smooth in any homogeneous variable. Work in the true a-spectral direct integral (with arbitrary multiplicity). Choose one actual fixed high mode h unoccupied in r. At spectral value ξ, the Fock vector U(ξ)*|r⟩ factors there into its one-mode squeezed vacuum and an otherwise normalized ket. The squared (1+N_h)^(-s)-weighted norm of that one-mode vacuum is

    [cosh(ξ/ω_h²)]^−1 Σ_(l≥0) (1+2l)^(-2s)
                        binom(2l,l)/4^l · |tanh(ξ/ω_h²)|^(2l)
       ≤ C_s [cosh(ξ/ω_h²)]^−1.

The elementary bound binom(2l,l)≤4^l suffices. The fixed bare row F_r=(Uφ)_r is obtained by pairing against U(ξ)*r. Cauchy–Schwarz with the weight and 1+N_h≤C(1+H₀) gives F_r∈D(a^q) for every q, because every fixed polynomial in ξ times cosh(ξ/ω_h²)^(-1/2) is bounded. This does **not** assert φ or F is smooth in the full homogeneous volume/scalar variables; no such assumption is needed. If F≠0, some bare row r is nonzero.

## 3. A necessary mode-by-mode eigenvector tail from the actual tagged full-source identity

Assume the eigen/deficiency equation in one of the two normalizations, so F′=zF. We need only treat φ∈H₁; if not, the H_(9/2) obstruction holds automatically. In the sequel take s=1 in the negative-Sobolev estimate. Let φ_m^0=P_(vac,m)φ, q_m=(1−P_(vac,m))φ. The ket Uφ_m^0 has the exact one-tag conditional squeezed-vacuum ratio, with the entire rest arbitrary. On the dense class of compact-spectral smooth, finite-mode tests with this tagged vacuum the preceding packet proves the strong identity (1) including **all other original noncommuting source terms**. In dual-row form it reads

    √2 ⟨B_(r+2m)(η),φ_m^0⟩ + ⟨B_r(η),T_m φ_m^0⟩
       = 2 ⟨η, [P(1+T_m²)−A T_m+gu²(1−T_m²)] (Uφ_m^0)_r⟩.      (4)

It therefore extends to every tagged-vacuum φ_m^0∈H_s: the left is continuous by §1; on the right place P,A,g† on the smooth test and then the bounded T_m functions, yielding a continuous linear functional at fixed m. Density here is just finite mode/occupation truncation in H_s and approximation by smooth compact a-spectral products on the independent homogeneous factor. Equation (4) does not require φ_m^0 to be in the signed operator domain, and in particular it does not replace S* by an arbitrary compressed operator.

Replace φ_m^0 by φ in (4). Since q_m=Π_m q_m, estimate (3′) and the bounded T_m on H₁ give a uniform bound C||q_m||₁ for the two left errors. The bracket on the right tested on η has uniformly bounded norm as m increases: its largest piece u^−1 T_mη is bounded by u||aη||; T_m preceding any other smooth test coefficient is bounded. Its error is O(||q_m||). Similarly the output satisfies

    |⟨Dη, √2 F′_(r+2m)+T_m F′_r⟩| ≤ (1+√2)|z| ||Dη|| ||q_m||

by the exact vacuum ratio on zφ_m^0. Putting the true adjoint row equation of §1 into (4), the scalar

    J_m =
       2⟨η,[P(1+T_m²)−A T_m+gu²(1−T_m²)] F_r⟩
       −⟨B_r(η),T_m φ⟩ + ⟨Dη,T_m F′_r⟩

therefore obeys |J_m|≤C_(η,r,z)||q_m||₁. The two terms not explicitly in brackets are **even** to order five. For the negative-Sobolev term transfer T_m to B_r(η), whose a moments in H_−s were proved in §1. By the spectral theorem on this Hilbert scale (H₀ commutes with a), T_m B_r= u² a B_r+O_(−s)(u⁶). The last term likewise has an even expansion by §2 or smoothness of Dη. With all true coefficients kept in order, the only possible nonzero powers through five are 2,3,5; the odd jets are exactly 2⟨η,L₃ F_r⟩ and 2⟨η,L₅ F_r⟩ from (2) of the preceding packet. There is an O(u⁶) scalar remainder, uniform in the direction of m. These estimates require only finite Taylor expansions on the real axis, not a bounded spectrum or holomorphic extension of all our unknown-state vectors.

For any nonzero F_r these two odd jets cannot vanish as distributions on all the compact-spectral tests η. If they did, cutoff approximation of each true finite volume × smooth compact p test by χ(a/T)η₀ gives the two weak equations of the preceding packet. By §2, a F_r∈D(a²); the actual C_min* positivity/injectivity proved in `hybrid-inflaton-background-coefficient-selfadjoint.md` then forces F_r=0. Thus fix a single test η for which at least one odd coefficient is nonzero. Its first nonzero coefficient is of order k∈{2,3,5} (if the even second-order coefficient is nonzero it leads). It follows from the asymptotic expansion that |J_m|≥c ω_m^(−k) for **every** sufficiently high actual m. For that state, row and test,

    || (1−P_(vac,m)) (1+H₀) φ || ≥ c′ ω_m^(−k).                (5)

This is a lower bound on the *weighted* high-mode occupation projection, not an unconditional bound on plain high-mode probability. It is stronger than detecting no exact last high frequency. No positive state or boundary is fabricated for this argument: (5) is necessary if a nonzero Hilbert eigenstate or deficiency vector exists.

## 4. Three-dimensional critical summation and fixed-probe interpretation

Sum the square of (5), weighted by ω_m^p, with p=2k−3∈{1,3,7}. The right side sums ω^(−3), logarithmically divergent for the actual torus modes. On the occupation basis

    (1+H₀)^p ≥ Σ_m ω_m^p 1_(N_m>0),   p≥1.

Indeed the sum of the individual positive energies to power p is bounded by the p-th power of their sum, and occupation integers ≥1 can only increase the right-hand total energy. The projections and (1+H₀) commute. Hence φ cannot belong to H_(1+(2k−3)/2); in particular it cannot belong to H_(9/2), even at the endpoint. Combined with the trivial case φ outside H₁, this proves the claim for every nonzero normalized signed eigenvector without any background regularity hypothesis. The argument also applies to the residual torus translation constraint by projecting all actual tests onto invariant states before pairing: the true full source commutes with the compact translation group, and both the energy weight and summed high-shell condition are invariant. It does not assume that a single real oscillator number is by itself a gauge-invariant observable.

For a selected normalized A, the shrinking actual spectral windows converge strongly to its point spectral projection P₀ at zero. The graph of the closed operator (1+H₀)^(9/2) U* is weakly closed. If a sequence of such window outputs had bounded graph norms, a weakly convergent subsequence of the derivative outputs would put its strong Hilbert limit P₀f in that domain. By the eigenvector obstruction this is possible only for P₀f=0. This proves the stated fixed-probe extended-norm limit; it distinguishes a point atom from a continuous density at zero. The same reasoning for the original A_o requires bounds on its **prepared** coordinates M^(1/2) E_I(A_o)f: if the vectors and their prepared Sobolev norms are uniformly bounded along a sequence, weak closedness first for M^(1/2), then for U and the energy weight, places M^(1/2)P₀f in the forbidden Sobolev domain. Equivalently the original composite test operator (1+H₀)^(9/2) U* M^(1/2) is itself closed: convergence of its outputs implies convergence of M^(1/2) times the inputs by the bounded inverse of the energy weight; now use closedness of M^(1/2). An original zero atom outside D(M^(1/2)) is allowed, but already has infinite composite extended norm. Thus a nonzero atom forces divergence of the *prepared composite* norm of every shrinking-window family in the unnormalized theory as well.

Equivalently a nonzero zero-atom projection cannot preserve the entire dense smooth dressed energy space in the normalized theory. This criterion does not establish the existence of a particular zero atom, select the global signed domain, or compute the continuous zero measure. The full negative-Sobolev convergence, weak-domain transfer, spectral smoothing and countably many physical modes are analytic. The Lean companion independently verifies the finite occupation combinatorics, squeeze algebra and critical powers.
