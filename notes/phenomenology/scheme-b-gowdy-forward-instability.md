[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original hybrid Gowdy scheme B: full first-step angular/Fock instability, beyond vacuum-only inversion

Primary source: Martín-Benito, Mena Marugán, Wilson-Ewing, arXiv:1006.2369v2, https://arxiv.org/pdf/1006.2369, Eqs.(2.8)–(2.11),(3.2)–(3.12),(4.1)–(4.3), and the stated §IV use of the vacuum inversion to construct a perturbative inhomogeneous solution. This follows the exact original hybrid model with both gravitational wave pair interaction and free Fock Hamiltonian, not a different matter quantization. Prior scheme-b-volume-clock-kernel.md showed the vacuum first-step inverse is not bounded and unrestricted algebraic-dual data do not fix the full solution. Here we show the *actual full first-step* map is unstable in ordinary anisotropy/Fock counting norms for every fixed interaction strength, even testing only finite-support anisotropy data and balanced Fock vacuum. This does not rule out a deliberately different weighted/dual-valued or restricted perturbative solution space.

## 1. Exact structure of the forward block including Fock interactions

Choose the source's ε=2 rational orbit (λσ⋆,λδ⋆)=(1,1), with first volume slice v=2 and successor v=6. The ordinary slice space is H=ℓ²(Q_{>0}²)⊗F_p, where F_p is the net θ-translation-momentum-zero Fock subspace. The source constraint Eq.(4.1) contains the homogeneous Bianchi I block C_H, a free H0 diagonal in volume, and

    const · R (Θσ+Θδ)^2 R ⊗ H_int,
    R=[1/|pθ|^(1/4)]^2.

The regulated inverse triad eigenvalue (4.3) gives on every positive slice v

    R_v(g,h)=c_v L(g,h), L(g,h)=g h,
    c_v=2[ sqrt(v+1)−sqrt(|v−1|) ]² /
         (4πγ sqrt(Δ) ℓ_Pl³)^(1/3)>0.

Each Θ_i is the source Eq.(2.8) operator with ±2 volume shifts and factors depending only on volume/orientation, besides the directional angular translation. In the forward change by 4, only two same-direction raising actions in (Θσ+Θδ)^2 contribute; these are the four words σσ, σδ, δσ, δδ. Their volume prefactors at v=2,4,6 are finite and the corresponding angular actions are fixed rational translations. The two R_v multipliers supply exactly one power of L on each side. No angular dependence beyond those actual translations and multipliers is introduced. The free H0 term is diagonal in v and contributes nothing to the forward block.

After dividing the full first-row equation by its original nonzero homogeneous forward prefactor, its actual forward block is therefore

    B=A⊗I + Σ_{r=1}^4 c_r (M_L T_r M_L) ⊗ H_int,

where A is the six-translation vacuum forward operator, M_L is multiplication by λσλδ, T_r are the actual four rational translation words, and c_r are finite real or complex constants determined by the ordering and fixed physical couplings. Their exact numerical values are not needed for the proof; only the precise common double multiplication by L and finite number of words enter. This is not a truncation in H_int. On finite-support anisotropy data and finite-particle Fock tests in the source domain, it is the actual forward action.

Write the first-row equation B Ψ_1=C Ψ_0, absorbing the sign of the same-volume terms into C. The backward volume branch vanishes at v=2 through its intermediate zero-volume factors. Any first-row term from the hybrid interaction has H_int as its Fock factor; the free term has H0.

## 2. Exact vacuum matrix elements and rational translations

In the original (4.2), the ±m terms contribute together 1/m times the pair creation from the vacuum. With normalized two-mode state |1_m,1_(-m)> for m>0,

    H_int |0> = Σ_{m≥1} (1/m) |1_m,1_(-m)>,

so ||H_int|0>||²=Σ 1/m²=π²/6<∞. Also <0|H_int|0>=<0|H0|0>=0 and H0|0>=0. Every created pair has zero net θ momentum; therefore the Fock vacuum and the resulting vector belong to F_p. This establishes the relevant domain and symmetry pairings without treating the infinite Fock sum as a finite-mode regulator.

For q∈Q_{>0}, use the actual anisotropy unitary (U_q f)(g,h)=f(g/q,h). It rescales the product L on support by q while preserving norm. Every rational translation T commutes with U_q. Thus on finite support,

    M_L U_q = q U_q M_L,
    M_L T M_L U_q = q² U_q M_L T M_L.

The adjoint word with T⁻¹ has exactly the same scaling. These identities use the real multiplicative labels of the actual inverse triad at fixed volume; they are not an angular reweighting of the Hilbert space.

## 3. Full forward block has normalized approximate null vectors

The actual six-translation operator A has Fourier multiplier at ε=2

    A=a+b+c+d+ad+bc,
    a=χσ(3/2), b=χσ(2),
    c=χδ(3/2), d=χδ(2).

Take the cubic-root phases a=b=ω and c=d=ω², with ω primitive root and ω+ω²=−1. This gives A=0 exactly, and the same-volume vacuum numerator B_0=b/d+d/b+b+b⁻¹+d+d⁻¹=−3. Normalized finite angular quasimodes f_j can be explicitly prepared as the corresponding character times a uniform box on increasing exponents of primes 2,3 in both anisotropy directions, zero elsewhere. Indeed the subgroup generated by 2 and 3 is free abelian of rank two and each translation occurring in the initial row is in this subgroup. A fixed translation of such a modulated box differs from multiplication by the character phase by the square root of the boundary-box fraction, which tends to zero.

Therefore ||A f_j||→0 and ||A^* f_j||→0. Furthermore <f_j,B_0 f_j>→−3 by the same phase estimate. All these test states have finite support. For each j choose q_j∈Q_{>0} sufficiently small that q_j² times the sum of the finite norms ||M_L T_r M_L f_j|| and ||M_L T_r^* M_L f_j||, times the fixed coefficients and ||H_int|0>||, is less than 1/j. Set

    g_j=(U_(q_j) f_j)⊗|0>.

These are norm-one states in the original physical diffeomorphism-compatible Fock sector and finite-support anisotropy domain (vacuum vector is in the full H_int domain). Exact scaling from §2 and commutation of A with U_q give

    ||B g_j||→0,   ||B_form^* g_j||→0,

where B_form^* is the actual local adjoint action on these finite-support tests. In particular adding the exact interaction cannot make the forward step bounded below, regardless of its fixed coupling strength. This uses one actual wavefunction family at very large λθ and fixed volume, not a claim about generic semiclassical small inhomogeneities. A closed everywhere-surjective injective extension with bounded inverse cannot agree with this forward action. A closed bijection onto ordinary slice H is also impossible, since its inverse would be everywhere-defined closed and hence bounded.

## 4. No bounded initial-to-successor transfer for the exact first equation

The previous approximate-kernel result alone could conceivably allow bounded transfer on the special range of C. We now exclude this for the actual original first-row right-hand side.

Take the same g_j as normalized initial slice data. Its Fock vacuum pairing annihilates every actual H_int and H0 contribution in C, regardless of the angular factors. The homogeneous same-volume vacuum term survives, with nonzero prefactor from Eq.(3.2) equal to sqrt(2/6)=1/√3 in the forward-normalized equation. Rational translation U_q commutes with these vacuum multipliers. Consequently

    <g_j,C g_j> → −3/√3 ≠ 0.

Suppose an ordinary normalizable successor y_j exists with the actual first equation B y_j=C g_j interpreted at least weakly against the stated finite-support/angular-vacuum test g_j. The exact source local matrix elements then require

    <B_form^* g_j, y_j> = <g_j,C g_j>.

Cauchy–Schwarz gives ||y_j|| ≥ |<g_j,Cg_j>| / ||B_form^*g_j||, or no solution if the denominator is zero. The numerator tends to √3 in modulus, the denominator to zero. Thus any such ordinary Hilbert-slice successor must have norm diverging along these norm-one initial states, or fail to exist. No bounded, everywhere-defined initial-to-successor map in the two original counting/Fock slice Hilbert norms is possible, even with the full untruncated H_int included. This is stronger and more specific than absence of a bounded inverse for B alone.

The source explicitly treats the hybrid solution as a perturbative expansion in H_int and generic constraint solutions in algebraic dual spaces. Our instability does not establish that no such selected/weighted dual solution space can be consistently constructed; it states precisely why the vacuum inversion plus the original ordinary Fock Hilbert product do not imply a stable all-data volume-time evolution. In particular the zeroth-order vacuum pole and ambiguity cannot be assumed cured by the interaction, and the exact full first-row weak equation already prevents an ordinary bounded Hilbert transfer. The finite-support Fock kinematical domain itself remains valid. A physical Hilbert space defined solely on initial data with a distinct topology for later slices needs its own explicit construction, such as the vacuum measurable-branch weighted completion discussed previously; carrying that construction through the noncommuting full hybrid operator remains open.

## Lean boundary

SchemeBGowdyForwardInstability.lean checks the exact quadratic rescaling of the two inverse-triad factors, paired vacuum coefficient, cubic-root nonzero numerator normalization and elementary bounded-transfer obstruction. The actual source-word expansion, finite-angular normalized quasimodes, Fock domain and full first-row weak pairing argument are analytic results and not asserted full Lean verification.
