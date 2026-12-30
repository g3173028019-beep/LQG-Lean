[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original modified-LQC Lorentzian regularizations: distinct chirped spectator harmonics cannot cancel integrated UV production

Sources: Cailleteau et al., arXiv:0808.0190, https://arxiv.org/pdf/0808.0190, actual canonical negative exponential scalar; Saini–Singh arXiv:1812.08937, https://arxiv.org/pdf/1812.08937, original independently regularized mLQC-I and mLQC-II Hamiltonians Eqs.(2.19)–(2.23),(2.32)–(2.36). The previous packet rigorously derived the standard LQC scalar-induced chirp and single stationary-phase transfer. Here the different original Lorentzian Hamiltonians generate **two different harmonics** of the chirp, and thus a nontrivial interference question. We show explicitly that interference cannot cancel integrated UV particle production, despite possible zeros at individual frequencies. This is an analysis of the actual polynomial-in-holonomy Hamiltonians, not a change of the earlier physical setup's free parameters.

## 1. Exact scalar matter and original modified Hamiltonian evolution

Use κ²=8πG, exponential slope λ_s>0, fixed U>0 and V(φ)=−U exp(λ_s κ φ), holonomy length λ_h>0, g=γ²>0, A=1+g, ρ_c=3/(8πGγ² λ_h²). Put b angle θ=λ_h b. Directly from the actual source constraints, the matter density on each original effective Hamiltonian is bounded as a periodic polynomial in θ:

    mLQC-I:   ρ/ρ_c=x(1−A x),    x=sin²θ.
    mLQC-II:  ρ/(4ρ_c)=y(1+g y), y=sin²(θ/2).

In the first case the continuous original b Hamiltonian can include negative total matter density down to −gρ_c when x=1; the canonical scalar with unbounded negative potential can realize it. We analyze this precise extended effective Hamiltonian solution; imposing an independent requirement of nonnegative total density throughout would restrict its domain, and the full repeated chirp would then not follow for mLQC-I. In the second case the original real b branch gives nonnegative bounded total density throughout.

The source v and b Hamilton equations, using the matter constraint, give in both cases

    b_dot=−4πGγ(ρ+P)=−4πGγ φ_dot².

For sufficiently large φ the bound on ρ implies φ_dot²=2(U exp(λ_sκφ)+ρ)>0. Choose the source positive scalar-roll direction. Exactly as in the standard proof, y_s=exp(−λ_sκφ/2) satisfies

    (y_s)_dot=−c√(1+(ρ/U)y_s²),  c=λ_sκ√(U/2),

which remains bounded away from zero from some sufficiently small y_s onward; the bounded (possibly negative) ρ changes it only by O(y_s²). The exact coupled smooth equations then reach y_s=0 in finite proper time t_s with τ=t_s−t,

    y_s=cτ+O(τ³),  φ_dot²=2U/(c²τ²)+O(1),
    θ=−D/τ+θ0+O(τ),  D=8πGγ λ_h U/c²=2γ λ_h/λ_s²>0,

and derivative of the angle's final O(τ) remainder bounded. These are actual Hamiltonian solutions on the selected domain up to the scalar singularity, not WDW or test-scalar substitutes.

The exact original Hubble equations of the two prescriptions simplify, respectively, to

    H_I = sin(2θ)[A cos(2θ)−g]/(2γ λ_h)
        = A sin(4θ)/(4γ λ_h) − g sin(2θ)/(2γ λ_h),

    H_II = sinθ[A−g cosθ]/(γ λ_h)
         = A sinθ/(γ λ_h) − g sin(2θ)/(2γ λ_h).

Both are finite sums of two nonzero harmonics at finite γ. Nontrivial Hubble oscillations persist up to the endpoint, while integrating the two exact chirps gives a=a_s+O(τ²), just as handled for each individual harmonic in the prior packet. A static positive metric continuation a=a_s on the right defines the same specified passive ordinary spectator transfer experiment (not a continuation of the original diverging matter). It is Lipschitz; one may smoothly splice in a static past away from the exact local solution.

## 2. Two stationary-phase amplitudes in exact mode dynamics

Write H=Σ_j h_j sin(jθ) with the actual real coefficients above, where j=2,4 for I and j=1,2 for II. In conformal s=−η near the left endpoint, τ=a_s s+O(s³) and jθ=−A_j/s+j θ0+O(s), A_j=j D/a_s>0. The exact original ordinary minimal scalar mode equation in q=aχ,p=aχ' yields α'=ℋ e^(2ikη)β, β'=ℋ e^(-2ikη)α with ℋ=aH. As established in the standard chirp packet, the uniformly truncated oscillatory primitive bound is O(k^-3/4) for each harmonic, hence also for their finite sum. Integration by parts in the exact equation gives β_out=∫ℋ e^-2ikη dη+O(k^-3/2). No small holonomy harmonic assumption is needed.

Each positive A_j/s carrier has a unique stationary point at s_j=√(A_j/(2k)); the negative carrier is nonstationary. The exact local phase argument of the previous packet gives

    β_k = k^-3/4 Σ_j C_j exp[i b_j √k] + O(k^-1),

    b_j=2√(2 A_j), 
    C_j=−(a_s h_j/(2i)) exp[−ijθ0+iπ/4]
                     √π A_j^(1/4) 2^-3/4.

All frequencies b_j distinct and coefficients C_j nonzero for g>0. These phases are computed at the source's original holonomy harmonics, not selected phenomenologically to manufacture a divergence. At individual k the leading term may interfere destructively; therefore one must not infer a pointwise lower bound proportional to k^-3/2 for all k.

Squaring the exact expression gives

    |β_k|²=k^-3/2[Σ |C_j|²+2 Re Σ_{i<j} C_i overline{C_j}
                                  e^{i(b_i−b_j)√k}]
              +O(k^-7/4).

The diagonal coefficient is strictly positive,

    S=Σ |C_j|²=π a_s² Σ h_j² √A_j /2^(7/2).

In particular each actual sign of the Lorentzian term changes interference phases but its squared amplitude adds positively to the integrated production.

## 3. Exact leading integrated ultraviolet divergence despite interference

For a fixed large lower cutoff and upper comoving momentum K, ordinary number and produced energy in the static out region have radial integrals proportional to ∫^K k²|β_k|² dk and ∫^K k³|β_k|² dk. Interference cannot remove their leading terms. Indeed, for any fixed nonzero b_i−b_j, substitute z=√k:

    ∫^K k^(1/2) exp[i(b_i−b_j)√k] dk
        =2∫^√K z² exp[i(b_i−b_j)z] dz=O(K),

    ∫^K k^(3/2) exp[i(b_i−b_j)√k] dk
        =2∫^√K z⁴ exp[i(b_i−b_j)z] dz=O(K²),

by one integration by parts and bounded lower powers (or direct evaluation). The O(k^-7/4) error integrates to O(K^(5/4)) and O(K^(9/4)), respectively, both subleading. Consequently

    ∫^K k²|β_k|² dk = (2/3) S K^(3/2)+o(K^(3/2)),
    ∫^K k³|β_k|² dk = (2/5) S K^(5/2)+o(K^(5/2)).

The same positive leading asymptotics up to the volume factor hold for a finite cubic spatial torus. Its radius lattice count N(K)=c_vol K³+O(K²) follows by covering lattice points with unit cubes. Summation by parts of a cross-term weight k^-3/2 exp(iΔ√k) against the O(k²) radius error gives O(K), since the derivative is O(k^-2); for energy the weight is k^-1/2 exp(iΔ√k) and the error is O(K²). The purely diagonal weights have even smaller lattice error. Thus neither exact two-carrier interference nor sampling on the physical torus prevents divergence of the Fock Hilbert-Schmidt norm or produced energy.

This is a sharp original effective-model comparison: different Lorentzian regularizations supply additional chirp frequencies but the positive diagonal amplitude dominates the integrated UV tails. It does not imply existence of the same matter solution beyond its divergent scalar, a universal instability of modified LQC, or divergence in a cutoff/full-quantum theory. In particular the mLQC-I conclusion is conditional on evolving its genuine continuous b Hamiltonian through its allowed bounded negative-density region for this negative-potential canonical matter, as explicitly specified above.

Lean boundary: ModifiedLQCExponentialChirpInterference.lean gives exact finite source harmonic identities. Scalar asymptotic, exact oscillator mode transfer, stationary phase and integrated interference estimate are analytic.
