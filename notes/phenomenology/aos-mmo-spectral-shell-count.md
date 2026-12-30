[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Extended AOS black hole: genuine MMO large-mass spectral shell count

Source: arXiv:2306.06090, *Extended phase space quantization of a black hole interior model in Loop Quantum Cosmology*, https://arxiv.org/pdf/2306.06090, Eqs.(2.7),(3.3),(3.6)–(3.9),(4.1),(5.1)–(5.6). The source chooses a continuous-mass algebraic-dual construction. Our preceding packet established the exact growing branches and the critical weight of that dual construction. Here we instead solve a precise spectral alternative on the **original source MMO positive orientation counting Hilbert space**, including the AOS large-mass holonomy scale. This is distinct from the reciprocal-mass model in arXiv:2006.08313: different operator ordering and holonomy power. No claim that this alternative replaces the published continuous rigging.

## 1. Original operator, positive orientation and bounded ordering comparison

Fix the positive sector offset a=ε̃_b/2∈(0,1], n≥0, X_a ψ_n=(n+a)ψ_n, μ=mL0>0. Equation (2.7) identifies p̃_b=γ X_a, so the actual geometric b fibre of Eq.(4.1), shifted to its zero constraint, is

    h_m = (Ω_a+μ)²+d(m)² X_a²−μ²,
    d(m)=γ|δ_b(m)|,
    (Ω_a ψ)_n = i/2 [sqrt((n+a)(n+a+1)) ψ_(n+1)
                    −sqrt((n+a)(n+a−1)) ψ_(n−1)].

The lower term is absent at n=0. Eq.(3.3) gives the physical large-mass scale d(m)=D m^(-1/3)(1+o(1)), D=γ(√Δ/(√(2π) γ²))^(1/3)>0 in source units. In particular we need only this true asymptotic scale, not its extrapolation into the Planck regime. In the following large-m spectral-index theorem only the asymptotic is assumed, no derivative bound or small-m hypothesis.

The original positive quadratic form after adding μ² is naturally the square norm of the closed graph operator

    T_a(m) ψ = ((Ω_a+μ)ψ, d X_a ψ),

on D(X_a), since Ω_a is symmetric and bounded relative to X_a there. For each fixed d>0 its graph norm is equivalent to the D(X_a) graph norm, and finite support is the form core. The associated self-adjoint operator has compact resolvent because X_a→∞. This is the standard counting-Hilbert (Friedrichs form) realization, not an imposition of decaying branches in the source's weighted algebraic dual. Comparing formal coefficients alone would be unsafe because Ω_a is unbounded.

Define an exactly solvable comparison operator on the full half-integer lattice n∈Z with X_* = n+1/2 and

    (Ω_* ψ)_n = i/2 [(n+1) ψ_(n+1) − n ψ_(n−1)].

The link across n=-1/0 vanishes exactly. The unitary reflection n→−n−1 takes X_*→−X_* and Ω_*→Ω_*, so the negative and positive halves are exactly equivalent for T_*†T_* and shifted h_*. Restrict the comparator to the positive half and compare on that same Hilbert space with the actual MMO ordering. For x=n+a>0,

    x+1/2−sqrt(x(x+1)) = 1/[4(x+1/2+sqrt(x(x+1)))].

The difference from the comparator link n+1 is therefore uniformly bounded, including near the lower endpoint for every fixed a. The difference X_a−X_* is exactly (a−1/2)I. Both operators have the same form domain D(n). Since d(m) is bounded in the large-m region, there exists K independent of large m such that

    ||(T_a(m)−T_*(m))ψ|| ≤ K ||ψ||.

Here T_* on the positive half is understood; the μ term cancels. This bounded estimate is on the **first-order graph operators**, not their quadratic Hamiltonian difference, which need not be bounded. The min-max principle for squared closed form norms gives for their ordered square-root eigenvalues s_j,

    |s_j(T_a)−s_j(T_*^+)|≤K.

Indeed s_j(T)=inf_dimS=j sup_{ψ∈S,||ψ||=1}||Tψ|| for S in the common form domain, and the two norm estimates transfer directly. Thus at μ>K the actual number of negative h_m eigenvalues is between half the full comparator's respective strict counts of s_j(T_*) below μ−K and below μ+K. Compactness makes these all finite. This controls the actual MMO ordering without a high-volume continuum approximation or an exact identification with a different lattice.

## 2. Exact Fourier transform of comparator and optical reduction

Use the complete Fourier basis exp(i(n+1/2)θ), i.e. antiperiodic functions on a 2π circle. Let Dθ=−i∂θ and s=sinθ. The full competitor has exactly

    X_*=Dθ,  Ω_*=sDθ−i s'/2.

Its closed form is elliptic for d>0. The mixed derivative from the imaginary coefficient integrates to −(s s')'/2, so

    ||Ω_*f||²=∫[s²|Dθf|²+V0|f|²],
    V0=−s s''/2−s'^2/4=(3s²−1)/4.

The form of h_* becomes

    ∫[A|Dθf|² + 2μs Re(overline{Dθf}f) + V0|f|²],
    A=s²+d².

Complete the magnetic square with W=μs/A. Gauge transformation removes W, retaining only a fixed twisted circle boundary. The exact effective potential is V0−μ²s²/A. Apply Liouville coordinate t=∫_0^θ A^-1/2 and shape transform f=A^-1/4 u, with the gauge already removed. The kinetic expression is ||u_t−(A'/(4√A))u||². Both the coefficient and its optical derivative A''/4−(A')²/(8A) are uniformly bounded, since A'=2s s' and (A')²/A≤4; integration of the mixed term respects the twisted boundary. Therefore the transformed exact full comparator is

    −∂t²−μ²F(t)²+R(t),    F=|s|/√A,   ||R||∞≤C

on an optical circle of length

    ℓ_d=∫_0^(2π) A^-1/2 dθ=4 log(1/d)+O(1).

Also |dF/dt|≤1 away from the zeros of s, and continuity gives a global Lipschitz constant 1. The square-root thresholds μ±K of the positive operator h_*+μ² correspond to an additional constant potential correction O(μ) in the transformed h_*; the same estimate below handles both thresholds.

## 3. Uniform bracketing including actual ordering shift

Partition the optical circle into segments of length ≤η=μ^-1/2, with O(ℓ_d/η+1) pieces, almost all of length η. Dirichlet cuts give a lower count and independent Neumann cuts an upper count, regardless of the twist. On each interval replace F by its extrema and the perturbation by its extremal O(μ) bound. Constant wells give the negative spectral count to within O(1+b√μ) of bμF/π on a segment of length b: this follows from the elementary Dirichlet/Neumann spacing π/b and

    |sqrt(max(0,v²+e))−v|≤sqrt(|e|) for v≥0.

The Lipschitz variation changes the leading term by ≤μ η b/π. Sum to obtain the same uniform estimate at both thresholds,

    N_full(threshold μ±K)
      = (μ/π)∫_0^ℓ_d F(t)dt + O(√μ ℓ_d+1).

Strict equality at a threshold can be handled by the constant-well O(1) bound; no nondegeneracy assumption enters this estimate. The actual ordering's count is sandwiched between half these full counts, exactly because the link at the half-integer reflection plane is cut and both comparator halves equivalent. Thus the genuine positive-sector MMO negative index is

    N_-(h_m)= (2μ/[π√(1+d²)]) atanh[1/√(1+d²)]
                 + O(√μ log(1/d)+1).

The phase integral used is the exact substitution cosθ on each half:

    ∫ F dt = ∫_0^(2π) |sinθ|/(sin²θ+d²)dθ
             = 4/√(1+d²) atanh[1/√(1+d²)].

At d=D m^-1/3(1+o(1)),

    N_-(h_m) = (2L0/π)m log(2 m^(1/3)/D) + o(m).

The error from the explicit phase formula is O(m d² log(1/d))=O(m^(1/3)log m), in addition to the o(m) from the asymptotic holonomy parameter. The bracketing remainder is O(√m log m). The coefficient of m log m is 2L0/(3π), on a single positive orientation sector. Both the 1/3 and the orientation factor matter; importing the earlier reciprocal-mass, both-orientation coefficient would be incorrect. The order m coefficient is also determined by the actual area-gap and Immirzi normalization.

## 4. Physical spectral crossing interpretation, scope and rigging

On every compact positive mass interval with smooth strictly positive d the fibres have the same closed form domain and compact resolvent. If d is real analytic there, local analytic eigenbranches exist. For an eventual nonincreasing d(m), every zero crossing is transversal and downward: a normalized zero vector f satisfies

    2mL0 <f,Ω_a f> = −||Ω_a f||²−d²||X_a f||²,

hence its derivative expectation is

    m <f,h'_m f> = −||Ω_a f||²−[d²−2m d d']||X_a f||² < 0.

Here X_a≥a>0 is crucial, ensuring strict negativity for all nonzero f including the whole zero eigenspace. For the exact large-m formula d=D m^-1/3 the second coefficient is 5d²/3. For this branch the number of mass shells above any fixed sufficiently large mass M and below m equals N_-(h_m)−N_-(h_M), up to the endpoint convention. Thus a regular spectral group average of this closed-form realization would carry a discrete positive shell spectrum with the asymptotic number above, and ordered shells (with multiplicity)

    m_j ~ 3π j/(2L0 log j).

If one assumes only the source's large-m formula up to relative o(1), with no derivative control, the exact index asymptotic remains valid; unsigned counting of all roots does not follow without a crossing hypothesis. Neither statement needs to use Eq.(3.3) at small m. If separately extrapolated as the exact power to all positive m, the estimate h_m≥d²a²−μ² gives an explicit positive gap at sufficiently small mass. That extra extrapolation is not part of the large-m source theorem.

This demonstrates how a normalizable spectral group-averaging choice would differ quantitatively from source Sec.V’s continuous growing-dual mass spectrum. It is not a declaration that the source's different rigging is impossible or that the discrete spectrum constitutes the physical outcome of all AOS quantizations. No shell-transition amplitudes or Hawking spectrum follow. The standard compact-resolvent branch has been analyzed at the actual prescribed large-mass scale and actual geometric ordering instead of a toy finite truncation.

## Lean boundary

The companion AOSMMOSpectralShellCount.lean records exact algebra for the ordering difference, reflection and shell derivative. The closed-form domain, min-max, exact Fourier and Liouville transforms, interval bracketing, asymptotic count and conditional spectral-flow interpretation remain explicit infinite-dimensional analytic proof, not full Lean kernel verification.
