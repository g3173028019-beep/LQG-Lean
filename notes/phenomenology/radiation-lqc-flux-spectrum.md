[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original radiation-dominated LQC: analytic essential self-adjointness and purely absolutely continuous physical spectrum on every positive semilattice

Source: Pawłowski, Pierini and Wilson–Ewing, [arXiv:1404.4036](https://arxiv.org/html/1404.4036), Phys.Rev.D90.123538, exact radiation-clock quantum model with three isotropic U(1) vector fields. We work on the actual gravitational difference operator chosen in their §III.1.2 Eqs.34–36 (sMMO-type positive semilattice ordering), not a WDW substitute or finite truncation. In property f) they appeal to deficiency-function inspection using numerical/asymptotic methods, and property g) reports the continuous positive spectrum but explicitly notes in its footnote that the rigorous scalar-field proof does not directly adapt to the fractional radiation power. Here a simple exact flux change proves essential self-adjointness and upgrades the spectral assertion to pure absolute continuity on [0,∞), with no zero atom, for every stated positive semilattice. This is a genuine infinite quantum evolution result for the published operator, distinct from our earlier effective Maxwell test-field dynamics; no whole full-LQG quantum constraint claim.

## 1. Exact half-line Jacobi matrix, including the actual first-site boundary

Write ν_n=ε+4n, n=0,1,…, ε∈(0,4] as in the source, and
    d_n=ν_n^(1/3), w_n=d_n^-2=ν_n^-2/3,
    c_n=(ν_n+2)^(2/3) for n≥0,
    c_{−1}=(max(ε−2,0))^(2/3).
The last quantity retains the source's actual diagonal Heaviside term at ν=ε; for ε>2 it is positive even though the downward hopping outside the positive semilattice is absent. In the source's Eq.34 this is the same positive sign-factor contribution, so no arbitrary first-site constraint is added. Set
    κ₀=9(2πγ√Δ)^(1/3)/(8γ√Δ ħ)>0.
The published operator on ℓ²(n), initial domain finite support, is exactly
    (Θψ)_n = κ₀ d_n [ (c_n+c_{n−1})d_n ψ_n
                    − c_n d_{n+1}ψ_(n+1)
                    − c_{n−1}d_{n−1}ψ_(n−1) ],
with the last hopping absent at n=0 and its diagonal coefficient as above. For n≥1, c_{n−1}=(ν_n−2)^(2/3). An alternating sign unitary on n makes the off-diagonal Jacobi coefficients positive if needed to use standard Jacobi theorems; it does not alter norms or spectral types.

Perform the exact unitary change ψ_n→u_n=d_n ψ_n from ordinary ℓ² to the weighted space ℓ²(w) with norm Σw_n|u_n|². The quadratic form on finite support becomes
    κ₀[ c_{−1}|u₀|²+Σ_(n≥0)c_n |u_(n+1)−u_n|² ]≥0.
Thus the minimal original operator is nonnegative. For the recurrence on the infinite right tail put E=ω²/κ₀ and p_n=c_n(u_(n+1)−u_n). Then the exact eigenvalue equation is the variable-mesh string
    p_n=p_(n−1)−E w_n u_n,
    u_(n+1)=u_n+r_n p_n, r_n=c_n^-1=(ν_n+2)^-2/3.
At n=0 the actual boundary gives p_(−1)=c_(−1)u₀. This uses the true fractional weights everywhere, no differential approximation. Their powers satisfy
    Σ w_n=∞, Σ r_n=∞,
    Σ w_n²<∞, Σ |r_n−w_n|<∞.
The latter follows by the mean-value estimate |(ν+2)^-2/3−ν^-2/3|≤C ν^-5/3, and w_n²=ν_n^-4/3. These elementary summability facts provide an exact asymptotic mesh analysis instead of relying on integer powers.

## 2. Analytic essential self-adjointness and absence of zero atom

At E=0 the actual right-tail solutions have p_n=p constant and
    u_n=u₀+p Σ_(j=0)^(n−1) r_j .
A nonzero constant u (p=0) fails ℓ²(w) because Σw_n=∞; a nonzero p gives |u_n|→∞ as Σr_n=∞, also impossible in ℓ²(w). Both formal independent zero-energy solutions therefore fail square integrability on the right tail. This alone proves the actual Jacobi endpoint is limit point at infinity by the Weyl limit-point/limit-circle alternative for scalar Jacobi recurrences: in the limit-circle case all right-tail solutions for every spectral parameter are square summable, including any tested real E. Standard scalar Jacobi theory applies in the original unweighted ℓ² because the transformation above is unitary, and the off-diagonal coefficients are nonzero on every successive positive site. The finite left endpoint is already fixed by the actual operator action (including its possible boundary term c_-1), so the minimal symmetric original matrix is essentially self-adjoint for every ε. Its closure has spectrum in [0,∞) by its exact nonnegative form. No zero-energy eigenvector exists, since the zero-energy right-tail solutions already fail ℓ²(w). This independently ensures a unique self-adjoint √Θ suitable for the actual radiation clock without using a numerical deficiency inspection or imposing a new extension at infinity.

## 3. Exact asymptotic rotations at every positive energy

For E>0 use the two-component exact flux vector X_n=(u_n,p_(n−1))^T. Its transfer is
    X_(n+1)=T_n X_n,
    T_n=[[1−E r_n w_n,r_n], [−E w_n,1]],
    det T_n=1.
For any two solutions the determinant of their flux vectors is conserved, by this exact transfer (finite Lean also checks the symbolic determinant and Wronskian identity over a field). Compare T_n with the constant real oscillator generator
    A_E=[[0,1],[-E,0]], A_E²=−E I,
    S_n=Σ_(j<n) w_j.
The genuine coefficient summability implies
    Σ ||T_n−exp(w_n A_E)||<∞,
uniformly for E in compact subintervals of (0,∞). Explicitly the first-order difference is r_n−w_n, summable, while the higher-order Taylor error and the true diagonal term −Er_nw_n are O_E(w_n²). For E>0 the exact real rotation exp(S_n A_E) and its inverse are bounded independently of n (their entries are cos(√E S_n), sin(√E S_n)/√E, −√E sin(√E S_n)). Thus in the rotating frame Y_n=exp(−S_n A_E)X_n,
    Y_(n+1)=(I+D_n)Y_n, Σ||D_n||<∞.
All factors are invertible with determinant one. Their product converges to an invertible matrix: discard finitely many early factors, use the convergent norm product and inverse product for the tail with ||D_n||≤1/2, then multiply by the finite invertible initial product. Uniformity on compact E intervals follows from the same norm estimates; continuity in E of the limiting coefficient matrix follows by uniform convergence. Consequently every nonzero formal real or complex right-tail solution has
    u_n=C cos(√E S_n)+(D/√E)sin(√E S_n)+o(1),
    p_(n−1)=−√E C sin(√E S_n)+D cos(√E S_n)+o(1),
with (C,D)≠(0,0). The right-tail solution space is genuinely two-dimensional and there is no exceptional positive E at which the asymptotic coefficient vector degenerates. This is an exact asymptotic reduction of the published fractional-power quantum recurrence for every positive energy, not a small-energy approximation.

The true WDW reference phase also follows directly. The integral comparison/Euler summation of w_n over the arithmetic ν lattice gives
    S_n=(3/4)ν_n^(1/3)+s_ε+O(ν_n^-2/3)
for a finite real constant s_ε. The source's radiation clock normalization Eq.42 gives E=(16/9)k², so √E S_n=k ν_n^(1/3)+constant+o(1). Dividing u_n by d_n=ν_n^(1/3) yields the correct actual oscillatory WDW falloff ν^-1/3 with radial-variable Fourier phase. The basic rotation proof only needs an o(1) remainder for u and does not claim their stronger asymptotic correction expansion or differentiability in k used in all cosmic-recall estimates.

## 4. Weighted solution norms and absolutely continuous spectral measure

The physical ℓ² norm of any original formal solution restricted to sites through N is precisely Σ_(n≤N) w_n|u_n|². Since w_n→0 and Σ w_n²<∞, the mesh sum for the squared bounded oscillator can be compared to its integral over w_n intervals. For a smooth bounded function f(s)=|C cos(√E s)+(D/√E)sin(√E s)|² with bounded derivative, the error between w_n f(S_n) and ∫_(S_n)^(S_n+w_n) f(s)ds is ≤C_E w_n². The sum of errors is bounded. The integral to S_(N+1) is
    [|C|²/2+|D|²/(2E)] S_(N+1)+O_E(1),
including complex C,D, since all cross trigonometric averages vanish. The o(1) amplitude error in the true solution contributes only o(S_(N+1)) to the weighted norm by a direct weighted Cesàro estimate. Therefore for every nonzero solution at every E>0,
    Σ_(n≤N)|ψ_n|² =
      [|C|²/2+|D|²/(2E)] S_(N+1)+o(S_(N+1))
where the leading coefficient is strictly positive. There is no subordinate solution at infinity at any positive energy: the ratio of truncated norm of any two independent solutions tends to a finite nonzero positive number, never zero.

Apply standard Jacobi subordinacy theory in the limit-point case, for example Gerald Teschl's [Jacobi Operators and Completely Integrable Nonlinear Lattices, §3.5](https://www.mat.univie.ac.at/~gerald/ftp/book-jac/jacop.pdf), which incorporates the discrete Gilbert–Pearson/Khan–Pearson criterion: an interval with no subordinate solution at every point has absolutely continuous spectral measure there and full interval in its absolutely continuous spectrum, with no singular spectrum in its interior. The hypotheses have just been proved for every compact subinterval of (0,∞) for the actual matrix, not inferred from a WDW analogy. Consequently Θ has no point or singular continuous spectrum in (0,∞), and its full absolutely continuous spectrum is [0,∞) by closure and positivity. The only remaining possible support of singular measure would be {0}; it carries no atom by §2, so there is no singular part at all. The first site is cyclic since its successive Jacobi couplings are nonzero, and hence the spectral multiplicity of the original one-ended semilattice operator is one. Every interval of positive energies has nontrivial continuous spectral weight; this establishes the pure ac sector the source invoked, including the noninteger asymptotic growth which their cited scalar-operator theorem did not immediately cover.

## 5. Physical clock consequence, scope and verification

In the positive-frequency Maxwell clock sector of the source's Eq.43, the actual nonnegative self-adjoint operator now has a uniquely defined unitary evolution exp(i√Θ A_γ) on the gravitational Hilbert space of each original positive semilattice, with genuinely continuous positive clock spectrum (no normalizable stationary E=0 or positive atom). The spectral theorem and above multiplicity establish a single ac channel with the original radiation frequency normalization. This is a rigorous physical-sector foundation for their scattering picture. It does not claim that the physical density ordering is automatically uniquely defined for every clock observable, that already published higher-order phase derivative/cosmic-recall bounds follow from the elementary rotation estimate, or that any other quantization ordering has the same type of spectrum.

Finite stock Lean RadiationLQCFluxTransfer certifies the exact field-generic flux reformulation, transfer determinant and two-solution Wronskian conservation and frequency normalization. The actual infinite Jacobi limit-point, summable rotating-frame transfer and subordinacy spectral theorem application are analytical proofs here. No full project build, numerical deficiency search or finite truncated spectrum used.
