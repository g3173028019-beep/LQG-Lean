[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The actual two-time volume history is coherent, not a classical birth process

The [single-time limit of positive full AL-volume counts](hll-actual-physical-volume-poisson.md) is Poisson on the sparse calibrated material markers of the dense vertical-Wilson-ring preparation. The **same original signed full Hamiltonian** yields a phase-sensitive limiting time history, not an independent-increment classical process. In particular an unpulsed two-time *symmetrized projection* has a strictly negative expectation, although every single-time Born probability is positive. A separate physical midpoint volume-phase echo cancels the new monitored volumes in the scaling limit. Both statements concern τ=t/N^(3/2) at fixed positive microscopic ℏ, not evolution for a fixed nonvanishing τ through refinement.

Use exactly the states Ψ_N, monitored projectors P_w=1_(V_w>0), source H_N, variance s_H², local response γ≥4m²>0, and marker spacing D=16 from the companion proof. Here ρ=γ/D³. For any piecewise continuous phase f(x) of modulus one in unit material coordinates, W_f is the actual product of local phases, equal to f(w/N) on a positive monitored volume and to 1 on zero. These bounded gauge-invariant measurements satisfy W_fΨ_N=Ψ_N and W_fW_g=W_(fg). Put X_f=W_f (H_N−Mµ) W_f†/√M, M=N³.

## From actual higher mixed moments to bounded free evolutions and tests

For any finite list f,g,… the centered source sums remain local of uniformly bounded range. The existing local-Peter–Weyl factorization and finite-range pair-counting proof gives the full ordered Wick moments. Their two-point function is
```
K(f,g) = s_H²−ρ + ρ ∫ conjugate(f(x)) g(x) dx .
```
Indeed (H−Mµ)Ψ_N can occupy at most one monitored star in any component and its occupied squared norm at each is γ. Thus s_H²≥ρ. The expression is the Gram matrix of the vectors
```
v_f=( √(s_H²−ρ), √ρ f )   in    C ⊕ L²(T³,dx).
```
Accordingly the ordered Wick moments are those of the vacuum fields Φ(v_f)=a†(v_f)+a(v_f) in symmetric Fock space. This statement defines a comparison representation for the source/probe observables, not an identification of microscopic LQG with free fundamental gravitons.

There is a useful convergence argument beyond a merely formal cumulant series or two marginal Fourier polynomials. For any polynomial P in finitely many source sums take the states P(X)Ψ_N (not necessarily normalized). All fixed moments of the spectral law of any one X_f in this vector converge by the joint Wick moment formula. In the corresponding polynomial Fock vector P(Φ)Ω, this marginal law is a polynomial-times-Gaussian density: isolate the oscillator along v_f from the finite-dimensional span of participating vectors, and the vector has finite particle number. It is moment-determinate and all higher marginal moments are uniformly bounded at each fixed order. The zero-norm and v_f=0 cases follow by norm convergence directly. Thus for any fixed time a and accuracy, a scalar polynomial can approximate exp(ia X_f/ℏ) on this polynomial vector in **limsup N** norm and on its Fock counterpart: use polynomial density in the limiting Gaussian-weighted L² law and weak convergence plus a uniform higher moment for the squared fixed-polynomial error. Starting at Ω and working right to left, approximate each successive unitary on the polynomial vector approximant. Unitarity transports all earlier errors without growth. This proves joint vacuum-expectation convergence for finite products of genuine bounded evolutions, without interchanging infinite source Taylor series and N.

The actual geometry phases interspersed in such products move to the right by W_g X_f W_g†=X_(gf). In the Fock vacuum the same algebra is implemented by Γ(1⊕M_g), second quantization of multiplication by g on monitored amplitudes. Therefore all bounded words in rescaled free source evolutions and these pure-volume phase measurements have the limiting Fock vacuum expectations. Equivalently, for real coefficients α_j the source portion is given explicitly by
```
⟨∏_j exp(i α_j Φ(v_j)/ℏ)⟩
 = exp{−(1/(2ℏ²)) Σ_j α_j² ||v_j||²
        −(1/ℏ²) Σ_(j<k) α_jα_k ⟨v_j,v_k⟩} .
```
The ordered complex pair covariance is essential. No assumption of global strong convergence of the Hamiltonians, of temporal Markov statistics, or of a common analytic-vector radius has been introduced.

## Unmodified original evolution: a negative symmetrized history weight

Fix a material region R of positive volume and negligible boundary, let K_R=Σ_(w/N∈R) P_w, put α=ρ|R|/ℏ²>0. Use its genuinely freely evolved Heisenberg counting observable K_R(t) at actual τ=t/√M. For fixed 0<s<t, u=exp(iθ) and v=exp(iφ), the ordered characteristic has limit
```
⟨u^{K_R(s)} v^{K_R(t)}⟩  →
exp{α [ s²(u−1) + t²(v−1) + st(u−1)(v−1) ]}.
```
To verify it directly, moving the two geometric phases to the right leaves the sources at phases 1,u,uv on R, with Weyl coefficients s, t−s, −t. Their sum is zero off R. Substitution into the preceding ordered three-factor expression gives the stated formula. Each individual marginal is the previous positive Poisson law, and measurements on disjoint material regions factorize in this limit.

Now Fourier extract the coefficient of u¹ v⁰. At each finite graph the two projectors are recovered by integrating the bounded ordered characteristic; dominated convergence applies. The result is
```
lim ⟨1_{K_R(s)=1} 1_{K_R(t)=0}⟩
    = exp[−α(s²+t²−st)] · α s(s−t)  < 0 .
```
It is real, so the symmetrized product has the same strictly negative expectation. This is **not** a negative sequential-measurement probability: the Born weight with an actual earlier projection on both sides is nonnegative. It does preclude a classical positive joint law reproducing these ordered/symmetrized source-derived correlations. It detects temporal quantum coherence with no drive inserted in the free correlation.

## Operational alternative: a diagonal geometric echo

Prepare the same original geometry, evolve for scaled time s, apply a bounded physical phase f=e^(iφ) to every monitored positive-volume subspace in R and phase 1 elsewhere, and then freely evolve for scaled time Δ. This phase pulse does not change the instantaneous volume probabilities at the middle time. The limiting state is a displaced vacuum whose marked amplitude in R is proportional to s e^(iφ)+Δ. The final count there is Poisson with exact limiting mean
```
α |s e^(iφ)+Δ|² .
```
At Δ=s and φ=π the probability of **zero monitored positive volumes in R** tends to one. Omitting the pulse at the same total time gives zero-count probability exp(−4αs²)<1. This is a selective volume echo; it does not restore the entire microscopic geometry or suppress unmonitored excitations. The unpulsed two-time witness above avoids treating this controlled experiment as the original unmodified dynamics.

**Formal scope.** The accompanying small Lean target certifies the algebra of the ordered characteristic, temporal sign, and pulse cancellation. The actual full-source range, finite-spin nonzero local coefficient and sparse response are specified in the previous packets. Mixed functional-calculus convergence and the Fock comparison are analytic.
