[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True critical scheme-B coupled log-triad clock: full energy spectral concentration and Gaussian fluctuations at the small-triad end

Use the actual full original scheme-B continuum physical channel and its exact critical Bessel outgoing state Ω_out(τ), τ=e^(2r)>0, δ=aτ/2, x=δ m, with ab=1/2 fixed by source constants. The previous theorem gave the genuine all-mode mean free energy 〈H0〉~1/(16δ²), mean interaction −log(1/δ)+O(1), and no bare Fock endpoint vector. Here determine energy fluctuations of the actual physical state, including the **full instantaneous log-triad clock Hamiltonian spectral law**, rather than infer sharply defined backreaction or quantum energy from a mean alone. No common product H0 Hint domain or joint classical measurement of these noncommuting operators is used. The construction is on the genuine exact physical continuum channel and its original finite-clock prepared readouts, not the discrete full-extension endpoint.

## 1. Exact actual pair probability laws

For each original ±m pair introduce the two canonical real oscillators q1,p1 and q2,p2 from the previous physical clock reduction. Their true outgoing state is the product of two identical squeezed pure Gaussians with q,p mode coefficients u(x),u_x(x),
```
u(x)=√(πx)e^(−iπ/4)H_0^(2)(x)/2,
n(x)=(|u|²+|u_x|²−1)/2.
```
The original pair Fock rotation is such that the real-mode annihilators b1=(a_++a_-)/√2 and b2=−i(a_+−a_-)/√2. Hence b1†²+b2†²=2a_+†a_-†. For a fixed identical squeeze parameter γ (|γ|<1), the product squeezed vacuum becomes
```
(1−|γ|²)^(1/2) ∑_(j≥0) γ^j |j_m,j_−m〉 .
```
Thus the **actual original** pair total free number is 2 L_m where L_m has geometric law with mean n(δm) and variance n(δm)[1+n(δm)]. Different pairs are independent in this state because the actual full propagator and the chosen outgoing product covariance factorize by pairs, as proved previously. Each state is already in the true balanced sector. The free energy H0 is a genuine spectral measurement ∑_(m≥1)2m L_m, not just a formal energy expectation.

For the actual interaction, each pair contribution is (q1²+q2²−1)/m. The two real q's are independent centered Gaussians of variance |u(x)|² in the same actual state. Therefore the corresponding pair interaction expectation is (2|u(x)|²−1)/m and variance is 4|u(x)|⁴/m². The entire Hint is its actual self-adjoint operator; finite sums converge on D(H0) by the earlier all-mode graph bound and Ω_out(τ) lies in this domain for every τ>0. Consequently the infinite-series laws for means and variances below are actual spectral moments, justified by graph convergence, with no assumption about simultaneous H0 and Hint spectral measurements.

## 2. Sharp concentration and Gaussian fluctuations of actual H0

Recall n(x)~(log x)²/(8π x) as x→0 and n(x)=O(x^-4) as x→∞. Thus
```
Var H0 = 4 ∑_(m≥1) m² n(δm)[1+n(δm)]
       ~ δ^-3 C_0,
C_0=4∫_0∞ x² n(x)[1+n(x)] dx ∈(0,∞).
```
The positive integrand is O(1+|log x|⁴) at zero and O(x^-2) at infinity. The same monotone-envelope/improper Riemann sum argument used for the true mean therefore applies. In particular the known mean coefficient 1/16 now gives
```
δ² H0 → 1/16 in measurement L² and probability in the actual state,
Var(δ² H0)~δ C_0.
```
The free energy divergence is relatively sharp, not dominated by growing fractional fluctuations.

There is also an exact central limit statement. For any q∈(2,3), a geometric random variable L of mean n obeys E|L−n|^q≤C_q(n+n^q). For n≤1, its parameter n/(1+n)≤1/2 gives the absolute moment directly by the convergent geometric series, bounded by a constant times n; for n≥1 its tail P(L≥l)≤exp[−l/(1+n)] bounds the moment by C(1+n)^q, and centering costs only a fixed multiple. The original mode integral of x^q[n(x)+n(x)^q] is finite: at zero the leading n^q contribution is O(log^(2q) x), and at infinity the n contribution is O(x^(q−4)), integrable for q<3. The corresponding Riemann sums are uniformly bounded. For the independent centered energy summands 2δ^(3/2)m(L_m−n_m) it follows
```
∑ E|2 δ^(3/2)m(L_m−n_m)|^q = O(δ^(q/2−1))→0 .
```
Their total variance tends to C_0 and no one summand has nonvanishing variance. Apply the Lyapunov characteristic-function proof (expand each actual centered factor to second order with remainder bounded by its q-moment and multiply, the variance sums converge; infinite products follow by the finite-variance tail). Thus the genuine H0 measurement law satisfies
```
δ^(3/2) [H0−〈H0〉] ⇒ Gaussian(0,C_0).
```
The strict q<3 is significant: the far UV n=O(x^-4) makes a third moment assumption unnecessary and would generally not justify summing cubic energy moments.

## 3. Actual interaction concentration and exact constant

The exact independent pair-coordinate interaction measurement gives
```
Var Hint = 4 ∑_(m≥1) |u(δm)|⁴/m²
         ~ δ C_I,
C_I=4∫_0∞ |u(x)|⁴/x² dx ∈(0,∞).
```
Again the integrand is O(log⁴ x) at zero and O(x^-2) at infinity. Thus the interaction's absolute fluctuations in this state tend to zero. Its exact subleading constant is determined with no regularization ambiguity by subtracting the harmonic sum. Define
```
g(x)=2|u(x)|²−1+1_(x≤1).
```
Then g(x)/x is integrable: O(log² x) at zero, O(x^-3) at infinity by the differentiable Hankel expansion (a jump at one is harmless). The exact mean decomposes as
```
〈Hint〉 = −∑_(m≤1/δ) 1/m + δ∑_(m≥1) g(δm)/(δm)
        = −log(1/δ)+C_H+o(1),
C_H=−γ_E+∫_0∞ g(x)/x dx .
```
This is a universal convergent integral fixed by the actual critical mode. Hence Hint+log(1/δ) converges to C_H in measurement L² and probability. These are separate actual spectral probabilities of H0 and Hint, not measurements of a simultaneous joint classical random variable.

## 4. True physical instantaneous clock energy, all-mode spectral fluctuations

The actual positive-orientation r=log λθ physical generator, up to its finite common scalar phase term, is
```
H_r = a τ H0+(b/τ) Hint.
```
For its genuine pair m and x=δm in the above q1,q2 real variables, because ab=1/2,
```
H_(r,m)= x(p1²+p2²) + [x+1/(4x)](q1²+q2²) −2x−1/(4x).
```
The actual instantaneous stable oscillator scale is λ(x)=√(1+1/(4x²)), frequency Ω(x)=2x λ(x)=√(4x²+1). In the positive canonical coordinates Q=√λ q, P=p/√λ (same for both true oscillators), the original pair operator becomes
```
H_(r,m)= E0(x)+Ω(x)(N'_1+N'_2), E0(x)=Ω(x)−2x−1/(4x).
```
Here the primed count is the genuine instantaneous squeezed basis of the actual clock Hamiltonian, not H0. Its finite-τ all-mode transformation is implementable (λ−1=O(m^-2) at large m) as in the prior true positive-squeeze operator construction. The scalar ground sum E0(δm) converges at fixed δ because E0=O(x^-3) at infinity; the finite complete Hamiltonian is self-adjoint on the original D(H0).

The actual evolved Ω_out mode in these instantaneous coordinates has mean occupation
```
n_inst(x)=[λ(x)|u(x)|²+λ(x)^-1|u_x(x)|²−1]/2.
```
Its two real oscillators again have identical squeezed covariances, so the instantaneous pair count has exact geometric spectral law 2 L'_m, mean of L'_m=n_inst(x), with different pairs independent. This is a spectral measurement of the actual **full instantaneous generator** itself, avoiding any attempt to form H0 Hint on its obstructed product domain. The exact small-x Hankel bounds give
```
n_inst(x) ~ (log x)²/(2π)  at zero,
n_inst(x)=O(x^-4)           at infinity.
```
For the first, λ~1/(2x), |u|²~x log²x/π, |u_x|²~log²x/(4πx), so each covariance term contributes log²x/(2π) and the outer half gives the stated coefficient. For the second, the ordinary outgoing mixing is O(x^-2) and the instantaneous normalization change λ−1=O(x^-2), giving the same bound in its actual Bogoliubov coefficient. Thus
```
Var H_r = 4∑_(m≥1) Ω(δm)² n_inst(δm)[1+n_inst(δm)]
        ~ δ^-1 C_r,
C_r=4∫_0∞ Ω(x)² n_inst(x)[1+n_inst(x)] dx ∈(0,∞).
```
Near zero Ω→1 and the integrand has at most log⁴ growth; at infinity Ω~2x gives x^-2 decay. The same Lyapunov proof for q∈(2,3), now with summands 2√δ Ω(δm)(L'_m−n_inst), yields
```
√δ [H_r−〈H_r〉] ⇒ Gaussian(0,C_r).
```
Indeed Ω^q(n_inst+n_inst^q) is integrable (log^(2q) at zero, x^(q−4) at infinity), so the q-moment sum is O(δ^(q/2−1)). This is an exact full-clock-generator fluctuation result, not obtained by adding two separate independent random variables for H0 and Hint. The physical cross correlations are retained by diagonalizing the actual generator pair.

The mean of the full generator follows from the true separate expectation identities (linear expectations require only the genuine common D(H0) domain, which Ω_out has):
```
τ〈H_r〉=aτ²〈H0〉+b〈Hint〉
       = −b log(1/δ)+b(C_H+1/2)+o(1),
```
because δ=aτ/2 and ab=1/2. Thus the true scaled, shifted generator Z_τ=τ H_r+b log(1/δ) converges in its own spectral-measure L² and probability to b(C_H+1/2), with Var Z_τ~(4 C_r/a²)δ. Its exactly centered fluctuations on scale √δ converge to Gaussian with variance 4 C_r/a². The finite common transverse scalar term in the original clock Hamiltonian would contribute only O(τ) to Z_τ and no variance. The leading logarithmically enhanced negative mean of H_r reflects the actual normal-ordered interaction and clock generator, not a positive matter energy or a renormalized gravitational stress tensor.

## Scope and original preparation

All statements describe actual spectral observables of the original coupled continuum physical clock at fixed transverse fibre (uniform on compact transverse sets away from S=0 after δ=a(S)τ/2 scaling). They establish a full energy probability concentration and central fluctuation law even though the original bare state has no Fock norm limit at τ=0. They do not identify this effective generator with a positive physical mass, conclude a spacetime backreaction, or imply that one fixed original discrete state has the same endpoint. At any fixed finite τ and desired bounded spectral test function these are the true reference Fock readouts; the prior genuine original discrete spectral preparations recover their bounded measurements in the selected continuum/local limit. The finite-τ preparations precede δ↓0. Lean verifies pair-mode coefficient, instantaneous frequency and physical scaling algebra; the true Bessel probability distribution, integrals and independent-pair fluctuation theorems are analytical.
