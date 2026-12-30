[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual full-background UV dressing: exact heavy-tailed original Fock energy and positive dressed observable

Use the true uncompressed background self-adjoint normalized pair coefficient a=F_infty^+/4 and the linear controlled squeeze U of hybrid-inflaton-full-dressed-domain.md. This is a consequence of the actual proved dense dressed source Hilbert states, not a vacuum-channel c-number approximation. It distinguishes a positive dressed perturbation-energy observable from a naive subtraction of the original bare energy. Here take a normalized original homogeneous test f=e^-ηa² f0 (normalized afterwards) as in that dense domain, times original perturbation vacuum Ω. The resulting state Ψ=U(f⊗Ω) is a genuine full background/Fock dressed state on the proven renormalized source test space (it is not assumed a group-averaged physical zero state).

## 1. Actual conditional mode probability and noncommuting background content

The exact a spectral measure μ_f(dξ) is that of the original unbounded homogeneous operator (all original volume and scalar degrees). Given this spectral value ξ, the high-mode controlled squeeze has parameter r_m=ξ/w_m² for w_m>W, with all true original real T³ modes w_m=2π|n|. The lower finitely many modes are unchanged vacuum on this input. Each mode has squeezed vacuum distribution
```
P_ξ(N_m=2k)= (2k)!/(2^(2k)(k!)²) sech(r_m) tanh^(2k)(r_m),
P_ξ(N_m odd)=0.
```
The modes are independent conditionally on ξ because the exact high squeeze is the product over modes. The actual measurement distribution on Ψ is the mixture with μ_f, not a projection onto a single background eigenvalue. This follows from the spectral theorem for a and from the Fock-number projections commuting with its background spectral projections prior to evaluating the controlled unitary. Thus joint readouts of the background spectral value and original Fock energy have the following exact conditional description despite the other homogeneous operators not commuting with a. Since f is Gaussian spectral-damped, μ_f has all polynomial and exp(C|ξ|) moments, and moments exp(C|ξ|^(3/2)) as needed below.

For each ξ the total high occupancy expectation is finite: Σ sinh²(ξ/w_m²)<∞. So conditionally the product Gaussian state belongs to the standard Fock Hilbert space, and for fixed ξ only finitely many real modes are occupied almost surely (independent Bernoulli events with summable probabilities; first Borel–Cantelli suffices). In fact the whole mixture has finite expected total occupancy by the Gaussian damping. The occupation-number representation and its counting structure are unchanged by the renormalization.

## 2. Exact original free-energy expectation and intrinsic fluctuation divergence

Write H0,R=Σ_(w≤R) w N_m. In a-spectral fibre ξ, the original actual mean number is n_m=sinh²(ξ/w_m²) and exact variance is 2 n_m(n_m+1). Both follow from the displayed even distribution or its generating function (cosh²r−z²sinh²r)^-1/2. Hence
```
E_ξ H0,R = ξ² Σ_(W<w≤R) w^-3 + O_ξ(1),
Var_ξ H0,R = 2ξ² Σ_(W<w≤R) w^-2 + O_ξ(1).
```
The errors converge absolutely by the actual T³ lattice count and the small r estimates, with Gaussian-integrable bounds in ξ from the exponential functions. In the source frequency convention, # {w≤R} = R³/(6π²)+O(R²+1), so
Σ_(w≤R) w^-3=(1/(2π²))log R+O(1),
Σ_(w≤R) w^-2=R/(2π²)+O(log(2+R)).
Thus the exact full-background mean original free Fock energy is
```
〈Ψ,H0,R Ψ〉=(||a f||²/(2π²)) log R+O_f(1).
```
On the combined Hilbert space a² commutes with all occupation measurements; subtract the genuine background-valued conditional leading mean a² Σ w^-3 from H0,R. This produces a finite limiting quadratic expectation on Ψ, yet leaves the intrinsic conditional variance unchanged. Its full variance is therefore at least
```
∫ Var_ξ(H0,R) μ_f(dξ)
    = (||a f||²/π²) R+O_f(log R).
```
Indeed the conditional means of the subtracted variable converge and are uniformly L²(μ_f) controlled by Gaussian damping, so their contribution to full variance is bounded. Consequently the bare original free energy, even after subtracting its correct background-valued mean logarithm, does not supply a Hilbert-norm generator on these dressed tests. This is a separate observable from the full renormalized constraint, whose off-diagonal pair action cancels precisely the leading high-energy dressing contribution.

## 3. Exact heavy tail of the full positive bare energy distribution

Despite its divergent mean (if a f≠0), the bare positive self-adjoint H0 has a finite random value almost surely on these Fock measurements. Its probability tail admits an exact coefficient, not merely a moment estimate. Given ξ, put X_m=w_m N_m, K the number of occupied high modes, and H0=Σ X_m. For w>E/2, any occupation gives X_m>E, with probability p_m=1−sech(ξ/w²) = ξ²/(2w⁴)+O_ξ(w^-8). The genuine 3d density gives
```
Σ_(w>E/2) w^-4 ∼ 1/(π² E),
Σ_(w>E/2) p_m ∼ ξ²/(2π² E).
```
The contribution of w≤E/2 to Σ_m P_ξ(X_m>E) is o(E^-1): above a fixed ξ-dependent threshold the geometric occupation ratio tanh²r is at most 1/2 and ≤C ξ²/w⁴; for √E≤w≤E/2 at least two pairs are needed, giving sum O_ξ(Σ_(w≥√E)w^-8)=O_ξ(E^-5/2); for w<√E at least √E/2 pairs are needed, hence exponentially small after the O(E^(3/2)) finite mode count (the finitely many lower w have fixed geometric ratios <1 as well). Consequently the tail of a single-mode maximum has the same leading coefficient: the correction from simultaneous events is ≤(Σ P)^2/2 by independence.

To justify domination by a single large excitation even for the full sum, first obtain a bound S_ξ(x):=Σ_m P_ξ(X_m>x)≤C(ξ)/x for x>0. Split lower w≤W_ξ=max(W,1+2√|ξ|), finitely many, whose sum of means bounds x times the summed tails by Markov. This low sum is bounded by a polynomial in 1+|ξ| times exp(C|ξ|). For w>W_ξ use q_m=tanh²r_m≤1/2 and q_m≤ξ²/w⁴. Expanding over positive pair numbers k, 
```
Σ_(w>W_ξ) P_ξ(X_m>x)
 ≤ Σ_(k≥1) 2^(-(k-1)) ξ² Σ_(w>max(W_ξ,x/(2k))) w^-4
 ≤ C ξ²/x,
```
by the lattice tail bound and Σ k2^-k<∞. Also ∑ p_m≤C(1+|ξ|^(3/2)) by splitting at √|ξ| and using the same w^-4 tail. Independence hence gives E_ξ e^K≤exp[C(1+|ξ|^(3/2))]. 

For fixed 0<ε<1/2 and large E choose integer L=L(E,ξ)=ceil(3log E+C(1+|ξ|^(3/2))) (increase the constant for the preceding exponential bound), so P_ξ(K>L)≤E^-3. If H0>E but each X_m≤(1−ε)E and K≤L, at least two **distinct** occupied modes have X_m≥ε E/L (one ≥E/L and the remainder sum ≥ε E, so a second ≥ε E/L). Independence gives a probability bound S_ξ(ε E/L)^2/2=O_ξ(log² E/E²). Thus
```
Σ P_ξ(X_m>E)−(Σ P_ξ(X_m>E))²/2 ≤ P_ξ(H0>E)
 ≤ Σ P_ξ(X_m>(1−ε)E) + O_ξ(log² E/E²).
```
Multiplying by E and sending E→∞ then ε↓0 proves
```
P_ξ(H0>E) ∼ ξ²/(2π² E)  for ξ≠0
```
(and zero tail at ξ=0). For mixture domination choose ε=1/2 in the bound above; E P_ξ(H0>E)≤C'(ξ) for E≥2 where C'(ξ) grows at most a polynomial times exp(C|ξ|)+exp(C|ξ|^(3/2)), using the bound S and supremum log² E/E. This is integrable against the Gaussian spectral test. Dominated convergence gives the **actual full-background physical readout law**
```
lim_(E→∞) E · P_Ψ(H0>E)= ||a f||²/(2π²).
```
The coefficient agrees with the logarithmic mean divergence but the result is stronger: it computes the positive spectral tail on actual full coupled-background dressed Hilbert vectors. No frozen-background energy spectrum or independent state assumption after averaging was made.

## 4. Why a separate conditional mean subtraction is not a physical energy observable, and a positive alternative

Conditionally on ξ≠0, H0,R increases to a finite a.s. random H0 while ξ² Σ w^-3→∞. Thus the centered variable H0,R−ξ² Σ w^-3 tends to −∞ almost surely (under the joint measurement of a and all occupation numbers), even though its expectation tends to a finite limit from §2. For a mixture with nonzero μ_f({ξ≠0}), that positive spectral mass escapes toward negative infinity; the sequence of centered spectral probability measures is not tight. If μ_f({0})=0 all its mass escapes. This is an intrinsic consequence of the rare large jumps in §3, rather than a failure of numerical mean regularization. The full constraint UV subtraction is meaningful with its **paired mixing terms** and controlled dressing; it does not amount to representing an ordinary separately subtracted bare H0 by the same spectral observable.

There is a natural positive, fully defined alternative readout for the dressed perturbative description: H_dress=U(1⊗H0)U*, a positive self-adjoint operator on the transported domain. For every dense dressed source test U(f⊗ν) with finite ν its expectation is finite, indeed the corresponding exact original free H0 reference value on ν. Either this transported energy or the unmodified positive bare H0 can be read as separate specified observables, but their physical interpretation differs: the latter has the computed heavy tail on dressed states, while the former counts the high frequency excitations relative to the conditional ultraviolet dressing. Equality of these constructions as Dirac observables on a global zero shell is not asserted. The result places a mathematically concrete restriction on using a c-number/conditional-energy subtraction as a positive energy measurement.

## Scope

The true uncompressed renormalized source dense dressed states have explicitly characterized original Fock energy probability tails and intrinsic divergent bare energy fluctuations, even after correct conditional mean subtraction. This gives a concrete positive transported perturbation-energy readout compatible with the proven dressed domain, rather than assuming the bare energy is form-finite on it. The states are original kinematical dense dressed vectors and no global physical zero rigging or inflationary observational spectrum is inferred. No additional source Hamiltonian change was made.

Lean boundary: HybridInflatonDressedEnergyReadout.lean checks the exact single-mode number variance, leading energy and variance coefficient identities and separate deterministic subtraction variance. All-mode probability distributions, single-large-jump asymptotic, Gaussian background mixture and spectral tightness conclusions are analytic proofs.
