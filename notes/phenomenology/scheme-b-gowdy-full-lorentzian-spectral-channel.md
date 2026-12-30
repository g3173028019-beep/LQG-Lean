[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original full scheme-B: anisotropic large-volume Lorentzian spectral channel and finite normalized zero-constraint readout

Use the exact original noncompact scheme-B Hilbert and operator C of arXiv:1006.2369v2 (2.7),(2.8),(4.1)–(4.3), with ε=2 rational angular orbit and balanced all-mode Fock sector. The preceding packet showed real self-adjoint extensions and full-action negative essential spectrum using trivial angular character. Here genuine nontrivial logarithmic characters and actual large volume produce the Lorentzian quadratic comparison, making the zero constraint an interior regular level rather than a square threshold. All energies, including positive ones, are in the true full operator's extension-independent essential spectrum. This is a positive spectral-channel construction, not merely a formal local replacement of difference operators.

## 1. Exact directional operators on the logarithmic character comparison

Use m=v/2>0. Let χσ(r)=r^(i s), χδ(r)=r^(i t) for any fixed real angular frequencies s,t, and χθ=1. These are exact characters of the original rational multiplicative groups, with the row phase convention chosen accordingly (inverse convention changes both signs). Against these characters, the genuine directional (2.8) inside the positive octant takes a smooth volume wave f at m to
```
(Θ_i f)_m=(aθ/i) sqrt(m) [
    sqrt(m+1) exp(i t_i h_+(m)) f_(m+1)
  − sqrt(m−1) exp(i t_i h_-(m)) f_(m−1)],
aθ=2πγℓ_Pl², h_±(m)=log(1±1/m),
t_θ=0, t_σ=s, t_δ=t.
```
Each shift changes parity of m, with the original physical v=2+4n corresponding to odd m. The signs or a common phase gauge convention only reverse a common directional momentum and the character signs, leaving the Lorentzian quadratic form below unchanged with consistent variables. We use the formula without gauge to derive the continuum comparison.

For x=log m−X, start with smooth compactly supported u(x), and sample f_m=√(2/m)u(x) on the appropriate parity. Directional application reduces to the exact difference
```
(Θ_i f)_m=(aθ/i) sqrt(2m) [
 e^(i t_i h_+)u(x+h_+)−e^(i t_i h_-)u(x+h_-)].
```
Here h_+−h_-=2/m+O(m^-3), h_+²−h_-²=O(m^-3). Taylor to second order with cubic remainder gives
```
(Θ_i f)_m = √(2/m)·2aθ (p+t_i)u(x)+O_u(m^-5/2), p=−i∂_x.
```
Uniform on the compact support plus one adjacent lattice site. The remainder is supported there and is a smooth function of x and r=1/m times m^-5/2 with bounded derivatives for fixed u. Even the crude bound on applying an actual Θ_j (hopping O(m)) to this error gives O(m^-3/2) pointwise and O(e^-X) in counting norm on the large-volume compact log support. Applying the leading difference to smooth (p+t_i)u thus establishes the product convergence for each of the six genuine G terms, not simply an expansion of symbols at a single step.

It follows that the exact physical two-step gravitational comparison of (2.7) converges in the logarithmic volume channel to
```
J_(s,t) = −d[3p²+2p(s+t)+s t],
d=(2aθ)²/(8πG_Nγ²)>0.
```
Both nonzero anisotropic momenta enter with the genuine Lorentzian cross terms. Completing the square gives
```
J_(s,t)(p)=d Q/3 − 3d (p+(s+t)/3)²,
Q=s²−s t+t².
```
This scalar self-adjoint Fourier multiplier on H²(R_x) has C_c∞(R_x) as core. Its spectrum is (−∞,d Q/3]; for (s,t)≠(0,0) the two zero momenta
p_±=−(s+t)/3±√Q/3
are simple, with |J'(p_±)|=2d√Q. The indefinite character term is absent at trivial angular character, where zero is instead a square-band endpoint.

## 2. Actual original angular and full Fock action prepares the entire logarithmic-volume comparison

For a precise contraction defined on L²(R_x), set X_j=2j and for each odd m≥3 use the cell
I_m^j=[log(m−1)−X_j, log(m+1)−X_j),
length ℓ_m=2/m+O(m^-3). Define
```
(S_j u)_m=ℓ_m^(-1/2) ∫_(I_m^j) u(x) dx,
(S_j u)_1=0.
```
These disjoint cells cover [log2−X_j,∞), and S_j is a contraction by Cauchy–Schwarz. Its norms tend to those of u on compactly supported smooth functions by shrinking largest cell on their support, hence on all L² by density. For smooth u the cell average is √(2/m)[u(x)+m^-2 w(1/m,x)], with smooth uniformly bounded w and derivatives on compact x support and small r=1/m. This follows by expanding the endpoints log(1±r), whose first-order average displacement cancels, and the length square root. The correction is a slowly varying smooth m^-5/2 profile. Applying either character-direction difference preserves that order: after multiplying neighboring corrections by sqrt(m±1), their difference is O(m^-3), then multiplying sqrt(m) gives O(m^-5/2), because w evaluated at neighboring r,x differs by O(1/m) and the character phases differ by O(1/m). The same estimate for a second directional difference follows by differentiating this smooth formula, or the crude next-shift bound is already o(1) in norm. Thus using cell averages rather than point samples does not change the true two-direction convergence.

Next choose the finite-support angular Følner vector f_j on the original Q_{>0}² modulated by χσ,χδ (conjugating convention if appropriate). Its norm is one. For each j make its boxes sufficiently large over the finitely many primes and integer exponents involved in the source row shifts for volumes whose x lies in [−j,j], plus neighboring rows. For all those finite rational translations T,
||T f_j−χ(T) f_j|| can be made arbitrarily small by the box boundary fraction. Choose the error less than 1/j times the inverse of the largest relevant original two-shift volume coefficient times a fixed finite stencil constant. Such a finite box exists however wide the set of volume labels is. It guarantees norm error o(1) in the full actual G action on all S_j u with compact fixed x support: row translations are unitary and there are only a fixed finite number per row, allowing the square-sum estimate using neighboring volume norms. No angular kinetic term is discarded.

For each j let U_(q_j) be the genuine rational multiplicative shift on the first angular label. Choose positive rational q_j sufficiently small that q_j² times the norm of B on the finite-dimensional subspace of relevant finite volume rows tensor f_j is ≤1/j. This exists since the actual B has finitely many geometry shifts on every such finite-support vector. Also choose q_j such that all first-angular support labels of U_(q_j)f_j are ≤1/j. Use the true full contraction
```
I_j u = (S_j u)⊗U_(q_j) f_j⊗Ω.
```
The original free H0 action vanishes exactly on Ω, but the infinite paired-creation interaction does not: its norm is precisely the selected q_j² bound times sqrt(ζ(2)). Hence for every u∈C_c∞(R_x) the actual full constraint on its image satisfies, uniformly over any self-adjoint extension C_ext,
```
||C_ext I_j u−I_j J_(s,t) u||→0,
||I_j u||→||u||,  I_j u ⇀0.
```
No finite-volume, finite-angular or finite-Fock Hamiltonian is used. The source's true full action on the prepared finite-support states is exactly what converges. As j increases the physical volume support tends to infinity and the angular support moves within the actual nonzero rational labels, guaranteeing weak escape.

## 3. Actual extension-independent full spectrum and dynamics

Use the core range density of (J_(s,t)−z) and the universal nonreal self-adjoint resolvent bound exactly as in the preceding trivial-character packet. The contractions I_j have asymptotic isometry and uniform norm≤1. It follows for every h∈L² and nonreal z that
```
||(C_ext−z)^(-1)I_j h−I_j (J_(s,t)−z)^(-1) h||→0.
```
Continuous spectral calculus and strong convergence for fixed h follow by the resolvent algebra and tightness of the actual and limiting spectral measures. In particular the actual C_ext unitary constraint-time evolution of I_j h tends in norm (under the comparison) to I_j exp(-i τ J_(s,t))h, uniformly over bounded τ. For every E≤dQ/3 choose finite smooth reference approximate eigenvectors by Fourier localization and the J_(s,t) graph core; after each fixed choice take j large enough that the exact original residual is small and actual vector norm near one, with weak escape. This produces genuine original Weyl vectors for each E, independent of extension. Taking arbitrary fixed s,t yields arbitrarily large dQ/3; hence
```
σ_ess(C_ext)=R
```
for every actual self-adjoint extension of the full source constraint. This does not claim purely absolutely continuous spectral type of the full extension; essential spectrum alone does not determine spectral measures.

## 4. Regular zero constraint and positive actual near-shell preparation

For (s,t)≠(0,0) choose h,g in L²(R_x) with smooth compactly supported momentum wavefunctions (Fourier convention unitary) near the two simple roots p_±. The true limiting spectral density of their pairing near E=0, following ordinary change of variables in the exact multiplier, is continuous, and
```
ρ_(h,g)(0) =
  [conj(hhat(p_+)) ghat(p_+) + conj(hhat(p_-)) ghat(p_-)]/(2d√Q).
```
Thus the limiting sharp, Abel and Gaussian raw zero densities all equal this positive pairing. It is genuine and nondegenerate on the two branch evaluations, unlike the trivial-character sqrt threshold. Compactly supported smooth momentum tests can choose either branch independently. In the conventional lapse group-average normalization it is multiplied by 2π.

By the exact full resolvent/PVM comparison, the same density is obtained as an iterated limit of actual original states:
```
lim_(r↓0) lim_(j→∞) (2r)^-1〈I_j h,1_{[-r,r]}(C_ext)I_j g〉=ρ_(h,g)(0).
```
For the Abel and Gaussian windows first use their bounded continuous functions at fixed resolution, then the limiting approximation identity. Uniformity over actual extensions in the first limit gives a diagonal sequence of genuine prepared states and shrinking resolutions, common to all three regulators: choose for each r the preparation index so each relevant fixed-resolution pairing error before normalization is o(r) for the sharp window, and the bounded continuous normalized kernels' errors are o(1). This yields actual nonzero regular normalized near-constraint states for the full original operator, not a phenomenological adjustment to either constraint or regulator. Choosing h with nonzero density, normalize the actual sharp spectral projection to obtain residual ≤r. For a fixed finite set of probe h,g the same preparation sequence works by taking the maximum required index; the limiting positive two-branch Gram matrix is exact. It is still a selected geometric scaling channel, not fixed-probe group averaging in the full noncompact C_ext.

## Scope

This supplies the original scheme-B all-volume all-angle all-mode operator's Lorentzian classical-like logarithmic spectral comparison, full real essential spectrum, and nontrivial finite regular zero spectral readout with exact branch normalization. The large-volume limit holds in actual rational-label preparation states; it does not select a unique extension, prove fixed-geometry zero rigging, or guarantee a physical volume-clock transfer in the entire full coupled theory. The use of the original vacuum input suppresses but does not omit the exact interaction, and no claim that its sector is invariant is made.

Lean boundary: SchemeBGowdyFullLorentzianSpectralChannel.lean checks the actual directional sum, Lorentzian square completion, simple roots/slope and discriminant. Full difference-to-differential graph convergence, angular preparation, spectral calculus, Weyl vectors and physical rigging in the comparison are analytic proofs.
