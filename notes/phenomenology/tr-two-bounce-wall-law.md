[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A single genuine quantum evolution through both mLQC-I bounces, and the scalar-clock boundary layer

This is for the original flat massless-scalar densitized Thiemann positive
4n tape of [Assanioussi–Dapor–Liegener–Pawłowski, arXiv:1906.05315v1,
§V.B, VI.B and Fig. 6](https://arxiv.org/html/1906.05315v1#S6.SS2).
The paper compared an effective two-bounce solution with numerical
wave packets. The statement below is an analytic scaling limit for a
specified class of **solutions of the quantum constraint**, using the
original all-extension spectral isometry of tr-mixed-plancherel.md
and tr-laguerre-liouville.md. It is not a theorem about general LQG
or finite-time passage in cosmological proper time.

## The observable limits

Fix γ,E>0, a separated extension β mod π, and any smooth compactly
supported F on the real line with ∫|F|²=1. For all sufficiently large K,
prepare the exact positive spectral vector
```
 f_K(k)=K^(−1/4) F((k−KE)/√K),  k>0,
 ψ_K(u)=Jβ[exp(iku) f_K(k)],    u=√(12πG)(φ−φ_wall).
```
This is one and the same state for both signs of u; no reset, matching
rule for packets, or gluing of effective solutions is imposed at 0.
n denotes the actual measurement of |v|/4 on the kinematic tape (its
compression is the physical volume POVM, not a separately diagonalized
compression of its first moment).

* For each u≠0, uniformly on compact sets away from zero,
  n/K concentrates in probability at
  `E(1+γ²cosh²u)/(2γ|sinh u|)`. Thus two bounces occur in this same
  history at u=±asinh(√(1+γ²)/γ), at n/K=E√(1+γ²). The ordered
  bounded ρ/ρc of the paper converges in mean square to
  γ²sinh²u/(1+γ²cosh²u)²; its limiting value at each turn is
  1/[4(1+γ²)].
* The transition is not adequately described by assigning a sharp
  infinite volume to a normalizable state. At u=v/√K with **v fixed**,
  set C=E(1+γ²)/(2γ), Φ(s)=∫F(q)exp(iqs)dq. The full law of
  **n/K^(3/2)** converges weakly to Y=C/X, where X>0 has density
  `[|Φ(v+X)|²+|Φ(v−X)|²]/(2π)`. The normalized density observable
  tends in mean square to zero here. Thus n/K escapes to infinity in
  probability at u=0, although every finite-K measurement returns a
  finite natural number. The limiting rescaled volume is *not* sharply
  determined: its density is
  C[|Φ(v+C/y)|²+|Φ(v−C/y)|²]/(2π y²), y>0.
  For Φ(v)≠0 its survival probability is asymptotic to
  C|Φ(v)|²/(πy); its first moment diverges. No exchange of unbounded
  volume moments and limits is used.
* Fix two extensions β,β' and the same incident packet preparation.
  Up to an immaterial eigenvector sign their common-tape overlap at
  u=v/√K tends to
  `w exp(i(β'−β))+(1−w)exp(−i(β'−β))`,
  w=(2π)^−1∫_v^∞ |Φ(s)|²ds, for the time and scalar product conventions
  above. At fixed u≠0 their ray fidelity tends to one. At v=0 for a
  real F, w=1/2, so the wall fidelity tends to **cos²(β'−β)**:
  horizontal and vertical extensions give asymptotically orthogonal
  states, even though their volume scaling laws coincide. This is
  kinematic state distinguishability, not sensitivity of the macroscopic
  probability law to β; a clock/phase-sensitive bounded measurement would
  be needed to see it.

## The actual spectral wave and its norm

On I=(π/2,π) a bare normalized parity ket is the function
cos(2nb)/√(2n), modulo constants. Thus the complex inner product is
(4/π)∫_I conj(B) |D_b| A db for ⟨B,A⟩, where |D_b| is the Neumann
square root (eigenvalues 2n). This is dimensionally important: ordinary
uniform db weighting would give an incorrect answer at the wall.
Use the exact b charts and unitarily calibrated dk modes:
```
 b_in(x)=π/2+atan(γ sin x),     x in [0,w0], w0=π/2;
 b(z)=π/2+atan(γ cosh z),      z≥0,  b_*=b(0);
 B_k(in)=ζ c cosh(kx)/[D cosh(kw0)],
 B_k(out)=ζ [c cos(kz)−s t sin(kz)]/D,
 t=tanh(kw0), D²=c²+s²t², (c,s)=(cosβ,sinβ),
 ζ=1/√(2k t).
```
These are the original β waves, with symmetric-volume, bare-dk
normalization; the normalization discrepancy of the paper's Appendix D
is handled in tr-laguerre-liouville.md. At k=KE+O(√K) the relative
errors replacing t,D by 1 are exponentially small with all fixed k
derivatives. Each outer traveling wave is therefore
```
 B_σ = K^(−1/4)/(2√(2E)) exp(iKE(u+σz)+iσβ)
                  Φ_K,σ(√K(u+σz)),       σ=±1.
```
Here Φ_K,σ→Φ in Schwartz space, with error O(K^−1/2): in the Fourier
integral this only expands the smooth positive weight √(KE/k) and the
above exponentially accurate coefficients on the fixed compact q
support. The formula can be taken exact by retaining them inside Φ_K,σ.
On the interior the modulus is at most C K^−1/4 exp(−cK(w0−x)).
Since b'_in(x)=O(w0−x), its unweighted squared L² norm is O(K^−5/2).
The global matched representative B=B_in+B_out (piecewise, not additive
on the same b) has unweighted norm O(K^−1/2) on the fixed-u intervals,
and O(K^−3/4) in the transition window. For the latter use b'(z)≤Cz
and the uniform Schwartz bounds, changing variable to X=√Kz.
These are just estimates in db: **we do not discard a singular wall
based on its L² mass**. Saturation of the true |D_b| energy below is
what excludes unaccounted tail or evanescent fractions.

## Away from u=0: concentration of the original lattice detector

Near z₀=|u|>0 exactly one carrier σ=−sgn u survives; the other decays
rapidly, uniformly on compact time sets avoiding zero. Cut the surviving
wave off smoothly on a fixed interior neighborhood of b(z₀) and call
it A. The angular frequency there concentrates at
m=KE/b'(z₀). In L²(db),
`||(|D_b|−m) A||=O(1)`: differentiate the envelope (cost √K) and the
chirp (1/b'(z)−1/b'(z₀)=O(|z−z₀|)); ||A||₂=O(K^−1/2).
For rigor this derivative estimate applies to the signed D=−i∂ on a
periodic reflected interval: split the interior support and its mirror,
use the opposite sign on the mirror and | |j|−|m| |≤|j−m| for the
signed Fourier series. Reflect both pieces before restoring Neumann
norms. Pairing with the true B now costs an error O(K^−1/2).
Both (4/π)∫conj(B)|D_b|A and (4/π)∫conj(A)|D_b|A tend to 1:
replace |D_b| by m, db by b'(z) dz, and use
(2π)^−1∫|Φ|²=1. Since the true B has physical norm exactly one,
||B−A||_physical→0, without any global derivative bound at b_* or π.
On Fourier frequencies |λ−m|≥εK one has
λ≤(m+εK)(λ−m)²/(εK)², so the physical energy of A there is O(K^−1).
As λ=2n and b'=γ sinh z/(1+γ²cosh²z), this gives the asserted law.

## Inside the transition layer: resolving the compressed semiclassical caustic

Write X=√Kz, a=γ/(1+γ²). On compact 0<δ≤X≤L,
```
  b=b_*+aX²/(2K)+O(K^−2),    b'(z)=aX/√K+O(K^−3/2);
  λ/K^(3/2) → E/(aX)        (before halving λ=2n).
```
Take χ smooth with compact support in (δ,L), with 0≤χ≤1, and
A=χ(X)Σ B_σ. On the support, the σ wave oscillates as
exp(iσ E√K X); the two signs are microlocally disjoint. More explicitly,
for a Fourier mode of the wrong sign on the periodic reflection, the
X derivative of the Fourier phase has magnitude ≥c(√K+|j|/K). Each
higher phase derivative is O(1+|j|/K); integration by parts any fixed
number of times thus gains (√K+|j|/K)^−M (the rescaled smooth amplitude
is uniformly bounded in every derivative). Summing even with two powers
of j gives errors O_N(K^−N) for arbitrary N by taking M large. The
reflected piece has opposite sign. Consequently |D_b| acts on the
cutoff carrier as σD on this arc, up to superpolynomial L² error.
Exact differentiation yields
```
 |D_b|(χ B_σ) = (KE/b'(z)) χ B_σ + O(K ||B_σ||₂,local),
```
with the constant depending on χ,δ,L, uniformly for v bounded. In
pairing with B this error is O(K^−1/2) since both db L² norms are
O(K^−3/4). The oscillatory cross terms vanish by the same elementary
integration by parts against exp(2iE√K X). The diagonal pair uses
(KE/b')db=KE dz=E√K dX, and gives exactly
```
 lim ⟨B,A⟩_physical  = ∫χ dμ_v,   lim ||A||²_physical = ∫χ² dμ_v,
 dμ_v = [|Φ(v+X)|² + |Φ(v−X)|²]dX/(2π).
```
The two half-line integrals cover the complete Fourier line; μ_v has
mass **exactly one**. Exhausting (0,∞) with χ→1 shows that A exhausts
the actual physical state in norm. This proves that no extra wall
mass, evanescent contribution, or lost large-n component can change the law.

For the asserted pushforward, test n/K^(3/2) against any smooth
compactly supported function g. On supp χ partition X into finitely
many overlapping intervals of mesh η, with smooth subordinate cuts χ_j
of bounded overlap and sum χ. For a piece A_j the L² deviation of
|D_b|/K^(3/2) from its local central E/(aX_j) is bounded by
Cη ||A_j||₂ plus O_η(K^−1/2 K^−3/4). The previous differentiated
formula proves this, including both signs. The function
t↦t g(t/2) is Lipschitz. By the Fourier spectral theorem this bounds
the error on replacing the test multiplier by its local central value
in the physical pairing: multiply the L² error by K^(3/2)||B||₂.
Upon summation, bounded overlap and Cauchy–Schwarz cost O(√η)
on a fixed compact, and the fixed-η remainder tends to zero. First
K→∞, then η→0. The Riemann sum yields ∫g(E/(2aX))χ dμ_v. Finally
exhaust (0,∞) using the full-norm argument. The limiting pushforward
has mass one, hence the compact tests imply weak probability convergence.
The overlap formula uses the very same norm exhaustion for both β and
β', leaving e^(iσ(β'−β)) on the two diagonal channels. No comparison
of differently normalized eigenstates or independently chosen incoming
states is made.

## Bounded ordered density

In the unweighted cosine representation the exact D=N⁻¹HN⁻¹ equals
multiplication by d(2b)=sin²(2b)−γ²(1−cos(2b))² modulo a compact
operator: its band coefficients tend to the corresponding constant
Fourier coefficients, with only a finite boundary defect. The n laws
above imply n→∞ in probability, so this defect tends to zero in norm
on these states. The unweighted cosine representative is |D_b|^(1/2)B.
It localizes at b(|u|) or b_* respectively. Indeed the norm-exhausting
localized approximants above have angular support there (shrinking to
that point, or choose arbitrarily small fixed neighborhoods away from
0); for any smooth cutoff outside, commuting it across |D_b|^(1/2)
costs O(||B_local||₂)→0, because
`|√|j|−√|l||≤√|j−l|` and a smooth cutoff's Fourier coefficients
have summable √|j|-weighted norm. Thus D acts there by its real
symbol value in mean square. ρ/ρc=D/4 before physical compression,
which can only reduce the error. Direct substitution of
cot b(z)=−γ cosh z gives the density above and d(2b_*)=0.
The absolute-volume/density statement is weak or bounded-observable
convergence, not an interchange of divergent expectation values.

**Verification boundary.** The spectral resolution, Fourier Plancherel,
microlocal estimates and limiting-law theorem here are analytic proofs
for this normalized model and not claimed to have full Lean receipts.
The accompanying core Lean leaf checks the exact weighted-frequency
tail estimates and normalization algebra used in the argument. No
full rebuild or numerical simulation was used to establish this result.
