[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original all-mode scheme-A Gowdy: a genuine transverse interval with no threshold zero eigensector almost everywhere, and two-order physical cutoff convergence

The original scheme-A full constraint in transverse spectral coordinates is C=K_S+D²/(2γ²). The previous exact flux-normalized positive rigging includes the possible K_S=0 embedded eigenspace with endpoint half weight, but could not infer that such a degenerate D=0 physical sector is absent. The latest true source eigenstate localization proves every normalizable K_S eigenvector lies in the actual separated original geometry/Fock term domains, hence also in D(K_(S')) for each fixed transverse parameter on the same geometric semilattice. Here use that concrete domain result to compare the true quadratic transverse pencil, obtain an explicit nonempty small nonzero transverse interval with no zero eigencomponent for almost every S, and consequently settle the reversal of physical threshold/Fock-cutoff limits there. This is a result about an actual full noncompact geometry/all-mode operator, not a replacement finite matrix or hypothesized spectral regularity.

## 1. Exact transverse pencil and actual common-domain comparison

In the actual positive phase gauge of the source write s=|S|>0. The exact original dependence is
```
K_s = s T + H_A + s² D_0,
H_A=diag(A_n H0)≥0,
D_0=diag(B_(0,n) Hint)−c0 I,   c0=1/(2γ²)>0,
```
where T is the original bare hopping with coefficient per unit s, A_n>0 is the source independent-of-S geometry factor, and B_(0,n)=B_n/s²≥0 the original inverse-triad coefficient. There is a fixed positive A_min=inf_n A_n>0 and finite B_max=sup_n B_(0,n), due to the true positive semilattice and its inverse-triad formula. Both H_A and D_0 are self-adjoint direct-sum operators; these assertions use exact H0 and Hint from the source, with their actual domains. For arbitrary states we still do not claim equality of all D(K_s). For **true eigenstates** the previous polynomial-moment domain theorem allows all displayed separated actions and every actual K_t graph. In particular for any actual f∈ker K_s and g∈ker K_t with s≠t, both can be tested in each of these true source equations. By self-adjointness,
```
0=⟨f, (K_s/s−K_t/t)g⟩
 =(s−t)⟨f,(D_0−H_A/(st))g⟩.
```
Thus their exact cross-parameter canonical comparison is
```
⟨ H_A^(1/2) f/s, H_A^(1/2)g/t ⟩
     − ⟨ f,D_0 g⟩ =0,   s≠t.
```
No weak differentiation of an unknown eigenbranch in s is needed. The square-root form of H_A is legitimate by the true separated eigenstate domain, as are the positive/negative parts of D_0.

## 2. Nonneutral actual zero eigenparameters are at most countable

Take the separable auxiliary Hilbert space H⊕H⊕H with indefinite metric diag(1,1,−1) and map each possible true zero eigenvector to
```
Z_s f = ( H_A^(1/2)f/s, D_(0,−)^(1/2) f, D_(0,+)^(1/2)f ).
```
Here D_(0,±) are the genuine spectral positive/negative parts, D_0=D_(0,+)−D_(0,−). The preceding exact comparison says [Z_s f,Z_t g]=0 for distinct s and t. At the same s the indefinite norm is the actual pencil-slope quadratic form
```
Q_s(f) = [Z_s f,Z_s f] = ⟨f,(H_A/s²−D_0)f⟩.
```
If at some s the true kernel has a vector with Q_s≠0, select one and normalize so its indefinite norm is +1 or −1. For any two distinct positive-normalized such vectors, mutual orthogonality gives indefinite norm 2 of their difference, hence Hilbert distance at least √2 (the metric's operator norm is one). The same argument with −2 works for the negative-normalized set. Each such separated set in a separable Hilbert space is countable (choose disjoint small balls or a countable dense set), so the union of all these transverse parameter values is at most countable. No assertion of smoothly varying spectral eigenvectors, discrete parameter roots or analytic Fredholm family was needed.

It follows that at almost every positive s, if ker K_s is nonzero at all, every vector in that actual kernel is Q_s-neutral; by complex polarization the entire restricted form then vanishes. The previous independent compact-band virial theorem proves that this kernel, if present, is finite dimensional at each s. The global existence/absence of such neutral kernels at arbitrary large s remains open. But an actual interval where neutrality is impossible can now be certified directly.

## 3. True small nonzero transverse interval excludes neutrality

Use the original balanced all-mode Hint=∑_(m>0)(N_m+a_m a_-m+a†_m a†_-m)/m (N_m=N_+ +N_-), H0=∑m N_m. For a Fock vector ν in D(H0), put h=⟨ν,H0ν⟩. With the source's exact pair creation and annihilation operators,
```
|⟨ν,a_m a_-m ν⟩|
 ≤ √[(⟨N_+⟩+||ν||²)⟨N_-⟩]
 ≤ (⟨N_+⟩+⟨N_-⟩)/2 + ||ν||√⟨N_-⟩ .
```
The weighted sum of the last term is controlled by Cauchy–Schwarz:
∑ m^-1 √⟨N_-⟩≤√ζ(3)√h, since use m^-3/2 and √(m⟨N_-⟩). Thus the exact interaction upper form bound, including all pair modes, is
```
⟨ν,Hint ν⟩ ≤ 2h+2√ζ(3)||ν||√h .
```
The bound holds by the actual D(H0) graph closure of the pair sum, not just a finite truncation. Summing over geometry n with B_(0,n)≤B_max and applying Cauchy–Schwarz to ||ν_n||√h_n gives for any normalized separated-domain f, h=⟨f,H0 f⟩,
```
⟨f,D_0 f⟩ ≤ B_max[2h+2√ζ(3)√h]−c0.
```
Also H_A≥A_min H0. Therefore
```
Q_s(f) ≥ (A_min/s²−2B_max)h−2 B_max√ζ(3)√h+c0.
```
If d(s)=A_min/s²−2B_max>0, complete the square in √h to obtain
```
Q_s(f) ≥ c0−B_max² ζ(3)/d(s).
```
Choose for example
```
s_* = √{ A_min / [2B_max+2 B_max² ζ(3)/c0] }
```
when B_max>0 (if B_max=0 the positivity is immediate for all s). For 0<s<s_* the lower bound exceeds c0/2. Thus **every actual nonzero zero eigenvector at such s is strictly positive-normalized in the Krein comparison**. By section 2 the parameter set having a true zero eigenstate on this interval is at most countable. In particular in the source's true transverse Lebesgue representation, ker K_S=0 for almost every S with 0<|S|<s_*. All constants are from the original actual positive volume/inverse-triad factors, not arbitrary frozen-background values. One could use their explicit exact extrema or any certified lower/upper bounds to obtain a numerical sufficient interval; positivity and existence of the interval already follow from the source coefficients.

This is not a claim that the fixed original operator has no zero eigenvalue for every transverse s in this range; possible exceptional countable parameters are immaterial to the original Lebesgue direct integral but may be interesting in isolation. Nor does it determine the globally possibly neutral kernels at larger s.

## 4. Consequence for the actual degenerate-clock flux rigging and Fock cutoff

The genuine flux-normalized raw zero rigging previously gave, on either transverse D sign, a positive regular negative-energy factor plus half weight of 1_(K_S=0) on the endpoint. On actual square-integrable S sections supported in a compact subset of 0<|S|<s_* the latter term now **vanishes identically after the true S direct integration**, because the genuine fibre projection is zero for almost every parameter. Thus there is no additional D=0 physical sector for those states. The exact full flux-rigged physical space on this interval is the ordinary regular negative spectral space (including arbitrary continuous spectral type there), with its true physical generator, even though no lower cutoff on |D| is imposed in test support.

In addition the earlier obstruction to reversing finite-Fock-cutoff removal and threshold group-averaging on flux-normalized tests disappears on this interval. For fixed compact smooth flux-clock profiles h,k on the y=D²/(2γ²) half-line, the physical zero filter multiplier of K_{S,M} is
```
F(λ)=1_(λ<0) b(−λ)+(b(0)/2)1_(λ=0), b=conj(h)k.
```
It is bounded and continuous except possibly at λ=0. The actual full K_S has zero spectral projection there for almost every relevant S; hence strong resolvent K_(S,M)→K_S gives strong convergence of F(K_(S,M)) on every actual probe in those fibres (bounded continuous approximation outside a vanishing spectral neighborhood). The fixed bound from the true b profile dominates the direct integral. Thus removing finite Fock cutoff **after** the zero group-average limit agrees with the previously established cutoff-first order for these actual flux-normalized physical probes across D=0. This conclusion uses the genuine all-mode zero-eigencomponent result, not an assumption of threshold mass stability in general.

Ordinary smooth *unweighted* D probes can still confront a continuous energy density weighted by |λ|^-1/2 near threshold. Absence of the actual atom alone does not prove that integral finite on every such probe. The conclusion is the exact original flux-normalized test class and the selected transverse interval, for any true continuous spectral component. Larger transverse regions with possibly neutral zero kernels and ordinary weighted density integrability remain open.

## Scope

The full original all-mode scheme-A pencil at fixed genuine geometry labels now has countable nonneutral zero-eigenparameters, explicit nonzero transverse interval where these are the only possibility, and no additional degenerate-clock eigensector almost everywhere there. The proof builds on the actual common-domain theorem for true eigenstates and the source interaction form, not on an artificial analytic eigenbranch. It gives the actual physical flux-rigging reverse cutoff convergence in that interval. Lean checks exact pencil subtraction, indefinite cross comparison and completed-square threshold bound; separability countability, actual form estimates and physical spectral convergence are analytical.
