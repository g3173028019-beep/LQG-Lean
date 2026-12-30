[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Complete literal matter-density current at every separated extension: no infinite-site truncation

For the original positive 4n tape and the actual matter ordering [Assanioussi et al., v1 PDF p.16 Eq.(67); HTML Eq.(69)](https://arxiv.org/pdf/1906.05315v1#page=16), take any γ>0, any first negative tower order a=1+2β/π mod 2 in (0,2], any finite original geometric preparation; then project **externally** to the physical positive spectrum. Its true normalized signed density is a computable finite expression. It does not require truncating the projected infinite tape, dropping any negative tower terms, or treating the inner Θ as positive. [Exact implementation] (archive reference: tr_general_density.py) builds the actual source projection and evaluates a single rational residue. Scope is this ordered semiclassical model, not a generic sign for every fixed parameter/state.

A portable physical consequence: for each **fixed** a≠1, postselecting just the first |v|=4 site gives
```
 successful probability ∼2(a−1)²/(1+γ²),
 ⟨ρ⟩/ρc → −(a−1)²/8                   as γ→∞.
```
Every nonhorizontal extension therefore admits a genuine strictly negative mean for sufficiently large γ. The preparation becomes rare. The unique horizontal extension is instead [everywhere nonnegative](tr-horizontal-exact-spectrum.md); the vertical is known to have [one negative level at every γ](tr-vertical-negative-index.md). This result does not say every β has a negative level at the usual γ=19/80. It is an exact statement on the dimensionless ratio ρ/ρc, not a fixed dimensionful density across couplings.

## Actual finite original source

Let g=γ², L=√(1+g), c=(L−1)/(L+1)∈(0,1), q=c^a, and v=exp[−arsinh(w/γ)], w=(1+z)/(1−z), v₀=√c. On the right half disk for v the **true orthonormal negative tower** consists of √(2/ν)(v^ν−v₀^ν), ν=a+2j, as proved in [the full source transform](tr-all-extension-cut-spectrum.md). For real Q(z)=Σ_(n=1)^M u_n zⁿ, p(z)=v(z)/v₀, put
```
 H(ν)=Σ n u_n [zⁿ]p(z)^ν,                 c p²+(1−c)w p−1=0, p(0)=1,
 G(t)=−q Σ_(j≥0) [2H(a+2j)/(a+2j)](ct)^j,
 A(z)=Q(z)−G(c),       h(z)=P_+Q(z)=A(z)+p(z)^a G(v(z)²).
```
The Dirichlet adjoint of each normalized negative power gives exactly this coefficient; H(0)=0, deg H≤M by the analytic power at p(0)=1. Consequently 2H(ν)/ν is a polynomial of degree ≤M−1. G is an explicitly proper rational function with denominator dividing (1−ct)^M: replace j^k by (t∂t)^k on the geometric resolvent. For complex tapes use real/imaginary parts and polarization of the real symmetric form.

## Eliminating the entire tail by an actual current

With D=4ρ/ρc, E=⟨h,Dh⟩ in the original tape, the exact angular current on the disk, including its circumference normalization, is E=Im∮d conj(h) dh/(2π); here d=sin²θ−g(1−cosθ)². For actual finite-source projections above all boundary derivatives are integrable, including Hölder powers at the GR end (a>0) and the square-root wall. Equivalently use smooth interior approximations in the Dirichlet norm. Let
```
 mix(A,h)=Σ_(i,j) d_(i−j)(i+j) A_i h_j/2,
 d₀=(1−3g)/2, d_±1=g, d_±2=−(1+g)/4,     B=Σ n u_n h_n .
```
The latter equals the physical norm squared by orthogonal projection. E=2mix(A,h)−mix(A,A)+J; only h's original Taylor jets through M+2 enter these mixed terms. J is the self-current of p^a G(v²). Along the imaginary half-disk diameter this remainder has a constant phase on each side, and vanishes at the joining v=0. Its self-current is exactly zero there, not assumed proportional to a tail bound. On the right unit semicircle v=exp(iφ), −π/2<φ<π/2, t=v² runs **once** counterclockwise around the circle. There |p|^(2a)=1/q, and d reduces to the genuine rational function
```
 d(t)=−16g t(1+t)²/[g(t−c)(t−1/c)]².
 J = (1/(2q)) Res_(t=c) { d(t)/t ·
        [aG(t)G(1/t)+(tG′(t))G(1/t)+G(t)(t⁻¹G′(t⁻¹))] }.
```
Indeed angular differentiation of v^a contributes a, that of G(v²) contributes 2Re(conj(G)tG′); changing variables φ→arg t gives the **one half** above. The reflected rational factors have no pole at t=0 because G is proper. The only interior pole is c, of order ≤M+3. This proves the finite complete value E/(4B), including all genuine signed contributions. This uses the source's full angular weight, not only its sign on the two arcs.

## First original site and the decisive large-γ limit

Put s=1/√(1+γ²), c=(1−s)/(1+s). For Q=z the physical tape is explicitly z+4s[(v₀ v)^a/(1−c v²)−q/(1−c²)]. In particular G(t)=4s q/(1−ct). After the single residue and the original three Taylor jets, the following exact real expression holds:
```
 B = 1−(1+s)²[1+2(a−1)s+s²]q,
 s² E = (4s²−3)/2 − (1+s)² J₀(a,s) q/6 + (1+s)⁴[1+(a−1)s]²q²,
 J₀ = −8a³s³+24a²s³−24a²s²+6as⁵−28as³+48as²−18as
                              +3s⁶−6s⁵+3s⁴+12s³−27s²+18s−3.
```
The measured quantity is E/(4B). As checks: at a=1 this reduces identically to the uniform horizontal mean s²/8; at a=2 it gives the known full vertical ratio (1−2γ⁴)/[8(1+γ²)(1+2γ²)]. At γ=40/9 the new genuinely off-axis a=3/2 and a=1/2 give respectively −2718490559/106838456328 and −1116203279/43311180168, probabilities 98081/2825761 and 39761/2825761. A second direct test with a=1/2, Q=z−z² gives −30474982818019/9347961479299848. All these are complete values, not upper bounds.

Since (1−s²)q′=−2a q, the first four Taylor coefficients of s²E cancel and its s⁴ coefficient is −(a−1)⁴. Likewise B=2(a−1)²s²+O_a(s³). This gives the negative limiting law above, with fixed a. The nonuniform near-horizontal transition can also be read without choosing a sign: for a=1+bs and fixed b, B/s⁴→(6b²+8b+3)/3 while
```
 (⟨ρ⟩/ρc)/s² → −(630b⁴+840b³−224b²−768b−315)/
                            [840(6b²+8b+3)] .
```
This finer double scaling is from ordinary Taylor expansion of the displayed closed formula (not marked kernel-checked); at b=0 it gives 1/8 as it must. It does not classify negative eigenvalues from a single preparation.

**Verification scope.** Stock Lean 4.37.1 ThiemannAllExtensionDensity 8704a8a851e3 checks the exact two off-axis examples and the all-a canceling coefficient jets for E and B that fix the sign/size of the generic large-γ limit. The independently executable residue implementation verifies the raw first-site formula at the off-axis sample in a completely different representation. The all-source projection/current identity and passage to parameter limits are analytic, not a kernel-checked operator theorem.
