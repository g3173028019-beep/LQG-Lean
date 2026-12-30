[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The signed density's negative physical spectrum is discrete and summable

For precisely the Assanioussi–Dapor–Liegener–Pawłowski ordering and
normalizations of tr-actual-sandwiched-density.md, let
D_phys=Jβ* N⁻¹[Θβ/(12πG)] N⁻¹ Jβ on the true positive k-frequency
space; the dimensionless density is D_phys/4. For every fixed γ>0 and
separated β,
```
 σ_ess(D_phys)=[0,1/(1+γ²)],       (D_phys)_− is trace class.
```
In particular the negative density exhibited earlier is **not a negative
continuum**: every strictly negative spectral value is an isolated
eigenvalue of finite multiplicity, and the sum of absolute values of all
negative eigenvalues including multiplicity is finite. Accumulation is
possible only at zero. At γ=1, vertical β, the physical density has at
least one actual negative eigenvalue ≤−ρc/48. At γ=19/80, vertical
β, it has one <−ρc/2000 by the earlier rational certificate. This need
not be an eigenvalue attained *on the witness state*. We do not claim
the lower bound is sharp, the number of negative eigenvalues finite,
or any sign violation for the alternative positive-middle ordering.

## Reduction to weighted penetration of the elliptic region

In the unweighted normalized cosine basis of b∈(π/2,π) the five-band
D differs from multiplication by
d(2b)=sin²(2b)−γ²(1−cos(2b))² **by a trace-class operator**:
the r-th band is d_r(2n+r)/(2√(n(n+r))), its difference from d_r
is O(n⁻²) by the rationalized exact identity in
ThiemannWallHubbleReadout.lean. A weighted shift with an ℓ¹ diagonal
has trace norm that ℓ¹ norm. Cosine reflection and omission of the zero
mode give only finite-rank boundary corrections. Negative d occurs
exactly on the inner angular sector b<b_*=π/2+atanγ and vanishes
simply at b_*. Set h=(max(−d(2b),0))^(1/2). It is smooth away from
the wall and is √(b_*−b) times a smooth positive factor just inside.
Evenly reflect at the Neumann endpoints and work on the resulting
periodic interval where necessary.

We prove h Jβ is Hilbert–Schmidt in the unweighted angular representation.
Consequently Jβ* M_{d_-} Jβ is positive trace class, and
D_phys=Jβ*M_{d_+}Jβ + S, S trace class self-adjoint. Finite-rank
variational sums on the negative spectral subspace give
Tr((D_phys)_−)≤||S||₁. Since the first term is positive and S compact
there is no negative essential spectrum. The actual positive-sector
Weyl packets of tr-actual-sandwiched-density.md already give the whole
band [0,1/(1+γ²)] in the essential spectrum; that note's operator
inequality forbids anything above it.

## Removing the genuinely nonlocal square-root angular normalization

Let B(k,b) be the explicitly calibrated matched angular mode in
tr-two-bounce-wall-law.md and B⁰=B−mean_b B. A physical superposition
in the **unweighted** cosine space is a fixed positive normalization
times |D_b|^(1/2)∫ f(k) B⁰(k,b)dk. Merely observing exponential
decay of B(k,inner) would not establish the theorem because neither
multiplication by h nor taking the order-half derivative is local.

First, [h,|D_b|^(1/2)] |D_b|^(−1/2) with the inverse zero on constants
is Hilbert–Schmidt. Its full periodic Fourier matrix at j≠0,
p∈Z, has squared entries
```
 |h_p|² |√(|j+p|/|j|)−1|² .
```
For |j|>2|p| the second factor is ≤p²/j² (rationalize), so this range
sums to O(1+|p|). For 0<|j|≤2|p| it is ≤C(1+|p|/|j|), hence
sums to O((1+|p|)log(2+|p|)). The square-root edge yields
h_p=O((1+|p|)^−3/2): cutoff smoothly, integrate by parts once, split
the remaining inverse square-root derivative integral at distance 1/|p|
and integrate its outer part once more. Smooth regions decay faster.
This proves the Hilbert–Schmidt commutator, also on the even subspace.
Thus it remains to bound ∫₀^∞ ||h B⁰(k,·)||²_{H^(1/2)} dk.
A finite integral proves the desired Hilbert–Schmidt property by the
standard Hilbert-valued kernel identity. One may first restrict k to
a compact subinterval of (0,∞), where all manipulations agree with
the calibrated physical transform; density then identifies the bounded
extension.

## Integrability at high and low scalar momenta

As k→∞ the angular mean is O(k^−5/2). Indeed the exterior integral
is ζ times a bounded linear combination of the cosine and sine
transforms of b'(z), ζ=O(k^−1/2). The Jacobian b'(0)=0, its first
two derivatives are absolutely integrable at infinity, so twice
integrating by parts gives O(k^−2). Inside, w−x=v≥0,
b'_in(x)=O(v) and the cosh quotient is O(exp(−kv)), again O(k^−2).
The mean multiplied by fixed h∈H^(1/2) is therefore harmless.

On the inside near a wall, let t=b_*−b. The inverse chart has
w−x=√t W(t), with smooth W bounded above and below by positive
constants. Write h=√t H(t) with H smooth. Up to a fixed smooth cutoff
and uniformly bounded scalar factors the local profile h B is
```
 k^−1/2 √t H(t) exp(−k√t W(t)),  t>0 ,
```
zero for t<0; the other cosh exponential is exponentially small on
this patch, with the same kind of endpoint integrability. Under
y=k²t the first displayed term is k^−3/2 a_k(y) where a_k is
uniformly bounded in L² and W^(1,p)(R) for any fixed 1<p<2.
Its derivative is bounded by C(y^−1/2+1+√y)e^(−c√y) on y>0;
a_k(0)=0 allows extension by zero. The homogeneous H^(1/2) seminorm
is scale invariant in one dimension and the a_k are uniformly bounded
in it. An elementary bound is
||a(·+s)−a||₂²≤||Δ_s a||_∞^(2−p)||Δ_s a||_p^p
≤C |s|^(3−2/p) for |s|≤1, from the W^(1,p) derivative bound and
one-dimensional Hölder; 3−2/p>1 suffices for the difference-quotient
integral. Hence this patch contributes O(k^−3) **in squared norm**,
integrable in k. For the cosh term exp(−k(2w−√t W(t))) choose the
patch with √t W(t)<w/2: it and the few derivatives required for
W^(1,p) are polynomially bounded times exp(−ck). Away from the wall
all inner terms are exponentially small, with their derivatives.
Reflections and smooth patch cutoffs preserve these estimates.
This accounts for the entire actual forbidden-region leakage.

At k↓0 the spatially constant mode ζ c/Dβ of B may itself grow 1/k.
Subtract its common wall value B_*=ζ c/Dβ before forming B⁰.
For fixed c=cosβ≠0, the exterior difference is bounded in L²(db) by
Cβ k(z²+z), using |1−cos kz|≤(kz)²/2, |sin kz|≤kz and t=O(k);
b'(z) decays exponentially. The inner difference is bounded and its
b derivative has at most O((b_*−b)^−1/2) strength. For c=0 the
interior vanishes and the exterior grows at most C z, still in
L²(db). Thus B_*−mean_b B stays bounded. The products h(B−B_*) on
the inner side are uniformly W^(1,p), 1<p<2, by the explicit cosh
quotient and the square-root chart; h itself has that regularity.
This proves uniform H^(1/2) control of h B⁰ near k=0. There is no
threshold eigenstate or discarded singular constant tape mode.

**Scope.** This is an analytic theorem about the actual positive
spectral space, using the already normalized eigenwaves and their full
spectral resolution. The compact/trace ideal analysis is not
kernel-checked. The exact coefficient defect, geometric source
stencil, and negative witnesses have the targeted receipts in the
linked density/Hubble notes; the companion core leaf gives a finite
all-cutoff Fourier tail estimate used in the trace-ideal argument.

## Both directions of the comparison: the physical positive continuum has multiplicity two

The same problem has a sharper answer than just its essential interval:
the absolutely continuous part of D_phys is unitarily equivalent to
`M_x on L²((0,1/(1+γ²)), dx; C²)` for **every** fixed β and γ>0.
The two model channels of the comparison are the low- and high-holonomy
branches at the same density (one ends at the GR boundary, the other
at the de Sitter wall). They should not be identified with two independent
choices of scalar frequency. Point spectrum or singular continuous
spectrum embedded in this interval is not excluded. This is a spectral
equivalence, not an identification of a given measured state's density
with the uniform angular measure.

A second, *converse* forbidden-region estimate is indispensable; compact
perturbations alone do not establish absolutely continuous multiplicity.
The full **negative-gravity** complement of the original positive subspace
has normalized radial eigenfunctions √(2ν)J_ν(s), ν=a_β+2j, j≥0,
0<a_β≤2. Invert the actual cosine–radial transform in
tr-laguerre-liouville.md. The bare angular representatives are exactly
```
 B_ν(in)  = cos(νx)/√ν,
 B_ν(out) = cos(πν/2) exp(−νz)/√ν.
```
For clarity, inverting the normalized even Fourier relation
q(s)=2s F̂(s)/√π gives B_ν(y)=√ν∫₀^∞J_ν(s)cos(sy)ds/s.
For p>0 the Laplace integral with e^(−ps) is
exp(−ν asinh p)/ν, by differentiating the usual Bessel Laplace transform
and fixing its constant at p=∞. Continue to p=0⁺−iy.
On y∈[0,1] asinh p=−i asin(y), and for y>1 it is
acosh y−iπ/2. The original Bessel integral with 1/s is absolutely
integrable at both ends for every ν>0, so this Abel boundary value
needs no distributional or truncation interpretation.

Write h_+=√(max(d(2b),0)). Near the de Sitter wall its one-sided
behavior is again a smooth factor times √|b−b_*|; near the GR endpoint
it decreases linearly (its even reflection has only an ordinary
absolute-value cusp). Thus the same commutator
[h_+,|D_b|^(1/2)] |D_b|^(−1/2) is Hilbert–Schmidt. The means of
B_ν are O(ν^−5/2): for the inside cosine integral in dx the endpoint
terms in the first integration by parts vanish because sin(ν·0)=0 and
b'_in(π/2)=0, and integrate once more. For the outside exponential
use b'(z)≤C z. On its exterior support h_+ B_ν now has H^(1/2)
squared norm O(ν^−3) by exactly the y=ν²(b−b_*) edge estimate above.
Away from the wall the exterior exponential and its b derivative are
exponentially small in ν: at the GR endpoint e^(−νz)=O((π−b)^ν)
locally for each ν and Jacobian inversion costs only O(e^z); one may
bound integrals in z≥z₀>0 by exponentials in ν. The fixed finitely
many ν≤2 eigenvectors have finite |D_b| energy by their independently
known tape normalization; the commutator argument needs only the
large-ν tail. The arithmetic tower has ∑ν^−3<∞. It follows that
h_+ times the original unweighted **negative** spectral embedding is
Hilbert–Schmidt, not merely compact.

Work on all cosine L² including its constant vector; denote the bare
positive, negative, and omitted constant projections P_+,P_−,P₀
respectively (P₀ has rank one). The *verified full* spectral resolution
gives P_++P_−+P₀=I. Define B=M_{h_+}Jβ. Then
```
 D_phys−B*B is trace class                  (first forbidden estimate),
 M_{d_+}−BB* = M_{h_+}(P_−+P₀)M_{h_+}  (second, positive trace class).
```
The polar decomposition identifies the nonzero spectral parts of B*B
and BB* with multiplicity. Apply the [Kato–Rosenblum trace-class
perturbation theorem (Kato 1957)](https://doi.org/10.3792/pja/1195525063)
to each line: their absolutely continuous parts are unitarily
equivalent. Finally the reference M_{d_+} has a zero eigenspace on the
whole inner region and two strictly monotone smooth branches outside.
At density x∈(0,1/A), A=1+γ², the two roots for s=sin²b are
```
 s_±=(1±√(1−Ax))/(2A),   |db_±/dx|=1/[8√(s_±(1−s_±))√(1−Ax)].
```
Both Jacobians are strictly positive, finite a.e., so ordinary
one-dimensional change of variable gives the multiplicity **two**,
not just support in the band. The trace-class wave operators here
carry these model channels to the actual physical absolutely
continuous sector; no explicit statewise scattering matrix or absence
of embedded singular spectrum is being asserted.

**Later sharper results.** The [vertical extension](tr-vertical-negative-index.md) has exactly one simple negative density eigenvalue at every γ>0, with an exactly evaluated [finite-source mean](tr-vertical-complete-density.md). The [horizontal extension](tr-horizontal-exact-spectrum.md) instead has purely absolutely continuous spectrum with no negative levels. At all extensions [the local commutator proof](tr-physical-density-mourre.md) excludes a singular continuous physical component; it does not yet classify every off-axis negative or embedded eigenvalue.
