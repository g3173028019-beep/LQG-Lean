[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# High spectrum of the true, unbounded positive-volume moment form

Normalize N=|v|/4 in the original [mLQC-I model](https://arxiv.org/abs/1906.05315), any γ>0, separated β. For a>0 fix one scalar clock. The *true* self-adjoint operator A_a=(N^(a/2)J)⁎(N^(a/2)J), with the actual positive-gravity isometry J, has eigenvalues increasing with multiplicity
```
                λ_j(A_a) ∼ (j/fγ)^a,    fγ=2 arctan(1/γ)/π.
```
Multiplying N by its original units 4α₀ multiplies A_a by (4α₀)^a. These *form* eigenvalues are not the eigenvalues of a sharp bare-label measurement. They also do not follow by simply inverting [the inverse-volume POVM moment](tr-physical-volume-weyl.md). Their leading asymptotic reciprocals agree, but for different reasons. The densitized projection is nonlocal and even a high carrier prepared well away from a wall can acquire infinite positive-volume moment when it is projected.

The closed dense positive form, compact resolvent, and the nontrivial ground bracket at γ=1, vertical β, are established in [the original domain discussion](tr-physical-volume-forms.md) and [the full-tail computation](tr-volume-moment-spectrum.md). For a quick half of the present result, the variational inverse formula, with y expressed on the original physical subspace, gives
```
 ⟨y,A_a⁻¹y⟩ = sup_(x∈ran P∩D(N^(a/2))) [2Re⟨y,x⟩−‖N^(a/2)x‖²]
             ≤ sup_(x∈D(N^(a/2))) [same] = ⟨y,N^(−a)y⟩ .
```
The optional constant in the angular representation is not an original physical ket, and is omitted throughout this formula. Thus # {λ_j(A_a)<R^a} ≤ (fγ+o(1))R. For the other direction **L² closeness to an angular indicator does not bound an unbounded moment**. We construct true variational preparations instead.

## Finite codimension suffices to control the negative projection in a strong norm

Let χ be a smooth real cutoff supported on a compact subarc of O=(b*,π) and extend evenly in the reflected cosine space. Take an original Fourier input h in n∈[δR,(1−δ)R] with fixed 0<δ<1/2. Given any integers l,B≥0 there is a subspace of these inputs of codimension bounded independently of R on which
```
                   ‖(I−P)χh‖_(H^l) ≤ C_(χ,l,B,δ) R^(−B) ‖h‖ .
```
This is not claimed on arbitrary high inputs: it crucially requires the following wall and endpoint cancellations. The normalized negative columns are Uν=c₀|D_b|^(1/2) Bν (constant overall normalization), ν=aβ+2j>0. The exact bare formulas, derived by the Bessel transform in [the forbidden-weight proof](tr-density-negative-spectrum.md), are
```
 Bν(b_in(x))=ν⁻¹ᐟ² cos(νx),       b_in(x)=π/2+atan(γ sin x),   0≤x≤π/2,
 Bν(b_out(z))=ν⁻¹ᐟ² cos(πν/2)e^(−νz),   b_out(z)=π/2+atan(γ cosh z), z≥0 .
```
First, for each prescribed J there is a finite-dimensional space of smooth functions (independent of R,ν) and gν in it such that ‖χ Uν−gν‖_(H^B)≤C_(J,B)(1+ν)^(−J). To see this take an exterior cutoff η=1 on a neighbourhood of supp χ. The contribution χ|D|^(1/2)(ηBν) is exponentially small up to any derivative on the compact exterior, since z≥cχ>0 there. For (1−η) the periodic kernel of the half derivative is smooth off the diagonal. Integrate it against the two exact formulas, including the smooth Jacobian db_in/dx or db_out/dz and the reflection. Repeated integration by parts against cos(νx) produces finitely many endpoint values and derivatives times scalar sin/cos factors and inverse powers of ν, with C^B remainder O(ν^(−J)). Similarly integrate against e^(−νz) at zero; the transformed Jacobian decreases exponentially at infinity. Derivatives in b of the off-diagonal kernel obey the same uniform bounds. All retained endpoints are fixed smooth functions of the output b times χ. This establishes the finite-dimensional approximation for arbitrary J, also at the finitely many small ν after increasing the constant.

Require h perpendicular to that finite-dimensional space. For cν=⟨Uν,χh⟩ the high-frequency input then gives |cν|≤C R^(−B)(1+ν)^(−J)‖h‖ by the H^B remainder and orthogonal Fourier support. Now impose the finitely many extra conditions cν=0 for ν≤l+3, as well as, for every 0≤j≤2l+5,
```
      Σ cν ν^(j−1/2)cos(πν/2)=0,    Σ cν ν^(j−1/2)sin(πν/2)=0 .
```
Choose J≫l+10 first, so every sum is absolutely and uniformly bounded. These are linear (or conjugate-linear under the alternate convention) conditions; no independence is required for the codimension bound. Put G=Σ cν Bν. As functions of the chart defects v=π/2−x and z, the derivatives of G to order 2l+5 are O(R^(−B))‖h‖. Its Taylor jets at the wall to that order vanish by the conditions: on the first side use cos(ν(π/2−v)); on the second use cos(πν/2)e^(−νz). Both defects are sqrt(|b−b*|) times smooth positive functions. Taylor with remainder, differentiating the remainder only as far as the available jet, therefore gives a C^(l+1) continuation in b with the same norm bound across the wall, all these derivatives vanishing there. At the GR endpoint e^(−z)=(π−b) times a smooth positive factor; the remaining ν>l+3 ensure the needed even extension is C^(l+1). Uniform estimates here follow by bounded derivatives of e^(−z) and the power rule (polynomial in ν), or a smaller patch with e^(−z)<c<1. At the inner endpoint cos(νx(b)) is even smooth. Thus ‖G‖_(H^(l+1))≤C R^(−B)‖h‖; applying the genuine half derivative gives the displayed estimate for the negative tower. Termwise reconstruction is legitimate by the rapid ν estimate and the L² orthonormal columns. The single omitted constant P₀χh is smooth O(R^(−B)) by ordinary Fourier decay. This proves the estimate in the original measure, not just for the raw angular waves.

## Variational lower count

Take any closed subinterval K strictly inside O; choose χ as above with 0≤χ≤1 and χ=1 on K. The usual *angular-indicator* finite gate on frequencies n∈[δR,(1−δ)R] has (|K|/|I|)(1−2δ)R+o(R) eigenpreparations of capture greater than 1/2. This is the explicit cosine trace/leakage count in [the window proof](tr-physical-volume-weyl.md) applied to K. Throughout their span ‖χh‖≥‖h‖/√2. Intersect with the finite-codimension space above for l>a/2; the leading dimension is unchanged. For v=Pχh the norm differs from ‖χh‖ by O(R^(−B))‖h‖, so h↦v is injective and v is in the true form domain. The Fourier tail of χh above n=(1−δ/2)R is O(R^(−B)) also in H^l: expansion of the smooth cutoff gives arbitrarily rapidly decaying shift coefficients across this fixed fraction of R, with weighted ℓ¹ tail. Consequently, uniformly on the trial space,
```
 ‖N^(a/2)v‖ ≤ [(1−δ/2)R]^(a/2) ‖χh‖ + O(R^(−B)) ‖h‖ .
```
For all sufficiently large R its Rayleigh quotient is strictly below R^a. By the min–max principle its dimension is a lower bound on #{λ_j(A_a)<R^a}. Let K exhaust the allowed arc, then δ↓0. The upper count and monotonic inversion give the claimed law.

**Scope.** The construction is at a fixed scalar clock; it does not assert a common finite-moment state at two different times, nor resolve the finite ground eigenspectrum for all extensions. All strong spectral approximation, domain and Weyl limits above are analytic. Stock Lean ThiemannPositiveMomentWeyl 8c7e765818a1 checks simultaneous original inner/outer jet cancellation for any finite weighted tower and order, and the finite diagonal squared completion in the variational inverse comparison.
