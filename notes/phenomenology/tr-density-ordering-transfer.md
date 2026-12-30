[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# How much does replacing the middle Θβ by its positive part change the actual density?

Let H=Θβ/(12πG), P its positive spectral projection, N the bare
|v|/4 number operator, and J the isometry for the true positive scalar
frequency representation. Keep the **same** scalar states and the same
original inverse volumes in both orderings. The previous counterexample
uses the literal signed H of [arXiv:1906.05315v1, HTML Eq. 69 or
original PDF Eq. 67](https://arxiv.org/pdf/1906.05315v1#page=16).
Define D=J* N⁻¹ H N⁻¹ J and Dpos=J* N⁻¹ H₊ N⁻¹ J as bounded forms
in the standard units 4ρ/ρc. For all fixed γ>0 and β,
```
  Dpos−D = L* L ≥0   and is trace class.
```
Replacing the middle by |H| gives Dabs−D=2L*L. Thus the literal
ordering's isolated negative levels disappear for either replacement,
but their entire absolutely continuous spectra and multiplicities are
the same: two channels on the band (0,1/(1+γ²)). All three have the
same essential spectrum. The sharp signed bound on the full operator
norm above need not also bound discrete eigenvalues of Dpos above the
band. Neither the positive replacement nor the literal one is declared
the only physical prescription. On the semiclassical families of the
two-bounce note or a single positive-frequency state translated to
|φ|→∞, the different bounded density operators act with a difference
going to zero in norm, because the normalized preparations escape
weakly and their difference is compact. This is consistent with the
same classical effective density but is strictly stronger than equality
of high-energy expectation values for one chosen trajectory.

## No unverified domain product

On dom N² the five-band full H obeys ||Hu||≤C||N²u|| uniformly in the
boundary extension. Finite sequences give the bound by estimating five
weight-shifts; cutting off any dom N² sequence in the graph norm of
N² includes it in the minimal H domain and hence every extension.
Equivalently H²≤C²N⁴ in the sense of quadratic forms (the larger-form
domain is dom N²). The positive square root preserves form order
(Löwner–Heinz), so |H|≤C N² as forms and dom N⊂dom |H|^(1/2).
Thus N⁻¹ on *every* tape takes values in the form domains of H₊,
H₋ and |H|, and all three sandwiches are bounded. On finite tapes
the signed difference H₊−H₋ agrees with the original stencil form.
Continuity thus identifies D with the bounded signed closure used
before; not all states are asserted to lie in dom(H N⁻¹).

## A measured cross-sign kernel, before taking any continuum limit

Write h_ν=√(2ν)J_ν(s) for the normalized full negative eigenmodes,
ν=aβ+2j>0; write h_k⁺ for the unitarily normalized continuous positive
modes. In the exact angular representatives of
tr-two-bounce-wall-law.md and tr-density-negative-spectrum.md, the
bare volume has Λ=|D_b|=2N and energy norm (4/π)∫conj(B)ΛB db.
Let bars denote angular means on I=(π/2,π). Hence **exactly**
```
 ℓ(ν,k)=⟨h_ν,N⁻¹ h_k⁺⟩
       =(8/π)∫_I conj(B_ν−bar B_ν) (B_k−bar B_k) db,
 (L f)_ν = ν∫₀^∞ ℓ(ν,k)f(k) dk .
```
This factor of 8/π and subtraction of the zero-volume constant are
essential: simply integrating unweighted raw modes with the original
H^(1/2) norm would not compute inverse volume. The identity holds first
after integrating against compactly supported smooth positive profiles
and then extends as the bounds below show. Since |H| on the negative
tower is ν², spectral decomposition gives Dpos−D=L*L.

At k,ν≥1 the inner overlap before taking means is bounded by
C(νk)^−1/2/(ν²+k²). Indeed the inner angular Jacobian a(x)=b'_in(x)
has a(±w)=0 and a,a',a'' bounded on the symmetric interval [−w,w].
Evenly extend the raw product
cos(νx) cosh(kx)/cosh(kw). Its exponential terms have exponents
±k±iν. Twice integrating by parts yields exactly the denominator
|±k±iν|²=k²+ν²; endpoint exponentials divided by cosh(kw) are bounded,
as is the remaining integral. On the exterior use
exp(−νz) exp(±ikz) times b'(z), where b'(0)=0 and its first two
derivatives are integrable at infinity. The same denominator follows.
All angular scalar prefactors are bounded by C(νk)^−1/2. From the
previous trace note, means are O(ν^−5/2), O(k^−5/2). It follows that
```
 |ℓ(ν,k)| ≤ C[(νk)^−1/2/(ν²+k²) + (νk)^−5/2].
```
Thus over k≥1 the sum of ∫ν²|ℓ|² is finite: for k≤ν the leading
squared integrand is ≤C/(kν³), and for k≥ν it is ≤Cν/k⁵. The integral
is O((1+log ν)/ν³). At 0<k≤1 subtract B_k(b_*) before subtracting
the angular mean. On the inner x chart this difference and its first
two x derivatives are bounded uniformly in k for fixed β; the
difference of its mean from the wall value is bounded too. Two
integrations of the remaining cos(νx) term give O(ν^−5/2). On the
exterior use |B_k−bar B_k|≤C(1+z²), the exponentially decaying
B_ν and b'(z)≤Cz, again O(ν^−5/2). The finitely many ν<1 cause no
issue: their large-k integral has the same high-k bound with
ν-dependent constant, and the low-k weighted angular integral is
bounded. Therefore L is Hilbert–Schmidt, so L*L is positive trace
class. This identifies the *entire* difference kernel through actual
normalized positive/negative gravitational modes and does not truncate
either sector.

Kernel scope: the continuum and trace-ideal argument is analytic.
The companion stock leaf binds the genuine inverse-volume factor to
the original bare Fourier normalization at every finite cutoff, and
checks the denominator and estimates for the off-sign spectral transfer.
