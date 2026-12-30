[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True mLQC-I scattering in the original volume lattice, not just the exterior x phase

**Setup.** Use the original densitized 4n sector, real self-adjoint extension β, its positive spectral sector, the [direct normalized Laguerre–Bessel transform](tr-laguerre-liouville.md), and f∈L²((0,∞),dk). Let p=1/γ, w=π/2, T=−sinβ/cosh(wk)−i cosβ/sinh(wk), A(k)=[T/|T|]·|Γ(1+ik)|/Γ(1−ik), and Lₙ=log(4pn). The unit-positive spectral representation follows from Stone in the preceding note. In particular e₁ has a nonzero analytic spectral density except at isolated nodes, so the spectral multiplier span of its positive projection is dense in bare L²(dk). There is no assumed second independent asymptotic channel localized at the de Sitter wall.

## Exact rows → controlled large-volume radiation
The true symmetric-site Bessel overlap bₙ(ik) has exact generating function
```
 G(z)=Σₙ≥1 √n bₙ(ik) z^(n−1)
     =−2p (1−z)^(-2) exp[−ik arsinh(P)] / √(1+P²),
 P=p(1+z)/(1−z),  |z|<1.
```
Fix compact K⊂(0,∞), not a single k and not a high-k expansion. At z=1, G has leading −(4p)^(-ik)(1−z)^(ik−1). This follows by P→∞ in the right half-plane and using the analytic branches of the square root and arsinh. At the other two boundary points given by P=±i, the singularities have order −1/2, and away from the three points G is smooth. More explicitly, D=(1−z)^2+p²(1+z)^2 is a quadratic with distinct unit roots, and
```
 G=−2p(1−z)^(ik−1) [√D+p(1+z)]^(-ik) /√D .
```
This identity provides the one-sided boundary branches. Subtract the leading z=1 term. At either wall the remainder is O_K(|θ−θwall|^(-1/2)) with first angular derivative O_K(|θ−θwall|^(-3/2)); at z=1 the remainder and first derivative are O_K(1) and O_K(1/|θ|). The constants are uniform by analytic endpoint expansions on compact k sets (the complex powers have bounded modulus for the two one-sided arguments). Dominated radial boundary passage is legitimate for the subtracted function. To bound its (n−1)th Fourier coefficient remove arcs of width 1/n about all three points; on those arcs direct L¹ bounds are O_K(n^(-1/2)), on their complement integrate by parts once and use the stated angular derivative bounds. The log(n)/n contribution near z=1 is smaller. The *unsubtracted* z=1 term has exact coefficient −(4p)^(-ik) Γ(n−ik)/[Γ(1−ik) Γ(n)]; Stirling's ratio is n^(−ik)(1+O_K(1/n)). Consequently the **true** positive-sector normalized mode on the n-th symmetric volume site is
```
 eᵝₙ(k)=−[A(k)e^(−ikLₙ)+conj(A(k))e^(ikLₙ)] / √(2π n)
             + O_K(1/n).
```
The 1/n terms are genuine (the de Sitter wall singularities give oscillatory components). They cannot be dropped for every unbounded volume moment; they are ℓ²-small in the outstanding tail. The one compact-k statement above does not posit an estimate uniform up to 0 or ∞. check-tr-volume-scattering.py independently extracts the exact generating-function coefficients by a Cauchy circle at n=32,128,512 and compares to the Gamma phase.

## All physical states: two strong wave operators
First take f∈C_c^∞(0,∞), a genuine scalar-time packet with e^(ikt). Let aₙ(τ) be its *actual* coefficient using the Stone-normalized eᵝₙ. The ℓ² error of replacing aₙ by the two WDW terms tends to zero at τ→±∞. Indeed the squared tail for labels n>N is bounded uniformly in τ by C_K²‖f‖₁² Σₙ>N n^(-2) ≤C_K²‖f‖₁²/N; at every fixed finite site the Fourier transform of the integrable mode error tends to zero (Riemann–Lebesgue). In a window translated to n≥exp(|τ|+a)/(4p), the same tail bound is exponentially small in |τ|. This step does not throw away the oscillations at finite time.

Embed aₙ as a complex constant on each interval [Lₙ−|τ|,Lₙ₊₁−|τ|), divided by √(Lₙ₊₁−Lₙ). This is **exactly** norm preserving for every τ. The cell width is log(1+1/n) and n log(1+1/n)→1. In the future only the first WDW term survives in norm; in the past only its conjugate channel. To see this, on a fixed finite X window apply the exact cell width and uniform continuity of the smooth compact-spectral Fourier kernels; the opposite wave is translated to infinity. Equivalently these embedded exact amplitudes converge locally L² to
```
 B_future(X)=−(2π)^(-1/2)∫₀∞ A(k) f(k)e^(−ikX) dk ,
 B_past(X)  =−(2π)^(-1/2)∫₀∞ conj(A(k)) f(k)e^(ikX) dk .
```
The norm of either limit is exactly ‖f‖₂ by Plancherel and |A|=1. Local strong convergence plus equality of the full norms gives global L² convergence (test first on a large finite window). Finally approximate an arbitrary spectral f by the dense smooth core; all finite-time embeddings and both limiting transforms are isometries. Thus both **strong wave operators hold for every positive physical state**, including states with no finite first volume moment. In particular Lₙ/|τ|→1 in probability in the actual geometric lattice: translated log-volume distributions are tight. This is not global propagation of volume expectation, and does not exclude a de Sitter epoch or an infinite ⟨volume⟩ at finite φ.

In these Lₙ conventions the true past-to-future scattering multiplier, after reversing the Fourier coordinate, is
```
 S_volume = A/conj A = − [conj(cosβ+i sinβ tanh(wk))/(cosβ+i sinβ tanh(wk))]
                           · Γ(1+ik)/Γ(1−ik).
```
If Lₙ is defined instead as log(4n), multiply by p^(−2ik); this is a shift of the ray origin. The exterior matched standing-wave ratio **alone** omitted the volume/Fourier Gamma phase and used the reciprocal incoming convention. In a comparison between two choices of extension the universal Gamma phase and the origin shift cancel. Thus the earlier normalized two-bin comparison may be implemented as a *relative two-extension physical WDW-channel* comparison, but dropping the Gamma factor in an absolute physical time-delay measurement is not justified. Distinguish these analytic full-transform derivations from any smaller kernel-checked coefficient, angular or tail estimates.

## The actual incoming/outgoing log-volume dispersions on smooth packets

For f∈C_c^∞(0,∞) the compact-band coefficient estimate also holds after every fixed number j of derivatives in k, with a j-dependent constant. At either wall the analytic base raised to ik has finite one-sided logarithm, so k differentiation leaves its inverse-square-root order unchanged. At z=1 the subtracted remainder gets at most log^j|1−z| and its angular derivative at most (1+|log|1−z||)^j/|1−z|. After Fourier extraction the latter gives O_j(log^(j+1)n/n) before dividing by √n, still smaller than O(1/n) in the normalized site. Differentiated Stirling ratios have the same bound (uniform complex neighborhood and Cauchy estimates, or differentiated gamma ratios). Repeated integration by parts in the compact spectral support therefore gives
```
 |aₙ(τ)−WDWₙ(τ)| ≤ C_{j,f} / [n(1+|τ|)^j]
```
on the dense smooth class. For any finite m∈ℕ the sum of its square multiplied by (1+|Lₙ−|τ||)^(2m) tends to zero (use j>m and ∑(1+log n)^(2m)/n²<∞). The remaining WDW waveforms are Schwartz, so centered-log polynomial moments converge in the exact sampling cells: on compact intervals use uniform continuity; on their complements use the Schwartz envelope against the exact widths dₙ=log(1+1/n), with (n dₙ)^(-1)≤1/log2, and then send the cutoff to infinity. The opposite moving wave has mean argument |τ|+Lₙ and tends to zero in every such weighted norm. This is an **original log-volume moment result on smooth positive spectral packets**, not a theorem on ⟨|ν|⟩ (different, much larger weight) or on irregular packets.

For unit f in this class the sum of the actual two centered expectation limits (add the measured future and past X means, using the reflected past convention) is exactly
```
 ∫₀∞ |f(k)|² Dβ(k) dk ,
 Dβ(k) = 2 Re ψ(1+ik) − π sin(2β)/[cosh(πk)+cos(2β)],
```
where ψ is the digamma function. Derivation: the future Fourier multiplier is A and conjugate A is used before reflection in the past; the position operator in the frequency representation is −i∂ₖ. The intrinsic phase of f cancels on adding the two means and Dβ=∂ₖ arg(A/conj A). The γ-dependent displacement from using log(4n) instead of Lₙ adds −2 log p to Dβ. The first term is universal; it grows as 2 log k at large k. Thus the previously proved *extension* contribution is exponentially bounded by π/sinh(πK) on a high-pass K, but the **absolute volume time delay is not**. Actual fixed horizontal/vertical extensions have the exact same channel delay (their scattering matrices differ by a constant sign).

Let σ_fut,past denote the corresponding limiting standard deviations of the true centered log volume. Then
```
  |σ_fut−σ_past| ≤ Std_{|f|²}(Dβ).
```
Indeed after reflecting the past in the frequency representation their centered vectors are those of (−i∂ₖ±∂ₖarg A)f, so their difference is exactly (Dβ−⟨Dβ⟩)f. Apply the reverse triangle inequality of the physical Hilbert norm. No semiclassical small-spread ansatz is imposed, and no claim is made when f lacks the differentiability needed for these moments.

## A domain consequence on every compact positive-energy band (not just a tuned state)

For any nonzero f∈L²(dk) supported in some [a,b] with 0<a<b<∞, **every** positive power of the original volume has infinite expectation at **each** fixed scalar clock, for **every** β. This includes smooth packets with good log-volume moments. It neither rules out finite volume moments for general non-bandlimited preparations nor predicts that a finite detector returns an infinite reading.

Proof. Fix τ and let W(L) be the *sum of both leading WDW branches* from the coefficient asymptotic, so aₙ(τ)=W(Lₙ)/√n+O_f(1/n). W is the ordinary Fourier transform of H∈L¹∩L² supported in the two separated compact bands ±[a,b]. On positive k one branch of H is a nonzero scalar multiple of f times two nonvanishing phases; thus H≠0. W and its derivative are bounded. Suppose ∑ n^u |aₙ(τ)|²<∞ for some u>0. Pick 0<α<min(1,u). The remainder is in this weaker weighted space because ∑n^(α−2)<∞. Therefore ∑n^(α−1)|W(Lₙ)|²<∞. Between sites use |W(L)−W(Lₙ)|≤‖W'‖∞ log(1+1/n); integrating on each true cell yields ∫₀∞ exp(αL)|W(L)|²dL<∞ (the discrepancy sums like ∑n^(α−3)). This is an actual physical moment assumption, not a heuristic pointwise decay claim.

Why impossible? W(L)=∫H(ξ)e^(iξL)dξ with constants absorbed. The weighted estimate gives the one-sided Laplace transform F(z)=∫₀∞ e^(−zL)W(L)dL a holomorphic continuation to Re z>−α/2 by Cauchy–Schwarz; arbitrary numbers of derivatives are justified on interior compact subsets. For Re z>0, Fubini gives the Cauchy transform C(z)=∫H(ξ)/(z−iξ)dξ. The half-plane Re z>−α/2 with the compact vertical spectral segments deleted is connected (go around their finite ends). Hence F=C on both sides of the segments. Across the imaginary axis F has no jump, whereas C(ε+iη)−C(−ε+iη)=∫2ε H(ξ)/[ε²+(η−ξ)²]dξ→2π H(η) at Lebesgue points by the Poisson approximate identity. Thus H=0 a.e., contradiction. The argument works for ordinary L² band profiles as well as smooth ones; it does not confuse compact-band sharp edges with the physical cause. A smooth nontrivial compact-band initial state has arbitrarily many finite centered log-volume moments and **no** positive volume moment, simultaneously.
