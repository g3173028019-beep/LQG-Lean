[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The literal signed density at the de Sitter edge has a critical Hardy limit

In the original [Assanioussi–Dapor–Liegener–Pawłowski mLQC-I model](https://arxiv.org/pdf/1906.05315v1#page=16), fix γ>0, any separated extension β. Let F∈C_c^∞((0,∞)), ‖F‖=1. Use the actual broad *positive* spectral packet f_K(k)=K^(−1/2)F(k/K) and resolve scalar time u=√(12πG)(φ−φ_wall)=τ/K, τ fixed. With the paper's literal full signed middle Θβ, external physical projection and original inverse volumes, one has
```
 lim K² ⟨ρ/ρc⟩_(f_K,τ/K) =
      γ²/(1+γ²)²  ∫₀∞ |(∂q−1/(2q))(e^(iτq) F(q))|² dq.      (1)
```
In other words the resolved edge density form is the **critical nonnegative Hardy form** −∂²_q−1/(4q²), not simply a positive classical density substituted for the signed operator. All β dependence cancels only after the two glancing sheets and their imaginary off-diagonal term are included. The right side is strictly positive for a nonzero compactly supported profile at any fixed τ; it is a parabola in τ, with universal quadratic coefficient γ²/(1+γ²)² for a unit packet and a possible linear term for an asymmetric spectral phase. The original signed density *does* have negative expectation on the previously exhibited finite-scale states. This result neither removes those states nor infers an all-states operator bound from the limit. It concerns a different scale from the narrow-band K^(3/2) volume crossover.

## Genuine volume bands, exact resolution and glancing blow-up

Use the established [actual normalized Bβ(k,b)](tr-two-bounce-wall-law.md) on b∈I=(π/2,π), with (4/π)∫conj(B)|D_b|B db the physical tape norm, and D=4ρ/ρc. Write d(b)=sin²(2b)−γ²(1−cos(2b))². Apart from subtracting the angular mean, its bare quadratic form is
```
             (4/π) Re∫ conj(d B) |D_b| B db .
```
Indeed in the normalized original tape this gives the full midpoint band (n+m)d_(m−n)/(2√(nm)), plus the cosine reflection (n+m)d_(m+n)/(2√(nm)). The latter is nonzero only at n=m=1 since d has bandwidth two; subtract that single correction. The mean correction is proportional to bar B times the first two cosine coefficients of B. For the edge packets these finitely many amplitudes are O(K⁻²), so all such corrections are O(K⁻⁴) in the quadratic form.

Set c=cosβ, s=sinβ, ε=γ/[2(1+γ²)K²], Y=(b−b*)/ε, G(q)=F(q)/√(2q) (replace F by e^(iτq)F for the chosen clock). The *bare* rescaled source wave has the two profiles
```
 W(Y)   =∫ G(q)[c cos(q√Y)−s sin(q√Y)] dq,     Y>0,
 W(−Y) = c∫ G(q)e^(−q√Y) dq,                    Y>0 .          (2)
```
These are not guessed boundary conditions: use the exact charts b_in=π/2+atan(γ sin x), b_out=π/2+atan(γ cosh z). Both b*−b_in and b_out−b* start with γ/[2(1+γ²)] times the square of the chart defect v=π/2−x or z. Hyperbolic t=tanh(πk/2) and the normalized extension factor have exponentially small corrections on k=K supp F. The two profiles match at Y=0 but their half-power derivatives need not. The source d=4 b_out′(z)² has slope d′*=8γ/(1+γ²). The scaled physical expectation thus reduces to
```
 lim K² ⟨D⟩ = [16γ²/(π(1+γ²)²)] Re⟨Y W, |D_Y| W⟩_L²(R).       (3)
```

Here are details justifying the rescaling despite the original nonlocal half derivative. Cut off smoothly to a fixed small angular neighborhood of b*. In the rescaled chart the two squared coordinates are Y times positive smooth factors of εY tending to one. The outer Fourier transforms of G are Schwartz, the inner Laplace profile and its fixed derivatives decay exponentially in √|Y|. After the cutoff the actual rescaled profile and (d/ε) times it converge in H^(1/2)(R) to W and d′* YW respectively. For example they converge in W^(1,p) for any 1<p<2, by the bounds C_m(1+√|Y|)^(−m)(1+|Y|^(−1/2)) on first derivatives and matching values at zero. In one dimension W^(1,p) together with these integrable tails embeds into H^(1/2): the translation difference obeys ‖Δ_h f‖₂²≤C |h|^(3−2/p)‖f‖²_(W^(1,p)), and 3−2/p>1. The rapidly small normalization remainders have the same constants after differentiating the compact q amplitude; the numerator of the inner cosh also has an exponentially small second exponential here. On this interior patch, the local periodic/Neumann half-derivative quadratic form has the same singular kernel as the real-line half derivative. The other reflected images and the difference from the real kernel are smooth or bounded diagonal terms, pairing B with dB by O(ε²); zero extension to the real line gives the same leading coefficient. This can equally be checked in the bilinear difference-quotient identity for |D|.

The removed inner tail is exponentially small in all fixed smooth norms, including the even endpoint. The outer tail away from the GR endpoint is Schwartz-small in K; near b=π ordinary derivatives in b cannot be bounded that way. Use z there: the Jacobian is comparable to e^(−z), and the same-side kernel db db′/|b−b′|² is bounded by C dz dz′/sinh²((z−z′)/2); the reflected cross-endpoint kernel by C dz dz′/cosh²((z−z′)/2). Fourier envelopes of compact smooth spectra on z≥z₀>0 have all fixed derivatives ≤C_L K^(−L)(1+z)^(−L), by integrations in q. The H^(1/2) norm of this far piece, and of its product with d, is consequently O_L(K^(−L)); use one derivative for the near-diagonal difference and the decaying kernels off it. This proves (3) and the claimed small original low Fourier amplitudes without assuming a finite uncompactified volume moment.

## A sign-sensitive Mellin transform

Let Mψ(t)=(2π)^(−1/2)∫₀∞ Y^(−1/2−it) ψ(Y) dY on each half-line. In this representation A={Y,|D_Y|}/2 has the matrix (C=cosh(πt), S=sinh(πt))
```
                 t/C · [ S     i ]
                       [−i    −S ] .                         (4)
```
Derive it on generalized powers Y_+^a with a=−1/2+it. On the positive side |D|Y_+^a=a cot(πa)Y^(a−1); on the negative side it is −a/sin(πa) times |Y|^(a−1). For 0<Re a<1 these follow by writing |D| as the Hilbert transform of ∂Y and evaluating the beta integrals, then continuing the homogeneous distributions (no exceptional integer exponent is used). Symmetrization in Y shifts a by one; reflection reverses the diagonal and fixes the two opposite imaginary off-diagonal signs. Equivalently the cross kernel from the negative sheet is −(x−y)/(2π(x+y)²) for x,y>0, giving i t/C directly. This calculates the dilation multiplier on compact tests off the origin, by Mellin transformation or by convolution in log coordinates. It extends to the needed W since W is in the L² domain of the dilation generator (Y∂Y W∈L²), with rapid tails. For identification with the specific quadratic pairing, cutting W out on |Y|<η costs o(1): its L² norm there is O(√η), YW∈H¹, the homogeneous H^(1/2) norm of the cut-out W stays bounded by scaling, and that of its product with Y is O(η). Thus the Mellin form equals the right side of (3).

The transform of (2), including its signs, is
```
 (MW_+(t), MW_−(t)) = R(t)(−s C+i c S, c),
 R(t) = 2Γ(1−2it)/√(2π) · ∫₀∞ G(q) q^(−1+2it) dq .
```
Substitute Y=v². The complex sine/cosine integrals can be Abel damped in v before exchanging q and the final limit; q stays in compact positive support. The norm of this vector is C²|R|². Its expectation of (4), **including** both off-diagonal terms, is t S C |R(t)|², independent of β. Omitting the inner mode or treating the off-diagonal term as real gives the wrong answer. By |Γ(1−2it)|²=πt/(S C) the full line form becomes 2∫ t²|∫G(q)q^(−1+2it)dq|² dt. Fourier Plancherel in r=log q yields
```
 Re⟨YW,|D|W⟩ = (π/2)∫ |∂r G(e^r)|² dr
              = (π/4)∫ |F′(q)−F(q)/(2q)|² dq .
```
Inserting this into (3), restoring the factor 4 between D and ρ/ρc, proves (1). Integration by parts on the compact q support equivalently gives ∫(|F′|²−|F|²/(4q²))dq. Formula (1) is a **quadratic-form expectation limit on the specified original packets** (mixed matrix elements follow by polarization), not a proof of strong-resolvent convergence, a selected self-adjoint extension of the limiting Hardy operator at q=0, or a classification of all small negative eigenvalues.

Native 4.37.1 ThiemannWallHardyDensity f00b7b2f55de checks the full signed Mellin compression, squared two-sheet matrix, original wall slope normalization, complex packet clock shift and critical Hardy boundary derivative. The original-wave scaling and integral transforms are analytic.
