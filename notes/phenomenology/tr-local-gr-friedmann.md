[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A fixed genuine quantum state in the GR wings: local Friedmann current and energy, not a second large-energy limit

Use the original [Assanioussi et al., arXiv:1906.05315v1, §§IV–VI](https://arxiv.org/html/1906.05315v1#S4.SS2) actual density `ρ/ρc=D/4` and Hubble `H_r=i[N,D]/(4γ√Δ)`. This is distinct from taking the large central scalar frequency K through a bounce: fix **one** normalized scalar spectral wave `f∈C_c^∞((0,∞))` first, not necessarily sharply peaked, and let t=|u|→∞ on either time branch. Observe the moving finite logarithmic-volume window `X=log(4pN)−t`, `p=1/γ`, with any real smooth compact gate χ(X). The source represents a product kinematic observable with the positive projector on its outside, so the quantities here are `Π χ D χ Π` and `Π χ H_r χ Π` on the actual state. They are not a serial multiplication of three separately physically compressed operators.

Let Ψ=Ψ_f^±(X) be the exact outgoing or incoming WDW scattering wave, including its proper Γ and β phase from [the original lattice scattering](tr-physical-volume-scattering.md). Write W=χΨ, L=e^(-X), `P_χ=∫|W|²dX`. Then in the *same* normalized physical state the probabilities and actual signed observables satisfy
```
 ⟨χ²⟩ → P_χ,
 e^(2t)⟨χ D χ⟩ → 16p² ∫ |∂X(LW)|² dX,
 e^t⟨χ H_r χ⟩  → (ip/(γ√Δ)) ∫ conj(W) L(2∂X−1)W dX
                  = −[2p/(γ√Δ)] Im∫ conj(W) ∂X(LW)dX.         (1)
```
Polarized versions hold for two smooth fixed gates and two smooth positive-band states. In particular the controlled low-density GR limit is nonnegative even though the *same* signed density admits negative physical witnesses in other preparations. With `ρc=3/(8πGγ²Δ)` and nonzero P_χ, the normalized limiting measurements obey
```
 |lim e^t ⟨χ H_r χ⟩ /P_χ|² ⩽ (8πG/3) lim e^(2t)⟨χ ρ χ⟩ /P_χ.
```
For a nonzero compact gate on a nonzero outgoing/incoming wave the inequality is strict: equality in the complex current bound requires `∂X(LW)=i c W` with one real constant on the whole line, which has no nonzero compactly supported solution. One must not replace the inequality with equality for a general spread-out quantum packet: dispersion and the measuring window both matter. No claim about an ungated divergent volume moment, all-time proper time, or a unitary equivalence of globally magnified unbounded densities is used.

## 1. Keep both high-volume Fourier species until after applying the observables

The original volume row generating function has three distinct unit-circle singularities, at z=1 and the two de Sitter walls ζ±. Its controlled Darboux expansion in tr-physical-volume-scattering.md extends by taking further terms: on a fixed compact positive k band the z=1 branch is `(1−z)^(ik−1)` times an analytic factor, and each wall has a convergent Puiseux expansion with lowest exponent −1/2. Subtract the leading and first correction at z=1, and the two singular wall powers −1/2,+1/2 (analytic powers do not contribute local tails). The remainder in each original row is `O(n^-5/2)` uniformly in k. For example the next z=1 coefficient before dividing by √n is O(n^-2), by the binomial Gamma ratio or the standard dented-circle coefficient integral; the next wall power gives O(n^-5/2) before dividing by √n. All singularities are on separated arcs with analytic continuation in cut neighborhoods, so the coefficient estimates apply to their sum; the finitely many extracted coefficients are smooth in k. Terms from the conjugate Bessel order have the conjugate ray exponents. Nothing here assumes a dispersionless packet.

After multiplying by a compact χ and integrating against f(k)exp(iku), on the window n≍e^t the actual tape decomposes as follows:
* The GR part is `n^(-1/2)` times smooth functions of X on the gate, with a smooth O(e^-t) next term; its leading factor and any fixed number of derivatives tend uniformly to W. The other WDW ray is evaluated at argument 2t+O(1) and vanishes with all derivatives. These follow by ordinary Fourier transformation of the compact smooth profiles times the calibrated Γ coefficients.
* The oscillating wall parts are `ζ_±^(-n) n^-1` and `ζ_±^(-n) n^-2` times χ and Fourier transforms of compact smooth k profiles at u. Their scalars are bounded by `b(t)=O_M((1+t)^(-M))` for each fixed M; mere powers of t should not be treated as an exponential. Thus their norm is O(e^(-t/2)b(t)). Each original D acting on a gated wall part has norm O(e^(-3t/2)b(t)), since its limiting zeroth-order symbol vanishes exactly at the respective wall carrier, first differences of its slowly varying gate/amplitudes cost O(1/n), and midpoint errors are O(n^-2).
* The remaining localized ℓ² norm is O(e^-2t), from the row remainder on O(e^t) sites. It does not need a controlled derivative, since D is bounded. In particular after the e^(2t) magnification the signed form of a wall part with itself is only O(b(t)²) and goes to zero, not exponentially large. It would not have sufficed simply to throw the walls out using leading norm convergence alone.

## 2. Compute on the true WDW lattice amplitude

For a compact smooth test v(X) set `S_t v = n^(-1/2) v(log(4pn)−t)`. Its norm tends to the ordinary L²(dX) norm by proper geometric Riemann sums. Use `H=Θβ/(12πG)=N D N` on these finite tapes. At each original shift r=0,±1,±2 its exact row there is
```
 (H S_t v)_n = √n Σ d_r(n+r/2) v(X+log(1+r/n)),
```
with d₀=(1−3γ²)/2, d_±1=γ², d_±2=−(1+γ²)/4. Hence `Σd_r=Σr d_r=0`, `Σ r² d_r=−2`. The term `−r²/(2n²)` in the logarithm cancels the first-derivative contribution from the exact r/2 midpoint, so `H S_t v = S_t(−v″)+O_ℓ²(e^-t)` for smooth compact families with bounded derivatives. Since `N⁻¹ S_t v =4p exp(−t) S_t(Lv)` exactly, this proves the norm generator approximation on such *windowed GR subsequences*:
```
 e^(2t) D S_t v − 16p² S_t[ L(−∂X²)Lv ] →0.
```
In particular D applied to the entire GR term in the row expansion is O(e^-2t) before scaling. By symmetry, its mixed forms with the wall parts consequently vanish after magnification. Mixed forms with the remainder are also negligible, using the previous true wall derivative bound when necessary. This proves the polarized version of the middle equation of (1). There is no claim that e^(2t)D acting on the *uncut, full* physical wave has the same norm limit.

The actual Hubble commutator now follows without dropping any additional waves: on the moving gate, e^-t N is multiplication by e^X/(4p). Apply the polarized density limit with this smooth factor on the left, then on the right. The resulting commutator is `4p [−∂X²,L]=4p L(2∂X−1)`. The integral is real after multiplication by i because this first-order expression is skew on compactly supported waves. The displayed normalized Friedmann bound comes from ordinary Cauchy–Schwarz applied to this current with the *same* W used in the measured energy. Mathematically the limiting energy is the natural positive s-wave radial Laplacian form in the variable exp X after unitary reweighting; (1) uses compact windows only and requires no choice of a boundary condition at zero radial size.

Stock Lean `ThiemannLocalFriedmann` e7c639459af4 verifies the actual five-band cancellation on arbitrary second jets, the sign of the volume commutator, and the current bound on every finite complex Born table. The physical scattering estimates, fixed-state magnified form limits and functional identification above are analytic, not yet full kernel statements.
