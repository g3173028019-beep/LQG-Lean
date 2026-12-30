[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A normalized physical state has finite original mean volume at exactly one clock

**Which theory/state?** The original densitized positive 4n mLQC-I stencil, γ=1, vertical extension β=π/2. In the symmetric kinematic basis let e₁,e₂ be |ν|=4,8, put g₊=(e₁+√2 e₂)/√3 and f=Π⁺g₊/√(7/8). It is a positive-frequency state, not spectrally bandlimited. The numerator has squared norm 7/8 by the exact finite matrix in [the radial note](tr-laguerre-liouville.md). Its first absolute volume moment is finite at τ=0 but infinite for every τ≠0. Shifting the preparation transfers the unique finite clock to any chosen time. The state stays perfectly normalizable/uniformly evolved for all clocks.

## Original volume form and the finite clock
Under the unitary Laguerre map, with X=2s/γ, the geometric number N eₙ=n eₙ has form
```
 ∑ n |⟨eₙ,u⟩|²=∫₀∞ (|du/dX|²+|u|²/4) dX ,
```
on the energy completion with trace u(0)=0; dimensionless |ν|=4N. This is not the radial gravitational Hamiltonian. The Laguerre equation gives Nuₙ=−Xuₙ''+Xuₙ/4. Integration by parts proves the equality for finite tapes; for any test of finite energy with zero boundary conditions the partial Laguerre sum satisfies its energy ≤ the test energy by Cauchy–Schwarz against the test. Conversely finite ∑n|cₙ|² implies the partial sums are form-Cauchy; local convergence identifies their radial limit and its derivative. In particular finite mean implies |u(s)|≤C√s near 0, and implies u∈L²(ds) at ∞.

In this extension the negative bound orders are κ=2(j+1). For any finite geometric tape g the unnormalized projected wave at τ=0 is Ug−Σ_{j≥0}2κ b_g(κ)J_κ(s). The b_g(κ) decay exponentially times a polynomial. Near s=0 this expression is O(s), with bounded derivative, by the integer Bessel power series. At s→∞ use the exact integer-order Bessel Fourier integral: the bound-mode sum is the angular oscillatory integral of exp(i s sinθ) against the smooth periodic amplitude Σ 2κ b_g(κ)e^(−iκθ)/(2π). At its two stationary points θ=±π/2 both amplitude values are proportional to the *same* signed sum
```
  Λ(g)=Σ_{j≥0} (−1)^j κ b_g(κ).
```
If Λ(g)=0, the O(s^(−1/2)) stationary contribution vanishes and both the sum and its s-derivative are O(s^(−3/2)). For the derivative insert i sinθ; its two stationary values still vanish. Ordinary one-dimensional stationary phase with a fixed smooth amplitude gives this uniform remainder without interchanging a nonuniform large-order asymptotic. If Λ(g)≠0, the surviving cos(s−π/4)/√s term prevents square integrability in ds. Thus Λ(g)=0 is a necessary and sufficient finite-volume-*mean* criterion at τ=0 on these projected finite tapes.

Use b₂(κ)=√2(λ−κ/d)b₁(κ) and b₁(κ)=−2exp(−κℓ)/d. Evaluating the two differentiated alternating geometric sums yields Λ(e₂)/Λ(e₁)=√2(λ−2/d²). At γ=1 this is −1/√2. Therefore g₊ cancels the large-s leading term and f has finite mean. The opposite-sign g₋=(e₁−√2e₂)/√3 instead cancels the **small-k** J₀ group-averaging obstruction and not Λ; its positive projection (squared norm 5/24) has infinite mean at zero clock. The two conditions remove physically different divergences.

## Why the positive-frequency clock loses this domain immediately
Let F(k) be the normalized positive spectral amplitude of f. On the vertical extension it is real, even analytic around k=0, exponentially decaying at high k, with F(0)≠0: F₂/F₁→√2λ=1/√2 for the two *individual* projected site amplitudes. The original projection sign in f is plus. Let L=log(2/s). The radial kernel at small s equals C Re[Z(k)e^(−ikL)]+O(s²), C=±√(2/π), Z(k)=|Γ(1+ik)|/Γ(1+ik). This remainder is **uniform** in all real k≥0: in the Bessel series after factoring the leading term, |(1+ik)_m|≥m!, while the continuum normalization cancels |Γ(1+ik)| exactly. The weighted remainder is therefore bounded by O(s²)‖F‖₁.

For the actual clock multiply each positive spectral coefficient by e^(iτk). Fourier integration by parts in the two radiating terms twice (with an additional integrable derivative for the remainder) gives
```
  U(e^(iτ√Θ)f)(s) = −i C τ F(0)/L² + O_τ(L^(−3)) + O(s²).
```
Indeed the 1/L endpoint contributions cancel. In the second-order coefficient the two derivatives of Z and conj(Z) cancel, F'(0)=0, leaving only iτF(0). At high k all finitely many needed derivatives are integrable by the explicit geometric-site transform, Stirling and polynomial/sine factors. For every fixed nonzero τ the displayed coefficient is nonzero. Since L^(-2) is not O(√s), the original volume form cannot be finite. This is an unbounded-observable-domain statement for a concrete evolving state, not a loss of unitarity, a volume measurement yielding infinity with probability one, or a claim that every positive physical state has this particular time behavior. It does not invalidate the scattering and finite-window results.

## General two-clock theorem for every β (no band limitation or preparation ansatz)

**Theorem.** For the original densitized 4n mLQC-I sector and any of its self-adjoint extensions, let f≠0 be a positive-frequency physical state. There is **at most one** scalar-clock value at which **any** positive power |ν|^a, a>0, can have finite expectation. In particular two clocks with finite mean volume are impossible, even if one replaces “mean” at either clock by an arbitrarily small fixed positive power. This does not assert that such a clock exists for every state: precisely the distinction demonstrated by the explicit preparation above. [Kamiński, arXiv:1906.07554, Theorem 1 and introductory discussion](https://arxiv.org/html/1906.07554) proves the related two-clock statement for WDW and listed second-order LQC models and explicitly distinguishes the then-recent modified cosmologies. Here the finite-volume radial transform treats this specific fourth-order model. No priority claim about the entire subsequent literature, and no refutation of the earlier theorem.

**Direct mean-volume argument.** In the original radial representation any q of finite mean has |q(s)|=O(√s) near 0 and q∈L²(ds) at ∞ by the actual volume form above. Therefore B_q(ν)=∫q(s)J_ν(s) ds/s is holomorphic for Re ν>−1/2. On compact order sets the Bessel series near zero gives O(s^(Re ν)); the large-s Bessel bound is O_K(s^(−1/2)), integrable against |q(s)| ds/s by Cauchy–Schwarz. The natural *unnormalized* spectral numerator is
```
 V_q(k)=−sinβ [B_q(ik)+B_q(−ik)]/[2 cosh(wk)]
         −i cosβ [B_q(ik)−B_q(−ik)]/[2 sinh(wk)] .
```
It is holomorphic and even on |Im k|<1/2; the apparent origin singularity in the second term is removable. No conjugation of q is required (conjugate only the Bessel kernel at real energy). On the real positive axis the true Stone transform is Nβ(k)V_q(k) with the *same nonzero scalar* Nβ(k)=√[2k/sinh(πk)]/|T(k)| at both clocks. If q and its positive-frequency evolution at τ≠0 both have finite mean, cancel Nβ to get V_{qτ}(k)=e^(iτk)V_q(k) a.e. on k>0. The identity theorem extends this to the whole strip. Evenness of both sides' unmodulated numerators implies sin(τk)V_q(k)=0 on the entire strip, hence V_q=0. The positive spectral transform is injective there, contradiction.

**Fractional strengths, with only a positive moment.** Suppose at a single clock ∑ n^a |qₙ|²<∞, a>0. For each eigenvector row of the finite normalized volume basis, put
```
 Vₙ(k)=−sinβ [bₙ(ik)+bₙ(−ik)]/[2 cosh(wk)]
        −i cosβ [bₙ(ik)−bₙ(−ik)]/[2 sinh(wk)] .
```
Each is holomorphic/even in |Im k|<1/2. For any compact spectral set K in |Im k|<min(a/2,1/2), choose δ with max_K|Im k|<δ<min(a/2,1/2). Uniformly on K,
```
  |Vₙ(k)| ≤ C_K n^(−1/2+δ).
```
Indeed the same exact generating function as in [the scattering derivation](tr-physical-volume-scattering.md) now has order ν=±ik with |Re ν|<δ. The z=1 leading term supplies O(n^(−1/2+δ)). Subtract it: the remaining Fourier integrand near θ=0 and its derivative are O(|θ|^(−δ)), O(|θ|^(−δ−1)), so after separating an arc of width 1/n it contributes O(n^(−3/2+δ)) to bₙ. The two simple square-root walls still give O(n⁻¹). At k=0 use Cauchy's derivative estimate on a slightly larger order neighborhood, still of width <δ, for the divided difference [bₙ(ik)−bₙ(−ik)]/sinh(wk). This avoids any spurious endpoint regularization.

Now ∑ |qₙ| |Vₙ(k)|≤(∑ n^a|qₙ|²)^(1/2)(C²∑ n^(−1−a+2δ))^(1/2) locally uniformly. Consequently V_q=∑qₙVₙ is even holomorphic throughout the connected strip. Finite-tape truncations converge in kinematic norm, so their actual positive spectral transforms converge in L²(dk). On real compact positive k intervals those same transforms converge locally uniformly to Nβ V_q. Thus the latter indeed represents f a.e., not an artificial analytic ansatz, even though the truncations themselves need not be positive. Apply the same evenness argument on the common strip determined by the smaller of the two moment exponents and use positive-sector injectivity. This proves the theorem.

**Single-clock corollary.** A nonzero positive physical state with a finite positive volume moment at a clock has a spectral representative Nβ(k)V_q(k) nonzero on almost every positive k: its zeros inside (0,∞) can only be isolated. Thus *any* exact positive-measure spectral gap, not merely hard edges of a compact band, forbids finite positive volume moments at every clock. Positive frequency changes only phases and never closes that gap. Bounded log-volume detectors and unitary evolution are unaffected. Both proofs use analytic identities/estimates beyond the stock Lean scalar receipts; this document does not claim all complex analysis has been checked by the kernel.

### Sign, branch, normalization and exponent audit (including k=0)

The tape inner product convention is linear in the prepared complex state. Equivalently write the direct transform as the integral of the *real* generalized mode against q, so it is linear in q. For complex q the symbols B_q(−ik) and B_q(ik) are generally **not** conjugates. On the real axis write the mode as (T J_{ik}+conj(T)J_{−ik})/2 before integrating. With w=π/2, sβ=sinβ and c=cosβ, T=−sβ/cosh(wk)−ic/sinh(wk). This gives exactly the two terms of V above, including the **minus i** on the antisymmetric Bessel-order difference. Complex reflection k→−k interchanges ±ik, leaves cosh fixed, and flips both the order difference and the sinh. V is therefore even on its strip, not just invariant under conjugation on the real line. At zero its removable value is
```
 V_q(0)=−sβ B_q(0)+(c/w) B'_q(0).
```
Here B'_q is the **order** derivative, not the energy derivative; the **plus** follows from −i·i=1. For fractional moments the formula is first evaluated on each row, then on the locally uniform weighted sum. One need not suppose the order integral for a general fractional-moment q converges. The independent source algebra for exchange of the two orders, the removable jet with i²=−1, cancellation, and the reflected obstruction passed stock Lean 4.37.1: ThiemannTwoClockObstruction, SHA256 609aa0684599dcc74520ed08e57bb878b79ed89e042283e63d8e3fe041846843; only the three standard axioms are reported.

For real k>0, |T|²=(c²+sβ² tanh²(wk))/sinh²(wk) never vanishes. Thus
```
 Nβ(k)=√(2k/sinh(πk)) sinh(wk)/√(c²+sβ² tanh²(wk)) >0.
```
If c≠0 then Nβ(k)∼√(2/π)wk/|c| at 0+. If c=0 then Nβ(k)=√(2k/sinh(πk))cosh(wk)→√(2/π). In particular the positive, even *modulus* extension for nonvertical β has a |k| factor; it is not what the identity theorem analytically continues. A smooth signed choice of phases for eigenvectors is unnecessary. At two distinct clocks one divides only for **strictly positive real k**, with the same β and γ; never at k=0 or at a complex k. The clock multiplier here is exp(+iτk) with τ=√(12πG)(φ₁−φ₀). Flipping the clock convention reverses both phases and changes no conclusion. For τ≠0 they disagree already at each z=iy with y>0 in the common strip, since exp(−τy)≠exp(+τy). Accumulation in the strip gives V=0 there without assuming anything about real isolated phase zeros.

Here is the uniform row estimate with its branch and exponent margins made explicit. For p=1/γ>0 and |z|<1, P=p(1+z)/(1−z) has positive real part. Select the holomorphic root √(1+P²) positive for P>0 and select arsinh(P)=log(P+√(1+P²)) by the real value for P>0. No negative-axis continuation is used. Put D(z)=(1−z)²+p²(1+z)², √D=(1−z)√(1+P²) (in particular √D(0)>0). For ν=±ik,
```
 Σ_{n≥1} √n bₙ(ν) z^(n−1)
  = −2p (1−z)^(ν−1) (√D+p(1+z))^(−ν)/√D .
```
All powers here are the interior-disk branches fixed at z=0; √D+p(1+z) cannot vanish in the disk since its vanishing would give (1−z)²=0. At z=1, √D→2p and the other factor's base tends to 4p. The leading term is **minus** (4p)^(−ν)(1−z)^(ν−1); its (n−1)st coefficient is exactly −(4p)^(−ν)Γ(n−ν)/[Γ(1−ν)Γ(n)]. Dividing this coefficient by √n gives O(n^(−1/2−Re ν)); choosing the worse of ν=±ik gives O(n^(−1/2+|Im k|)), not O(n^(+1/2+|Im k|)) and not both signs negative. At the two distinct roots of D, different from z=1, the factor p(1+z) is nonzero and the square-root walls are integrable. Near z=1 the subtracted numerator has one extra integer power 1−z, by analyticity of its prefactor through z=1. On compact |Im k|≤η this leaves O(|θ|^(−η)) and angular derivative O(|θ|^(−η−1)); near either wall the two bounds are O(|θ−θwall|^(−1/2)) and O(|θ−θwall|^(−3/2)). Passing radially to these integrable boundary remainders, cutting angular arcs of radius 1/n and integrating by parts once off the arcs gives bounds O(n^(−3/2+η)) and O(n^(−1)) in the **normalized** row. Take 0<η<δ<min(a/2,1/2), with η strictly greater than max_K |Im k|. This leaves room to take Cauchy discs across the origin for the odd difference and absorb its first derivative uniformly with the same weaker δ exponent. sinh(wk) has no other zero in the strip and cosh(wk) has none there. The locally uniform row bound times n^(−a/2) is square summable precisely by comparison here with Σn^(−1−a+2δ); no uniformity at the edge δ=a/2 is used or implied. For two different moment powers use the minimum of the two widths.

The holomorphic-strip estimates, weighted normal convergence, spectral identification, identity theorem, Laguerre/Bessel representation and existence example above are analytic arguments, not jointly replayed in the current Lean kernel. Only the enumerated algebraic stock leaf and the earlier recorded scalar leaves are kernel-checked.
