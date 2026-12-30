[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# At an actual mLQC-I bounce the geometric spread and Hubble fluctuation form a canonical pair

[Assanioussi–Dapor–Liegener–Pawłowski, arXiv:1906.05315v1, §IV.B and Fig. 6](https://arxiv.org/html/1906.05315v1#S4.SS2) compare the means and dispersions of selected wave packets with the effective double bounce. The previous [all-clock comparison](tr-uniform-scalar-clock.md) gives sharp macroscopic trajectories for all fixed spectral shapes. The statement here is about the first **quantum** scales hidden by those sharp trajectories: the actual fluctuations are not jointly a pair of classical random effective initial data.

## Observable statement

Use the original positive 4n semilattice, separated extension β, and the same normalized actual positive k-space packet of central k=KE and width √K with fixed normalized profile F(q), `q=(k−KE)/√K`. Put `g=γ²`, `A=1+g`, (u_B=±\operatorname{arsinh}(\sqrt{A}/γ)), and for either turning time define
```
 p=b'(|u_B|)=1/(2√A),   C=(1+2g)/(2γ√Δ A^(3/2)),   S=(1+2g)/A².
 Q_K=(2pN−KE)/√K,      P_K=√K H_phys,
 Z_K=4K(ρ_max−ρ_phys)/ρc=K(A⁻¹−D_phys),   ρ_max=ρc/(4A).
```
The first measurement uses the actual volume POVM, not a newly chosen self-adjoint first-moment extension; its characteristic operator is Π exp(i a Q_K) Π. H_phys and ρ_phys are the actual externally compressed commutator and density orderings; their rescaled exponentials are the functional calculi of the **compressed** operators. At (u=u_B+ξ/√K), ξ fixed, their limiting representations on the actual normalized rescaled packet are
```
 Q_K ↦ q multiplication,        P_K ↦ C P,        Z_K ↦ S P²,
 P=−i d/dq,                    profile ↦ exp(iqξ)F(q).
```
More precisely, any fixed finite word of the corresponding characteristic operators converges in its matrix elements to that word of these three indicated operators' characteristic functions. Equivalently the norm intertwiners below hold for each characteristic operator on a fixed profile. In particular:

* The actual volume fluctuation has law |F(q)|²dq, independent of ξ at this scale. Hubble and density deficit have a common asymptotic joint law: push `|Φ(s)|²ds/(2π)` through `(C(ξ−s), S(ξ−s)²)`, with the plus-sign Fourier convention of the preceding notes. Thus at the turn the density has no order-1/√K spread: its first nontrivial gap from the sharp upper edge is of order 1/K, nonnegative and generally not Gaussian, even for a Gaussian F. The positive mean coefficient when it exists in the *limiting law* is not automatically a finite-K moment-asymptotics theorem.
* The two first-order detectors do not commute on this scale. Their limiting Weyl relation has phase exp(−iabC): applying the volume phase and Hubble evolution in opposite orders leaves an order-one relative phase. For a profile with finite limiting variances the canonical limiting distributions satisfy ΔQ ΔP_H≥C/2 (the ordinary Fourier uncertainty principle). There is no assertion that the unbounded physical volume has a finite variance at two scalar times. Unlike the commuting macroscopic wall readouts, this is a genuinely quantum fluctuation limit.
* The relation between the two compatible scaled curvature/density readouts is `Z = [4γ²Δ(1+γ²)/(1+2γ²)] P_H²` in this limit. Thus the quadratic Friedmann turning-point relation holds for the *distribution of fluctuations*, not as an exact operator identity at finite K. Neither one is an implicit input to the calculation.

## 1. Identify the genuine state in the original integer tape

First take F smooth compactly supported. Set σ=−sgn(u_B), `b₀=b(|u_B|)`, `θ₀=−2σ b₀`. In the traveling component of the exact calibrated b-wave, on `Y=√K(z−|u_B|)` bounded, `u_B+σz=σY/√K` and
```
 b(z)=b₀+pY/√K+O(Y³/K^(3/2)),    b''(|u_B|)=0.
```
In particular there is **no quadratic chirp** in this Fourier chart; at a generic epoch such a term would survive. On a fixed Y cutoff the half-derivative angular transform differs by o(1) in unweighted norm from the frozen factor √(KE/p), by the signed derivative estimate in tr-uniform-scalar-clock.md. The phase differs from `σ KE(b−b₀)/p` by O_M(K^-1/2) and the rescaled envelope from `Φ(σ√K(b−b₀)/p)` by o_M(1). Exhausting the cutoffs in true norm, and reflecting to the Neumann circle, gives in original normalized ℓ²
```
 T_{K,β} F = exp(iσβ) S_K F + o(1),
 (S_K f)_n = (2p/√K)^(1/2) exp(i nθ₀) f(q_n) η(n/K),
 q_n=(2pn−KE)/√K.
```
Here T is the actual positive spectral preparation evolved to u_B. Constant common Fourier basis signs, if chosen differently, multiply the first equation by an immaterial common unit phase. One direct normalization check is to pair against S_K G, smooth compact G, in the unweighted cosine transform: the Riemann sum with mesh `2p/√K` tends to the inverse Fourier integral for G on bounded scaled angles. The prefactors from `(4/π)` in the bare energy norm and the reflected cosine basis give `(2π)^−1∫conj(Φ_G)Φ_F=⟨G,F⟩`. Equivalently Fourier sampling periodizes the rescaled profile on the full circle; its translates away from b₀ and the reflected arc decay faster than every power. Both maps have limiting norm ||F||, so this identification is strong. The cutoff η is smooth, equals one around `x₀=E/(2p)>0`, vanishes outside a slightly wider compact positive interval, and changes a Schwartz packet by a superpolynomial tail. Bringing u to u_B+ξ/√K simply changes F to exp(iqξ)F, up to a constant phase. All arithmetic signs are the same on either turn apart from θ₀ and σ.

## 2. Discarding negative gravitational modes at the *required* order

Norm convergence alone does not justify applying K times a bounded observable to the error above. Instead work on the auxiliary finite tapes S_K f and apply Duhamel to the **unitaries**, not to the unknown error in T_{K,β}F. On any bounded Schwartz family of f, every fixed integer l satisfies
```
 ||(H/K²−E²)^l S_K f|| = O(K^(−l/2)),   H=Θβ/(12πG)=N D N.
```
Indeed each finite tape is in the common core, as are all its finite-stencil iterates. With n/K=x₀+q/(2p√K), the stencil divided by K², after removing the carrier, is a finite sum of translates by r(2p/√K). Its coefficients and their envelope derivatives come from the exact n-dependent midpoint bands, smooth in n/K away from zero, with O(K^-1) or smaller corrections to the frozen value. Subtract the constant-symbol sum `x₀² d(θ₀)=E²`. Each difference on the centered finite range is O((1+|q|)/√K), and translation minus identity is O(K^-1/2) times one Schwartz derivative. These statements with every fixed weighted Schwartz seminorm, losing only finitely many seminorms, iterate. The outer cutoff and a slightly wider support handle the finitely shifted ends without approaching n=0. Sampling the resulting bounds is uniform via the lattice mesh. On H≤0 the spectral distance from E² of H/K² is at least E². Hence `||(1−Πβ)S_K f||=O_l(K^(−l/2))` for every l, uniform in β. This controls even the K-scaled density; it does not infer projection control merely from a positive frozen symbol.

## 3. Take the true finite-difference fluctuations

D=N⁻¹ H N⁻¹ has diagonal (1−3g)/2 and limiting bands d_±1=g, d_±2=−A/4, with exact off-diagonal multiplier `(2n+r)/(2√(n(n+r)))=1+O(K^-2)` uniformly on the finite positive interval under consideration. Thus the midpoint errors still vanish **after multiplying by K**, not just before rescaling. Put δ=2p/√K. On S_K f, a shift r contributes exp(irθ₀)[f+rδ f′+r²δ² f″/2+O(δ³)] sampled in q, with uniform weighted errors. At the true turn `cos θ₀=g/A`, `sin²θ₀=S`, `d(θ₀)=A⁻¹`, `d′(θ₀)=0`, `d″(θ₀)=−2A S`. The actual Hubble symbol is `−d′/(4γ√Δ)`. Hence in ℓ² norm, also for bounded Schwartz families,
```
 K(A⁻¹−D)S_K f − S_K[S (−∂q²) f] →0,
 √K H_r S_K f − S_K[C (−i∂q) f] →0.
```
The exterior compressed versions on ΠS_K follow from the previous arbitrary-power leakage estimate (take l≥3) and contractivity. The diagonal volume phase maps S_K f exactly to S_K(exp(iaq)f). This also controls its physical characteristic operator after projection; it is *not* an assertion that compressing an unbounded first-moment operator commutes with functional calculus.

For A_* equal to CP or SP², `exp(it A_*) f` is Schwartz for Schwartz f, with bounded families for t in compact intervals. Integrate the preceding generator norm errors along this limiting evolution: Duhamel gives `exp(it A_K^phys) ΠS_K f − Π S_K exp(it A_*) f →0`. Comparing endpoint maps with T_{K,β} proves the claimed strong intertwining for the original positive states. Iterate on Schwartz to obtain each finite word (bounded contractions); density extends to every fixed normalized L² F using T's uniform boundedness after the negligible positive half-line cutoff. Commuting Hubble/density exponents give the joint scalar law; shifting an envelope versus multiplying by a phase gives the stated nontrivial Weyl relation for the other pair. All errors and finite operator bounds are uniform in separated β, but this is a fixed turning-window result, not a uniform all-u fluctuation expansion.

Stock Lean 4.37.1 checks the original five-band action on general second jets in both orientations, the Hubble commutator normalization and the resulting physical coefficient ratio (ThiemannBounceFluctuation, SHA 5f3a58329877). The spectral limit, Duhamel comparison and Hilbert-space claims here are analytic; not a full Lean theorem or a full-LQG observable.
