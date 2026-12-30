[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact time-slice POVM moments and a certified unbounded form ground bracket

γ=1, β=π/2, |ν|=4n. This calculation improves the earlier bounds in [the dense volume form construction](tr-physical-volume-forms.md). Denote the positive projector by Π. The physical POVM and the spectral measure of its *first-moment* form operator A₁ are different. The former has the volume values 4,8,…; the lowest eigenvalue of the latter is the sharp infimum of the full mean over states.

## Exact positive preparation ψ+
For the actual ψ+ define C(z)=Σ√n⟨eₙ,Πg+⟩ z^(n−1), before final normalization P=7/8. With t(z)=√(1+z²), the [exact all-site projector](tr-two-site-power-tails.md) gives
```
 C(z)=[A(z)−B(z)t(z)]/(4√3 z³),
 A=4+2z+2z³+4z⁴,          B=4+2z−2z²−4z³.
```
The apparent pole at zero cancels. The first n moment is the Hardy boundary norm ‖C‖². On |z|=1, |t|²=2|cos θ| has Fourier coefficient 4/π at zero, 4/(3π) at ±2 and zero at every odd index. Thus ‖A‖²=40, ⟨A,Bt⟩=8, and ‖Bt‖²=352/(3π). In the second n moment use ‖C‖²+Re⟨C,zC′⟩, quadratic in the **amplitude**. Equivalently 48 times the unnormalized second moment is
```
 Re⟨A−Bt,z(A−Bt)′⟩−2‖A−Bt‖².
```
The derivative pairings are ⟨A,zA′⟩=80, ⟨A,z(Bt)′⟩=⟨Bt,zA′⟩=−38. For J=Re⟨Bt,z(Bt)′⟩ the part from differentiating B is 176/π; the part from differentiating t is 176/(3π), since Re(conj(t)z²/t)=|cos θ| away from the two wall points. Hence J=704/(3π). The Abel limits of the products are integrable: C stays bounded at the walls, while C′ grows at most as the inverse square root of angular distance; the independently proved n⁻⁴ probability tail already gives the finite second moment. Combining terms yields the unnormalized second n moment 9/4. After dividing by P and restoring 4n,
```
 ⟨|ν|⟩ = 16/7+704/(63π) ≈ 5.8427009504,
 ⟨|ν|²⟩ = 288/7,       Var(|ν|)=288/7−[16/7+704/(63π)]²≈7.0057027474 .
```
These are exact **POVM** moments on ψ+ at the preparation clock. They do not identify its variance with the operator variance of A₁. A finite variance is compatible with the divergent cubic and with divergence of every positive volume moment at later clocks.

## The finite-volume spectral compression, without finite-tower truncation
Summing the true even negative orders 2j, j≥1, in both Laguerre rows gives the bivariate generating kernel
```
 K₋(z,y)=Σ√(nm)⟨eₙ,Π⁻eₘ⟩ z^(n−1)y^(m−1)
        =(1−z)(1−y)/[t_z t_y ((1+z)t_y+(1+y)t_z)²],
 K₊(z,y)=1/(1−zy)²−K₋(z,y).
```
Indeed the raw sum reduces to Σ_{j≥1}j (E_z E_y)^(2j) and u/(1−u)²=1/[4sinh²(v_z+v_y)] for u=e^(−2v_z−2v_y), v_z=arsinh[(1+z)/(1−z)]. The identity sinh(v_z+v_y)=sinh(v_z)cosh(v_y)+cosh(v_z)sinh(v_y) gives the displayed rational square-root kernel. Thus its finite jet coefficients are exact rationals. At z=y=0 the negative coefficient is 1/4, as independently obtained from the whole bound spectrum. Only finitely many coefficients are needed at any finite clipping cutoff.

For a lower bound, clip the observable n from above at L+1 on the entire infinite space. Its compressed bottom equals L+1−λmax(sqrt(D) Q_L sqrt(D)), with D_j=L+1−j for 1≤j≤L and Q_L the true compressed positive projector (the additional infinite-dimensional orthogonal complement has value L+1). If h is a candidate lower bound in **|ν| units**, it is enough to prove positive definiteness of the fully rational L×L matrix
```
 (L+1−h/4) diag(j/(L+1−j)) − [√(ij) Q_{ij}].
```
This is a congruence by positive diagonal factors; clipping never overestimates the actual unbounded mean. The reproducible, dependency-free [finite certificate] (archive reference: tr_volume_ground.py) expands K₋ by a coefficient recurrence and checks positive rational LDL pivots, without floating-point eigenvalues. For L=12, h=11/2 the smallest pivot is ~0.0957792208 and all twelve are strictly positive. Run the short exact calculation with
```
 python notes/phenomenology/tr_volume_ground.py --sites 12 --lower 11/2
```
The decimal is just a display of the exact rational positivity test. This gives λ₁(A₁)>11/2, not the eigenvalue of a truncated approximation erroneously used as a lower bound.

## A true three-site variational upper bound with the complete infinite tail
Use raw g_A=e₁+√2 e₂, g_B=3e₁+2√3 e₃. Since both satisfy the right-wall cancellation, Πg_A, Πg_B belong to the actual mean form domain. For g=Σ√i c_i e_i the raw negative amplitude generator is Σ c_i [y^(i−1)]K₋(z,y). If H=1+z+t(z), the two positive generators are therefore
```
 C_A=1+2z+2(1−z)/H³,
 C_B=3+6z²−6(1−z)/H³−6(1−z)t/H⁴ .
```
For example [y²] of the denominator inverse and (1−y)/t_y gives (3u²+3u−3/2), u=t/H, relative to its y⁰ coefficient; 3[y⁰]+2[y²] cancels the u⁰ piece. Rationalizing H via 1/H=(1+z−t)/(2z) yields the following polynomial pairs 16 z⁴C_i=A_i+B_i t, useful for independent Parseval:
```
 A_A=16z⁵+8z⁴+8z²+16z,   B_A=16z⁴+8z³−8z²−16z,
 A_B=48z⁶+24z⁴+24z²+48,   B_B=48z⁵−48 .
```
The finite-source physical Gram G_{ij}=⟨g_i,Πg_j⟩ and (unscaled in n) full moment E_{ij}=⟨C_i,C_j⟩ are then
```
        [21/8  39/8 ]             [3/2+22/(3π)   6+28/(5π)]
  G =   [39/8  45/4 ],      E =   [6+28/(5π)       72/π   ] .
```
For E use the Fourier coefficients of 2|cosθ|: 4(−1)^j/[π(1−4j²)] at ±2j, zero at odd frequencies; cross terms against t require only its finite Taylor jet because the A_i are polynomials. No geometric tail is cut in this energy. Taking v=(1,−1/8), one finds vᵀGv=405/256 and vᵀEv=847/(120π); restoring |ν|=4n in the Rayleigh quotient gives the conservative bracket
```
                 5.5 < λ₁(A₁) ≤ 108416/(6075π) ≈ 5.68063944 .
```
This lower and upper calculation uses true moving-sector probabilities, not |ν| eigenvectors of the original kinematic theory. All scalar clocks are unitarily conjugate, so the ground bracket is independent of the time chosen for the spectral operator. The variational trial is evaluated only on its finite clock domain.

Analytic proof (completeness, Hardy norm, variational comparison) and independent exact rational finite certificate above; these are not a full Lean proof of the spectrum.

The stock kernel now separately checks all finite Fourier coefficient contractions, both complete trial-energy coefficient matrices (rational and 1/π pieces), the trial norm and rational Rayleigh coefficient: ThiemannVolumeSpectrumMoments, source SHA256 a4548dbf9a1beba563b1689b5ba9b3a1b12cb58059d31f82501d88e60d4727cd. The positive 12-site lower test is an exact Python rational certificate, not reported as a Lean certificate here.

## A strictly positive, quantified gap between the two notions of variance
The distinction above is not just terminology. For the same physical unit ψ+ let V be multiplication by 4n in the kinematic tape. The true POVM second moment 288/7 is finite, so Vψ+∈ℓ². On this vector the positive first-form operator acts as A₁ψ+=ΠVψ+ (as a physical vector); this follows directly by pairing the closed form with any vector in its domain. By Pythagoras,
```
 Var_POVM(|ν|;ψ+)−Var_spectral(A₁;ψ+)=‖Π⁻Vψ+‖².
```
A single true discarded-sector vector suffices to bound the right-hand side from below. Choose u=Π⁻e₁, so ‖u‖²=1/4 by the original spectral calibration. For g_A as above, C_u from the exact bivariate generator at y=0 and its rationalization are
```
 C_u=(1−z)/(t H²)=[U(z)+V₀(z)/t(z)]/(2 z²),
 U=−1+z²,  V₀=1−z³.
```
Then ⟨u,N Πg_A⟩=⟨C_u,C_A⟩ as an absolutely convergent coefficient pairing (N denotes bare n here). Though C_u alone need **not** have finite H² norm, this pairing exists: its coefficients are O(n^−1/2), those of C_A are O(n^−3/2). Equivalently take Abel limits of the boundary integrand dominated at the walls by inverse-square-root singularities times a bounded factor. In the notation 16z⁴C_A=a_A+b_A t from above, the four terms in 32⟨C_u,C_A⟩ are
```
 ⟨z²U,a_A⟩=0,  ⟨z²U,b_A t⟩=20,  ⟨z²V₀/t,a_A⟩=−12,
 ⟨z²V₀/t,b_A t⟩=−160/(3π).
```
For the last term t/conj(t)=z sgn(cosθ) on the boundary. The constant Fourier average of (z^(−1)−z^(−4))b_A(z)sgn(cosθ) uses only the harmonics ±1,±3 of sgn(cosθ), whose complex coefficients are respectively 2/π and −2/(3π). Thus the physical discarded-sector overlap is not zero. Cauchy–Schwarz, ψ+=Πg_A/√(21/8), and V=4N give the explicit noise floor
```
 Var_POVM(|ν|;ψ+)−Var_spectral(A₁;ψ+)
   ≥ (512/21)(1/4−5/(3π))² ≈ 1.91852480 .
```
Thus the same state's geometric POVM variance ≈7.00570 cannot equal its A₁ spectral variance (the latter is ≤5.08718). This is not an assertion that A₁ ceases to be a well-defined self-adjoint representation of the **first** moment. No choice of postmeasurement instrument is involved.
The intrinsic-noise witness's four Laurent/Fourier coefficient contractions and both absolute normalization factors now have an independent pinned stock receipt: ThiemannIntrinsicVolumeNoise 76cd95626189ab734e069f2daa934170d1e7be30cfeffe50f37cdcec5fedbc98.
