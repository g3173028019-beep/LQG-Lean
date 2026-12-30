[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact hybrid LQC massless tensor zero-mode Legendre transfer and quadratic-log infrared scattering, distinct from dressed and deformed prescriptions

Compare the actual smooth tensor effective masses of hybrid and dressed LQC in G. A. Mena Marugán, A. Vicente-Becerril and J. Yébana Carrilero, [arXiv:2409.18302v1 (26 Sep 2024)](https://arxiv.org/html/2409.18302v1), published Universe 10,365 (2024), Eqs.(14),(15),(32),(33). Their full mode propagation with a massive inflaton is treated via conformal-time Pöschl–Teller and subsequent approximations and an NO-AHD initial vacuum. Here the physical background is the exact purely kinetic (massless scalar) effective bounce over the entire contracting and expanding trajectory, with asymptotic plane-wave Jost choices. In this sector the *actual hybrid zero mode* is exactly soluble in a different variable, giving a precise all-line low-frequency scattering distinction, not a new approximation to their particular inflation sequence. The preceding deformed-tensor-massless-infrared-memory.md established an exact log infrared transfer for the dressed-effective and deformed-algebra prescriptions on this same background. Hybrid has a strictly nonzero log-slope conversion and thus quadratic-log infrared squeezing. Both positive-speed smooth wave prescriptions also have regular ultraviolet scattering, unlike the deformed-algebra Cauchy continuation.

## 1. Genuine effective masses and a printed dressed-mass denominator typo

The cited source distinguishes tensor masses s_h=−(4πG/3)a²(ρ−3P) in the hybrid scheme and s_d=−a''/a in the dressed metric scheme (their Eqs.14 and 32; restore G explicitly). For a free massless scalar P=ρ and the same exact effective background
    a=a_B(1+x²)^(1/6),  x=t/t_B,
    t_B=(24πGρ_c)^(-1/2),  ρ=ρ_c/(1+x²),
the two canonical tensor mode equations are μ''+(k²+s)μ=0 with respectively
    s_h=(8πG/3)a²ρ,
    s_d=(8πG/3)a²ρ(1−4ρ/ρ_c).
This follows from the source's actual Eq.32 or direct twice-differentiation of the exact scale factor in conformal time, not its later approximate mass model. In particular the correct dressed mass in proper time is
    s_d=(8πG/3) a_B² ρ_c (x²−3)/(1+x²)^(5/3)
       =8πG a_B²ρ_c [8πGρ_c t²−1]/[1+24πGρ_c t²]^(5/3).
The arXiv v1 Eq.(33) (PDF Eq.5.20) instead prints 24πρ_c(t−t_Bounce)²−1 in the denominator, in G=1 units. The plus sign is required by their own exact Eqs.(15),(32). The printed minus would give a spurious finite-time denominator zero and the wrong bounce sign if the odd fractional power is read real. Correct mass is finite at the bounce and negative there, exactly as the text and plotted mass indicate. This is a localized printed formula sign correction; we do not assert their numerical computation or comparison conclusions used the typo. The actual source's mass formulas, not the typo, are used throughout below.

## 2. Exact zero-frequency physical hybrid solution is a degree-1/3 Legendre equation

Use physical relative tensor amplitude h=μ/a, and y=asinh x. The canonical momentum in these variables is p=a²h' (equivalently μ and μ' are related by the time-dependent symplectic matrix μ=ah, p=a μ'−a' μ). At k=0 the true hybrid mode equation in x is
    μ_xx + x/[3(1+x²)] μ_x + 1/[9(1+x²)] μ=0 .
Here the coefficient 1/9 is exact, by t_B² (8πG/3)ρ_c=1/9; the conformal time derivative d/dη=(a/t_B)d/dx has been retained. With x=sinh y and μ=a_B cosh^(1/3)y h this reduces exactly to
    h_yy + (4/9) sech² y h =0 .
This is not a Pöschl–Teller approximation to the conformal-time mass near the bounce: it is an exact k=0 equation in the explicit cosmic-time coordinate transform y. With u=tanh y it becomes
    (1−u²) h_uu−2u h_u+(4/9)h=0 .
The degree ℓ satisfies ℓ(ℓ+1)=4/9, hence ℓ=1/3 (or equivalent −4/3). The exact independent real functions on −1<u<1 are the Ferrers P_(1/3)(tanh y), Q_(1/3)(tanh y). Moreover p=(a_B³/t_B) h_y identically, because dη/dy=(t_B/a_B)cosh^(2/3)y and a²=a_B²cosh^(2/3)y. Thus these are exact canonical zero-frequency solutions, not just a redefinition of the metric mass.

Use the [DLMF §14.9](https://dlmf.nist.gov/14.9) real Ferrers reflection identities and [§14.8](https://dlmf.nist.gov/14.8) endpoint asymptotic:
    P_ℓ(−u)=c P_ℓ(u)−d Q_ℓ(u),
    Q_ℓ(−u)=−c Q_ℓ(u)−e P_ℓ(u),
    c=cos(πℓ)=1/2, d=(2/π)sin(πℓ)=√3/π,
    e=(π/2) sin(πℓ)=π√3/4,   c²+de=1.
At y→+∞,
    P_ℓ(tanh y)=1+O(e^(−2y)),
    Q_ℓ(tanh y)=y−γ_E−ψ(ℓ+1)+O(y e^(−2y)),
with differentiated estimates; γ_E is Euler's constant and ψ the digamma function. Consequently the solution normalized to a constant one with zero slope at y→−∞ is P_ℓ(−tanh y), which has nonzero future y-slope −d=−√3/π. This is an exact zero-energy conversion, absent in the metric-propagating/dressed equation where h_yy=0 at k=0.

For physical conformal-time tail s=|η|, define A_tail=2a_B³/(3t_B), λ_0=3/2, and
    C_y=λ_0 log(2a_B/(3t_B)) + log 2,
    Q0=C_y−γ_E−ψ(4/3).
The exact background's large-|t| behavior gives a²=A_tail s+O(1), and |y|=λ_0 log s+C_y+O(s^-1) in the chosen common length units. Thus any real zero-energy solution has asymptotic constants/slopes h∼A_L+B_L log s on the left, h∼A_R+B_R log s on the right. The right coefficient matrix for basis (P_ℓ(tanh y),Q_ℓ(tanh y)) is
    R=[[1,Q0],[0,λ_0]],
and the left matrix using the same basis is
    L=[[c−d Q0, −c Q0−e], [−λ_0 d, −λ_0 c]] .
Hence its exact left-to-right transfer in log-tail coordinates is
    (A_R,B_R)^T= N(A_L,B_L)^T,
    N=R L^-1 = [[m,n],[b,−m]],
    m=c−d Q0, n=(d Q0²−2c Q0−e)/λ_0, b=−λ_0 d=−3√3/(2π).
Its determinant is −1, as required by opposite tail orientation since p≈−A_tail B_L at the left and +A_tail B_R at the right. It is the nonzero coefficient b that produces the new leading infrared term.

## 3. Controlled physical low-frequency Jost matching

At both tails the actual hybrid mass s_h=1/(4s²)+O(s^-3) with differentiated bounds. Thus the same Bessel reference and Volterra estimates as in deformed-tensor-massless-infrared-memory.md apply exactly to canonical μ (not to an approximate h in the bounce). The unit-Wronskian asymptotic past/future positive-frequency Jost modes have reference √(πs)/2 e^(±iπ/4)H₀^(1,2)(k s). Choose matching s=L_k=k^-1/2, where the Hankel small-argument expansion applies but the exact tail estimate remains valid. Let
    C_L=√π/(2√A_tail) e^(iπ/4), C_R=overline(C_L),
    δ=2/π, Λ=log(k/2)+γ_E.
The incoming physical h asymptotic log coordinates are
    (A_L,B_L)=C_L (1+iδΛ, iδ)
up to errors tending to zero after multiplying by any fixed log power. To justify the strong error statement at the finite matching point, the actual tail μ equation differs from the reference inverse-square Bessel problem by O(s^-3); the Green kernel weight w(s)=√s[1+|log ks|] for ks≤1, k^-1/2 for ks≥1 yields Volterra operator size O(L_k^-1 log²k+k). Canonical h=μ/a and p=a μ'−a' μ and their first derivatives then have small matching errors times at most powers of log. Small-argument Hankel remainders at kL_k→0 are equally controlled. Extracting asymptotic log constants and slopes from the exact zero-mode Legendre basis incurs only O(L_k^-1 log powers) errors due the differentiated asymptotic of y and the Ferrers functions.

The exact inner evolution with k>0 differs from k=0 only by the canonical lower-left term −a² k². The exact zero-frequency Legendre transfer from any fixed base point to |η|≤L_k and its inverse have norm O(1+log L_k), since h basis values grow at most logarithmically and p=(a_B³/t_B)h_y stays bounded. Transfers between two arbitrary points of the interval consequently have norm at most O((1+log L_k)²). In the interaction picture relative to the base-point transfer, the generator error has integrated norm O(k² L_k² (1+log L_k)²), which tends to zero. The corresponding Grönwall estimate, transformed back and applied to logarithmic initial amplitudes, bounds the finite-k correction by O(k² L_k² times a fixed power of log L_k). This tends to zero even after all fixed log factors needed for matching the two tail coefficients. This is a controlled k→0 expansion for the actual effective pure massless equation, not use of an unbounded-time zero-mode approximation without overlap. In particular the full finite-k right log coefficients are N(A_L,B_L) to the required accuracy.

Let the exact evolved incoming positive mode be α_k times the right positive Jost mode plus β_k times its conjugate. Use Acoef=α_k C_R/C_L=−i α_k. The leading right reference mode log coordinates in normalization C_L are
    (A_R/C_L,B_R/C_L)=(Acoef+β_k+iδΛ(−Acoef+β_k), iδ(−Acoef+β_k)).
The exact matching solve has fixed nonzero canonical determinant and at most logarithmic factors in its inverse, so the established errors remain o(1). From the Legendre connection we also have
    A_R/C_L=m(1+iδΛ)+n iδ,
    B_R/C_L=b(1+iδΛ)−m iδ .
Solving these two expressions gives the infrared physical Bogoliubov coefficient
    β_k=(i/2)[δ(2 m Λ+n−b Λ²)−b/δ]+o(1) .
In particular
    β_k ∼ (3 i√3/(2π²)) (log k)² ,
    |β_k|² ∼ [27/(4π⁴)] (log k)^4 .
The phase convention is the actual common asymptotic Jost choice; |β|² is phase independent. Logarithm units are balanced by Q0 and Λ in the exact polynomial; the leading quadratic coefficient is independent of arbitrary common length-unit choice. By contrast the deformed Ω Cauchy and the dressed Ω=1 pure-massless metric sector both have β_k=(2i/π)log k+O(1), with the finite constant difference proved earlier. The hybrid leading extra logarithm arises specifically from its original positive effective mass correction near the bounce converting a constant physical-area mode to a nonzero late log slope. It would be missed by treating those tensor masses as equivalent at the level of zero-energy transfer simply because both approach the same classical stiff-fluid asymptote.

All three infrared particle-number integrals ∫₀^ε k²|β_k|² dk remain finite in continuum three-dimensional momentum measure despite their logarithmic amplitudes. This calculation concerns the specified all-massless in/out background and common Jost states, not the NO-AHD choice defined around a massive-inflaton pre-inflationary bounce. It is not a fit to or claimed contradiction of the 2024 paper's different inflationary power-spectrum comparison.

## 4. Positive-speed ultraviolet scattering versus the deformed-algebra Euclidean band

In the pure massless background both actual hybrid and dressed metric tensor equations have the smooth form μ''+[k²+s(η)]μ=0 with s,s'∈L¹(ℝ) (near the bounce smooth finite; at either tail s=O(|η|^-2), s'=O(|η|^-3)). Use usual interaction-picture plane-wave coefficients α(η),β(η) from the incoming state, satisfying first-order equations with diagonal and off-diagonal terms bounded by |s|/(2k), the off-diagonal terms carrying e^(±2ikη). Uniform Grönwall gives α,β bounded and β=O(k^-1). In the exact integrated β expression, the diagonal term is then O(k^-2). The off-diagonal integral is (a constant)/k times ∫ s(η) α(η) e^(−2ikη)dη; since s,s' integrable, α bounded and α'=O(|s|/k), one integration by parts, with zero asymptotic boundary term, gives O(k^-2) for the whole contribution. Thus both positive-speed physical schemes have |β_k|=O(k^-2) in this exact asymptotically Minkowski frequency normalization. On a spatial three-torus the high-wave-number Hilbert–Schmidt sum ∑|β_k|² converges since the shell multiplicity grows quadratically, unlike the deformed-algebra chosen Cauchy evolution across Ω<0 where it diverges exponentially. There is no claim one scheme is a proven microscopic full-theory limit over all states, merely an exact contrast among the actual published effective tensor equations in a specified background and state choice.

Proof status: stock HybridMasslessTensorLegendreIR checks finite Legendre degree, connection determinant and coefficient algebra; the exact zero-mode reduction, real Legendre connection using DLMF, controlled tail/inner small-k matching and ultraviolet oscillatory estimate are analytical. The independent published single-sign typo is a direct substitution check, not a claim invalidating the source's numerical plots. No full build or parameter-grid simulation.
