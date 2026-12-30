[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact infrared physical tensor memory of the regular Ω-LQC massless-scalar bounce

Complement deformed-tensor-euclidean-transfer-fock.md and deformed-tensor-regular-airy-prefactor.md (ultraviolet). The actual source tensor propagation prescription is [Linsefors–Cailleteau–Barrau–Grain, arXiv:1212.2852v2](https://arxiv.org/pdf/1212.2852v2), Eqs.(9)–(15) (13 May 2013), with [Cailleteau et al., arXiv:1206.6736](https://arxiv.org/abs/1206.6736). Use the exactly integrated standard effective massless scalar homogeneous bounce, not the source's massive inflaton numerical background. For the actual full past-to-future regular canonical Cauchy continuation, derive a precise infrared logarithmic Bogoliubov coefficient and its finite difference from the equal-background metric-propagating tensor equation Ω=1. This is a genuine mode observable rather than a comparison of background minima. The pure stiff fluid asymptotes are not a realistic inflation transfer function; and the Cauchy prescription through Ω<0 is the same scoped mathematical assumption as in previous notes.

## 1. Exact zero-frequency shear in the original regular phase variables

The actual physical variables h,p=a²g obey
    h'=Ω p/a²,     p'=−a² k² h .
The standard massless scalar bounce from H²=(8πG/3)ρ(1−ρ/ρ_c), ρ a⁶=constant has
    x=t/t_B,    t_B=(24πGρ_c)^(-1/2),
    a=a_B(1+x²)^(1/6),    Ω=(x²−1)/(x²+1),
    dη=(t_B/a_B)(1+x²)^(-1/6)dx .
Use η=0 at the bounce. At exactly k=0 the canonical p is constant and
    h(η)=H+p F_Ω(η),
    F_Ω(η)=∫₀^η Ω/a² dη
           =(t_B/a_B³)[asinh x−2x/√(1+x²)] .
For metric-propagating tensor with the same a and Ω replaced by 1, F_1=(t_B/a_B³)asinh x. Their difference at the two infinite endpoints has a finite relative shear despite the individual logarithmic divergences:
    ∫_{−∞}^{∞}(Ω−1)/a² dη
       =−(2t_B/a_B³)∫_{−∞}^{∞}(1+x²)^(-3/2)dx
       =−4t_B/a_B³.
This follows exactly from the physical massless background and regular p; no singular z_T variable was integrated through Ω=0.

The asymptotic stiff-fluid tails have
    a²(η)=A |η|+O(1),       A=2a_B³/(3t_B),
with differentiated expansion to all orders needed here. Indeed η(t)=sgn(x)(t_B/a_B)[(3/2)|x|^(2/3)+c_η+O(|x|^(-4/3))], by integrating its explicit derivative and differentiating the remainders; a²=a_B²|x|^(2/3)[1+O(x^-2)]. More precisely on a tail a²=A |η|+a_*+O(|η|^-2), and Ω=1+O(|η|^-3), with the corresponding differentiated estimates. Set s=|η|. At both tails F_Ω is odd and obeys
    F_Ω(η)=sgn(η) A^-1[log s+C_Ω]+O(s^-1),
    C_Ω=log(2a_B/(3t_B))+(2/3)(log2−2).
For Ω=1 replace C_Ω by C_1=log(2a_B/(3t_B))+(2/3)log2. Logarithms of dimensionful s and the constant individually can be understood in the common chosen length unit; their sum and the final combination with log k are dimensionless. Thus C_Ω−C_1=−4/3 exactly, the relative shear expressed in the natural asymptotic normalization A.

## 2. Rigorous low-frequency matching for the true asymptotic positive-frequency modes

At each far Lorentzian tail Ω>0, use the genuine canonical variable v=z_T h, z_T=a/√Ω. This variable is used **only** there, not through Ω=0; the inner evolution remains the regular physical h,p system. At the tails z_T²=A s+O(1) with derivative estimates from §1; hence z_T''/z_T=−1/(4s²)+O(s^-3). The true tail equation
    v''+[Ω k²−z_T''/z_T]v=0
can thus be written
    d²v/ds²+[k²+1/(4s²)]v=U_k(s)v,
    |U_k(s)|≤C(1+k²)s^-3
for all sufficiently large s. The model of the leading long-range potential is the *critical-order* Bessel equation, not plane-wave h. Define proper positive-frequency Jost modes (the canonical v plane waves at infinity) by v_in∼e^(−ikη)/√(2k) as η→−∞ and v_out∼e^(−ikη)/√(2k) as η→+∞. Their reference tail solutions, respectively, are
    v_in^0(s)=(√(πs)/2)e^(iπ/4) H₀^(1)(ks),
    v_out^0(s)=(√(πs)/2)e^(−iπ/4) H₀^(2)(ks).
These phases fix the convention for the final complex β coefficient. Canonical Wronskians are preserved since z_T² h'=p, and these positive Jost modes are unit-Wronskian normalized at infinity. The metric-propagating comparison has the same tail asymptotic and uses the same phases.

We need control at low k sufficiently strong to determine the **constant** part after the leading logarithm, not merely extrapolate a fixed asymptotic series. Choose matching scale L_k=k^-1/2 in common units, kL_k→0 and L_k→∞. The exact Jost solution has a standard Volterra equation on s≥L_k using the reference Green kernel made from √s J₀(ks), √s Y₀(ks), integrated from infinity. The bounds on these Bessel functions from their exact small-/large-argument expansions give
    |G_k(s,t)|≤C w_k(s) w_k(t),
    w_k(s)=√s (1+|log(ks)|) for ks≤1,   w_k(s)=k^-1/2 for ks≥1 .
Here t≥s and the Bessel Wronskian of the sqrt-s normalized functions is constant. At s=L_k specifically the s-derivative Green kernel is bounded by C w_k(s)w_k(t)/s, using the corresponding regular small-argument derivative bounds. The weighted integral size for the Jost Volterra operator is
    ∫_(L_k)^∞ w_k(t)² |U_k(t)|dt
      ≤ C [L_k^-1 (1+|log k|)²+k] = ε_k →0 .
Thus a direct weighted contraction solves the exact tail equation and bounds |v−v^0| at s=L_k by C w_k(L_k)ε_k and the derivative error by C w_k(L_k)ε_k/L_k. Both translate into errors O((1+|log k|)ε_k) for h=v/z_T and p=z_T v'−z_T'v at matching (using signed η derivative for p). Replacing z_T by √(A s) supplies only O(L_k^-1 |log k|) corrections. The Bessel small-argument expansion errors themselves are O((kL_k)² (1+|log(kL_k)|)) in the normalized h,p expressions. All these errors tend to zero even after multiplication by any fixed power of |log k|. This establishes precise matching of the exact Jost modes to their logarithmic formulas, not an uncontrolled use of the reference tail solutions at finite distance.

For the inner interval η∈[−L_k,L_k], use the original regular h,p throughout, including both Ω zeros. The k=0 fundamental shear from η₁ to η₂ is
    T_0(η₂,η₁)=[[1, F_Ω(η₂)−F_Ω(η₁)],[0,1]],
with norm and inverse bounded by C(1+log L_k). The perturbing generator is just the lower-left entry −a²k². Its interaction-picture integrated norm relative to T_0 is bounded by
    C k² (1+log L_k)² ∫_{−L_k}^{L_k} a² dη
        ≤ C k² L_k² (1+log L_k)² →0 .
Therefore the exact inner transfer differs from T_0 by O(k² L_k² (1+log L_k)^3), using the corresponding Grönwall estimate in the interaction picture. Acting on endpoint data of size O(1+|log k|) gives errors o(1) in h,p, and still o(1) after any additional fixed log factor. The same proof is valid for Ω=1. This gives the needed quantitative overlap between the long stiff-fluid tail approximation and the exact regular quantum-bounce interior. It does not assume h itself is uniformly bounded at k→0.

## 3. Canonical logarithmic coefficient and exact finite infrared shift from the Ω band

Let c=2/π, L=log(k/2)+γ_E, C_L=(√π/(2√A))e^(iπ/4), C_R=overline(C_L), γ_E the Euler constant. By the controlled expansion above, the exact incoming h,p at η=−L_k have
    h_in=C_L [1+i c(L+log L_k)]+o(1),
    p_in=−A i c C_L +o(1),
with the errors still vanishing after any fixed log factor (the sign in p follows from s=−η on the left tail). The reference right positive-frequency exact outgoing mode similarly has
    h_out^+=(C_R)[1−i c(L+log L_k)]+o(1),
    p_out^+=−A i c C_R+o(1),
and the negative-frequency right mode is its conjugate. Their canonical symplectic determinant is the exact unit Wronskian; no approximate normalizing factor is used. The logarithmic growing constant and the p coefficients are from the exact small-argument expansion H₀^(1)(z)=1+i(2/π)(log(z/2)+γ_E)+O(z²(1+|log z|)), together with its derivative; H₀^(2) is the conjugate.

Propagate the incoming mode through the exact inner interval. The above interaction estimate and zero-mode shear yield its data at +L_k:
    h_trans=C_L [1+i c(L−log L_k−2 C_Ω)]+o(1),
    p_trans=−A i c C_L+o(1).
Indeed F_Ω(+L_k)−F_Ω(−L_k)=2 A^-1(log L_k+C_Ω)+O(L_k^-1), which when multiplied by the physical p causes the sign reversal of the log radius and the finite shift.

Write the exact global physical scattering relation as
    h_trans=α_k h_out^++β_k overline(h_out^+)
and the corresponding p relation (equivalently for v and its canonical derivative on the right tail). Since C_R/C_L=−i, let a_k=−i α_k. Solving the leading normalized data comparison gives
    a_k−β_k=1,
    a_k+β_k=1+2i c(L−C_Ω),
and thus
    β_k=(2i/π)[log(k/2)+γ_E−C_Ω]+o(1),
    α_k=i−(2/π)[log(k/2)+γ_E−C_Ω]+o(1).
These complex phases follow the explicitly fixed Jost phase conventions above; |β_k|² is independent of them. For rigor the actual 2×2 matching matrix entries have at most logarithmic growth and its determinant is the fixed canonical Wronskian. The inverse amplifies error by at most a logarithmic factor, controlled by the estimates of §2 even when solving for coefficients of size O(log k). This supplies the stated little-o(1), not just the leading logarithmic growth. The exact coefficients also obey the canonical relation |α_k|²−|β_k|²=1; the displayed leading affine-log expressions are themselves compatible with that identity. The norm and particle-number divergence in the **infrared** is only logarithmic; the continuum three-dimensional low-k integral ∫₀^ε k² |β_k|² dk is finite. This contrasts sharply with the ultraviolet divergence established previously.

For the metric-propagating comparison Ω=1 on the same exact massless scalar effective background (the local tensor wave equation of the dressed-effective treatment), repeat the derivation with C_1 in place of C_Ω. The two scattering coefficients have the same leading infrared log but a distinct finite term:
    β_k^(Ω)−β_k^(1) → (2i/π)(C_1−C_Ω)=8i/(3π) .
The precise constant is stated in the common plane-wave Jost phase convention; physical |β|² finite/log-subleading differences follow with that consistent comparison. The difference is tied to the exact physical zero-frequency shear −4t_B/a_B³, not a normalization artifact of moving a cutoff or evaluating the singular Mukhanov variable in the Euclidean interval. This supplies an actual infrared memory of the changed Ω dynamics on an otherwise identical symmetric massless background. It is a genuine asymptotic scattering observable of this specific effective perturbation prescription, not the full massive-inflation primordial spectrum the original source computed numerically.

Proof status: stock DeformedTensorInfraredMemory checks finite shear and exact two-coefficient log matching algebra; the background solution, zero-mode primitive, Bessel tail Volterra error estimates, regular inner transfer perturbation control, scattering asymptotic and infrared integrability are analytical. No heavy numerical mode propagation, full Lean build, or singular-variable evolution was used.
