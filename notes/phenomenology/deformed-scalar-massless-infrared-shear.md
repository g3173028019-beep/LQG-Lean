[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact physical scalar infrared shear and Jost transfer on the massless Ω-LQC bounce, with the original scalar constraints at the 𝓗=0 pole

Continue deformed-scalar-constraint-regularity-across-bounce.md and deformed-tensor-massless-infrared-memory.md. Source for the actual scalar constraint system: Cailleteau–Mielczarek–Barrau–Grain [arXiv:1111.3535](https://arxiv.org/pdf/1111.3535) CQG 29,095010 (2012), original Eqs.(104),(106),(125),(128)–(130). This is the physical scalar curvature mode on the same exactly integrated massless scalar effective bounce as the previous tensor calculation, using the original regular longitudinal constraint continuation derived previously. Its canonical MS factor z has a simple odd pole at the bounce, so the tensor zero-mode comparison cannot blindly use its singular MS oscillator or a divergent curvature momentum there. We construct a regular momentum shift that agrees with the actual metric/matter scalar continuation, and prove the true low-frequency Jost transfer through the entire bounce. The exact finite infrared difference between scalar and tensor squeezing follows from their different zero-mode shear, even though their leading UV signature-change action is identical. All statements use the pure massless background and explicit Jost choices, not a massive-inflaton observational power spectrum.

## 1. Exact zero scalar-curvature mode and the massless bounce pole

Let x=t/t_B, t_B=(24πGρ_c)^(-1/2) and standard effective a=a_B(1+x²)^(1/6), ρ=ρ_c/(1+x²), Ω=(x²−1)/(1+x²). Choose background scalar momentum p_φ=a²u>0 with u=φ̄' and conformal time η=0 at bounce. Its conformal Hubble factor 𝓗=a'/a is odd with simple zero, u even nonzero. In the original anomaly-free scalar model the curvature ℛ=v/z with z=a u/𝓗 obeys away from 𝓗=0 the original MS-divided equation and canonical system
    ℛ'=P/z²,      P'=−Ω k² z² ℛ .
The preceding physical reduction from the original longitudinal constraints gives
    Ψ'=−𝓗 Ψ+4πGΩ u δ,   δ'=(u−k²/(4πG u))Ψ−3𝓗 δ,
    ℛ=Ψ+𝓗 δ/u,    ℛ'=−𝓗 k² Ψ/(4πG u²),
    P=−a² k² Ψ/(4πG 𝓗).
Here δ is the longitudinal physical scalar fluctuation. This system makes ℛ finite through the bounce and uniquely fixes its cubic coefficient by the regular δ variable. It also gives an invariant canonical chart even though P is singular for generic nonzero k.

From the explicit massless solution `dot φ̄=√(2ρ_c)/(1+x²)^(1/2)`, H=t/[3(t_B²+t²)], the physical z has signed value z=a(dot φ̄/H), so
    z²=(3/(4πG)) a_B² (1+x²)^(4/3)/x² .
In particular z has sign of x. The scalar zero-mode canonical shear is exactly
    F_s(η)=∫₀^η z^-2 dη
      =(4πG/3)(t_B/a_B³)[asinh x−x/√(1+x²)] .
The integrand is smooth at the bounce (vanishes quadratically in η), and F_s is odd. The scalar zero-mode physical amplitudes are ℛ=H_0+P F_s, with canonical P constant; this is the k→0 comparison system for nonzero physical Fourier modes (not a claim that an independent homogeneous k=0 fluctuation has the same gauge counting as k>0). The tensor deformed-algebra zero mode has the different primitive (t_B/a_B³)[asinh x−2x/√(1+x²)].

On a far stiff-fluid tail s=|η|, a²=A_T s+O(1), A_T=2a_B³/(3t_B), as shown in the previous tensor IR proof. The signed z has magnitude √(A_s s)[1+O(s^-1)], where A_s=(3/(4πG)) A_T. The differentiated expansions follow from the actual analytic background expressions. The exact scalar primitive satisfies
    F_s(η) = sgn(η) A_s^-1[log s+C_s]+O(s^-1),
    C_s=log(2a_B/(3t_B))+(2/3)(log2−1) .
Thus the scalar shear constant exceeds the tensor deformed value C_T by 2/3. These logarithmic constants are understood in a common length unit; final combinations with log k are dimensionless.

## 2. Smooth canonical momentum shift that agrees with actual physical matching

Let C_z=lim_(η→0) η z, positive for our field orientation, and write z=C_z/η+O(η). By even massless symmetry, z²=C_z²/η²+b_z+O(η²). Ω(0)=−1 and Ω+1=O(η²). For generic k>0, the original regular Ψ,δ system determines
    ℛ(0)=Ψ_B,  ℛ'(0)=0, ℛ''(0)=−k² Ψ_B,
    ℛ'''(0)=8πG k² u_B δ_B .
Thus P=z²ℛ' has a simple pole −k² C_z² ℛ(0)/η. It is a canonical-coordinate singularity, not an actual matter or metric blow-up in the physical constraint variables.

Choose any smooth even cutoff χ(η) equal to one in a fixed neighborhood of bounce, zero outside a somewhat larger compact region. Set f_k(η)=k² C_z² χ(η)/η away from zero, and make the canonical momentum shift
    Π=P+f_k ℛ .
At each regular η this is a canonical shear; its smooth extension at zero is well-defined on the original physical solutions. The exact transformed system is
    ℛ'=−f_k z^-2 ℛ+z^-2 Π,
    Π'=[−Ω k² z²+f_k'−f_k² z^-2]ℛ+ f_k z^-2 Π .
The trace is zero. In a neighborhood of the bounce f_k' has pole −k² C_z²/η² exactly cancelling the pole of −Ω k² z². All other coefficients are regular there: z^-2=O(η²), f_k z^-2=O(k² η), f_k² z^-2=O(k⁴), and the remaining curvature terms are smooth even functions. The explicit z and Ω parity rules ensure no residual 1/η term. Away from zero the functions are ordinary smooth and the cutoff makes Π=P on both distant tails, so the shift does not redefine the endpoint canonical frequency conventions. The Ω=0 surfaces are also regular in this pair because z has no zero or pole there. Hence this is a smooth canonical two-dimensional system for every finite k, reducing at k=0 to the exact zero-mode shear above.

It is crucial that the continuation in this chart agrees with the actual physical constraint evolution rather than imposing an arbitrary finite value on a divergent P. At η=0, Taylor expansion gives
    Π_B = (C_z²/2) ℛ'''(0)=4πG C_z² k² u_B δ_B.
The background identity 𝓗'_B=4πG u_B² gives C_z=a_B/(4πG u_B), thus
    Π_B= a_B² k² δ_B/(4πG u_B).
This is finite and, for k>0, invertibly paired with ℛ_B=Ψ_B. The determinant of their map matches the physical original canonical two-form derived in deformed-scalar-constraint-regularity-across-bounce.md. Therefore continuity of Π at the bounce is exactly continuity of the original regular δ physical field in addition to Ψ. It fixes the cubic ℛ coefficient and is not an arbitrary matching condition on a singular MS variable. Changing χ changes a regular time-local canonical shear away from zero, with identity at the asymptotic endpoints; it does not change the transfer.

## 3. Controlled low-frequency Jost matching with a pole-free inner interaction

On either far tail Ω>0 and z≠0, use the original canonical v=zℛ and its Wronskian. Its equation is v''+[Ω k²−z''/z]v=0. As above z²=A_s s+O(1) with differentiated estimates, z''/z=−1/(4s²)+O(s^-3) and Ω=1+O(s^-3). Thus the same Bessel H₀ tail and small-k Volterra control as in the tensor IR note applies. In particular, at L_k=k^-1/2, the errors in ℛ and P relative to the corresponding asymptotic Bessel-mode expressions decay faster than any fixed inverse power of log k: the reference Green kernel bound with weight w(s)=√s(1+|log ks|) for ks≤1, k^-1/2 for ks≥1 gives weighted integral O(L_k^-1 log²k+k), and its small-argument derivative counterpart controls P=z v′−z′v. No singular v variable is used in the inner region.

Use the smooth (ℛ,Π) system across [−L_k,L_k]. At k=0 the fundamental shear
    T_0(η₂,η₁)=[[1,F_s(η₂)−F_s(η₁)],[0,1]]
and its inverse have norm O(1+log L_k). The perturbation of the coefficient matrix from k=0 is smooth order k² in a fixed compact bounce neighborhood (the canonical pole cancellation just proved), plus globally O(k²(1+|η|)) on the tails where f_k=0 and z²=O(1+|η|). The f_k² term has order k⁴ with bounded compact coefficient. Consequently the integrated interaction-picture norm is O(k² L_k² (1+log L_k)²)→0, with corresponding Grönwall control of the full finite-k inner transfer; after any few further fixed log factors needed for matching it still vanishes. This is a genuine uniform overlap argument despite the singular standard P chart at bounce. The exact scalar Jost coefficients can thus be matched to their zero-mode log tails with errors o(1) in the final coefficients, by the same two-dimensional log matching algebra as for the tensor.

There is one physical phase-convention detail: z is negative in the remote contracting tail and positive in the expanding tail. To compare common curvature-amplitude orientations with the positive-a tensor normalization, choose the past positive-frequency MS mode with an overall minus phase (−e^(−ikη)/√(2k) at η→−∞), and the future positive-frequency mode with the usual plus phase. This preserves the physical Wronskian. With this alignment the curvature ℛ tail amplitudes have the same C_L,C_R phase relation as the tensor, now with A_s replacing A_T. If one chooses the conventional unflipped MS phase at both endpoints, the following α,β both simply acquire an overall minus sign; all occupation numbers and the modulus comparisons are unchanged.

In the aligned convention define c=2/π, L=log(k/2)+γ_E, C_L=√π/(2√A_s) e^(iπ/4), C_R=overline(C_L). The incoming tail at −L_k has ℛ=C_L[1+ic(L+log L_k)]+o(1), P=−A_s ic C_L+o(1), and right positive mode has ℛ=C_R[1−ic(L+log L_k)]+o(1), P=−A_s ic C_R+o(1). Through the exact regular physical inner transfer:
    ℛ_trans(+L_k)=C_L[1+ic(L−log L_k−2C_s)]+o(1),
    P_trans(+L_k)=−A_s ic C_L+o(1).
The endpoint errors are smaller than any necessary inverse log factor as shown above; normalized template determinants are the fixed canonical Wronskian. Solving the physical positive/negative Jost matching yields exactly
    β_k^(scalar)=(2i/π)[log(k/2)+γ_E−C_s]+o(1),
    α_k^(scalar)=i−(2/π)[log(k/2)+γ_E−C_s]+o(1)
in the stated aligned phase convention. This is controlled scattering for the actual massless Ω scalar constraints, not an inferred equality with the tensor mode at the bounce pole.

## 4. A physical scalar/tensor infrared difference despite identical UV exponent

The original deformed-algebra tensor on this same background and matching convention has β_k^(tensor)=(2i/π)[log(k/2)+γ_E−C_T]+o(1), so
    β_k^(scalar)−β_k^(tensor)→−4i/(3π)
after the explicit common physical-amplitude phase alignment. More invariantly, using the modulus squared removes any arbitrary endpoint phase choices:
    |β_k^(scalar)|²−|β_k^(tensor)|²
         = (16/(3π²)) |log k|+o(|log k|)   as k→0⁺ .
Indeed C_s−C_T=2/3 and 
    (L−C_s)²−(L−C_T)²=−(4/3)(L−C_T)+4/9 .
The o(1) error in each β yields at most o(|log k|) in this comparison. Both individual infrared number integrals are finite in three momentum dimensions, as before, and both have the same positive leading deformed-algebra Euclidean UV action S from the regular physical mode-transfer theorem. This is a concrete scalar/tensor scattering distinction in the same exact background, tied to the physical differing z and tensor canonical shears. It is not a prediction of the inflationary tensor-to-scalar primordial ratio, which requires the actual inflation potential, initial state and later evolution, nor an obligation physically to use the chosen Euclidean Cauchy transfer.

Proof status: stock DeformedScalarInfraredShear checks finite canonical momentum-shift/trace algebra and exact relative log constants. The scalar primitive, physical continuation equivalence, smooth pole cancellation, tail Bessel and exact inner interaction estimates, Jost coefficient and invariant scalar/tensor comparison are analytical. No full build or singular mode numerical integration was needed.
