[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original Bianchi II: actual positive wall packets, asymptotic scattering, and joint polymer schedule

Use the exact limiting curvature wall obtained from the original Ashtekar–Wilson-Ewing Bianchi II quantum Hamiltonian (arXiv:0910.1278v1, https://arxiv.org/pdf/0910.1278), as derived in awe-bianchi-ii-quantum-wall.md. We prove genuine normalized scalar-clock incoming and reflected packet limits and realize both on the same sequence of actual original finite-volume polymer evolutions. This result is weaker than a uniform scattering theorem for the uncompressed full polymer operator, but stronger than a formal reflection coefficient of a single generalized eigenfunction.

## 1. Spectral normalization without an assumed plane-wave inner product

In the gauge and coordinates (z,x,y) of the preceding packet, the continuum gravitational scalar generator is Θ'=4πG(k_xk_y−H_z), with
H_z=−∂z²+4β²γ²e^{4z}, u=βγe^{2z}, βγ>0. By the Kontorovich–Lebedev transform (NIST DLMF §§10.43(v), Eqs.10.43.30–31, https://dlmf.nist.gov/10.43.v) and the measure dz=du/(2u), the eigenfunctions

    k_p(z)=sqrt[p sinh(πp/2)]/π · K_(ip/2)(βγ e^{2z}), p>0,

give the delta-normalized spectral transform in dp on L²(R,dz). In detail the identity/inversion weight for K_(iν)(u) in du/u is 2ν sinh(πν)/π². Substituting ν=p/2 and du/u=2dz gives the weight p sinh(πp/2)/π² in dp after including the normalizations on the two transform directions.

The relevant small-argument expansion follows from the modified Bessel connection and power series (DLMF §§10.27,10.45, https://dlmf.nist.gov/10.27 and https://dlmf.nist.gov/10.45) and, on any compact p-interval away from zero,

    K_(ip/2)(u)
      = 1/2 Γ(ip/2)(u/2)^(-ip/2)
        +1/2 Γ(−ip/2)(u/2)^(ip/2) + O(u²),

uniformly as u→0. The gamma modulus identity |Γ(iν)|²=π/[ν sinh(πν)] implies the two free coefficients of k_p have modulus 1/√(2π). Multiply each k_p by the smooth unit phase needed to make the incoming coefficient real positive, defining ψ_p(z). Its asymptotic form is

    ψ_p(z)=(e^(ipz)+S(p)e^(−ipz))/sqrt(2π)+O(e^(4z)),
    S(p)=Γ(ip/2)/Γ(−ip/2) · (βγ/2)^(−ip).

Hence |S(p)|=1, with the same exact phase computed in the original limiting wall. This phase adjustment preserves spectral unitarity. For p in a fixed compact positive interval, ψ_p and ∂p ψ_p have uniformly bounded L² norm on each half-space z≥−Z with Z fixed. For large z this follows directly from the integral representation K_(iν)(u)=∫_0^∞e^(−u cosh t)cos(νt)dt, also after differentiation in ν; both then decay exponentially in u, while the remaining z interval is compact. This suffices for the following norm scattering proof.

## 2. Positive scalar-frequency Hilbert packets and their exact norm limits

Choose any smooth compactly supported F(p,k_x,k_y) on p>0 with norm one in dp dk_x dk_y, and support confined to a compact part of k_xk_y−p²>0 (thus separated from both p=0 and E=0). With ω(p,k)=sqrt(4πG(k_xk_y−p²)), define the actual limiting positive-frequency wall packet in Fourier-tangential coordinates:

    ũ_T(z,k)=∫_0^∞ ψ_p(z) F(p,k) exp(i T ω(p,k)) dp.

The choice positive sign matches the source convention for scalar time. By the unitary wall transform, ||u_T||=1. Define the incoming free packet on the whole z-line by

    ũ_T^in(z,k)=(1/sqrt(2π))∫_0^∞ e^(ipz) F(p,k)e^(iTω) dp,

and the outgoing free packet by replacing e^(ipz) with S(p)e^(−ipz). Both are normalized by ordinary Fourier Plancherel, and the outgoing spectral amplitude differs exactly by the wall phase.

The group derivative is ∂pω=−4πG p/ω. On the given compact spectral support it is negative and bounded away from zero in magnitude, and derivatives are uniformly bounded. Write a(p,k)=−∂pω≥c>0.

We claim

    ||u_T−u_T^in||→0 as T→−∞,
    ||u_T−u_T^out||→0 as T→+∞.

Here is a direct proof requiring no unproved asymptotic wave-operator theorem. Fix Z>0. On z<−Z the exact wall packet differs from the sum of the two free packets by an error whose L²_(z,k) norm is at most C e^(−4Z), uniformly in T, by the uniform small-u remainder and compact spectral support. At past T=−t, t→+∞, the unwanted outgoing free branch on z<−Z has p-phase derivative −z+T∂pω=−z+t a≥|z|+ct. Integrating by parts once in p (compact support gives zero endpoints) gives absolute pointwise bound C/(|z|+t). The second phase derivative is O(t), which contributes the same bound after division by the squared first derivative. This bound is L² over z<−Z and tends to zero like O(t^-1/2) in norm, uniformly over the compact set of k. The desired incoming free packet on z≥−Z has phase derivative z+t a≥ z+ct; for all large t this is bounded below by a positive constant times (t+max(z,0)), so its norm there tends to zero by the same integration estimate. The wall packet itself on z≥−Z has phase e^(iTω), and an integration by parts in p gives norm O_Z(t^-1) using the uniform half-space L² bounds on ψ_p and ∂pψ_p from §1 and the smooth compact amplitude.

Thus the limsup of the total incoming norm difference is ≤C e^(−4Z); send Z→∞. At future T=t the same argument interchanges the incoming and outgoing branches, because the unwanted incoming derivative on z<−Z is z−t a with magnitude at least |z|+ct. The outgoing packet on z≥−Z is also nonstationary and the wall packet tends to zero there. This proves both asymptotic norm claims. Tangential k were Fourier variables; full spatial norms are obtained by Plancherel in x,y.

In original ungauged logarithmic coordinates the connection factor U^−1 differs from 1 by O(e^(2z)) on the free negative tail, and its absolute magnitude is one everywhere. The free packets escape every half-space z≥−Z in the corresponding time direction by the same estimates. Thus applying that gauge to return to the source variables does not change these asymptotic free state limits after the specified linear coordinate change. Physical scalar energy E=4πG(k_xk_y−p²) is preserved, as are tangential momenta and positive frequency; the exact S(p) gives reflection of the normal momentum p→−p.

## 3. Joint positive-frequency polymer preparations with both incoming and outgoing limits

The preceding packet proved generalized resolvent and continuous spectral-function convergence on original growing finite-volume band compressions Θ_N, with explicit finite-support sampling maps P_N on compact smooth original log envelopes. In particular, for every fixed smooth compact test f,g and fixed continuous C0 energy filter F_0,

    <P_N g,F_0(Θ_N)P_N f>→<g,F_0(Θ_II)f>,
    ||F_0(Θ_N)P_N f||²→||F_0(Θ_II)f||².

The original finite-band generators are self-adjoint on the appropriate angular wall domain. The sampling map approximately preserves test norms and exactly samples bounded geometric multiplication. We now select an actual joint sequence N_j,T_j for the same evolving prepared states.

Fix any T_j→+∞ and tolerances ε_j→0. Let ψ_0 denote the wall packet at scalar time zero in the original gauge coordinates, and choose one continuous energy filter a compactly supported inside strictly positive E, equal to one on the compact spectral support of ψ_0. Approximate ψ_0 in L² by a compact smooth original-coordinate envelope f_j with error ≤ε_j. Independently choose compact smooth envelopes g_j^- and g_j^+ approximating the actual incoming free packet at -T_j and the outgoing reflected free packet at +T_j, respectively, with error ≤ε_j (returning to original coordinates as in §2). For this fixed j, the continuum physical spectral functions F_j^±(E)=a(E)e^(±iT_j sqrt(E)) for E>0, zero otherwise, are continuous compactly supported. Fixed-function norm and matrix-element convergence gives

    ||F_j^±(Θ_N)P_N f_j−P_N g_j^±||²
        → ||F_j^±(Θ_II)f_j−g_j^±||².

This follows by expanding the squared norm and using the approximate sampling norms. Choose N_j beyond all thresholds for both signs and the norm of a(Θ_N)P_Nf_j, with N_j increasing to infinity. The continuum norm differences on the right tend to zero by §2 and the initial/target approximation errors. Normalize the single positive-frequency polymer initial state

    Ψ_j = a(Θ_(N_j)) P_(N_j) f_j /
          ||a(Θ_(N_j)) P_(N_j) f_j||.

The denominator tends to one. Each Ψ_j lies entirely in the positive spectral part of an actual original polymer finite-volume compression and its original scalar-clock evolution is well defined. It is the same state at both ±T_j. We obtain the genuine joint-schedule result:

    ||e^(−iT_j sqrt(Θ_(N_j))) Ψ_j−P_(N_j) g_j^-||→0,
    ||e^(+iT_j sqrt(Θ_(N_j))) Ψ_j−P_(N_j) g_j^+||→0.

For any prescribed finite list of bounded smooth geometric multiplications (e.g. bounded phases or sharply localized smooth shape readouts), choose N_j simultaneously large enough for the corresponding compact-target sampling norm comparisons. Then both early and late geometry matrix elements converge to those of the prescribed incoming and reflected free wave packets, with the actual wall's phase S(p) in the late target. Thus there exist normalizable physical scalar-clock polymer band states that realize the reflection on this joint schedule, not just an eigenfunction or effective classical trajectory.

This does NOT assert that N and T limits commute, that a fixed finite band has a scattering channel at T→∞, that the uncompressed polymer S-matrix equals the continuum wall, or that the construction resolves all Kasner-bounce phenomena. The explicit order of quantifiers is: choose a wall packet and the desired increasing clock times, then choose sufficiently large original bands and actual polymer preparations. A uniform estimate of N_j in terms of T_j or a genuine full-space scattering theorem is a further problem. The result is nevertheless a direct dynamical preparation with norm-controlled early and late physical data in the same sequence of original quantum models.

## Lean boundary

AWEBianchiIIWallScatteringPacket.lean checks the exact positive scalar dispersion/reflection energy and ordered nonstationary phase sign inequalities. The normalized KL transform, Bessel bounds, nonstationary integration and diagonal selection of the original polymer physical preparations are the analytic proof and are not claimed full Lean verification.
