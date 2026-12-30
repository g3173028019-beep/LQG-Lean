[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual Ω-LQC elliptic Dirichlet continuation: bounded boundary map, but a specific Gaussian crossing is still UV-incompatible with Lorentzian adiabatic Fock states

The original deformed tensor equations are those of Linsefors–Cailleteau–Barrau–Grain [arXiv:1212.2852v2](https://arxiv.org/pdf/1212.2852v2), Eqs. (9)–(15), (17)–(18). Earlier notes deformed-tensor-euclidean-transfer-fock.md and deformed-tensor-regular-airy-prefactor.md prove exponential squeezing for the original regular *Cauchy* continuation through signature change. That does not forbid an elliptic boundary-value alternative. Here construct a different mathematically specified positive Euclidean Dirichlet action from the **same actual regular tensor differential equations**, calculate its high-frequency boundary kernel, and examine a particular Gaussian quantum continuation. Do not identify this conditional Euclidean prescription with the original authors' Cauchy choice. No universal conclusion on every possible signature-change matching rule or full LQG follows.

## 1. Positive elliptic boundary-value problem and canonical relation

Use one real physical polarization mode k>0 and proper conformal-time orientation. Original (h,p) obey
    h'=Ω p/a², p'=−a² k² h.
On the finite interval η_-<η<η_+ of negative Ω write f=−Ω>0, q=−p. The exact regular equations become
    h'=f q/a², q'=a² k² h.
Thus the positive Dirichlet energy
    I_k[h]=1/2 ∫_{η_-}^{η_+} (a²/f)|h'|²+a² k² |h|² dη
has Euler equation q=(a²/f)h', q'=a² k²h. At the endpoints f has simple zeros, but the first-order system is entirely regular; finite q implies h'=O(f), so the minimizing energy is finite even at the endpoints. For finite-energy functions traces exist by Cauchy–Schwarz using ∫ f/a²<∞. Let the regular transfer in (h,q) be
    M=[[A,B],[C,D]], det M=AD−BC=1 .
The trace-free coefficient matrix proves det=1 exactly, and its cooperative off-diagonal positive coefficients in the open interval give A,D>1 and B,C>0. This follows from the positive integral equations for initial vectors (1,0),(0,1); strict inequalities from nonzero interval. For any two Dirichlet values x=h_- and y=h_+, the unique solution has
    q_-=(y−Ax)/B, q_+=(Dy−x)/B.
It is the unique global minimizer: for any finite-energy variation w with zero traces, the cross term integrates to the vanishing endpoint term [q w]; I[h+w]=I[h]+I[w]. This establishes existence without uniform ellipticity at f=0. The on-shell action is the boundary term
    I_k(x,y)=1/(2B) [A x² −2xy +D y²].
Its Hessian maps (x,y) to the outward Euclidean derivative data (−q_-,q_+); diagonal entries A/B,D/B, cross entry −1/B, determinant C/B>0. In original real p coordinates this boundary relation is exactly the same finite-mode classical canonical graph with q=−p; it is not a claim that the Dirichlet approach makes the map of arbitrary one-end Cauchy data bounded. Instead one specifies two endpoint field values, and both momenta are outputs. The quantum positive Gaussian kernel below is a distinct prescription, not the unitary quantization of that canonical graph.

## 2. Exact leading Airy constants for the boundary Hessian

Let s_-=f'(η_-)>0, s_+=−f'(η_+)>0, a_±=a(η_±), S=∫_-^+√f dη. For the exact symmetric massless bounce a=a_B(1+x²)^(1/6), x=t/t_B, f=(1−x²)/(1+x²); hence a_-=a_+=2^(1/6)a_B and s_-=s_+=a_-/t_B. These are smooth analytic simple turning points. The regular dual v=q/(ak) obeys
    v''=[k² f+𝓗²−𝓗']v, h=(v'+𝓗v)/(ak), q=ak v,
where 𝓗=a'/a. This is the actual equation, no f-divisions. Apply the uniform simple Airy turning-point theorem [DLMF §2.8(iii)](https://dlmf.nist.gov/2.8.iii) separately from each endpoint to a fixed interior midpoint. For a solution with bounded derivative-to-value ratio at its own endpoint, its local fundamental Airy variable is ξ=k^(2/3)s_±^(1/3) times inward distance. Relative to basis normalized at ξ=0, the leading growing Bi coefficient is π[Ai(0) v_ξ(0)−Ai'(0)v(0)]. This follows from W(Ai,Bi)=1/π, with o(1) errors in appropriately normalized endpoint data. At the midpoint each such Bi component has value
    c /√π k^(-1/6) s_±^(1/6) f_m^(-1/4) exp(k I_±)[1+o(1)]
and derivative toward the interval interior of +k√f_m times that value. I_± are inward actions from each endpoint, I_-+I_+=S. The normalized Ai contribution is exponentially subleading when the growing coefficient is nonzero, as in the initial data below. The above constant also follows directly from Liouville coordinate ζ=(3I/2)^(2/3), prefactor (ζ/f)^(1/4) and Ai/Bi large-positive-argument asymptotics. Errors for values and derivatives follow from the cited uniform theorem with smooth bounded lower-order potential on each one-turning-point compact interval (the regular O(k⁰) potential does not change the leading constants).

For the two exact auxiliary solutions v_L,v_R with initial h_±=0,q_±=1 at their respective endpoints, v(η_±)=1/(a_±k), v'(η_±)=−𝓗_±v(η_±). Their leading inward growing coefficients are
    c_±=−π Ai'(0)/(a_± k) [1+o(1)] .
The Wronskian W(v_R,v_L), evaluated at η_+, is exactly B by the recovery h=(v'+𝓗v)/(ak). At the fixed midpoint the opposing inward derivatives make W a sum of leading terms, so no exponentially ill-conditioned subtraction is required:
    B = [2π Ai'(0)²/(a_-a_+)] (s_-s_+)^(1/6) k^(-4/3) exp(kS)[1+o(1)].
Replace the left auxiliary data by h_-=1,q_-=0: v_-=0, v'_-=a_-k, inward growing coefficient π Ai(0)a_- k^(1/3)s_-^(-1/3)[1+o(1)]. The identical Wronskian now gives A, hence
    A/B = c_A a_-² s_-^(-1/3) k^(4/3)[1+o(1)],
    c_A=Ai(0)/[-Ai'(0)]>0.
At the right replace the auxiliary data by h_+=1,q_+=0, v'_+=a_+k; inward orientation reverses the derivative, giving coefficient −π Ai(0)a_+ k^(1/3)s_+^(-1/3)[1+o(1)]. W of this right auxiliary with the original left one equals −D, yielding
    D/B = c_A a_+² s_+^(-1/3) k^(4/3)[1+o(1)].
In particular the cross-boundary coupling 1/B is exponentially **suppressed**, despite the exponential Cauchy transfer. The positive elliptic boundary energy is an order-4/3 diagonal pseudodifferential quadratic form, with an exponentially smoothing cross-boundary part (on a spatial torus after Fourier decomposition). Its natural nonzero-mode Dirichlet trace space is H^(2/3) on each boundary, because high-frequency energy is comparable to k^(4/3)(|x|²+|y|²).

For the symmetric massless bounce, reversal h(η)→h(−η), q(η)→−q(−η) gives M=J M^(-1) J, J=diag(1,−1), hence A=D. Write α=A/B, β=1/B. Then α>β>0 and
    A = 2π Ai(0)[−Ai'(0)] exp(kS)[1+o(1)] = (1/√3) exp(kS)[1+o(1)]
using exact Ai values and the gamma reflection identity. Thus all leading constants have been fixed from the actual regular equation.

## 3. A specified elliptic Gaussian quantum prescription: Euclidean contraction

At a finite Fourier cutoff, define the real positive Gaussian integral kernel on physical h coordinates
    K_k(y,x)=N_k exp[−α (x²+y²)/2+β xy].
This is a natural finite-dimensional normalized Euclidean boundary kernel constructed from the above action; choosing it and interpreting each endpoint Schrödinger variable h with original canonical p=−i∂_h is an additional quantum prescription. It is not asserted to be required by LQG or by every signature-change framework. Set g=√(α²−β²)>0 and r=β/(α+g)∈(0,1). The normalized Hermite functions for oscillator width g diagonalize it by the exact Mehler identity [DLMF 18.18.28](https://dlmf.nist.gov/18.18.E28). In fact α=g(1+r²)/(1−r²), β=2gr/(1−r²). After choosing N_k to normalize the ground eigenvalue to 1, its eigenvalues are r^n, n=0,1,...; this is a positive self-adjoint compact contraction, not unitary. The leading asymptotic
    r=(1/(A+√(A²−1))) ∼ (√3/2) exp(−kS)
holds for the symmetric massless bounce. On a compact three-torus with nonzero wavevectors and real sine/cosine polarizations, ∑ r_k<∞ by lattice growth and the positive action S. Consequently the abstract tensor product of these ground-normalized kernels on their **own Euclidean-reference Fock space** is positive trace class, because ∏(1−r_k)^(-1)<∞. This does not yet establish a map on the conventional Lorentzian adiabatic field Fock space.

More physically, start at the left boundary with any normalized one-mode Gaussian of width Γ_in with Re Γ_in>0. Real h configuration kernel integration is exact:
    Γ_out=α−β²/(α+Γ_in).
The denominator has real part at least α; thus |Γ_out−α|≤β²/α, and Re Γ_out>0. For **every** such incoming Gaussian, even k-dependent, Γ_out/α=1+O(A^-2). The high-frequency outgoing state loses its incoming Gaussian width and tends to the same real Euclidean ground width g/α→1. No interpretation as a unitary transport of arbitrary Lorentzian information is possible. This conclusion requires neither a special initial vacuum nor an uncontrolled large-k extrapolation of a finite simulation; it concerns the exact specified continuum effective prescription formally.

## 4. Independent exterior adiabatic state and residual UV particle density

Compare that normalized outgoing state to the positive adiabatic physical mode on any fixed Lorentzian slice η_b>η_+. Propagate the adiabatic mode backwards through the regular real exterior system to η_+. Its dual v is the positive-frequency branch; at its right turning point its Airy pair has relative complex coefficients Bi−i Ai up to a unit phase and o(1) in normalized value/derivative by the same uniform theorem. The derivative inward sign is negative. The endpoint Airy identities Bi(0)=√3 Ai(0), Bi'(0)=−√3 Ai'(0) give
    v(η_+) ∝ Ai(0)(√3−i)[1+o(1)],
    v'(η_+) ∝ k^(2/3)s_+^(1/3) Ai'(0)(√3+i)[1+o(1)] .
The proportional factors are identical. From p=−a k v, h=(v'+𝓗v)/(ak), the exact physical ratio therefore satisfies
    p_f/h_f = α (√3−i)/(√3+i) +o(α) = α(1/2−i√3/2)+o(α).
This is written at the right endpoint; at the left endpoint the sign of its real part is negative. The Gaussian vacuum width for a normalized positive complex mode f in the physical Schrödinger variable h is Γ_ad=−i overline(p_f/h_f), with positive real part. At the right endpoint this yields
    Γ_ad/α → √3/2−i/2.
The real Euclidean kernel output has Γ_out/α→1, **not** this complex width. This discrepancy is not a mere overall phase of a mode; the phase cancels in the ratio p_f/h_f and is precisely a difference of Gaussian covariance and h–p correlation. The exact one-mode particle overlap between two normalized pure Gaussians of widths g_1,g_2, each positive real part, is
    N_rel=|g_1−g_2|²/[4 Re(g_1) Re(g_2)].
This follows using mode vectors (h,p)=(1,−i overline Γ)/√(2 Re Γ), and taking their physical symplectic pairing; the normalization is exact. Consequently here
    lim_(k→∞) N_rel(k) = [(1−√3/2)²+(1/2)²]/(2√3)
                      = 1/√3−1/2 ≈ 0.077350269.
Because the same regular Lorentzian symplectic transfer evolves both compared states to η_b, the overlap remains exactly unchanged. On a compact three-torus the nonzero limiting occupation means ∑ N_rel(k)=∞, so the Gaussian output does not belong to the conventional output adiabatic Fock representation as a vacuum obtained by a Hilbert-Schmidt Bogoliubov change. With the formal mode cutoff, even the adiabatic normal-ordered number energy on a fixed positive-Ω output slice grows quartically with maximum comoving k (ω scales as k). This is not a claim about the fully renormalized stress tensor of microscopic LQG or about reliability of arbitrarily sub-Planckian effective wavelengths. It is a precise ultraviolet obstruction within this mathematically specified continuum prescription.

## 5. Scope and proof status

The elliptic boundary-value problem is demonstrably bounded in its natural energy trace norm, and its cross-boundary transfer kernel suppresses high frequencies. The Gaussian continuation tested here evades the exponential Cauchy particle growth but replaces it by nonzero constant ultraviolet occupation when compared with conventional Lorentzian adiabatic states. It is not a rescue of Lorentzian Fock-unitarity and does not rule out prescriptions adding complex boundary terms, additional microscopic degrees of freedom, changed quantum state conditions, or a physically motivated UV cutoff. Such changes would require a separate derivation; the conditional Euclidean kernel is not attributed to the source as its chosen evolution.

DeformedTensorEllipticGaussian.lean checks finite exact rational boundary-action, determinant, Gaussian and complex-ratio algebra only. The positive Dirichlet theorem, singular-endpoint traces, actual Airy asymptotics, Mehler spectrum, and continuum Fock conclusion are analytic arguments, not represented as kernel theorem statements. No full build or extrapolated numerical solution is used.
