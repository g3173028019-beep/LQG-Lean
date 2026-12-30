[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual Maxwell polarization scattering through the standard Bianchi-I LQC bounce

## Scope and primary dynamics
Here ordinary source-free test Maxwell theory propagates on the **standard** improved-dynamics Bianchi-I effective metric with a massless scalar, differing from the earlier mLQC-I critical/de Sitter trajectories and from the gravitational perturbations of a dressed or deformed-algebra quantization. We do not prescribe a modified Maxwell constraint or assume a quantum-state calculation beyond this effective metric. The model is the Wilson-Ewing improved Bianchi I Hamiltonian in [arXiv:1711.10943](https://arxiv.org/abs/1711.10943), §III.A Eq. (36), converted from lapse v to proper time N=1; compare Agullo–Olmedo–Sreenath [arXiv:2006.01883](https://arxiv.org/abs/2006.01883), §III.1. Let λ=√Δ, κ=8πG, v=√(p1p2p3), b_i=λ c_i p_i/v. Absorb the fiducial cell into momenta. The physical constraint and Hamiltonian are
[
 C=-\frac{v}{κγ²λ²}S+\frac{P_φ²}{2v}=0,\quad S=Σ_{i<j}\sin b_i\sin b_j .
]
The canonical brackets give D_i=γλ d(log p_i)/dt=cos b_i(sin b_j+sin b_k), H_i=(D_j+D_k-D_i)/(2γλ), and γλ d(log v)/dt=ΣD_i/2. The scale-factor dependence through v implies exact constants c_ip_i−c_jp_j (also the primary Eq.37 in Misner momenta). Thus write b_i=u+q_i y, y=v_B/v, Σq_i=0, with constants q_i; set a_i(0)=a_B by a coordinate choice. We use a specific actual small nonzero anisotropy family and positive scalar momentum, not a prescribed profile.

## An actual globally defined massless-scalar bounce and two optical ends
Let `C(y)=Σ cos(q_i y)`, `D(y)=Σ sin(q_i y)`, `R(y)=√(C²+D²)`, `A(y)=Σ_{i<j}cos((q_i−q_j)y)=(R²−3)/2`. Use R>0 and smooth φ(y)=arg(C+iD) for small q. The exact pair-sum identity is S=[A−R cos(2u−φ)]/2. Set y(0)=1 and u(0)=(π+φ(1))/2, which gives Σ D_i=∂_u S=0. Choose K=(A(1)+R(1))/2>0 and scalar momentum P_φ²=2v_B² K/(κγ²λ²), giving S=Ky² everywhere. Let P=(A−2Ky²)/R. Then the true constraint gives cos(2u−φ)=P and
[
 (\dot y)^2=\frac{y²}{4γ²λ²} (R−A+2Ky²)(R+A−2Ky²).
]
Both factors have controlled global behavior for sufficiently small q. R and A are smooth even in y. The first divided by y² extends smoothly to y=0; at q=0 this quotient is 6 identically. The second divided by 1−y² extends smoothly to y=1 because of the chosen K; at q=0 the quotient is 6 identically. Both quotients remain strictly positive on [0,1] by compactness and continuity. In particular no other turning point occurs for 0<y<1. The actual Hamiltonian is a smooth ODE in positive p_i; at isotropy d²y/dt²(0)=−9/(γ²λ²), and this is still negative for small q. The initially expanding and contracting square-root branches are therefore selected by its unique smooth solution. The quadrature dt/dy diverges only at y=0 and is integrable at the bounce y=1; p_i remain finite and positive for every finite proper time (their logarithmic derivatives are globally bounded). This proves global existence and two ends, with y=Θ(1/|t|) and y(t) exactly even. This is a genuine constraint-preserving Hamiltonian solution. It is not a phenomenological ansatz for the directional scale factors.

More explicitly the quadrature has integrand y^{-2} times a positive even analytic function near y=0, with coefficients smooth in q. Thus t=±(c(q)/y+d(q)+O(y)) with c(q)>0 and smooth coefficients. The chosen continuous u branches tend to u=0 in the future and u=π in the past, with u or π−u analytic in y near zero: P=1−c_1(q)y²+O(y⁴) with c_1>0, so the inverse phase has a regular analytic expansion proportional to y. Accordingly H_i(t)=k_i^±(q)/t+O(t^{-2}), with smooth coefficient functions and derivative expansion; k_i^±(0)=1/3. Integrating gives
[
 a_i(t)=A_i^±(q)|t|^{k_i^±(q)}(1+O(|t|^{-1})),\qquad \dot β_i=O(|q|/|t|),
]
where α=log(v/v_B)/3+log a_B, β_i=log a_i−α. Remainders differentiated in q acquire at most log|t| factors when exponentiated. We only use the small-q family, for which all k_i^± are in (0,1). Hence both proper-time ends have infinite optical time τ=∫_0^t du/a3(u). In this coordinate |τ|=Θ(|t|^{1−k3^±}) and d/dτ=a3 d/dt. In particular h=(β2−β1)/2 satisfies h'=O(|q|/(1+|τ|)), h''=O(|q|/(1+τ²)). These estimates follow by differentiating the above convergent asymptotic expansions in y, or using h''=a3²(\ddot h+H3\dot h); they are uniform on a small parameter neighborhood with adjusted constants. Differentiating in q at fixed τ is legitimate: the implicit optical-time inversion gives ∂_q t=O(|t|log|t|), hence ∂_q h''=O((1+log(2+|τ|))/(1+τ²)). This proves L¹ differentiability of the short-range scattering potentials below. No assumption of compact temporal support or anisotropy switched off at infinity is needed.

## Physical Maxwell reduction and exact partner scattering
Take a nonzero comoving wave number k along principal direction 3. In conformal time dη=dt/a, the metric is conformal to −dη²+Σ e^{2β_i}(dx_i)² and its conformal spatial determinant is 1. Maxwell conformal invariance in four dimensions removes a. The charge-free transverse gauge A0=A3=0 is consistent for the two independent physical Fourier modes. Their exact quadratic action, up to the common cell/real-mode convention, is
[
 \frac12∫dη Σ_{i=1,2} e^{-2β_i}(|A_i'|²-k²e^{-2β_3}|A_i|²).
]
Passing to dτ=e^{-β3}dη=dt/a3 and using Σβ_i=0 gives weights e^{β2−β1} and e^{β1−β2}. With h=(β2−β1)/2, the canonical variables f_1=e^h A_1 and f_2=e^{-h}A_2 have actual equations
[
 f_1''+(k²−W_+)f_1=0,\quad f_2''+(k²−W_-)f_2=0,\quad W_±=w²±w',\quad w=h'.
]
All subsequent primes refer to physical axial optical time τ. This field redefinition preserves the physical symplectic form: weighted original A Wronskians equal canonical f Wronskians, with the derivative-of-weight terms canceling. Both real smooth W_± are in L¹(ℝ), with w→0 at both ends. Standard Volterra Jost integral equations exist for each k>0; their solutions and derivatives have plane-wave in/out asymptotics. Since h can grow logarithmically at infinity, using bare A_i amplitudes instead would be the wrong normalization.

Set Q=∂τ−w, Q†=−∂τ−w. The exact physical potentials factor as H_+=Q†Q and H_−=QQ†. Intertwining H_−Q=QH_+ is an actual differential identity. If f_+ is the normalized incoming positive-frequency solution, f_−=(i/k)Q f_+ is the equally normalized incoming solution of the second polarization. The asymptotic action of (i/k)Q on e^{−ikτ} tends to +1 and on e^{+ikτ} to −1; w vanishes. Consequently, for every k>0,
[
 \alpha_-(k)=\alpha_+(k),\qquad \beta_-(k)=−\beta_+(k),\qquad
 |\alpha_±|²−|\beta_±|²=1 .
]
The differential Wronskian identity W(Qf,Qg)=k²W(f,g) on the physical eigen-equation supplies an independent flux normalization check. This is an exact constraint on nonperturbative mode-by-mode photon creation in a genuinely anisotropic bounce, including arbitrary orders in q within the constructed family. It holds more generally for any smooth diagonal Bianchi I with these optical scattering asymptotics. It is not a no-production theorem: both independent linear polarizations have exactly equal occupation from the common incoming vacuum, but opposite anomalous squeezing amplitudes in the stated phases. In particular no axial polarization occupation difference can be attributed to minimal Maxwell propagation alone. Phase redefinitions change the explicit signs, not equality of physical occupations.

## Actual nonzero photon production for small anisotropy
Write q_i=ε d_i with Σd_i=0, d1≠d2. At ε=0, define x=t/t_B, t_B=γλ/3. On the exact isotropic massless-scalar LQC solution y0=1/√(1+x²), sin u0=y0, cos u0=x/√(1+x²). The first variation of y and u vanishes: the symmetric Hamiltonian has no linear trace-free source in the mean variables; equivalently A,R,K and φ have vanishing linear variation directly in the quadrature and phase. Expansion of D_i gives γλ \dot β_i=(1+sin²u0) ε d_i y0+O(ε²) on every compact interval. With β_i(0)=0,
[
 β_i(t)=ε d_i F(x)+O(ε²),\qquad
 F(x)=\frac{\operatorname{asinh}x+x/\sqrt{1+x²}}{3}.
]
At isotropy τ=τ_0(x)=(t_B/a_B)∫_0^x(1+s²)^{-1/6}ds is an odd increasing bijection. Thus h_1(τ):=∂εh|_0=(d2−d1)F(x(τ))/2. Its derivative is a nonzero smooth even function and tends to zero at infinity; its second derivative is odd and nonzero, and lies in L¹. The variation of τ does not contribute because h=0 identically at ε=0. By the uniform L¹ estimates above W_+(ε)=ε h_1''+o(ε) in L¹; W_−(ε)=−ε h_1''+o(ε). For fixed k>0, the retarded sine-kernel Volterra equation for f_+ (normalized here to incoming amplitude 1) is
[
 f_+(τ)=e^{-ikτ}+\frac{1}{k}∫_{-∞}^τ\sin(k(τ-s)) W_+(s) f_+(s)ds.
]
Gronwall bounds f_+−e^{-ikτ}=O_k(||W_+||_1), uniformly on ℝ. Reading the late positive-exponent coefficient yields
[
 \beta_+(k;ε)=\frac{ε}{2ik}∫_ℝ e^{-2ikτ}h_1''(τ)dτ+o_k(ε).
]
Fourier uniqueness on L¹ implies the nonzero h_1'' cannot have zero transform at every real frequency; reality and oddness exclude support solely at zero. Thus there exists an open positive-k interval on which this first derivative is nonzero (shrinking if desired to a compact interval with a strict lower bound). For every fixed such k and sufficiently small nonzero ε, the actual two polarizations each have strictly nonzero |β|² of order ε². Uniformity on compact k intervals away from zero follows by the same Volterra bound. This is a genuine existence proof on the Hamiltonian family, not a numerical mode fit. There is no claim every k produces photons, nor an all-direction Fock theorem (the exact principal-axis modes form a special directional sector). This test-field result does not establish an observational signal or backreactive matter production.

## Verification boundary
The sibling StandardBianchiMaxwellScattering.lean (actual name without space) certifies finite exact rational algebra for the offset norm, constraint factorization, directional first/second coefficients, canonical rescaling, differential intertwiner, Wronskian preservation, and free phase/occupation identities. The continuous ODE, asymptotics, scattering existence, Fourier nonvanishing and Maxwell physical interpretation above are analytic arguments, not statements already in Lean. No axiom, fake photon spectrum, or parameter-only scan. Target only this Std leaf; no full project build.