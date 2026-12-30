[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual all-direction Maxwell scattering on the standard Bianchi-I LQC bounce: exact duality of the two-channel Bogoliubov matrix and positive open-angle photon creation

This extends standard-bianchi-maxwell-axial-scattering.md, which established genuine axial partner scattering but only in a measure-zero set of directions. Use the same actual standard improved Bianchi-I effective Hamiltonian massless-scalar family [Wilson–Ewing, arXiv:1711.10943](https://arxiv.org/abs/1711.10943), §III.A Eq.36, at small trace-free anisotropy. We solve the true minimal source-free Maxwell Gauss constraint at arbitrary comoving wavevector, construct the physical canonical two-mode problem, derive an exact nonperturbative duality constraint on its scattering matrices, and prove strictly positive production on a nonzero-measure set of momentum directions and a finite frequency band. No effective modified Maxwell constraint, matter backreaction or unrestricted all-frequency Fock implementability is asserted.

## 1. Exact two-dimensional reduced Maxwell action in a fixed coordinate transverse plane

The actual metric is conformal to
    −dη²+dx^T D(η) dx,
    D=diag(e^(2β₁),e^(2β₂),e^(2β₃)), det D=1,
where a=v^(1/3), dη=dt/a and β_i=log(a_i/a). Ordinary four-dimensional Maxwell theory is conformally invariant, so the overall a² drops out of its action without dropping the time-dependent anisotropic spatial matrix. For arbitrary nonzero comoving covector k n, k>0, |n|=1, choose constant real Euclidean orthonormal columns U (3×2) with U^Tn=0 and the oriented frame (U₁,U₂,n). This is a fixed coordinate gauge plane, not the changing physical screen. The remaining gauge is fixed by n^T A=0 for this Fourier mode, so its spatial vector potential is A=U q. The temporal Fourier potential A₀ is a Lagrange multiplier in the electric term
    |A′−ik n A₀|²_{D^-1};
elimination by the exact Gauss equation subtracts the D^-1-orthogonal longitudinal component. Put K²=k² n^T D^-1 n. The magnetic term is the same reduced quadratic form multiplied by K², because F_{ij}F_{lm}D^{-1}_{il}D^{-1}_{jm}/2 equals K² A^*D^-1 A−k² |n^T D^-1 A|². Therefore the exact reduced physical action, up to the standard Fourier real-mode normalization, is
    1/2 ∫ [q′* M q′−K² q* M q] dη,
    M=U^T[D^-1−D^-1 n n^T D^-1/(n^T D^-1 n)]U .
No temporal gauge mode is being propagated. The matrix is positive definite. It is the Schur complement of the longitudinal entry of D^-1 in the orthonormal basis (U,n). The block inverse identity gives the more useful exact expression
    M=(U^T D U)^-1,
    det M=1/(n^T D^-1 n)=k²/K².
The latter follows from det D=1. Thus the physical two-mode normalization is fixed before making any approximation.

Define true direction-dependent optical time
    dτ/dη=K/k, equivalently dτ/dt=P(t)=√Σ n_i²/a_i²>0,
with τ(0)=0. In this coordinate the action is
    1/2 ∫ [q̇* N q̇−k² q* N q] dτ,
    N=(K/k)M, det N=1,
where dots in the rest of the canonical reduction mean τ derivatives. Choose a real orientation-preserving matrix E with E^T E=N and det E=1, and put χ=E q. One may take the positive square root of N then multiply on the left by a suitable SO(2) matrix O(τ) to ensure
    Z=Ė E^-1
is symmetric. Explicitly if E=O S with positive S=N^(1/2), solve Ȯ=−O skew(Ṡ S^-1), O(0)=I. Then Z=O sym(Ṡ S^-1)O^-1. Since det E=1, Z is real symmetric and tracefree. At the bounce a_i=a_B, N=I, so this frame is initialized canonically by E(0)=I. The reduced action becomes
    1/2∫[|χ̇−Zχ|²−k² |χ|²]dτ,
and integration by parts of the symmetric cross term gives the exact two-component canonical wave equation
    χ̈+[k²I−V_+]χ=0, V_+= Ż+Z².
The canonical symplectic transformation is genuine: the weighted q Wronskians become the standard χ Wronskians, because subtraction of Z from momentum cancels between the two entries when Z is symmetric. Rotation of the initial oriented screen conjugates the matrix potential by a constant SO(2) and leaves all traces/occupation norms invariant.

## 2. Actual all-direction scattering existence and uniform small-anisotropy expansion

From the proven actual Hamiltonian family, at both tails all a_i∼A_i |t|^(K_i) with K_i in a common compact subinterval of (0,1), near 1/3. The anisotropy satisfies physical-time estimates
    |β_{i,t}|≤C|ε|/(1+|t|),
    |β_{i,tt}|≤C|ε|/(1+t²).
The differentiated estimates follow from the actual smooth parameter-dependent volume/mean-phase quadrature and H_i asymptotics; for every fixed trace-free direction d and sufficiently small ε they hold uniformly. All optical times are complete, including directions with vanishing components. To ensure uniformity even where asymptotic dominant components switch, observe that
    P_t/P=−Σ [n_i² a_i^-2/P²] H_i,
a convex weighted sum. On either sufficiently distant end, bounds on tH_i in a common positive compact subinterval of (0,1) give |τ| comparable to |t|P(t), with constants uniform in n. Indeed integrating the bounds on tP_t/P gives power bounds on P along the full tail, and integrating P from a fixed finite point to |t| then gives that comparability. Thus at every direction
    |β̇_i|≤C|ε|/(1+|τ|), |β̈_i|≤C|ε|/(1+τ²)
uniformly (the second follows via β̈=(β_tt−β_t P_t/P)/P²). This avoids presuming that the physical optical screen tends smoothly to one fixed principal direction for n→axis.

These estimates control Z despite any large condition number of N at the remote ends. Let C=U^T D U. The first and second relative matrix derivatives of C satisfy
    ||C^-1/2 Ċ C^-1/2||≤2 max_i|β̇_i|,
    ||C^-1/2 C̈ C^-1/2||≤C₀(max_i|β̈_i|+max_i|β̇_i|²)
by compressing the corresponding positive diagonal relative bounds on D. Inverting C preserves these forms of estimates via the exact inverse differentiation formula. The scalar factor K/k has logarithmic first and second derivative bounds of these same orders by differentiating its positive weighted sum. Therefore the relative first and second derivatives of N obey the same type of bounds. Since Ṅ=2 E^T Z E and N̈=2 E^T(Ż+2Z²)E, conjugating to this relative orthonormal frame yields
    ||Z||≤C|ε|/(1+|τ|), ||Ż||≤C|ε|/(1+τ²).
The conversion E^-T Ṅ E^-1 differs from the positive-square-root relative normalization only by orthogonal conjugation, so no condition-number factor has been omitted. Hence V_+ is a real symmetric L¹ potential on the full optical line for every direction, Z vanishes at both ends, and its L¹ bound O(|ε|) is uniform on the sphere. Matrix Volterra Jost integral equations with the scalar sin(kΔ)/k kernel therefore give well-defined two-polarization in/out scattering at every k>0. Their continuity in n in any local oriented frame follows from compact-time smooth dependence and the uniform integrable tail bound just proved.

For the actual small-anisotropy family q_i=ε d_i with Σd_i=0, its original first variation is
    β_i(t)=ε d_i F(x)+O(ε²), x=t/t_B,
    F(x)=[asinh x+x/√(1+x²)]/3, t_B=γ√Δ/3.
Let D_d=diag(d_i), d_n=n^TD_d n, and use the isotropic optical map τ₀(t)=∫₀^t dt/a(t). At ε=0 all directions have this same optical map, and the coordinate change contributes no extra first-order β term because β=0 identically there. Define the real symmetric tracefree two-matrix
    M_n=2U^T D_d U+d_n I₂ .
The first-order exact action matrix is
    N=I−ε F M_n+O(ε²).
Indeed δ(D)=2F D_d, δ(U^T D U)^-1=−2F U^T D_d U and δ(K/k)=−F d_n. Also Tr(U^TD_d U)=−d_n. At first order the screen's antisymmetric connection vanishes in the chosen initialization, since the first derivative of the positive square root is symmetric. Thus δZ=−M_n Ḟ/2, and
    V_+/ε → −M_n F̈/2 in L¹(dτ)
uniformly in n. On compact optical intervals this is smooth first variation, whereas the just-proved uniform bound |V_+/ε|≤C/(1+τ²) proves dominated tail convergence. This is an actual perturbation within the nonperturbative effective Hamiltonian solution family.

## 3. Exact electromagnetic duality constraint on the full scattering matrices

Define the fixed quarter-turn matrix J on the oriented canonical screen by J=[[0,−1],[1,0]], J²=−I. For every real symmetric tracefree Z,
    J Z J^-1=−Z, Z²=(scalar)I.
Put Q=∂τ−Z, Q†=−∂τ−Z on the ordinary real two-component line. Then the exact operator identities are
    H_+=Q†Q=−∂τ²+Z²+Ż,
    H_−=QQ†=−∂τ²+Z²−Ż=J H_+ J^-1,
    H_− Q=Q H_+.
They follow by explicit matrix differentiation, with order of factors retained. Let F_+(τ,k) denote the 2×2 normalized incoming matrix solution of H_+F=k²F with past e^(−ikτ)I (common 1/√(2k) would cancel). Its exact H_− partner with same incoming normalization is (i/k)Q F_+. It is equally J F_+ J^-1 by the partner relation and uniqueness, since Z→0 at both ends and J preserves the incoming identity. If the future coefficients of F_+ are α e^(−ikτ)+β e^(+ikτ), applying iQ/k changes the sign of the latter plane wave only, while conjugating by J rotates both matrices. Hence the exact nonperturbative identities for every k>0 and every direction are
    J α J^-1=α, J β J^-1=−β.
The usual real symmetric wave-potential Wronskian gives α†α−β†β=I. Thus α commutes with the oriented quarter turn (a linear combination of I,J), while β is a complex symmetric tracefree two-matrix in this canonical real-screen convention. The identity alone does not imply equal circular-polarization occupation for arbitrary direction; noncommuting physical temporal shear could produce additional phase structure. For a principal-axis fixed diagonal screen this reduces to the previously derived exact opposite squeezing signs with equal two occupations. For generic directions it is a real operator duality of the complete two-channel scattering, not a perturbative basis artifact or assumption of no polarization transport.

## 4. Actual positive open-angle and frequency-band production; exact angularly averaged leading coefficient

Apply the exact matrix Volterra equation to the L¹ perturbation. At fixed k>0 its leading anomalous coefficient is
    β(k,n;ε)=−ε M_n/(4ik) ∫_ℝ e^(−2ikτ) F̈(τ) dτ + o(ε),
uniformly for k in compact positive-frequency intervals and n on the sphere, by the L¹ convergence and uniform bounds above. Here F is evaluated along the isotropic optical time. Its first optical derivative is a smooth nonzero even function tending to zero at infinity, and its second derivative is nonzero integrable (as previously established for the actual axial calculation). Fourier uniqueness on L¹ implies that the transform of F̈ is nonzero on some open positive-frequency interval. The symmetric tracefree M_n is nonzero for example along a principal direction with differing two transverse d_i, which always exists for nonzero trace-free d; by continuity a whole angular neighborhood gives positive photon occupation on a frequency band. Thus the phenomenon does not live only on a measure-zero set of axial momentum directions. There is a compact positive-frequency band and open set of solid angle on which the actual total photon production is bounded below in integrated occupation by a positive constant times ε² for sufficiently small nonzero ε.

The full angular mean of the leading total two-polarization occupation can also be obtained exactly. If P=I−nn^T, finite trace algebra gives
    Tr M_n²=4Tr D_d²−8 n^T D_d² n+2 d_n².
Use the ordinary normalized sphere moments ⟨n_i n_j⟩=δ_ij/3 and ⟨n_i n_j n_k n_l⟩=(δ_ijδ_kl+δ_ikδ_jl+δ_ilδ_jk)/15. Since Tr D_d=0, these give ⟨n^T D_d² n⟩=Tr D_d²/3 and ⟨d_n²⟩=2Tr D_d²/15. Consequently
    ⟨Tr M_n²⟩_(S²)= (8/5)Σ d_i²,
    ⟨Tr β†β⟩_(S²)
      = ε² [(Σ d_i²)/(10 k²)] |∫ e^(−2ikτ)F̈(τ)dτ|² + o(ε²)
on each compact positive-frequency interval, with uniform remainder. This is a genuine angle-resolved leading physical prediction from the actual massless Hamiltonian bounce, summed over the two exact physical polarizations. It does not claim an exact full-frequency number or energy integral, infrared/ultraviolet convergence uniformly as anisotropy varies, or a self-consistent geometry including those photons. It closes only (but importantly) the previous axial-measure-zero limitation and proves the real effect in a nonzero three-dimensional momentum band.

Proof status: BianchiAllDirectionMaxwell.lean checks finite exact tracefree matrix/quarter-turn identities and angular moment contraction arithmetic. Actual Maxwell Gauss reduction, optical canonical transformation, chronological mode/scattering analysis and sphere integrals are analytical proofs above and in the cited actual background note.
