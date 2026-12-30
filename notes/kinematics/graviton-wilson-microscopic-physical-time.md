[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True Hamiltonian spectrum of a sharpened SU(2) Wilson graviton probe, and its microscopic time scale

This is a two-time statement about **the actual positive free graviton Hamiltonian H** on the TT Fock space, not an independently postulated diffusion time. It concerns the noncommuting SU(2) transport of the two-polarization connection defined in graviton-ordered-su2-transport-scaling.md. Use g_ε=λ ε^(3/2) with λ>0 and no deterministic background drift unless specified. The equal-time limiting increments have color covariance D=d(I+ttᵀ) ds with d=λ²(1+γ²)/(256√π). We now propagate each physical metric oscillator by exp(−iωt), not each Lie-algebra Brownian component independently in time.

## Distinct macroscopic times decorrelate even at null contact

For any fixed finite family of graphs measured at distinct fixed physical times, bounded matrix coefficients of their SU(2) holonomies have all vacuum ordered moments converging to those of **independent copies** of the equal-time limiting graph diffusions, one copy per different time. It holds for every normal Fock preparation, and for a finite word with interleaved times, adjoints and shared subedges at the same time. Thus the limiting macroscopic algebra is classical across slices; this does not say that graviton correlations at finite thickness vanish.

Here is the step not implied by equal-time graph convergence. In vacuum the true Wightman kernel of δA=B/2 at lag τ is precisely the earlier |k| TT(k) symbol times exp(−iτ|k|): each helicity gives the common amplitude |σ−iγ|²=1+γ². A covariance pairing between different measured times, after the overall g_ε², has total variation tending to zero on any two different or identical finite regular analytic curve slots. To see this, first work in ℝ³ with relative coordinate r. For |r|≥|τ|/2, the angular TT symbol is a sum of harmonics of degree 0,2,4. Its angular transform at radial frequency u is bounded by C/(1+u|r|) (the three spherical Bessel bounds). Multiplying by ε³ and integrating u³ exp(−ε²u²)du gives a uniform C/|r| bound, **even on the light cone**. For |r|<|τ|/2 the oscillatory phase u(θ·r−τ) has slope bounded away from zero. Four radial integrations by parts give a uniform unscaled bound C/|τ|⁴ there (the fourth derivative of u³exp(−ε²u²) has uniformly bounded L¹ norm). Away from |r|=|τ| this scaled kernel tends pointwise to zero by nonstationary phase. For |r|>2|τ| the unscaled tails are O(|r|⁻⁴) uniformly: on a dyadic frequency shell of radius R the derivative of k·r−τ|k| is bounded below by |r|/2, giving C_N R⁴(1+R|r|)^(-N), summable over shells. These tails periodize absolutely on T³.

It remains to exclude a positive product measure of exact null contacts |e(s)−f(s')+2πN|=|τ|. On analytic pieces positive measure would force this equality identically. Differentiating in both parameters shows the affine spans of the two arcs have orthogonal direction spaces. Each has dimension at least two, since a nonconstant line interval cannot be at fixed distance from a fixed point. Two such orthogonal subspaces cannot fit in ℝ³. There are finitely many relevant period images. Dominated convergence now gives the required zero total variation; mere separation at equal coordinate time would have missed null rays. Same-time pairings survive exactly as in the earlier Wick–Dyson proof, and mixed pairings vanish. After removing them the Wick sums factor by actual time even for interleaved words. Matrix coefficients at any single time are commuting configuration multipliers; retain all their original shared-edge relations.

The operator Wick–Dyson expansion used here is legitimate on finite-particle/coherent test vectors: at fixed ε the smeared one-particle norms are bounded along the finite curves, and Cauchy–Schwarz plus Gaussian Wick bounds give ordered n-field vacuum-vector norm at most C_ε^n √((2n−1)!!). Simplex factorials ensure convergence; alternatively start with a finite smooth-mode truncation and remove it at fixed ε. For the limit, the symmetrized *expected* paired terms have the uniform factorial bounds from the preceding note. In a matrix element between two finite-mode coherent states Wick's extra singletons have smooth means times g_ε, vanish uniformly, and their exponential majorant is harmless. Coherent density plus boundedness of all tested finite products proves weak convergence against arbitrary normal states.

## At lags of order ε there is genuine, noncommuting quantum time

For times 0,cε, the diagonal cross-time pair mass on the same oriented portion of curve is instead
    
    D ψ(c) ds,      ψ(c)=∫₀∞ e^(−icr) ν(dr),     ν(dr)=4r² e^(−r²)dr/√π .

The angle slice is unchanged; its radial frequency has gained exp(−icr). Thus Re ψ=(1−c²/2)e^(−c²/4), ψ(0)=1, ψ'(0)=−2i/√π, and ψ(c)→0 for |c|→∞. For c in a compact set the rescaled inverse tensor kernels still have the integrable (1+|r|)^(-4) tail by the same dyadic proof. Their limit is concentrated on the arclength diagonal, with no endpoint term. The complex covariance belongs to the displayed Wightman ordering; reversing the quantum operators conjugates ψ.

Take a **single straight primitive closed torus geodesic** of proper length ℓ, and W_ε=½ Tr hol(A_ε), a bounded self-adjoint Wilson-loop observable at each time. Set a=dℓ and use the time orientation W_ε(cε) W_ε(0). Combining the two actual fundamental representations on a common arclength gives moment generator
    
    −d I + ψ(c) d [T_x⊗T_x+T_y⊗T_y+2T_z⊗T_z],

where z is the tangent, T_i=−iσ_i/2. The dimensionless bracket has eigenvalues −½,−½,0,+1 (two parallel-spin states, the symmetric zero-magnetic state, and the singlet). In the two-slot Dyson series, merge the arclength orderings by the usual simplex shuffle, keeping the original *quantum* word ordering for every Wightman pair. Unlike internal generators on one slot, the two external representation-matrix factors commute with one another. Same-slot adjacent pairs contribute their half masses. A cross-slot pair may be in either relative arclength order; its two half masses sum to the full ψ(c)D, since the vacuum ordering between slots is fixed by the original product. As before, nested or crossed distinct pair times have vanishing measure. The result is the generator just stated, not the generator of two classical correlated Brownian motions when ψ is complex.

The exact limiting ordered correlator is consequently
    
    lim_{ε→0} <W_ε(cε)W_ε(0)> =
        e^(−a)/4 [ 2e^(−aψ(c)/2)+1+e^(aψ(c)) ] .

At c=0 this reproduces ¼[1+e^(−a)+2e^(−3a/2)], including the true adjoint contribution to W²; at |c|→∞ it approaches the square of the mean e^(−a). Its imaginary derivative at c=0 is strictly negative for a>0, so the physical **closed Wilson** commutator survives at order ε in time. Replacing these observations by a commuting classical multi-time heat process would get this wrong.

## What energy is actually present in the Wilson preparation?

By the spectral theorem the last correlator is the characteristic function of the positive, unnormalized energy measure of W_εΩ for the **rescaled physical H** εH. Continuity at zero and the preceding explicit series identify its weak limit:
    
    μ = e^(−a) δ₀ +
        (e^(−a)/4) Σ_{m≥2} [1+2(−½)^m] a^m/m!  ν^{*m} .

The mass is ¼[1+e^(−a)+2e^(−3a/2)] because W_εΩ was not normalized. All coefficients m≥2 are strictly positive. The one-particle term cancels exactly between the real SU(2) spin channels; a single real-frequency probe model would miss it. More specifically the Dyson–Wick contraction with an independent scalar factor z tagging every cross-slot contraction gives the same expression with ψ→zψ. In the Gaussian Fock representation z^N (0≤z<1) between the two operators implements this contraction weight, as seen on coherent vectors or homogeneous chaoses. Thus m here resolves **actual graviton number** jointly with the rescaled physical energy, not just an alternative convolution expansion of one density. There is no assertion that W_εΩ has identically zero one-graviton component at every finite cutoff simply from the limiting formula.

The limiting unnormalized first energy moment is
    
    lim ε <W_εΩ, H W_εΩ> = a[1−e^(−3a/2)]/(2√π).

One can differentiate the finite-ε Wick series at c=0: each differentiated cross pairing multiplies its scaled Fourier symbol by −iε|k|. The rescaled kernel for this symbol has the same uniform row-L¹ bound and a finite radial diagonal first moment; the resulting factor at most m in the m-pair bound stays summable. This justifies the moment limit in addition to weak spectral convergence. The centered state (W_ε−<W_ε>)Ω removes the vacuum atom; its finite nonzero probability escapes ordinary fixed physical energy bands as ε→0. At each nonzero fixed lag its covariance tends to zero by the first section, but its variance v=¼[1+e^(−a)+2e^(−3a/2)]−e^(−a) is strictly positive. In the all-macroscopic-times sharp GNS limit these centered Wilson vectors at distinct times are orthogonal, so the time shift on them cannot be strongly continuous or be generated by a self-adjoint Hamiltonian. The original free GR evolution is strongly continuous: resolving the time lag at order ε recovers the missing positive spectral and commutator information.

Native LQG.Kinematics.ALTTWilsonPhysicalEnergy, SHA 38905c8479a1111d1d654d0c6205f65a0bf7a8950cbeccebc62ce4c1257cf077, builds the two-spin cross term from both actual Pauli actions, verifies all four magnetic eigenvectors, and proves positivity of the entire integer spectral-weight sequence with its vanishing first weight. Spacetime kernel estimates, time shuffling, Fock tagging and convergence are analytic. This is not a statement about a nonlinear SU(2) LQG Hamiltonian.
