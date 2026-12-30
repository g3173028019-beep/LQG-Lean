[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Smooth conformal future to every finite order, and injectivity of the complete canonical boundary of the controlled nonuniform Einstein–Gaussian solutions

For the general small three-dimensional positive-density analytic Gaussian reference family with Λ>0, the previously derived metric, matter and tidal expansions can be strengthened. The massive scalar constraint eliminates the problematic future trace resonance exactly. Subtracting the genuine intrinsic Schouten contribution from the tracefree shear leaves a system regular at zero conformal scale. The actual solution has a smooth conformal extension with ALL finite boundary-time derivatives. Its complete canonical future pair (γ_∞,Π_∞), including the material charges fixed by its constraints, uniquely determines the original full classical solution within the established wide-strip small-data class. Moreover each fixed finite order of this canonical conformal geometry can be recovered from the genuine unfiltered graph in a controlled multi-epoch increasing-physical-time refinement, rather than differentiating a single uncontrolled very-late quantum reading. This is an injectivity result for reached boundary data in a regular family, not existence for arbitrary boundary conditions or a general quantum gravitational state-space theorem.

## Eliminate the true trace constraint before conformal time normalization

Use the previously proved complete nonlinear future Einstein–Gaussian solution with Λ>0, h=√(Λ/3), physical scale a=e^(ht), and denote the conformal scale by b=a^-1 (this b is NOT the mean launch perturbation parameter). Write q=a²γ, Θ=hI+S, m=√q E, J_i=√q j_i conserved, ρ=m/√detγ. Decompose the mixed extrinsic correction into trace and tracefree tensors
    τ=tr S,      U=S−τ I/3 .
The genuine normal scalar constraint R^(3)+θ²−tr(Θ²)=2Λ+2gE (g=8πG) is equivalent to
    (2/3)τ²+4hτ + b² R(γ)−tr(U²)−2g b³ρ=0.                (1)
This equation holds on the same original continuum history, not in an auxiliary vacuum model.

The established second/third-order expansions from canonical-dust-future-tidal-boundary.md imply
    U=b² F(γ_∞)+b³ S₃^TF+O(b⁴),
    F(γ)=−Ric(γ)^TF/h .
Since γ−γ∞=O(b²) with the necessary spatial derivatives, subtract F of the ACTUAL evolving metric instead of the unknown boundary limit. Define
    W=b^(-3)[U−b² F(γ)],     τ=b² A .
Then W→W₀=S₃^TF in positive analytic reserve strips, while γ,m,J converge to previously computed boundary values. Substitute U=b²(F+b W), τ=b² A into (1), divide by b² for b>0 and use its regular limit:
    4h A+R(γ)−2g bρ
       + b²[(2/3)A²−tr((F(γ)+bW)²)]=0 .                  (2)
At b=0 derivative of its left-hand side with respect to A is exactly 4h, nonzero. Thus the regular small-data solution picks a unique analytic algebraic branch A(b,γ,W,m) near the boundary, with A(0)=−R(γ∞)/(4h). The used coefficients and their fixed spatial derivatives are bounded on the actual trajectory; the same branch is reached by its normalized trace. This eliminates the trace resonance of a naive time-integration of the scalar expansion. No wave number was excluded and no arbitrary logarithmic coefficient was fitted.

## The complete regularized conformal equations

Set Sbar=F(γ)+bW+(A/3)I, so S=b² Sbar. With prime denoting d/db, db/dt=−h b, the exact metric and matter conservation become
    γ' = −2 b γ Sbar/h,
    m' = (b/h) ∂_i(γ^(ij)J_j),       J'=0.
For the tracefree mixed spatial Einstein equation,
    U̇=−(3h+τ)U−b² Ric(γ)^TF .
Differentiate U=b²F(γ)+b³W, use hF=−Ric^TF, and cancel the COMPLETE derivative of the b² term and the homogeneous b³ decay. This gives
    W' = [ A F(γ) + 2 D F_γ(γ Sbar) + b A W ]/h.          (3)
In (3) D F is the genuine first variation of the intrinsic mixed Ricci tracefree functional, with all its connection/raise-index terms and finitely many spatial derivatives of its argument. F has spatial order two, so (3) can involve up to four spatial derivatives of γ. The important result is not a claim of ordinary first-order hyperbolicity in b, but removal of every potentially singular negative power of b on the already existing regular trajectory. In particular the genuine tracefree gravitational datum W₀=S₃^TF is retained instead of having been erased by the counterterms.

The fields γ,W,m,J and any fixed number of their spatial derivatives converge on a smaller reserve analytic strip from the previous global estimate and higher-order shear extraction. Equations (2)–(3) and the two density/metric equations have analytic coefficients in b and finitely many spatial derivatives on this nondegenerate neighborhood. They imply that the first b derivatives extend continuously to b=0 on a slightly smaller strip. Inductively differentiate the same equations in b: each fixed derivative order uses finitely many additional spatial derivatives, controlled by a finite Cauchy strip loss. Allocate a summable sequence of positive losses within the original spare width, so ALL finite-order derivatives extend continuously into a common still-positive final strip. An equivalent induction treats the integral of the continuous derivative from b=0 and its spatial derivatives to establish the next order. There is no assumption that the power series in conformal time must converge; this argument proves smoothness and every finite Taylor jet. The higher spatial order of (3) makes arbitrary-boundary forward solvability a separate problem.

In particular the conformally rescaled Lorentzian spacetime metric itself,
    b² g_spacetime= −db²/h² + γ(b,x),
extends smoothly and nondegenerately up to b=0, with spacelike future boundary. The normalized actual material fields are smooth as well. Every finite coefficient of these conformal-time expansions is recursively determined by the boundary values γ_∞, W₀, m_∞, J: the coefficient of order n+1 is the known nth derivative of the right-hand sides divided by n+1. The physical trace constraint supplies A analytically at each step. Thus there are no logarithmic asymptotic terms at any finite order in this controlled family. This is stronger than the previously obtained a^-2 and a^-3 geometric/tidal coefficients but does not assert convergence of an infinite formal Taylor expansion.

## Full injectivity on reached future canonical data, using physical backward estimates

Suppose two genuine small analytic Einstein–Gaussian positive-density histories in the established broad strip class have the SAME canonical future pair (γ∞,Π∞) on the marked material torus and the same Λ/clock calibration. From the previous canonical boundary constraints,
    m∞ = −2h γ_(∞,ij) Π∞^(ij),
    J_i = −2 γ_(∞,ij) ∇_k^(∞) Π∞^(kj).
Also S₃ is recovered algebraically from Π∞ and γ∞, since the map S₃↦S₃−tr(S₃)I is invertible in dimension three. Thus W₀ and all the other boundary values of (2)–(3) agree. The exact regularized equations recursively determine the entire boundary Taylor jets, as just proved, so differences of the two fields and their fixed spatial derivatives are O(b^N) for every finite N on any sufficiently smaller analytic strip. Use Taylor's theorem with integral remainder; equality of all jets is not simply presumed to imply equality of functions. Flat differences such as exp(−1/b) must still be excluded.

For that last step return to the ORIGINAL physical proper-time normalized Einstein system (γ,∂γ,aS,m,J) of the general future theorem, not the higher-spatial-order conformal equations. On the common regular ball, differences of any two actual solutions have the same one-exterior-derivative analytic field structure as before. Reversing physical time gives an upper difference estimate with a finite zeroth-order constant C₀ (damping reversed is bounded growth) and derivative loss C₁ a(t)^(-1). Over a backwards interval from arbitrarily late T to any fixed t₀≥0 the total radius cost is at most C₁/h, independently of T. Choose at launch the wider analytic neighborhood with enough spare radius for both the forward estimate and this backwards budget, possible by the same small analytic initial-data construction. A decreasing-radius Wiener difference inequality along backwards time then yields
    ||ΔU(t₀)||_(smaller strip) ≤ exp[C₀(T−t₀)+C] ||ΔU(T)||_(wide strip).
Here U is the original normalized physical-time vector listed above, and the chosen smaller strip has positive reserve; its constants do not depend on T. The established all-order conformal-jet equality implies ||ΔU(T)||≤C_N exp(−N h T) for every N (all needed changes of normalized variables are regular powers of b). The wide strip in the estimate can be chosen strictly inside the original reserve and kept fixed for each such finite N. Select N>C₀/h once and let T→∞. The difference on t₀ is zero. Since t₀ was arbitrary, the complete ordinary Einstein–Gaussian physical histories coincide, not just their conformal jets.

This proves injectivity of the actual future canonical map on the stated reached wide-strip regular class. It removes the potential ambiguity from functions flat in the conformal variable. The result uses the physical Einstein evolution and conserved positive Gaussian matter. It does not construct a solution for every choice of boundary data satisfying the leading boundary constraints, prove inverse Lipschitz bounds uniformly over all modes, or give a universal quantum information-at-infinity theorem from a finite Planck experiment. The previously proved canonical symplectic preservation and this nonlinear injectivity are complementary: the complete genuine future pair retains both the reduced symplectic structure and the actual classical solution in this class.

## Observe any fixed finite boundary jet on a true increasing-duration original graph

For any prescribed finite N choose a possibly smaller logarithmic proper-time horizon T_μ=c_N log(1/μ)→∞, where the already established uniform normalized original Gaussian graph error on the smooth nonuniform solution is O(μ exp(K_N t)). Enlarge K_N once for the fixed spatial derivative probes needed. Choose c_N>0 small enough that this error is o(b(T_μ)^N) and also o(b(T_μ)^4) to retain all positive physical sign/current and regularity margins. For example c_N=1/[2(K_N+(N+4)h+1)] suffices. The true graph still evolves from ONE exact-Gauss positive launch through a diverging physical proper age, without a replacement by a new continuum slice.

Let `F(b,x)` be any one of the regular geometric field components (normalized γ from the original flux Gram, normalized mixed expansion, or an actual scalar/vector/volume-calibrated material density). Its actual conformal expansion on the resolved compact spatial region is
    F(b,x)=Σ_(k=0)^N b^k F_k(x)+O(b^(N+1)).
One may choose finite Fourier/material region smearings or finite derivative component readings as in the previous geometry interface. To recover a coefficient one need not assume the lower-order boundary coefficients independently known exactly. Put b_μ=b(T_μ) and choose N+1 fixed distinct positive constants c_j≥1, independent of μ. On the SAME graph run observe the chosen quantity at the finite proper ages
    t_(μ,j) = T_μ − (log c_j)/h,
where b=c_j b_μ. All are within [0,T_μ] for fine enough μ. The matrix V_(j,k)=c_j^k is a fixed nonsingular Vandermonde. With the actual readings Z_j one reconstructs the coefficient arrays by
    F̂_k = b_μ^(-k) (V^(-1) Z)_k .
The ordinary remainder and actual graph comparison errors give, uniformly in the chosen spatial probes,
    F̂_k−F_k = O(b_μ^(N+1−k)) + o(b_μ^(N−k)) →0
for 0≤k≤N, INCLUDING k=N. This is a finite multi-time extrapolation from genuine propagated geometry, not an assumed infinite Taylor series or differentiation of a noisy graph signal at one epoch. At N=2 the exact three measurements at b,2b,3b satisfy Z3−2Z2+Z1=2b²F2 and Z2−Z1−3b²F2=bF1 for the quadratic part; the Lean leaf checks these explicit finite identities. General N uses only the fixed finite Vandermonde condition. Its constants may deteriorate with N, which is held fixed before choosing the actual time and width.

At each fixed finite μ all these proper ages are finite and the positive original graph path is regular. Choose a common semiclassical h_μ so finitely many corresponding bounded calibrated actual metric/constraint probes are accurate o(b_μ^N), including their normalized volume/momentum combinations. Separate identical copies or the actual single-run soft geometry instrument from canonical-dust-single-run-geometry-history.md can supply the readings; the latter uses a precision and aggregate disturbance budget chosen for this finer accuracy before the run. Their error amplification after Vandermonde inversion is included in the same o(b_μ^(N−k)) term. This realizes any fixed prescribed order of the smooth conformal future data by the actual original positive Gaussian HLL finite-time evolutions on physical refining graphs of fixed initial density/volume, not only the leading FLRW asymptotic geometry. It does not claim all boundary derivatives can be simultaneously resolved by a single fixed Planck width or by a universal μ- and N-independent protocol.

**Proof scope:** the finite Lean module checks exact Hamiltonian trace division, complete tracefree Schouten subtraction and conformal derivative cancellation, nonzero Taylor-coefficient divisor, reconstructed mass and backwards exponential reserve, and explicit second-order multi-epoch extraction. The nonlinear smooth conformal extension, all-order jet recursion, backwards analytic uniqueness, and original increasing-time graph/quantum readout are the analytic proof above.
