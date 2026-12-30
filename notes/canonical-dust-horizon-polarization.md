[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Entire true future null-front metric: quadratic roundness and cubic electric/magnetic polarization

The previous optical result recovered electric curvature from proper radial distances and matter from the complete area. We can now compute the full angular pullback of the actual late event-horizon metric. In the physically calibrated receiving directions, its ENTIRE order-b² deviation from a round de Sitter sphere cancels pointwise, not merely after area integration. Its first order-b³ tensor separates actual independent gravitational electric and magnetic Weyl data by antipodal parity. The odd term is an angular-registration shear, not an independently invariant intrinsic scalar curvature signal. This distinction is essential.

## Actual null Hamiltonian expanded in the receiving sphere parametrization

Keep the general positive-Λ Gaussian solution, b=e^(−ht), γ=γ∞+b²G₂+b³G₃+O(b⁴) and exact same future endpoint, null Hamiltonian and Riemann-normal coordinates of the previous note. At the endpoint write

    P=G₂, Q=G₃,   B=P(n,n), C=Q(n,n),
    D_i=∇_i P(n,n),    D_n=n·D,    H=∇_n P.

Use constant parallel basis at the endpoint and n unit. The actual outgoing past-null Hamilton characteristics satisfy x(0)=0,p(0)=n. The reference spatial γ∞ geodesic has x=(b/h)n,p=n constant, by Gauss' radial lemma. The small perturbation gives x−(b/h)n=O(b³), p−n=O(b³) in several angular derivatives. We need the FULL vector rather than its radial part. Because the reference normal-coordinate metric differs from I by O(b²), its spatial derivative is O(b); the δx correction to metric is O(b⁴), and the linearized reference covector derivative evaluated at δx starts O(b³). The leading covector correction comes from the actual b² metric perturbation:

    p' = b² D/(2h)+O(b³),    p=n+b³ D/(6h)+O(b⁴).

In the velocity γ^-1 p/|p|_γ, the covector correction is projected perpendicular to n and the inverse metric correction is −δγ n+(δγ(n,n)/2)n. The b² term evaluated along x=(b/h)n has its further b³ spatial piece b³ H/h. Thus integration over b gives, with all angular derivatives needed for the surface metric and curvature,

    x(b,n) = (b/h)n
           + (b³/(3h))(B n/2−P n)
           + (b⁴/(4h))(C n/2−Q n)
           + (b⁴/h²)(D/24−H n/4+D_n n/12)
           + O(b⁵).                                             (1)

Contracting with n gives exactly the previously obtained material radius through fourth order, but (1) retains the indispensable tangential ray displacement. The three derivative terms in its last parenthesis include the nontrivial momentum correction; dropping it would give the wrong magnetic response. The angular comparison uses n as the direction label in the observer's regular orthonormal receiving sky at the future endpoint, not as an arbitrarily chosen chart of the resulting emitting sphere.

## Exact cancellation of the b² angular metric

Let σ be the standard unit-sphere angular metric of n. Take screen tangent vectors e_A,e_B perpendicular to n at the endpoint and use them to differentiate (1). The induced physical metric of the emitting front in these angular coordinates is `g^cut=(x(b,·))^*(b^-2 γ(b))`. Its natural normalization h² g^cut has leading term σ.

At order b², differentiating the first correction to x contributes (B σ_AB−2P_AB)/3; the direct physical metric contributes P_AB; and the actual intrinsic normal-coordinate curvature of γ∞ contributes −R_(A n B n)/(3h²). These terms combine to

    [B σ_AB+P_AB−R_(AnBn)/h²]/3 = 0.

Indeed in THREE dimensions the full Riemann tensor is the metric wedge with the Schouten tensor; here h² P=Schouten of γ∞ as derived from the actual dynamical constraints. Thus R_(AnBn)=h²(P_AB+Bσ_AB), without any conformal-flatness assumption. This is pointwise angular roundness through b² for the entire small positive analytic family, even where the independently measured boundary Cotton is nonzero. The earlier matter-area cancellation is consequently a particularly weak projection of this identity.

## Complete cubic tensor: retain all spatial derivatives

The first b³ even-parity contribution comes from Q:

    (C σ_AB−2Q_AB)/4 + Q_AB = Q_AB/2+Cσ_AB/4.                   (2)

For the derivative terms, let A=∇_(e_A)P(e_B,n), B'=∇_(e_B)P(e_A,n), N=∇_nP(e_A,e_B). Differentiate (D/24−Hn/4+D_n n/12) in (1). The D derivative produces (A+B')/12, Hn gives −(A+B'+2N)/4, and the projected last term gives D_n σ_AB/6. The direct metric coefficient evaluated at the true radial location contributes N. The normal-coordinate cubic intrinsic metric coefficient is −∇_n R_(AnBn)/(6h²)=−(N+D_nσ_AB)/6. Summing all these terms (the common factor for the full odd part is b³/h) gives

    N/3−(A+B')/6
      = [(∇_n P_AB−∇_A P_nB)+(∇_n P_AB−∇_B P_nA)]/6.       (3)

Products between quadratic corrections enter only at order b⁴ and are covered by the controlled remainder. Equation (3) is exactly the symmetrized magnetic Cotton projection; no derivative of the physical metric or ray position was dropped. It has vanishing screen trace by symmetry of the magnetic Weyl matrix. In the orientation of the previous tidal-boundary result, M=lim a³ Bcal=(1/h) ε∇Schouten. Consequently

    h² g^cut_AB
        = σ_AB + b³ { Q_AB/2 + Q(n,n)σ_AB/4
                + [ε_(nAi) M^i_B+ε_(nBi) M^i_A]/(6h²) }
             + O(b⁴).                                          (4)

The angular pullback under antipodal map n→−n has (2) even and (3) odd. The electric tensor E=lim a³ Ecal and matter density provide Q=−2E/(3h²)−gρ∞ I/(9h²). Thus the even part has exactly the independent electric anisotropy and dust trace, and the odd part consists solely of the independent magnetic curvature, not a classical angle distortion from the order-b² intrinsic curvature. Screen components are always paired via the differential of the antipodal map, not by subtracting coordinate chart labels. Equation (4) resolves both independent wave polarizations at real finite time along one actual original GR trajectory, through this angle-calibrated optical observable.

The magnetic matrix M is symmetric tracefree. For n=e₃ and an oriented e₁,e₂ frame, its projected odd coefficient before the common scalar is the tracefree 2×2 matrix [2 M₁₂, M₂₂−M₁₁; M₂₂−M₁₁, −2 M₁₂]. Varying n along three axes recovers all three off-diagonal entries and two independent diagonal differences. The even screen coefficients similarly recover the five E components: their screen tracefree parts for three axes give the transverse differences and off-diagonal entries, with full trace controlled by matter. This is a finite direction-resolved observable, not a general claim about all gravitational Fock modes.

## Intrinsic curvature versus sky registration

There is a crucial further invariant check. For any symmetric constant endpoint tensor Q, write its tracefree part Q_T and harmonic f(n)=Q_T(n,n), so Δ_σ f=−6 f. The even tracefree perturbation in (2) can be written

    (1/4) Hess_σ f + (3/4) f σ.

The Hessian piece is a pure infinitesimal pullback of the round sphere metric, whose scalar curvature is constant; its linearized intrinsic scalar response is zero. The conformal piece changes scalar curvature by −(Δ_σ+2)(3 f/4)=3f. The isotropic Q trace piece of (2) is (tr Q/4)σ and contributes −tr Q/2. In contrast, for the magnetic quadratic harmonic m(n)=M(n,n), (3) is a constant multiple of the Lie derivative Lie_(J grad m) σ, with J the spherical ninety-degree rotation. This follows from Hess m=2 M_AB−2m σ_AB, ∇J=0 and the symmetric combination J_A^C M_CB+J_B^C M_CA. Its intrinsic linearized scalar curvature is also zero. Therefore the actual unparametrized horizon surface has intrinsic scalar curvature

    R_cut(n) = 2 h² + b³[−2 E(n,n)+g ρ∞(x₀)/6] + O(b⁴)

with no odd cubic intrinsic scalar signal. The magnetic datum in (4) is instead genuinely resolved by the induced metric as a function of the calibrated receiving direction sphere, i.e. intrinsic neighboring emission distances versus known initial angular separations. A bare unlabeled two-sphere metric cannot independently infer this odd shear. The angle calibration is geometric: choose the receiving observer's orthonormal spatial frame and label arriving rays in that frame (or transport the frame from the marked material coframe). All phase-space gauge rotations of that frame simply rotate the complete direction labels and the recovered tensor, leaving the calibrated statement covariant. This is a spacetime optical test; no external gauge-internal direction is treated as a gravitational observable.

These results make the previously constructed actual pure electric (U=0,V≠0) and pure magnetic (V=0,U≠0) positive exact-boundary families distinguishable by independent null-surface observables. In the magnetic family, the intrinsic curvature quadrupole of the horizon cut vanishes at this order but its direction-registration shear does not whenever Cotton is nonzero. They have fixed total initial material mass and volume; the signals do not reduce to different homogeneous cosmological parameters.

## Finite-epoch original graph reconstruction

The previous actual graph-to-null-cone comparison extends with the needed finite angular derivatives, because we have spare spatial analytic derivatives in the uniform normalized HLL comparison and can differentiate the regular null Hamilton ODE a fixed number of times. Use the same finite future epoch T_f and steadily increasing emission T_e< T_f/4, with b_f=o(b_e⁴). The orthonormal receiving frame at the REAL T_f can be taken by normalizing the measured metric there; it differs from the conformal endpoint frame by O(b_f²) and the null front data from omitting the future interval by O(b_f). These give normalized angular metric and finite curvature reconstruction errors o(b_e³) after dividing by the O(b_e) leading front scale, exactly as in the earlier radius/area argument. Higher spatial-derivative uniform accuracy and sufficiently dense finite sampling reconstruct the needed finite derivatives; choose c smaller if necessary and the established diagonal ħ_μ for the finite quantitative readouts. The null-propagation and optical data are postprocessed from the single original graph history over finite true proper times, not from a second choice of clock or by substituting the prescribed asymptotic metric for the actual evolved geometry. At these epochs the parity-separated intrinsic/electric and angle-registration/magnetic observables of (4) have resolved finite normalized responses in probability. The calculation does not claim an exact finite-lattice Maxwell Hamiltonian or a fixed-ħ limit.

**Proof scope:** stock Lean checks the complete rational coefficients of the tensor cancellation, Cotton sum, trace, parity and intrinsic curvature/electric scalar. The detailed null ODE, normal-coordinate curvature expansion, full tensor evaluation and original graph optical comparison are analytic proofs above.
