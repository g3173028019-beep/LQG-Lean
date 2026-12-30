[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine anisotropic LQC bounce has a state- and renormalization-independent integrated conformal trace anomaly

This is distinct from the isotropic conformal-vacuum energy calculation in lqc-conformal-vacuum-anomaly.md. Use the actual standard improved Bianchi-I effective Hamiltonian massless-scalar family proved in standard-bianchi-maxwell-axial-scattering.md, from Wilson–Ewing [arXiv:1711.10943](https://arxiv.org/abs/1711.10943), §III.A Eq.36 with unit proper lapse. It is the exact globally defined near-isotropic family with true directional rates and both generalized Kasner ends, not a prescribed anisotropic metric. Ordinary conformal free matter in any admissible Hadamard state is considered on this fixed effective spacetime. We derive a strictly positive integrated trace anomaly per unit comoving cell for every sufficiently small nonzero trace-free anisotropy, independent of the finite R² ambiguity and independent of the state. Its exact leading quadratic coefficient is calculated from the original Hamiltonian trajectory. This is not an assumed semiclassical feedback equation.

## 1. True family, asymptotics and invariant trace formula

Write ds²=−dt²+Σ a_i²(t)dx_i², v=a_1a_2a_3, H_i=dot a_i/a_i, Θ=ΣH_i. The actual Hamiltonian construction gives positive a_i and v for all proper t, smooth dependence on small trace-free constant offsets q_i=ε d_i, Σd_i=0, and both t→±∞ ends
    v=Θ(|t|), H_i=K_i^±(ε)/t+O(t^-2),
    dot H_i=−K_i^±(ε)/t²+O(|t|^-3),
with differentiated field/parameter estimates from the phase and volume quadrature. The constants K_i^± are near 1/3. The common coordinate normalization at the bounce is a_i(0)=a_B. Let t_B=γ√Δ/3 at ε=0 and x=t/t_B. The exact isotropic trajectory is a=a_B(1+x²)^(1/6), H=x/[3t_B(1+x²)].

For real massless conformal scalar species, the ordinary conserved four-dimensional trace on a smooth Lorentzian geometry in −+++ convention has the form
    T=<T^a_a>=c_W C_{abcd}C^{abcd}−A_E E₄+B □R,
where c_W=N/(1920π²)>0, A_E=N/(5760π²)>0 for N real scalars, and B is freely shifted by the allowed local curvature-squared counterterm. The fixed coefficients follow from the standard conformal anomaly, e.g. [Meda–Pinamonti–Siemssen 2007.14665, Eq.17 and v₁](https://arxiv.org/html/2007.14665) and [del Río et al. 1703.00908v2, 105–106](https://arxiv.org/html/1703.00908v2). B is retained arbitrary, and any equivalent state-independent lower-dimensional Newton/cosmological renormalizations are taken fixed. For massless conformal matter the trace itself is independent of the Hadamard state (although the full stress need not be). We do not assume the absence of particle creation on anisotropic trajectories.

In diagonal Bianchi I the Euler density is exactly
    E₄=8[(dot H₁+H₁²)H₂H₃ + H₁(dot H₂+H₂²)H₃
          + H₁H₂(dot H₃+H₃²)]
       = (8/v) d(v H₁H₂H₃)/dt.
For instance, in an orthonormal frame the only independent Riemann sectional components are R_{0i0i}=−(dot H_i+H_i²), R_{ijij}=H_iH_j (i≠j), and substitution in E₄=Riem²−4 Ric²+R² gives the three cross-sectional products. Their equality to the derivative follows by dot v/v=Θ, as also recorded in finite Lean arithmetic. For homogeneous curvature R, □R=−(R_ddot+ΘR_dot)=−v^-1 d(v R_dot)/dt. Both full proper-time spacetime integrals per comoving spatial cell vanish exactly:
    ∫_ℝ v E₄ dt= 8[v H₁H₂H₃]_{−∞}^{+∞}=0,
    ∫_ℝ v □R dt=−[v R_dot]_{−∞}^{+∞}=0.
Indeed v=O(|t|), H_i=O(|t|^-1), curvature R=O(|t|^-2), dot R=O(|t|^-3) on the actual asymptotic solutions, with all quantities smooth in the interior. Thus this integrated anomaly has no R² scheme dependence whatever. No arbitrary cutoffs on the contracting/expanding branch are taken.

## 2. Weyl invariant has a positive structure on the actual diagonal homogeneous family

Relative to the physical comoving tetrad the magnetic Weyl tensor is identically zero in diagonal spatially homogeneous Bianchi I: the mixed components C_{0ijk} vanish because the spatial metric and extrinsic curvature are diagonal and independent of spatial coordinates. The electric Weyl tensor is diagonal, with entries
    E_i=C_{0i0i}=−dot H_i−H_i²+(1/2)R_ii−(1/2)R_00−R/6,
where in this tetrad R_00=−Σ(dot H_j+H_j²), R_ii=dot H_i+Θ H_i. This follows directly by trace subtraction of the actual Riemann tensor, and its sum is zero. The standard Lorentzian electric/magnetic decomposition yields C_{abcd}C^{abcd}=8Σ E_i² because the magnetic part vanishes. Equivalently square the diagonal electric trace-free components and their uniquely determined spatial Weyl partners: all terms have an even number of time indices. Hence
    ∫_ℝ v T dt=8 c_W∫_ℝ v Σ E_i² dt ≥0
on the actual family, regardless of state or B. The integral converges absolutely by E_i=O(|t|^-2), v=O(|t|); strict positivity requires a genuine nonzero Weyl component rather than just anisotropic notation, which is established next from the original Hamiltonian.

## 3. Exact small-anisotropy coefficient derived from the true phase equation

In the actual background solution of standard-bianchi-maxwell-axial-scattering.md, write β_i=log a_i−(log v)/3. The Hamiltonian phases b_i=u+q_i y have no first-order mean/volume change for trace-free offsets, and its explicit directional rate variation integrates with β_i(0)=0 to
    β_i(t)=ε d_i F(x)+O(ε²),
    F(x)=[asinh x+x/√(1+x²)]/3.
This follows from γ√Δ dot β_i=(1+sin² u₀)ε d_i y₀+O(ε²) on the actual mean solution, where sin u₀=y₀=(1+x²)^-1/2, and no external trial shear is introduced. Thus H_i=H+ε d_i dot F+O(ε²), Θ=3H+O(ε²), and scalar/R_00 first variations vanish by Σd_i=0. Substitution in the electric trace subtraction gives the exact first-order physical components
    E_i=−(ε d_i/2)(F_ddot+H F_dot)+O(ε²).
Now
    F_x=(x²+2)/[3(1+x²)^(3/2)],
    F_xx=−x(x²+4)/[3(1+x²)^(5/2)],
so with the actual isotropic H,
    F_ddot+H F_dot=−2x(x²+5)/[9t_B²(1+x²)^(5/2)],
    ∂ε E_i|₀= d_i x(x²+5)/[9t_B²(1+x²)^(5/2)].
For any trace-free vector d not identically zero this electric curvature is nonzero at any fixed x≠0 for at least one i. Smooth perturbation then implies strictly positive integrated anomaly for every sufficiently small nonzero ε along that actual direction.

More precisely the full leading coefficient can be integrated, not just proved positive from a compact interval. The explicit phase quadrature discussed earlier makes H_i, dot H_i smooth in ε at each t and yields uniform parameter-derivative bounds O(|t|^-1), O(|t|^-2) respectively on the physical tails. Since the isotropic E_i is zero, E_i/ε is uniformly O((1+t²)^-1), and v/(1+|t|) bounded uniformly for small ε. These estimates are also obtained by differentiating the convergent asymptotic expansions H_i=K_i(ε)/t+O(t^-2) at fixed physical t; the coefficients and the remainders are smooth in ε. They give a uniform integrable bound O(|t|^-3) on the quadratic integrand divided by ε², allowing dominated convergence over the entire trajectory, not just a compact-time Taylor approximation. At ε=0 v=a_B³√(1+x²). Hence
    ∫_ℝ v C² dt
      = [8 a_B³ ε² Σd_i²/(81 t_B³)]
        ∫_ℝ x²(x²+5)²/(1+x²)^(9/2) dx + o(ε²).
The exact elementary beta moments in this integral are
    ∫ x²/(1+x²)^(9/2) dx = BETA(3/2,3)=16/105,
    ∫ x⁴/(1+x²)^(9/2) dx = BETA(5/2,2)=4/35,
    ∫ x⁶/(1+x²)^(9/2) dx = BETA(7/2,1)=2/7,
all over ℝ. Expanding x²(x²+5)²=x⁶+10x⁴+25x² gives total 110/21. We obtain the exact leading state- and R²-scheme-independent anomaly:
    ∫_ℝ v <T^a_a> dt
       = (880/1701)c_W (a_B³/t_B³) ε² Σd_i² + o(ε²)>0.
The units are the integration over one comoving cell with physical volume factor v and proper time dt; rescaling the fiducial spatial coordinate cell rescales the per-cell integrated observable consistently. Since c_W>0 this result cannot be canceled by changing the finite curvature-squared renormalization coefficient, changing the incoming conformal Hadamard state, or dropping particle creation. The isotropic special case is exactly zero for the integrated trace (its Euler and □R contributions integrate to zero and Weyl vanishes), in contrast to the earlier nonzero local renormalized isotropic vacuum response.

## Scope

This is a genuinely geometric, state-independent conformal matter source integrated over an actual anisotropic effective LQC trajectory, and a mathematically controlled distinction from exact isotropy. It does not determine the trace-free part of the anisotropic stress, full backreaction or the physical uncertainty once quantum metric fluctuations are included. The finite BianchiConformalAnomaly.lean sibling checks the local Euler derivative factorization and exact leading beta arithmetic; the actual curvature, Hamiltonian parameter estimates and anomaly integration are analytic proofs.
