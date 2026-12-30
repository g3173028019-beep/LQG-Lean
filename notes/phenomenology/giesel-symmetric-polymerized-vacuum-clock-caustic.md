[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Symmetric LQC polymerized vacuum: finite metric curvature does not give a regular mimetic clock or a smooth bounded-branch spacetime bounce

Use K. Giesel, H. Liu, P. Singh, S. A. Weigl, [arXiv:2405.03554v1 (06 May 2024)](https://arxiv.org/html/2405.03554), published [PRD 111,064064 (2025)](https://doi.org/10.1103/PhysRevD.111.064064), §3.2 conserved mass and LTB coordinates, §4.1.1 standard symmetric LQC branch, exactly Eqs.(57)–(67). This is the actual class II∩III local effective model and corresponding mimetic embedding, not the different 2024 Han–Liu Hamiltonian or the 2025 AB scale-independent model. The source correctly finds finite limiting metric Ricci and Kretschmann scalars for symmetric vacuum at r_min. We establish an independent physical limitation: the physical scalar clock congruence has an invariant caustic at finite proper time there, other causal geodesics reach the limiting surface in finite parameter, and a regular nondegenerate completion that remains entirely inside the same bounded positive-mass branch r≥r_min cannot be achieved by gluing the contracting and expanding copies without a geometric thin shell. A formal metric-only static extension to smaller r exists, but cannot retain the same real unit stationary mimetic scalar or bounded mass-conserved branch. We do not contradict the paper's true finite curvature formulas or its piecewise canonical shell trajectory.

## 1. Actual original vacuum trajectory and invariant physical-clock caustic

Let α=α_Δ>0 and r_s=2Gm>0 in the actual class II∩III vacuum; source Eq.(57) gives F(b)=sin²(α b)/α² and conserved mass identity r_s=R³ F(b) from Eq.(43). Its exact positive-radius marginal vacuum LTB solution is Eq.(63) with M(x)=m:
    R(z)=r_* [1+9 z²/(4α²)]^(1/3),   r_*=(r_s α²)^(1/3)>0,
    z=x−t
after choosing the allowed residual radial gauge s(x)=x. The classical LTB condition of the model is g_Δ=1, so the genuine physical spacetime metric on each nondegenerate side z≠0 is
    ds²=−dt²+R_z² dx²+R²dΩ² .
Its physical dust/mimetic clock is T=t, with normalized geodesic flow u^μ=(∂t)^μ, even in the formal polymerized vacuum where the dust stress density is zero; the scalar supplies the deparametrized clock and corresponding mimetic potential (62). The matter-density limit at a vacuum caustic cannot by itself establish regularity of that scalar congruence.

At the limiting radius z→0, the exact analytic expansion is
    R=r_*[1+3 z²/(4α²)+O(z⁴)],
    R_z=(3r_*/(2α²))z+O(z³),
    R_zz=3r_*/(2α²)+O(z²) .
Thus every comoving clock geodesic at x fixed reaches its positive minimum areal radius in finite proper time. The local LTB determinant is degenerate at that event; we now examine coordinate-invariant fields rather than infer a singularity from the determinant alone. On either regular side the expansion scalar of the physical clock congruence is exactly
    Θ=∇_μ u^μ=∂t log(|R_z|R²)
       =−R_zz/R_z−2R_z/R
       =−1/z+O(z).
This is invariant under a coordinate transformation of the metric and clock. The transverse angular rates ∂t R/R stay small and the radial rate ∂t log|R_z| diverges. In an orthonormal comoving frame the eigenvalues of ∇u are H_r=−R_zz/R_z and H_⊥=−R_z/R (two angular), so the additional scalar
    (∇_μ∇_ν T)(∇^μ∇^ν T)=H_r²+2H_⊥²
      =1/z²+O(1)
also diverges. Here ∇T=−u_μ and ∇u has only spatial components because the proper-time flow is geodesic. The Hessian scalar and expansion therefore provide a direct physical caustic obstruction to a C² mimetic-scalar extension at the actual finite-time endpoint, even though the curvature tensors of the **metric alone** may remain finite. This is particularly important in the reconstructed potential depending on the second derivatives of T (source §3.5 and Eq62). It is not an ordinary matter-density blow-up in a vacuum where M'=0, and it does not deny the original finite geometric Ricci and Kretschmann limits in Eq.(66),(67).

## 2. Actual static metric patch: finite-affine endpoint of nondust geodesics

On the contracting side R_z>0, transform to areal radius r=R(z), dr=R_z(dx−dt). The metric becomes
    ds²=−f dt²+2G_r dt dr+dr²+r²dΩ²,
    G_r=R_z, G_r²=r_s/r−α² r_s²/r⁴,
    f=1−G_r²=1−r_s/r+α²r_s²/r⁴ .
This is precisely the source's Schwarzschild-like metric Eq.(58), in an ingoing Painlevé-type chart, and locally diagonalizes for f>0 near r_* to
    ds²=−f d𝒯²+f^(-1) dr²+r²dΩ² .
Here 𝒯 is the static Killing time, not the physical mimetic scalar T. Importantly,
    f(r_*)=1,   f'(r_*)=−3 r_s/r_*²<0 .
Thus a genuine regular static metric neighborhood of the endpoint has finite Riemann components, and the original branch r>r_* is untrapped sufficiently near it. Any future inward radial null geodesic with positive Killing energy E satisfies dr/dλ=−E (unit affine normalization conventional), hence reaches r_* in finite affine length. Similarly a radial timelike geodesic of Killing energy E>1 satisfies (dr/ds)²=E²−f, with inward speed tending to √(E²−1)>0; it reaches r_* in finite proper time. These actual nondust geodesics are distinct from the E=1 comoving dust congruence, whose speed tends to zero and which can turn at r_* in the analytic static metric. Finite curvature on an individual comoving dust trajectory does not establish vacuum geodesic completeness. The physical clock Hessian already diverges across the surface for the original branch; radial nondust geodesics show it is reachable transversely, not a boundary infinitely far away.

## 3. No regular same-branch completion by folding two copies at the positive minimum radius

The exact bounded polymerization and conserved mass require r_s=R³ F(b) with F(b)≤1/α². Therefore every regular point of this **same** marginal vacuum branch with fixed positive m satisfies R≥r_*. Both contracting and expanding pieces of the canonical LTB solution meet at its equality. Suppose one attempts a nondegenerate smooth spherically symmetric completion by attaching those same pieces at the limiting sphere while keeping R≥r_*. The geometrical areal radius R is a C¹ positive scalar if the metric is C¹ and nondegenerate there (it is the positive square root of the area of the symmetry orbit divided by 4π). At an interior minimum of this scalar one has ∇R=0. But on approach from the actual branch,
    (∇R)²=f(r)→1
as r↓r_*. Continuity of a C¹ metric and scalar would require the same nonzero invariant at the alleged regular minimum, contradiction. This already forbids a regular same-domain vacuum bounce interpretation of the two pieces, independently of the scalar-clock divergence.

The distributional geometric version is explicit. To join two copies r≥r_* at the timelike hypersurface r=r_* (since f(r_*)=1), choose Gaussian unit normal increasing from the first side to the second. Since r is decreasing towards the seam on one side and increasing away from it on the other, the normal derivatives of areal radius are −√f(r_*)=−1 and +√f(r_*)=+1. Then the angular extrinsic curvature K_AB=r_* n(r)γ_AB has jump 2r_* γ_AB. Its nonzero magnitude cannot be changed by a radial parameter, an orientation convention common across the whole junction, or a constant time rescaling. Thus this folded minimal-radius construction necessarily has distributional metric curvature (a geometric thin shell), not a Darmois-type regular completion. We use the geometric junction invariant rather than invoking the GR Israel surface stress equation as an assumed field equation of this modified model. If one nevertheless interpreted the jump in Einstein units it would produce the familiar negative spherical throat surface density, but that interpretation is not needed here.

This does not prohibit a continuation into regions with R<r_* in a *different* model or sector. In fact a purely formal analytic extension of the diagonal metric using that same function f(r) is possible on a neighborhood of r_* into r<r_*: no metric coefficient singularity exists at r_*. However that continuation is no longer the real fixed-mass bounded-polymerization marginal vacuum branch, since r_s/R³ exceeds 1/α² immediately below. The distinction between the piecewise shell trajectory in degenerate LTB coordinates, a metric-only static extension and a regular effective solution with the same scalar and Hamiltonian is essential.

## 4. The formal static extension also cannot keep the same real stationary unit mimetic clock

On either regular static region where the original clock scalar is reconstructed, the Killing vector ∂𝒯 (equal to ∂t+∂x in LTB coordinates with orientation chosen) has unit clock derivative. One may write the actual scalar on the contracting side as
    T=𝒯 + ∫^r G_r(ρ)/f(ρ) dρ .
The gradient normalization of the mimetic field g^(μν)∂_μT∂_νT=−1 then yields, more generally for a stationary scalar of the same Killing normalization,
    (∂r T)²=(1−f)/f² .
For r<r_* sufficiently close, the analytic static f satisfies f>1 because f'(r_*)<0. Therefore the right-hand side is strictly negative, ruling out any real stationary unit clock extension with this normalization on that side. This is consistent with G_r losing reality and with the conserved-mass sine bound. Even a nonstationary C² scalar extension agreeing with the *existing* physical clock along z>0 cannot have bounded Hessian there, by the invariant divergence in §1. Allowing caustics, weak solutions or different clock sectors would require a separate demonstration of their equations and junction regularity. We do not assert these alternatives are impossible in all generalized effective models.

The original paper's §4.1.1 demonstrates no central/Schwarzschild curvature divergence in the symmetric vacuum through the limiting radius, and explicitly identifies the two analytic monotonic phase-space branches and their unique Schwarzschild-like metric. That narrow statement is correct and is preserved. This analysis identifies the missing issue if such a result is interpreted as a physical nondegenerate complete symmetric **mimetic vacuum** bounce without extra interface or branch physics. The positive minimum radius and the finite scalar curvatures alone are insufficient. It also differs from the asymmetric bounce curvature singularity explicitly recognized by the authors in §4.1.2 (78); here the obstruction exists even though the metric scalar invariants remain finite on approach.

Proof status: stock GieselSymmetricVacuumClockCaustic checks finite algebra of the limiting metric numerator, forbidden real stationary-clock numerator and nonzero angular derivative jump. The exact proper-time expansion, Hessian scalar divergence, static geodesic completeness test and C¹ invariant gluing obstruction above are analytical. The underlying class II∩III Hamiltonian and mimetic scalar are retained, and no full build or numerical solution beyond their exact published trajectory is required.
