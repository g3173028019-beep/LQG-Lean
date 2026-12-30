[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Asymmetric class II∩III LQC vacuum: two published formula corrections, exact physical tidal strengths, and the unchanged singularity conclusion

Use Giesel–Liu–Singh–Weigl [arXiv:2405.03554v1 (06 May 2024)](https://arxiv.org/pdf/2405.03554v1), §4.1.2 Eq.(68)–(78), and the [APS author-accepted manuscript](https://link.aps.org/accepted/10.1103/PhysRevD.111.064064) dated 18 February 2025, published as PRD 111,064064 on 21 March 2025. Both PDFs actually print the two audited expressions below; this is not an HTML equation-rendering error. The accepted manuscript numbers the relevant parametric solution (4.19) and curvature asymptotic (4.22). For the exact original asymmetric Thiemann-inspired LQC class II∩III vacuum, the printed parametric radius has a factor-two error in R³ relative to the same paper's conserved mass and Schwarzschild limit, and the printed leading Ricci pole has the wrong sign relative to the actual metric and their own symmetric convention. The Kretschmann blow-up coefficient is correct and their stated vacuum curvature singularity remains correct. We also independently establish the different tidal and affine strengths along actual radial physical geodesics, distinguishing a weak finite-affine transition from a smooth regular bounce.

## 1. Exact mass normalization from the original polymerization, not the printed radius

Let a=α_Δ>0, γ>0, A=1+γ², D=1+2γ², r_s=2G_N m>0. In source Eq.(68) set θ=aγ b and
    F(b)=sin²θ [1−A sin²θ]/(a²γ²).
The exact class II∩III conserved mass relation from their Eq.(43) is
    R³ F(b)=r_s .
The original radial modified Friedmann dynamics in the same reconstruction (53 and Fig.3) is Ṙ/R=−F'(b)/2, with F' denoting derivative with respect to b. It preserves the above conserved mass and gives ḃ=3F/2 wherever F'≠0 and F>0, with continuation at the bounce by the actual smooth phase evolution. These equations are consistent with the source Eq.(69) squared static branch. They are the reference equations used here; no new mass convention is inserted.

On the physical branch 0<sin²θ<1/A, introduce the parameter η=(2aγ/3) cot θ. Then
    w=sin²θ=4a²γ²/(9η²+4a²γ²),  η>2aγ²/3,
    F=4(9η²−4a²γ⁴)/(9η²+4a²γ²)² .
The exact time equation follows by differentiating η in the original dynamics:
    dη/dt=−(1−A w),
    d(s−t)/dη=1/(1−Aw)
      =1+B μ/(η²−μ²),   μ=2aγ²/3, B=2a A/3 .
Its integrated primitive is exactly the source's printed time relation
    z=s−t = η−B atanh(μ/η)
(up to the same freely absorbed integration constant). This part of their Eq.(75) is correct in the original Friedmann system.

But the original mass relation then uniquely fixes
    R³ = r_s (4a²γ²+9η²)² / [36η²−16a²γ⁴] .
The source arXiv Eq.(75) and APS author-accepted Eq.(4.19) instead print the denominator 18η²−8a²γ⁴ with the numerator 2GM(x)=r_s in the vacuum, a factor of two in R³. It cannot be rectified by a time integration shift. Substituting the printed result into R³F gives 2r_s, not the original r_s. Two separate checks:
* Maximum F_B=1/(4a²γ² A), at η0=(2aγ/3)√D. Thus the original conserved minimum radius satisfies r_B³=4a²γ² A r_s. The printed expression gives 8a²γ² A r_s. The accepted paper's following textual minimum-radius formula itself corresponds to the correct 4a²γ² A r_s, confirming the internal inconsistency.
* As η→∞ on the classical branch, z∼η. The original Schwarzschild/Lemaître equation in source Eq.(12) gives R³∼(9/4)r_s z². The printed expression gives (9/2)r_s z². The corrected one recovers 9/4 exactly.

One might rescale the mass parameter by 1/2 in only that one formula, but the paper identifies the same M(x) and r_s=2GM(x) across these equations. We preserve this common conserved mass label. The underlying F, the branch metric dependence and the time primitive do not need to be changed. In particular the correction to R³ is a global constant scale factor relative to the printed trajectory, so logarithmic radial-time ratios are unaffected; no new singularity is manufactured by the normalization correction.

## 2. Exact static branch differentiability and signed Ricci coefficient

Use z−z0 as the proper marginal time-offset coordinate, where z0=z(η0) and δ=η−η0. The exact time primitive gives
    z_η(η0)=2,     z_ηη(η0)=−3√D/(aγ A) .
For the corrected R³ function in §1 one obtains by direct differentiation and the chain rule
    R_z(z0)=0,
    R_zz(z0)=3 r_B D/(8 a²γ² A²)>0,
    R_zzz(z0)=−27 r_B √D/(32 a³γ A³)≠0 .
These coefficients can be derived by differentiating R³ before taking the cube root (the first derivative vanishes at the extremum) and using z_η=2. In particular their ratio has the simple exact sign
    R_zzz/R_zz=−9γ/(4 a A √D) .
A separate symbolic differentiation of the printed and mass-corrected R functions confirmed the ratio (the constant radius scale cancels). A 50-digit numerical sanity check at a=1,γ=.2375 gave δ R_4→−0.47951718097, agreeing with the same analytic signed expression; it is not the proof.

For vacuum in this compatible marginal sector the actual LTB metric is −dt²+R_z²dx²+R²dΩ² and each side of the minimum can be represented in areal static coordinates by f(r)=1−R_z². On a regular monotone branch,
    f'(r)=−2 R_zz,     f''(r)=−2 R_zzz/R_z .
These follow by d/dr=(1/R_z)d/dz. Because z−z0=2δ+O(δ²), one has R_z=2 R_zz(z0)δ+O(δ²). The original metric's Ricci scalar in the convention also used by the source symmetric case is
    R_4=−f''−4f'/r+2(1−f)/r²
       =2 R_zzz/R_z+8 R_zz/R+2(R_z/R)² .
The leading coefficient is therefore **negative**:
    R_4 ∼ −9γ/[4a(1+γ²)√(1+2γ²)(η−η0)] .
The arXiv Eq.(78) and APS accepted Eq.(4.22) print the plus sign. This is not a choice of curvature convention: the same expression gives R=−6/a² in the symmetric standard-LQC vacuum member, exactly matching their Eq.(66), and our prior direct static calculation agrees. On the contracting branch η>η0 the pole is negative; on the expanding branch it has the opposite sign. In contrast the actual Kretschmann leading term is f''²:
    K ∼ 81γ²/[16a²(1+γ²)²(1+2γ²)(η−η0)²] .
This is exactly the positive coefficient printed. Hence the author's main conclusion of a genuine shell-crossing-type divergent vacuum metric curvature is preserved; the printed signed Ricci coefficient and mass normalization should be corrected. The source's characterization of the divergence power is also consistent.

Write q=z−z0, R_B=r_B, A₂=R_zz(z0)/2>0, A₃=R_zzz(z0)/6≠0. Then locally
    R=r_B+A₂ q²+A₃ q³+O(q⁴).
With y=r−r_B↓0 on each branch, R_z²=4A₂ y+[8 A₃/√A₂] sign(q) y^(3/2)+O(y²), so
    f_±(r)=1−4A₂ y ∓ (8A₃/√A₂)y^(3/2)+O(y²).
The static branch metrics share f and f' at the limiting radius, but their curvature second derivative diverges with opposite signed branch coefficients. They are each C¹ with Hölder-1/2 first derivative at the one-sided boundary (not C²). A formal metric-only extension to smaller r with suitable C¹ matching is not a solution of the same bounded mass-conserved branch. Joining two copies r≥r_B as a smooth minimum remains obstructed by (∇r)²→1 and the nonzero angular extrinsic-curvature jump, exactly as proved independently for the symmetric branch (giesel-symmetric-polymerized-vacuum-clock-caustic.md). This asymmetric result adds intrinsic curvature singularity, so cannot be repaired merely by a smooth change of physical clock coordinates.

## 3. Tidal strength along actual physical observers (not inferred just from coordinate poles)

On each monotone static side f(r_B)=1, finite f', and f>0 sufficiently close to r_B. A radial null geodesic of nonzero Killing energy E has dr/dλ=±E, so reaches the radius r_B after a finite affine interval transversely. A radial freely falling timelike observer with E>1 satisfies (dr/dτ)²=E²−f with nonzero limiting radial speed, hence also reaches the same minimum after finite proper time with y=r−r_B proportional to its remaining proper time. These observers are not the special marginal E=1 comoving dust congruence.

For the spherically symmetric static metric with f and inverse f, the parallel-propagated radial timelike tidal eigenvalues are f''/2 in the longitudinal radial direction and f'/(2r) in the two transverse directions (rotation and radial boosts leave these particular tidal expressions invariant; this follows directly from the warped-product curvature and normalization of a radial geodesic). Thus on a transverse E>1 radial timelike approach the only divergent tidal magnitude is of order y^-1/2, equivalently remaining proper time^-1/2, and its single and double proper-time integrals are finite. The Kretschmann scalar itself behaves as y^-1, also demonstrating why the source's δ^-2 divergence should not be interpreted as δ being the affine parameter of all causal observers. On a true radial null principal direction, the screen tidal components actually vanish on each regular side: the cross-sectional radius is r(λ) affine linear, and the angular Jacobi vector generated by spherical rotation has magnitude r(λ) and satisfies zero second affine derivative. Spherical isotropy then forces the screen tidal operator proportional to the identity with zero proportionality at these regular points. This does not negate the full invariant curvature divergence; it shows specifically that the radial null transverse tidal focusing is not a blow-up of the same coordinate power.

For the actual comoving marginal E=1 dust observer, the radius instead approaches quadratically, y∼A₂(z−z0)². Its proper time to the bounce is |z−z0|, so f''/2 has magnitude proportional to 1/|τ_B−τ|, with the single absolute tidal integral logarithmically divergent but the double weighted integral finite. This is distinct from the transverse radial geodesic behavior. The same physical mimetic clock Hessian obstruction from the symmetric case also holds, since R_z∼2A₂(z−z0), hence clock congruence expansion Θ=−R_zz/R_z−2R_z/R∼−1/(z−z0).

A direct geodesic-deviation criterion confirms that the timelike singularity is Tipler-weak, rather than merely assigning the word weak to the power of a scalar invariant. In a parallel-propagated radial frame the independent scalar Jacobi equations along the above radial timelike observers are
    J̈_i = −𝒯_i(τ) J_i ,
where 𝒯_i are the actual diagonal tidal coefficients. Let s=τ_B−τ>0 and choose a regular initial point s=s_0 sufficiently close to zero. For every component on the comoving approach, |𝒯_i(s)|≤C/s for some fixed C (for the transverse approach an even better bound holds). Choose scalar Jacobi solutions with J_i(s_0)=0 and derivative with respect to increasing proper time equal to one there. The exact Volterra equation is
    J_i(s)=s_0−s−∫_s^{s_0}(v−s)𝒯_i(v)J_i(v)dv .
The kernel on 0≤s≤s_0 has sup-integral ≤C s_0; for small s_0 this is a contraction on bounded continuous functions including the endpoint. Therefore J_i(0)=s_0+O(s_0²)>0. Choosing orthogonally directed initial derivatives gives an independent Jacobi triad vanishing at the *same* earlier point, with positive finite volume limit as the actual singularity is approached. Hence the singularity is not Tipler-strong along these radial timelike approaches. We do not identify the single absolute tidal integral criterion alone with a full Królak-strength classification. Unlike the earlier AB no-crossing central example, this particular asymmetric minimum has genuine curvature divergence but need not crush every initially independent Jacobi volume. The authors' qualitative weak-singularity assessment is thus supported by a physical geodesic-strength calculation, while their two specific formula mistakes are corrected.

Proof status: stock GieselAsymmetricVacuumMassTides checks finite denominator factor, bounce coefficient algebra, signed numerator and power identities; the original mass-conserved trajectory derivation, symbolic derivative, static curvature, affine/tidal estimates and Jacobi Volterra argument are analytical. All conclusions refer to the actual source branch in both 2024 preprint and 2025 author-accepted manuscript, not to arbitrary asymmetric LQC scenarios or full LQG.
