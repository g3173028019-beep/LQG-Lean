[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Resolve the actual transverse tidal pulse into a finite stretching / large relative-velocity Jacobi transfer

In the original AOS effective metric the ordinary equatorial capture family with e=1, ℓ=η m>0 (e.g. η=1 at exterior r=4m) experiences a parallel-propagated polar tidal component growing like d^-2∝m^(4/3) and a short proper-time integral growing like d^-1, as proved in aos-parallel-tidal-observer.md. A large curvature component alone does not determine relative displacements. Here solve one **actual screen Jacobi equation exactly** using rotational symmetry, then take the original area-gap macroscopic limit. It is the same physically captured geodesic, not a locally manufactured boosted congruence.

Let T_*=log(q)/2, d=γ²δ_b², N₀²=γ²Δ/(4π). Choose a fixed U>0 and follow the geodesic in its physical infalling orientation T=T_*+U to T=T_*−U. Let j be the polar Jacobi coefficient in the parallel frame n=r⁻¹∂θ, and dot j its proper-time derivative (initial separation and covariant relative velocity in that screen). In the rescaled initial/final data (j,d dot j), the exact transfer matrix converges as m→∞ to the finite positive symplectic matrix
    [ A_U  B_U ]
    [ C_U  A_U ],
    A_U = 1+4 tanh(2U) tanh(U/2),
    B_U = [4 N₀ cosh(2U) sinh(U/2)]/(√2 η),
    C_U = (A_U²−1)/B_U ,
with determinant one. Thus an initially parallel transverse separation (dot j=0) stretches by a finite factor A_U>1 across this shrinking transition window, but emerges with a covariant relative velocity per unit initial separation proportional to d^-1 with nonzero coefficient C_U. For a fixed U=1/8 the stretching factor is about 1.061; for increasingly large fixed U taken **after** the macroscopic limit it tends to five. This explicitly resolves the distinction between large tidal force and actual Jacobi displacement: not every tidal amplitude divergence implies displacement divergence over a shrinking time. Nor does finite displacement imply uniformly bounded exit relative velocity or absence of strong focusing effects subsequently. This is linearized polar geodesic separation, not a finite-size material model.

## 1. Exact screen Jacobi fundamental solutions

For an equatorial timelike geodesic in any smooth spherical warped-product spacetime, rotations of the plane of that geodesic are isometries. Infinitesimal rotation about either of two independent equatorial axes produces a genuine geodesic variation with polar component proportional to sinϕ or cosϕ. Its Jacobi coefficient on the parallel unit vector n=r⁻¹∂θ is therefore
    j₁(s)=r(s) cos[ϕ(s)−ϕ_-],
    j₂(s)=r(s) sin[ϕ(s)−ϕ_-].
This follows directly from the sphere Killing vectors restricted to θ=π/2; there is no component of those infinitesimal rotations in T,x or ϕ along the equator. Since the screen is parallel propagated and orthogonal to the tangent (proved in the previous AOS observer note), both solve the actual decoupled polar Jacobi equation in proper time. Their Wronskian is
    j₁ dot j₂−dot j₁ j₂ = r² dotϕ = ℓ ,
nonzero for the captured family. Hence they span all polar Jacobi solutions, not just one physically constrained variation. This argument also confirms independently the earlier tidal contraction: j'' = (r''/r−dotϕ²)j because terms proportional to derivative sine and cosine cancel by angular momentum conservation, so R_{nunu}=−r''/r+dotϕ² in the adopted sign convention along the observer.

Let s_-,s_+ denote the initial/final proper times, Δϕ=ϕ_+−ϕ_-, r_-=r_+=r_U (the exact area function r²=8m²q cosh(2(T−T_*)) is symmetric). For arbitrary j_-,dot j_- the exact value expression obtained from the two fundamental solutions is
    j_+ = [cos Δϕ−(r_U dot r_-/ℓ) sin Δϕ] j_-
             +(r_U²/ℓ) sin Δϕ · dot j_- .
The corresponding proper-velocity transfer follows by differentiating j₂ etc. More cleanly write the exact full matrix entries
    a=cos Δϕ−(r_U dot r_-/ℓ) sin Δϕ,
    b=(r_U²/ℓ) sin Δϕ,
    e=cos Δϕ+(r_U dot r_+/ℓ) sin Δϕ .
The lower-left coefficient c is fixed by ae−bc=1 when b≠0, from the conserved Wronskian. In the rescaled data (j,d dot j) the entries are a,b/d,dc,e and still have determinant one. The values and normalization are exact for finite mass and no approximation to the proper-time evolution is needed to derive them.

## 2. Take the matched observer's actual macroscopic limit

Use ξ=T−T_*; the original functions' uniform fixed-ξ scaling limit in aos-parallel-tidal-observer.md gives
    r_U∼m d √[cosh(2U)/2],       N_U→N₀ √cosh(2U) cosh(U/2),
    h(T_*±U)=±tanh(2U),          u^{hat0}∼ℓ/r on this window.
Because the physical infalling orientation is decreasing T (from ξ=+U to −U), the initial proper radial velocity is negative, dot r_-∼−ℓ tanh(2U)/N_U, and final positive velocity satisfies dot r_+∼+ℓ tanh(2U)/N_U. This assigns their true signs without presuming an exterior stationary radial coordinate through the transition.

The angular advance along the captured geodesic obeys, with absolute T orientation,
    dϕ/d|T| = ℓ N/(r² u^{hat0}) ∼ N/r = √d /√(1−C²) .
The error is relative o(1) uniformly in this fixed window since ℓ/r is uniformly of order 1/d. At fixed ξ the remaining factor tends to cosh(ξ/2). Hence
    Δϕ/√d → S_U=∫_(−U)^U cosh(ξ/2)dξ =4 sinh(U/2).
In particular sin Δϕ~√d S_U and cos Δϕ→1. Also r_U/N_U ∼ sech(U/2)/√d, exactly the original lapse-area ratio. Then
    a,e → 1 + tanh(2U) sech(U/2) S_U = A_U .
For b/d, use the original AOS scaling m d^(3/2)→√(γ²Δ/(2π))=√2 N₀:
    b/d ∼ [m d^(3/2) cosh(2U)/(2η)] S_U → B_U .
This is strictly positive for every U>0, so the Wronskian identity gives dc→C_U. Nothing is inferred from the raw unbounded curvature component alone. The plane-radial spherical symmetry supplies the exact transfer and carries through the phase evolution. The resulting determinant remains exactly one since the data rescaling is a constant diagonal conjugation of the original Jacobi system for each mass.

For dot j_-=0 and j_-=j₀, the exit separation tends to A_U j₀ (finite). In contrast d dot j_+→C_U j₀ with C_U>0, giving a positive divergent exit relative velocity coefficient for a nonzero fixed infinitesimal initial separation. Equivalently an actual finite relative velocity in the linearized geodesic description at large mass requires initial separation much smaller than d*length units, or suitably correlated initial relative velocity. The latter is a statement about infinitesimal Jacobi data, not a finite-size observer subject to nonlinear geodesic separation. If one first evolves to a macroscopic proper-time distance beyond the short transition window, subsequent Jacobi propagation and the re-expanding areal radius can alter these conclusions; no unproved divergence claim about the complete horizon-to-horizon displacement is made.

Stock AOSJacobiTransitionTransfer checks the exact fundamental-solution Wronskian and limiting determinant/positivity algebra. The symmetry-derived Jacobi equation, physical capture, angular integral and matched two-endpoint macroscopic limits are analytic. This completes the bounded-window polar-geodesic-deviation question left open by the preceding tidal calculation without requiring a finite-difference time integrator or conflating curvature scalars with actual tidal readouts.
