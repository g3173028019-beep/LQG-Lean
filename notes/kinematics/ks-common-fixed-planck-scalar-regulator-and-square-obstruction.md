[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A common fixed-ℏ limit for the nonlinear scalar itself and its deformation commutator, and a domain obstruction

The earlier weighted [scalar-commutator habitat](ks-fixed-planck-continuum-scalar-commutator-and-measure.md) did **not** give a limit of either scalar operator separately. On a positive polarized T³ sector this cannot be fixed by changing the sampling weight alone while retaining the original nearest-neighbor curvature derivative. There is, however, a shortest real centered two-offset curvature derivative that yields limits for **both** individual Lorentzian scalar constraints and their directly regulated commutator on the *same* smooth cylinder tests at fixed ℏ. The leading individual square on a locally constant test is also computed below: it still diverges on a completely flat vacuum, so the distinction from a true common invariant operator domain is explicit.

## What is fixed and what is changed

Keep genuine smooth cardinal background labels, the actual KS shifts s=ℏκλ, the area/flux readouts, and the symmetric midpoint kinetic operator exactly as in the [finite-ℏ regulator](ks-fixed-planck-shift-smooth-and-weak-polymer-limits.md). The coordinate spacing is h=2π/n, odd n>4; y,z have unit period. Only choose (i) a positive electric sampling density, and (ii) a finite-range antisymmetric stencil on the spatial curvature potential
  U_N=−(h/κ)∑ F[N((D r)²−(D(y−z))²)/4+(DN)(D r)],
where r,y,z are the three log electric triad slots and F=bc/a. Scalar lapses are functions of x alone. These are actual opposite-triad and spatial derivative regulators, not a prescription for filling in the answer for H-H by hand.

At fixed h,λ→0 and physical ℏ>0 the symmetric kinetic pair t v_i v_k (same site, i≠k, t=−P_i P_k/(κhV)) becomes −ℏ²κ²[t∂_i∂_k+(t_i∂_k+t_k∂_i)/2+t_ik/4] on the smooth sampled envelopes. Use density σ_n=∏_l V_l⁻¹. Conjugation by √σ_n cancels **all first and zeroth derivatives** for every pair: ∂_i log t=1/(2P_i) and ∂_i log√σ=−1/(4P_i) in its two momentum slots (log |t| when t<0). The zero order terms have coefficients +1,−2,+1 in units t/(16P_iP_k). What remains is simply −ℏ²κ² t∂_i∂_k. More generally any universal one-cell log-density G(r,y,z) that avoids divergent drift for all smooth linear smears/lapses must satisfy ∑_{i≠k}(1+2G_i)=0 for each k; arbitrary smooth positive profiles and locally supported lapses separate the coefficients. This forces G_i=−1/2, i.e. σ=const/V. This uniqueness concerns this ordering, without adding a new first-order term or subtracting a divergent one; one can separate drift from multiplication by comparing tests of equal value and different derivatives.

For Φ=φ(J_1,…,J_d), J_α=∫∑_i ξ_{αi}P_i dx, sample these integrals by nodal quadrature as before. Each electric derivative of a cylinder argument carries h. Let first λ→0 per lattice, divide by the same √σ_n, then refine smooth positive profiles. The resulting individual operator is explicitly
  H_N Φ = U_N[P]Φ + ℏ²κ ∑_{αβ,i<k} ∫ N(P_iP_k/V) ξ_{αi}ξ_{βk} dx · ∂_{αβ}φ.
Here U_N[P] is the actual integrated spatial potential with ordinary derivatives. The sign follows from the negative classical gravitational kinetic term. This is an evaluation on smooth cylindrical functions, not a self-adjoint continuum operator in a posited infinite product measure.

## Why a changed spatial derivative is necessary and which one works

Take D f_l=∑_{ν>0} d_ν(f_{l+ν}−f_{l−ν})/h; 2∑νd_ν=1. Repeating the exact two-lapse trace calculation with this antisymmetric matrix gives, on **the σ required by individual scalars**,
  div_σ B=∑_l(C_l−(5/2)A_l)/V_l,
where A=F(Dr)(N D M−M D N) and C_l=∑_m D_lm² F_m(N_l M_m−M_l N_m). Pairing the two orientations of every link makes the C contribution a sum over ν of
  (d_ν²/h²)∑_l (N_l M_{l+ν}−M_l N_{l+ν})(P₁,l+ν²−P₁,l²)/(V_l V_{l+ν}).
Midpoint expansion uniformly on a smooth positive torus therefore gives
  div_σ B = [2∑ν²d_ν²−5/2] h⁻¹ ∫ S r′ dx + O(h),
  S=a⁻²(NM′−MN′).
The scalar density and shifts themselves remain second-order consistent for any of these finite stencils. The coefficient 2∑ν²d_ν², by contrast, remembers the microscopic stencil through a genuine contact trace, not the classical derivative. For nearest neighbors d₁=1/2 the coefficient of the divergence is −2. This divergence is visible on an exact vacuum, not just arbitrary off-shell data: use the flat Milne quotient ds²=−dt²+dx²+t²dy²+dz², t>0, with compact spatial coordinates; take the Cauchy graph t=t₀+ε sin x>0, |ε|<1. Its transverse area P₁=t varies, a=√(1−t′²), P₂=a,P₃=at. N=1 and M=log t give ∫ S r′=∫(r′)²/a²>0. Thus nearest-neighbor scalar and commutator cannot both have the above fixed-ℏ limit on any common ultralocal sampling weight with the stated order.

To get rid of this term while retaining the individual H limit one must now also have ∑ν²d_ν²=5/4. With two offset radii set x=2d₁,y=4d₂. Then x+y=1, x²+y²=5, so (x,y)=(2,−1) or (−1,2). The first yields
  D_* f_l=(f_{l+1}−f_{l−1})/h−(f_{l+2}−f_{l−2})/(4h).
Its multiplier is i sin θ (2−cos θ)/h. The other solution gives i sin θ (2cos θ−1)/h, producing an additional spurious zero at θ=π/3. Thus D_* is the unique shortest centered stencil meeting both conditions without an extra zero between 0 and π. It still has the usual endpoint Nyquist zero of a centered derivative; no uniform high-frequency continuum claim is made.

With this choice the half-density divergence is O(h) for all smooth positive polarized data and all smooth lapses, not merely in a vacuum example. Therefore on precisely the *same* √σ sampling used for the individual H above one also has
  [H_N,H_M]/(iℏ) Φ  →  iℏ dΦ_P[−L_S P],
where on the left the two operators are composed at finite regulator before taking the limits. There is no semiclassical ℏ→0 here. The two different Euclidean grids across h are offset-smooth actual KS backgrounds; as previously, this is not weak operator convergence on fixed counting vectors, and σ is not assumed a projectively consistent measure.

## Check that this is not yet a common invariant Hilbert domain

On the actual flat vacuum torus P=(1,1,1), zero K, N=1 and any test locally constant one, the first kinetic action vanishes, so H_1 1=U_1. After λ→0 at fixed h the intermediate function is the discrete spatial curvature functional. At this point its value and gradients are zero, but its same-node mixed Hessian is not: ∂_{2l}∂_{3l}U_1=−h∑_m D_{ml}²/(2κ)=−17/(16κh) for D_*; the other two distinct-slot mixed Hessians vanish. This follows from the term +h∑(D(y−z))²/(4κ) at the flat point. Consequently in the σ sampling
  (H_1)²1 = −17ℏ² n/(16 h²)=−17πℏ²/(8h³)
at that label after removing the momentum step. Equivalently take the fixed-h differential kinetic regulator twice; smooth finite stencils converge with their derivatives on compact neighborhoods, so this is also the sequential λ limit of the twice-regulated action. A smooth cutoff equal to one around the flat point gives the same evaluation. Both compositions diverging individually while their antisymmetric combination has a finite limit is not contradictory. It rules out claiming an ordinary common invariant product domain from these limits and makes clear where a renormalized product or a genuine distributional domain would still be needed.

**Verification.** KSCommonScalar checks the drift uniqueness, midpoint factor-order cancellation, change of measure trace, exact stencil moments and the finite Hessian numerator; the physical reduction, sampled limits, explicit vacuum and divergence powers are derived analytically. None of this establishes full SU(2) 3+1 operator closure or physical inner products.