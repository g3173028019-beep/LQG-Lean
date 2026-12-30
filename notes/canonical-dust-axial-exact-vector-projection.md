[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact local momentum-zero preparation of genuinely smooth inhomogeneous axial original graph data

The explicit vector residue of a pure material relabeling of continuum comoving FLRW is a true finite lattice effect: exact Gauss and volume and zero continuum current do not by themselves make the original discrete vector constraint zero. Here we solve that local vector constraint **exactly on all sites** of increasing odd periodic cubic graphs for a class of arbitrary fixed analytic even longitudinal profiles, by an order-μ³ correction to the transverse holonomy angles (order-μ² normalized connection). This keeps the actual physical flux geometry entirely unchanged and supplies genuinely inhomogeneous smooth original initial data on which Gauss and vector are both exactly zero and both original physical clocks have identical positive local energies. It is a useful actual constraint preparation, not a proof that this initial vector-zero condition is preserved by the general full Brown or Gaussian graph evolution.

## Full local signed clovers before any reduction

Keep the original quarter-turn symmetric plane-invariant diagonal source data with normalized p_x=1 and p_y=p_z=L_r>0 on row r of a periodic n-long x direction, n odd, and transverse translation invariance. Every source edge holonomy is aligned to its own axes, with positively oriented x angles a_r and equal y,z angles b_r at row r; the two transverse axis fluxes share L_r. These data obey exact Gauss for all `a_r,b_r,L_r`: longitudinal opposite transported fluxes cancel because p_x constant, and transverse opposite fluxes cancel because the rows are homogeneous in their respective directions and the true holonomies fix their own axes. The actual volume geometry is independent of either angle list. Work at fine μ=1/n and small smooth angles of order μ, with a nonzero ordinary signed-density margin in the continuum normalization (the earlier relabeled comoving FLRW example satisfies this).

The actual neighboring transverse angles in the xy plaquette must now be distinguished. Write C_r=cos(b_r/2), S_r=sin(b_r/2); the directed x-link half-angle quaternion at the source is A_s with orientation s and full angle magnitude a_s=a_r for s=+ or a_(r−1) for s=−. The transverse first y link at the neighbor row has quaternion B_(r+s,t) and the last inverse link at the base row has B_(r,t)^-1. The genuine signed four-loop word is

    A_s B_(r+s,t) A_s^-1 B_(r,t)^-1,

not the commutator of a common constant B. Its quaternion imaginary part is exactly

    t { C_r S_(r+s)[cos a_s e_y+s sin a_s e_z]
                      −S_r C_(r+s) e_y }
                 +s S_r S_(r+s) sin a_s e_x.

This is ordinary SU2 quaternion multiplication/conjugation, in the same fixed convention of the earlier explicitly proved group identities. Summing with signs st and dividing by four gives the actual off-axis y component of the xy clover

    B_z^y = (1/2) { C_r[S_(r+1) cos a_r−S_(r−1)cos a_(r−1)]
                                     −S_r[C_(r+1)−C_(r−1)] }.

The transverse xz clover gives the corresponding opposite z component in B_y. The yz clover is purely along x and contributes no vector defect. With the unchanged diagonal centered actual triad and coframe, the two cross contributions add with Z_y=Z_z positive and equal (in the normalized p_x=1 convention each is one). Thus the entire actual original vector constraint vanishes EXACTLY if and only if

    R_r(b) =
       C_r[S_(r+1) cos a_r − S_(r−1) cos a_(r−1)]
          − S_r[C_(r+1)−C_(r−1)] = 0                          (1)

at every row, in the stated true normalization. Its remaining components vanish by the proper transverse rotation. This is not the scalar momentum constraint of an invented plane minisuperspace; it is the literal original signed vector clover contracted with its genuine regular local coframe. No modification of the globally computed Lorentzian scalar K insertion is involved in solving this vector equation.

## Genuine uniform local inverse on the odd lattice with an exact reflection condition

Assume the longitudinal angles are the analytic midpoint sampling of a fixed smooth even density, with a_(-r-1)=a_r and a_r=O(μ) in a fixed weighted Wiener norm. The example a_r=κ[f((r+1)μ)−f(rμ)] has this property if the orientation-preserving periodic relabeling derivative F=f' is fixed even analytic. Let b be a fixed homogeneous transverse angle of order μ, and seek corrected angles b_r=b+η_r with η even under r→−r and zero mean. This leaves the desired homogeneous transverse mode unchanged. Reflection then maps R_r to −R_-r exactly: the forward/backward longitudinal links exchange and the neighbor transverse trigonometric factors exchange as well. Hence R maps EVEN zero-mean variations into the ODD site functions. Its constant-angle zeroth residual is

    R_r(b)=cos(b/2)sin(b/2)(cos a_r−cos a_(r−1))=O(μ⁴)

uniformly in the analytic norm on a smaller reserve strip, by the centered smooth a samples.

Normalize (1) by μ. Its leading derivative in η at small angles is the ordinary central difference

    L_0 η = (η_(r+1)−η_(r−1))/(2μ).

For odd n, on the entire space of even zero-mean row functions it is an ISOMORPHISM to the odd row functions, each cosine frequency 1≤k≤(n−1)/2 mapping to the corresponding sine. Its Fourier multiplier magnitude |sin(2πk/n)|/μ has a uniform positive lower bound for ALL these minimal frequencies, including those near the high-frequency edge: the only zeros would require k=0 or 2k=n, the latter impossible for odd n. Hence its inverse is uniformly bounded in the periodic exponential Wiener norms. This is a genuine statement on all row frequencies, not a fixed-wavelength continuum inverse. On even n the checkerboard zero requires a separate argument; we intentionally use the odd refining subsequence.

Differentiate the EXACT equation (1) on the ball ||η||_ρ≤C μ³ around b. All C_r−1=O(μ²), S_r=O(μ), cos a_r−1=O(μ²) as coefficient functions in the Wiener algebra. The derivative of R differs from the derivative of its leading (b_(r+1)−b_(r−1))/2 by multiplication and shift coefficients O(μ²); this follows term-by-term from differentiating the displayed sine and cosine factors, including those at the base row. Dividing by μ bounds the difference of the normalized derivative from L_0 by O(μ) as an operator on the SAME norm (no derivative/radius loss). Products and shifts are bounded exactly in the finite periodic Wiener algebra. Use the uniform inverse of L_0 and the fixed residual O(μ³) of R(b)/μ to form the Newton fixed-map with constant linear derivative L_0. On the even zero-mean O(μ³) ball it is a contraction for sufficiently small μ and maps the ball into itself. Hence there is a unique real even η in that ball solving (1) EXACTLY on all rows. Covariance under the reflection and real analyticity of the finite coefficients preserve reality. It depends analytically on the prescribed small-angle profile parameters, with the same uniform bounds by the derivative contraction. No spurious division by the zero mode or assumption of arbitrary discrete momentum-constraint surjectivity is made.

For the relabeled smooth FLRW example with κ=βH, b=κ μ and F=f', the leading correction is particularly transparent. The constant-angle raw residue is −κ³ μ⁴ F F'/2+O(μ⁶) by the direct clover computation. Set η_r=μ³ u(rμ) to leading order. Its principal contribution to R is (η_(r+1)−η_(r−1))/2=μ⁴ u'+O(μ⁶). Thus the analytic leading correction is

    u(ξ)= (κ³/4)[F(ξ)²−〈F²〉].

This is even and mean zero as required; using its exact discrete average instead makes the sampled mean identically zero without changing the leading coefficient. The actual μ³ sample has R/μ of higher order after canceling the displayed leading μ³ term, and applying the uniform contraction inverse proves the exact solution has this leading asymptotic with o(μ³) remainder on a narrower strip. Hence the physical normalized transverse connection adjustment is of order μ², not an order-one distortion of the continuum FLRW data. The true physical flux and AL volume remain EXACTLY unchanged throughout the preparation. The corrected axial holonomies still commute with their source fluxes, preserving exact Gauss independently of the vector solve.

## What this genuinely proves, and what remains dynamical

For the earlier pure material relabeling of ordinary comoving flat FLRW, the corrected actual initial graph now has EXACT original Gauss and local vector zero values simultaneously, exact initial volume and regular positive signed scalar density at fine μ. The new momentum correction changes normalized physical connection by only O(μ²), and so can also be included analyticly in the initial total mass adjustment (vary the homogeneous expansion parameter; its continuum derivative is nonzero). At launch BOTH original HLL positive Hamiltonian densities agree pointwise on the ordinary signed scalar branch without order-μ⁴ initial vector-energy contamination. The initial C_v>0 physical density and any fixed finite total mass matching remain strict. This is a nontrivial long-wavelength n-independent material geometry/constraint preparation, not a fixed period-two lattice symmetry.

The established actual regular unfiltered Gaussian finite-time theorem applies to these corrected exact initial data; it recovers the true comoving continuum geometry and zero continuum current over its fixed regular finite interval. It does not guarantee that the discrete local vector remains EXACTLY zero under the true graph dynamics. Nor does this initial exact momentum projection establish nonlinear unfiltered Brown propagation: previous true off-axis instability can occur even from exact initial zero vector, and (1) alone is not a dynamically invariant manifold proof. We use it only ONCE at the original launch, not as a repeated projection replacing the physical equations. For both clocks the corresponding regular initial quantum packets can resolve the common leading true classical root and the corrected actual vector in the semiclassical limit; no exact finite-Planck annihilation of the signed vector operator on these packets is implied. This is a concrete partial way to address the original constraint preparation side of future axial stability studies, not a covert regulator modification.

**Proof scope:** stock Lean checks the actual neighbor sine/cosine residual, exact half-angle derivative combination, odd-cycle absence of a Nyquist zero and leading corrected derivative. The signed quaternion words, full analytic even/odd contraction inverse, exact source Gauss and ordinary positive constraint preparation are analytical proofs above.
