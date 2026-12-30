[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Certified complex susceptibility of the actual 197-variable EPRL four-cell

At the **regular finite** shape d=1/2, γ=4/3 the imaginary motion of the independent central spin and the attenuation of packet 221 can now be quantified. Directed integer bounds, where D=−Re(H^(-1))_hh and Q_φ=Im(H^(-1))_hh for the specified oriented coherent action, are
    0.00353819139406 <= D <= 0.00353819139407,
    0.00323784941764 <= Q_φ <= 0.00323784941765,
    0.00314505901694 <= W=2 γ² d² D <= 0.00314505901695.
These are normalized physical spins (central area d/2), not an auxiliary Schur ansatz. Thus at k=15/sqrt(λ) the local marked-to-flat amplitude modulus lies asymptotically between 0.49280 and 0.49282. The finite non-geometric phase after division by the real geometric phase, subtraction of the possible roundoff boundary spin phase and the common stationary prefactor lies between 0.64756 and 0.64758 radians on this orientation. The conjugate orientation need not have the same sign. Squaring the amplitude would square this contrast; no probability normalization is imposed here.

## Building the actual action Hessian, without numerical differentiation

Every flat coordinate in the seven-point mesh is rational. In an oriented tetrahedron solve Δt=Δx·v by three-by-three Cramer determinants. Since |v|<1 the future unit normal has Lorentz factor a=(1−v²)^(-1/2). Use the proper SL2 boost
    G_e=[(1+a)Id+a v·σ]/sqrt[2(1+a)].
Each triangle's two edge vectors in that rest tetrahedron have three-vectors Δx−[a/(1+a)]Δt v. Their oriented cross product gives its exact area (half its norm) and its Bloch direction. Choose normalized spinors ξ_ef for these directions and z_vf proportional to G_e^(-†)ξ_ef. The geometrical orientations of the primal triangles are fixed by ascending vertex labels. The dual wedge order, chosen by the simplex sign and the two oriented boundary incidence numbers, swaps exactly once on each side of every internal tetrahedron. Thus the same shared ξ is a ket and bra at its two endpoints. This is the directed representation of the usual coherent action: with source/target labels as selected,
    S_vf/j = 2log〈Z_s,ξ_s〉+2log〈ξ_t,Z_t〉
              −(1+iγ)log||Z_s||²−(1−iγ)log||Z_t||².
In this form no extra J is applied to a direction already oriented along the dual face. The equivalent all-outgoing-tetrahedral-normal convention uses J at the target. The geometry fixes real projectors and closure; the independent double-precision replay also checks both transported rays, the actual gradient and flat spin resonance.

Three exterior tetrahedra per vertex are genuine fixed external *intrinsic* data. Their Lorentz frames are integrated, except one left gauge choice in each cell. Write G=exp[(η+iθ)·σ/2] G_e. For each normalized shared spinor use (ξ+w Jξ)/sqrt(1+|w|²), and the projective ray uses z+w Jz. The SU2 quotient freezes two tangent components of the first shared direction and one component of the second with verified nonzero rate under rotation about the first; all remaining internal directions are varied. The complete 196 continuous shape/frame variables and the rescaled spin h appear in the pencil. The phase depends linearly on the individual j before the exponentiation; hence the central hh entry vanishes and its mixed entries are the actual first derivatives of the four central wedge actions. No numerical second differences, fitted prefactor, or free regulator.

## Integer certificate

The certified replay starts from dyadic rectangles of scale 2^178 for real and imaginary parts and uses exact integer sums, products, reciprocal bounds and integer square roots. It builds each local second jet and accumulates it into the 197×197 pencil. The logarithm's derivatives only use inverses and products; its phase value is not needed to certify the Hessian. Its entries are rounded to common denominator 2^81; all real and imaginary component radii are then at most 2/2^81. All topology, proper boosts and spacelike tetrahedral determinants are evaluated directly. A floating suggested chart merely specifies coordinates with their necessary nonzero denominators checked; the approximate inverse is only a candidate.

Quantize the preconditioner R to integer real/imaginary numerator matrices over 2^65. Compute I−R H_mid by exact integer matrix multiplication. In the induced row-sum norm based on |Re|+|Im|, add ||R||*197*(2 times the entry radius) for the full interval matrix error. This certifies ||I−RH|| < 2.7e−9. For y=R e_h, include the first Neumann correction (I−RH_mid)y, also exactly dyadic. Its remaining vector error is bounded by
    ||y|| [ ||R(H−H_mid)|| + ||I−RH||²/(1−||I−RH||) ] < 1.4e−16.
Taking the h component and rounding *outwards* proves the displayed boxes. The derivation applies to the physical large-spin Hessian at the indicated shape only; no claim of uniform constants on the singular d→0 wedge, full unlocalized amplitude, or refined twelve-cell foam. The independent direct-double eigenvalues/residuals are diagnostics only; no floating determinant or eigenvalue is accepted as a proof.

To replay (single small matrix, no project build):
    OPENBLAS_NUM_THREADS=1 python notes/continuum-eprl-certified-susceptibility.py
It uses the sibling continuum-eprl-complex-spin-hessian.py to propose a preconditioner and coordinate patch, then validates from scratch. EPRLFourCellBoundaryWindow.lean checks source normalization, finite phase interval and the rational alternating-series bounds for the near-half modulus. The analytic bridge from this certified matrix to the oscillatory integral is in the preceding two packets, not claimed as a kernel theorem.
