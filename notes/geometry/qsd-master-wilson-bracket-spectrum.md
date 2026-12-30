[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact continuous spectral result for a true physical connection/flux bracket

The previous composite-core theorem established essential self-adjointness and a common invariant rapid-spin domain for the genuine holonomy/flux bracket K=i[C_f,W] on the Master point channel. Here one actual closed-cycle physical sector yields a definite infinite-dimensional spectrum, with no compact Casimir stabilizer. The spectral parameter is not interpreted as gravitational time.

## An invariant scalar-cycle channel of the actual point Hilbert space

On the same rigid graph use the triangle (0,1,3,0), optional integer link absent, with the genuine selected one-arc scalar factors at the non-optional endpoints as already specified. At its three vertices choose the actual invariant tensors pairing the cycle germs into r=0 and the other pair into r=0; keep the off-cycle physical spin wave fixed. Allow the cycle spin j=1,3/2,2,… from the safe-color lower boundary. The old spin wave on this cycle is exactly its SU(2) spin-j character, tensored with the fixed old other-link wave; the elementary scalar arcs preserve the true Haar norms. Denote the resulting orthonormal point states e_n with j=1+n/2, n=0,1,…. This closed scalar-cycle sector is in the normalizable zero kernel of the actual published graph-changing Master as before, with the original weak equations also annihilated.

The physical safe Wilson W on the triangle leaves this subspace invariant; it is the actual character multiplication e_n→e_(n−1)+e_(n+1), omitting e_(−1) at the safe lower color boundary. The true magnetic Casimir C_f on a cycle edge is j(j+1) on e_n. Since K=i[C_f,W] is symmetric and finite-band, it leaves the algebraic cycle span and its finite-color orthogonal complement invariant. The finite-color projection onto that span commutes with K on the core, and the prior essential self-adjointness extends that commutation to its closure; equivalently the restriction's own finite sequences are a core by the same cutoff argument. Thus this is a reducing physical sector, not a noninvariant kinematic truncation.

With the phase basis f_n=i^n e_n the actual bracket is the self-adjoint real Jacobi matrix
     K f_n = a_(n−1) f_(n−1) + a_n f_(n+1),
     a_n = C_(j+1/2)−C_j = j+3/4 = (n+7/2)/2,
     a_(−1)=0 .
These are the exact actual color changes of the genuine Wilson and true flux Casimir, not adopted abstract Jacobi couplings. Its spectrum on this physical reducing sector is all of R, contains **no eigenvalues**, and has no spectral gap. We establish this without asserting absolute continuity of the spectral measure (which needs an additional spectral-measure argument).

## No point spectrum: exact skew large-color transfer

For a real proposed eigenvalue E, any generalized solution u obeys for n≥1
     (n+α)u_(n+1)+(n+α−1)u_(n−1)=2E u_n,
     α=7/2.
Set z=n+α, v_n=(u_n,u_(n−1)) and
     T_n= (1/z) [[2E,−(z−1)],[z,0]] .
The exact pair transfer identity is
     T_(n+1)T_n =
       −I+(I+2E J)/z + (1/[z(z+1)]) [[4E²−1,4E],[0,0]]
where J=[[0,−1],[1,0]]. This is verified as an algebraic numerator identity in QSDPhysicalWilsonBracketSpectrum.lean for arbitrary ring variables, so not a large-spin fit.

Put w_m=(-1)^m sqrt(2m) (u_(2m),u_(2m−1)) for sufficiently large m. The exact transfer and z=2m+α imply
     w_(m+1) = (I−(E/m)J + O_E(m^(-2))) w_m.
The leading term is skew in its order-1/m correction; the stock kernel checks (I+hJ)^T(I+hJ)=(1+h²)I. Its norm distortions are therefore O_E(m^-2); the summable residual has this same bound. In particular for all sufficiently large m the multiplier distorts norms by factors between 1−C_E/m² and 1+C_E/m². Every nonzero initial recurrence solution stays nonzero (invertible transfers), so the product bounds give a finite strictly positive limiting pair norm up to at most this summably changing factor. More explicitly conjugate each transfer by accumulated exact rotations exp(−(E/m)J): the resulting product differs from the identity by summable O_E(m^-2) factors and converges to an invertible matrix. Its action on the nonzero initial vector converges, with positive norm. Thus
     |u_(2m)|²+|u_(2m−1)|² ~ c_E(u)/m,   c_E(u)>0 .
Every nonzero real-energy recurrence solution, including the one with the required half-line boundary condition, has divergent squared norm ∼const log m. No real E can be an eigenvalue. The self-adjoint closure has no nonreal spectrum.

## Spectrum covers the entire real line

For any prescribed real E choose the nonzero solution of the actual left boundary condition u₀=1, a₀ u₁=E u₀. Its pair asymptotic just proved holds. Take a smooth compactly supported bump φ in (1,2), equal to one on [5/4,7/4], and define on the color index
     χ_L(n)=φ(log(n+1)/L),     η_L=χ_L u .
This is finite support, moving outward to arbitrarily high physical spins. The pair asymptotic gives ||η_L||² bounded above and below by positive multiples of L for large L. For the Jacobi equation the exact residual is
     [(K−E)η_L]_n =
       a_(n−1)(χ_L(n−1)−χ_L(n))u_(n−1)
       + a_n(χ_L(n+1)−χ_L(n))u_(n+1).
The finite differences obey |χ_L(n±1)−χ_L(n)|≤C/[L(n+1)] on the affected support, and a_n is linear. Thus squared residual norm is ≤C_E/L, because the sum of |u_n|² over the extended support is O(L). Dividing by ||η_L|| gives a normalized Weyl sequence with residual O(1/L), escaping every finite-color block and hence weakly converging to zero. The self-adjoint Weyl criterion places every E∈R in the essential spectrum, and the preceding no-square-summable result excludes all eigenvalues. Every real spectral value is continuous spectrum in the usual self-adjoint operator classification; not having point spectrum does not distinguish absolutely continuous from singular continuous spectral measures, so that distinction is intentionally left open.

This is an exact continuous-spectral statement about a genuine unbounded connection/flux observable on a real infinite-dimensional physical Master point sector. Its self-adjoint closure differs sharply from the compact-resolvent composite with a stabilizing Casimir. Neither result determines the constraint spectrum of the full theory or a physical Hamiltonian evolution. The finite kernel file verifies the SU(2) physical color slope, the exact pair-transfer matrix numerator and the skew norm identity; recurrence convergence and Weyl construction are analytic.
