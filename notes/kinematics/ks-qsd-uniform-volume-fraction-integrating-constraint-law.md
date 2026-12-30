[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Remove the exponential mesh-time estimate: an exact inverse-volume integrating factor for regional Hamiltonian constraints

The previous feedback identity showed that a regional densitized residual's forcing is governed by its measured volume-fraction derivative, but a Gronwall coefficient can grow as the mesh gets fine. It also required controlling a noncommuting rapidly oscillating derivative. There is a stronger exact identity in this regular original QSD clock model. An inverse-volume integrating factor cancels the feedback entirely. The resulting sufficient criterion for finite **fixed physical refinement time** is a small actual *volume fraction contrast*, not its derivative. This is substantially weaker, and can exploit symmetry or concentration even when microscopic volume currents fluctuate rapidly.

## Use physical scales from the beginning

Let eta=ell²/j be the common canonical area parameter, with fixed conventions absorbed as previously. On the proof collars use the actual smooth regular gravity H_i=ell S_i and physical V_i=ell³ v_i, H=sum H_i, V=sum V_i, W=sqrt(V), M=V^-1. Write Theta=−2 W H W for the PHYSICAL squared scalar frequency, Theta_N=−2 W H_N W. On the actual chosen physical positive core K=sqrt(Theta), and scalar-field evolution is exp(−i phi K/eta). This equals the previous dimensionless convention exp(−ij phi K_dimensionless). Let delta=(i/eta)[Theta,·]. Use spatial weights N_i, f_N=V_N/V, E_N=delta f_N, X=delta V. The previous full noncommutative identities, now with physical units, are
    
    delta Theta_N=Theta_N M X−Theta M X_N,
    X_N=E_N V+f_N X,       X_N=delta V_N .

The hypotheses remain the exact ordinary original local commutation [H_N,H]=0 and [H_N,V]=[H,V_N], with their true opposite-end factorization. V_i and V all commute. C_N=Theta_N−{Theta,f_N}/2 is the exact global-zero densitized residual (C_1=0), matching the earlier weak local smooth-lapse balance on the guarded initial chart.

## The actual quantum integrating factor

Rather than differentiate a fully symmetric sum immediately, define the one-sided expressions D_N=Theta_N+Theta f_N and its adjoint D_N^*=Theta_N+f_N Theta. Directly substitute X_N above:
     
    delta D_N=(D_N−2 Theta f_N) M X−Theta M [E_N,V].
     
The analogous naive symmetric expression would have an extra [E_N,Theta] term that need not be small, since E_N is typically a fast current. The one-sided exact ordering avoids it. Taking the true Hermitian adjoint yields
     
    delta D_N^*=X M(D_N^*−2f_N Theta)+[E_N,V] M Theta.
     
Now put Z_N=M D_N^*. The exact quantum derivative of the inverse volume is delta M=−M X M. Consequently the feedback cancels IDENTICALLY:
     
    delta Z_N = −2 M X M f_N Theta + M [E_N,V] M Theta .
     
This equality needs no heuristic commuting replacement. The residual can be reconstructed by the equally exact expression
     
    C_N = V Z_N−f_N Theta−{Theta,f_N}/2.
     
Z_N itself is not necessarily Hermitian; its Hermitian and anti-Hermitian parts are two actual regular readouts. The anti-Hermitian differences of the underlying orderings are governed by the known commutators with the common slow volume and energy factors. This is an estimate of the true residual norm, so using this auxiliary non-Hermitian coordinate causes no measurement ambiguity. All formulas are for the same full original ordinary E/T plus chosen homogeneous scalar. Taking N replaced by N−r for any constant r changes f_N to f_N−r and leaves C_N exactly unchanged. Hence the useful contrast may be a region's volume-share drift from a fixed reference fraction, not a signed spatial test of zero target.

## Uniform physical operator budgets on the regular history proxy

On the fixed-physical-volume meshes with q=Theta(ell^-3), where each actual local normalized total-Y word is confined to the common compact regular shape/spin range, the proof-only smooth caps may be chosen uniformly. They permit actual history depths well beyond j as in the latest depth cone. There ||V|| and ||M|| are O(1) and bounded away from their degeneracy, while ||H||=O(ell^-2). Keep a physical positive band for K with lower and upper bounds a,b independent of mesh (fixed positive physical density and volume). Ordinary locality of the normalized magnetic words gives
     
    J_i=(i/eta)[H_i,V_i],       ||J_i||=O(ell²),
    ||[J_i,V_i]||=O(ell^5/j) .
     
These factors follow directly from H_i scale ell, V_i scale ell³, one normalized commutator O(1/j), division by eta=ell²/j, and one additional slow-volume commutator O(1/j). They use the original full Euclidean and Lorentzian word's true first-response bounded coefficients, not a classical replacement of J_i. The two local estimates are uniform in the capped true history depth and the number of cells. Since distinct star pairs commute, J_N=sum N_i J_i and X_N=−2 W J_N W, so
     
    ||X||=O(ell^-1),
    ||[X_N,V]||=O(ell²/j) sup|N|,
    ||[E_N,V]||=O(ell²/j) sup|N|.
     
For the latter use E_N=(X_N−f_N X) M, with all V functions commuting, not a global bound on fast angular derivatives. No extra q factor is incurred in commutation with V: only SAME-STAR pairs contribute. These powers include the actual cosmological physical clock normalization; a spurious j acceleration is not present.

## A mesh-uniform criterion for actual finite time

Choose one interior compact physical frequency band with positive collar P. On the normalized physical proxy solution psi(phi), suppose the genuine volume fraction contrast satisfies
     
    ||f_N m(K) psi(phi)|| <= d_ell ||m||_infty
     
for the compact reweightings of the conserved energy needed below, uniformly over |phi|<=T, and d_ell=o(ell). A sufficient stronger condition is that the redistribution bound holds for every vector in the relevant invariant prepared subspace; it is then automatic on all the energy wings. It is not required that the operator E_N itself be small, or that local observables commute with the frequency. Then the exact equation for Z_N and the physical uniform operator budgets imply on each actual right damped wing
     
    || delta Z_N exp(−sK) psi(phi) ||
           <= C e^(−a s) (d_ell/ell + ell²/j)
     
because f_N acts on the true Theta exp(−sK) input and M X M remains on the left. The second term uses the proven [E_N,V] norm bound; no estimate of a fast [E_N,Theta] is made. The actual positive-root derivative on the confined output is the positive Sylvester inverse of P delta Z_N P. Integrate left damping of norm <=e^-as. Thus
     
    || (i/eta)[K,P Z_N P] psi(phi)|| <= C(d_ell/ell + ell²/j) .
     
Integrating its genuine Heisenberg evolution yields, with a CONSTANT independent of mesh and without a Gronwall exponential,
     
    ||P Z_N P psi(phi)|| <= ||P Z_N P psi(0)|| + C |phi| (d_ell/ell+ell²/j) .
     
To recover the actual C_N through the inverse identity, a small measurement-band output correction is needed: Z_N nearly preserves the positive energy collar at each FIXED mesh since [Theta,Z_N]=eta/i times the above exact operator identity (use bounded f_N and raw proxy Theta), so its normalized commutator is O_mesh(1/j). For smooth spectral cutoffs supported between the inner input and outer band P this gives (1−P) Z_N psi=O_mesh(1/j). This error can be made arbitrarily small physically before increasing mesh, as in earlier spin/depth orderings. Similarly [Theta,f_N]=eta/i E_N=O(ell/j) in norm, since E_N has norm O(ell^-1). Place Theta on the right when applying it to f_N; the positive support remains of O(1) energy. The preceding recovery formula therefore gives
     
    ||P C_N P psi(phi)|| <= C[||P C_N P psi(0)||+d_ell
                         + |phi| d_ell/ell + |phi| ell²/j]+o_j(1)
     
uniformly |phi|<=T with uniform physical constants except the explicitly iterated fixed-mesh o_j(1) error. This establishes mesh-uniform persistence of the selected regional Hamiltonian residual whenever the actual volume-share contrast stays o(ell) through, for example, symmetry, even if its microscopic derivative is large. It is not the previous estimate in which the allowed physical time had to shrink because an exponential coefficient was of order ell^-1.

The proof is unconditional for the legitimate smooth regular-word proxy while the true physical comparison on enlarged no-erasure charts uses the direct positive-path leakage criterion just established (require sufficiently fast spin decay if measuring raw polynomially bounded original words rather than their bounded regular extensions). No auxiliary Fourier regularity is required. Thus, if the prepared genuine regular paths meet that single physical guard and the stated volume-share concentration, the SAME mesh-uniform positive-time constraint estimate and actual bounded geometers' agreement hold on the original ordinary true scalar-constrained dynamics. This is not yet a proof that the warped CMC initial geometry dynamically preserves all its local fractions to o(ell), or that the geometry remains regular for every T. It sharply reduces the constraint preservation problem from controlling noncommuting first-current time series to controlling the actual spatial distribution of volume itself. The Lean leaf checks the exact integrating-factor cancellation, one-sided commutator identity, recovery and physical exponent accounting; the norm and propagation results are analytical.
