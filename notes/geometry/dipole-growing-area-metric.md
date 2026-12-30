[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# From an exactly matched small boundary to a finite metric discrepancy at arbitrarily large total area

Here the original Hamiltonian really CHANGES the area: no pulse sequence or face-color postselection. On the FOUR-link two-tetrahedron graph use the full critical operator of Eq.(83) in Borja et al. at lambda=2|sigma|>0. Begin with total spin J=1 in the normalized four-loop superposition
   |13>-|14>-|23>+|24>  (divide by 2).
|ij> means the actual matched spin network with j_i=j_j=1/2, the other two zero, and the unique endpoint singlets. Both cells give identical results on every same-color pair metric measurement initially; no local magnetic shape degree is unresolved at these colorings. Nevertheless
   Pr[k_left != k_right] -> 2/9  as clock time tends to infinity .
There is no conditioning on a particularly symmetric final color. Precisely one unit of the spin k occurs in every unequal readout. Thus the result is a nonvanishing probability of quantum-resolved geometric disagreement, not an order-one fractional failure of a classical smooth metric. The area to infinity statement is escape in probability from any FIXED finite set of J, not an assertion about a monotone increase of every sampled quantum trajectory.

## The elementary symmetry that lets us track a genuine preparation

The initial vector is F from dipole-exact-metric-swap.md restricted to J=1; there K=-F. Put Phi_-(J)=F_J-K_J and Phi_+(J)=F_J+K_J. These are fixed polarizations in the (p,q)=(1,1) and (2,0) angular series respectively, up to J-dependent real normalization. For precision, consider the equivariant maps from symmetric products of the complexified U(4) generators into End(H_J) by symmetrized multiplication. The degree-two polynomial source with upper/lower pairs separately alternating (respectively symmetric) is a fixed trace-free tensor in (wedge^2 C^4) times its dual (respectively the symmetric square times its dual). Coincident upper/lower index traces vanish by the two disjoint zero-sum color forms defining F,K; their two separate exchange symmetrizations give proportional to F-K,F+K. The corresponding highest irreducibles occur once both in the generator tensor and in each allowed End(H_J). Equivariance therefore gives the SAME angular vector when transferring between J, not arbitrarily rotating the zero-weight degeneracy. Equivalently, apply the f† intertwiner to the unique full-irrep map and use Schur's lemma. The factors are nonzero from J=1 for the minus series and J=2 for the plus series, as is also seen directly from their norms below. Since the actual f† and f preserve these angular tensors, conditional on total J the evolving angular state is exactly the normalized Phi_-(J), for any time and any couplings with a nonzero transition probability. Criticality will ensure that large J is really reached asymptotically.

## Conditional mismatch at every J

Use S,T,d_1,d_2,k and the integer variables m,x,z as in the unconditional fixed-area swap note. K still only connects equal or nearest-neighbor k in a fixed common coloring. Its diagonal at k>0 is exactly
   K_kk = (F_kk/2) [1-(S+1)(T+1)/(k(k+1))].
To see this project J_1-J_2 along the total pair vector in spin k: within this irrep its diagonal vector part is (C_1-C_2)(J_1+J_2)/[k(k+1)] by rank-one covariance, with C_1-C_2=d_1(S+1). Do likewise on the opposite pair and use the singlet relation between the two total vectors. At k=0 both differences are zero; the diagonal is zero without division. Since ||F||=||K||,
   9 ||Phi_-||^2 = D_J+H_J,     9 ||Phi_+||^2 = 3D_J-H_J.
Here D_J is the prior exact unnormalized positive sum, and
   H_J=sum_(x+z+m=J) m(m+2)(m+1)^2(2x+m+2)(2z+m+2).
This follows by using the same exact d_1,d_2 sum on F^2 (S+1)(T+1)/(k(k+1)); both angular states share the same off-diagonal numerator N_J/9 because F is diagonal. Convolution of sum_x(2x+m+2)t^x=[m+2-mt]/(1-t)^2 gives
   sum_J H_J t^J = 108t(t+1)(t^2+4t+1)/(1-t)^9.
Consequently the EXACT, normalized mismatch probability in the actual minus-polarization ladder is
   P_-(J)=N_J/(D_J+H_J)
         =2(J-1)(J^3+11J^2+36J+38)/[9(J+1)(J+2)(J+3)(J+4)].
It starts at 0, and tends to 2/9. The independently prepared plus polarization, available at J>=2, has
   P_+(J)=14(J^3+11J^2+36J+38)/[27(J+2)(J+4)(J+5)] ->14/27.
This latter choice need not be perfectly metric-matched initially. DipoleGrowingMetric checks the finite extraction and the distinct limiting normalizations, while the actual SU(2) fusion derivation is explicit here.

Finally the physical critical Jacobi measure of the first state is the (p,q)=(1,1), n=0 absolutely continuous measure in dipole-critical-physical-spectrum.md. For every fixed J the transition amplitude out of the bottom into its J coefficient tends to zero by the Riemann–Lebesgue lemma applied to its absolutely continuous polynomial-weighted finite spectral measure. The same holds for every fixed finite set of areas. Thus the unconditioned joint mismatch probability sum_J Pr[J at time t] P_-(J) tends to 2/9, since P_-(J) is bounded and converges. This uses the original autonomous, globally U(4)-symmetric, positive-critical evolution on the entire face-matched sector, not a homogeneous scalar or an extrapolated large-J recurrence. In particular the distinct two numbers 28/45 (fixed-area oscillation from F) and 2/9 (area-changing evolution from the given exactly matched small boundary) do NOT describe the same preparation.
