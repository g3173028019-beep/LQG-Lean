[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Direct constraint propagation on the raw original finite positive-frequency dynamics, without an all-cell regularity hypothesis

The previous all-mode conical Regge result used a smooth regular proxy and a direct trajectory comparison requiring very small joint active-spin/volume escape. For macroscopic Hamiltonian constraints that is stronger than necessary. Here an exact identity works on the original FRACTIONAL-volume finite matrix even if some cells become degenerate, plus its actual positive global scalar branch. The sufficient propagation conditions are measured spatial second moments of particular physical source insertions and of the transition through the *global* zero-volume sector. This is a different, direct route to constraint control, without replacing the true generator or assuming every microscopic spin remains regular. Its physical moment estimates on arbitrary actual evolved states are not yet proved; this packet specifies exactly what must be bounded and why.

## Actual global positive-volume range and its only compression correction

Fix each explicit true finite graph-history chart with local ordinary properly symmetrized E/T matrices H_i and actual positive AL volumes V_i, in physical units. They are the raw original fractional-volume matrices on the genuine compatible actual retained graph, not the smooth proxy. Keep distinct-star commutation [H_i,H_l]=[H_i,V_l]=0 for i!=l from the genuine fixed-middle-label radial factorization. This applies on such a chart irrespective of how small a cell volume may be. Let H=sum H_i, V=sum V_i, W=sqrt(V), Theta=−2 W H W. All V_i commute. Let Q=1_(V>0), P0=1−Q. The actual positive scalar-frequency subspace lies in Q (Theta annihilates P0 and hence Q reduces Theta). This follows directly from the two volume wings, without assuming a physical lower bound on all cells.

On Q the true V is invertible in this finite chart. Write M=V^-1 there. V_i and V_N commute with Q. Let H'=Q H Q, H_N'=Q H_N Q (suppress the Q labels on W,V). Theta and Theta_N are unchanged by these compressions. A crucial subtlety: H and H_N commute in the actual whole chart, but H' and H_N' need not commute on Q. The exact correction is
     
    [H',H_N']=Q H_N P0 H Q−Q H P0 H_N Q .
     
It explicitly passes through the TRUE global zero-volume sector, not an artificial local cutoff. In a genuinely disjoint-star chart, a local operation on star i can reach P0 from Q only when all other stars already have zero volume: its matrix element commutes with every other V_l. Hence this correction samples only the actual histories in which at most ONE site has positive volume on the incoming side of the intermediate zero-volume transition (and likewise on the outgoing side). It need not vanish on an arbitrary physical state. It is precisely the missing term if one blindly uses the regular disjoint identity on an inverse-volume-compressed raw Hilbert space. An incoming path with some individual V_i=0 but at least two other sites positive is not excluded by this boundary term.

## Exact integrating identity on Q with the global extinction term

Use physical delta=(i/eta)[Theta,·], X=delta V, X_N=delta V_N, f_N=V_N M, E_N=delta f_N. The relation [H_N',V]=[H',V_N] still holds exactly by Q commuting with the volumes. The finite true raw algebra gives
     
    delta Theta_N=Theta_N M X−Theta M X_N+B_N,
    B_N=4(i/eta) W [H',H_N'] V W .
     
To prove it expand [Theta,Theta_N]=4 W(H' V H_N'−H_N' V H')W, separate the two volume commutators, then the extra [H',H_N']V term. The inverse fraction derivative E_N=(X_N−f_N X)M is unchanged. Repeat the one-sided integrating factor of the previous packet with D_N=Theta_N+Theta f_N, Z_N=M D_N^*. Its feedback cancels exactly as before and the adjoint B_N correction simplifies because M W V=W. Thus on the entire raw global positive-volume range:
     
    delta Z_N = −2 M X M f_N Theta 
                 + M [E_N,V] M Theta 
                 + 4(i/eta) W [H',H_N'] W .
     
No local high-spin/signed-volume cap, commuting slow-variable replacement or neglect of low-volume derivatives is used in this identity. M is the true inverse on the finite nonzero global volume range, which might have a very large norm across a family of charts. It is not silently bounded by a fixed number. Z_N may be non-Hermitian; as before consider its two measured Hermitian components or its norm. The actual densitized residual C_N=Theta_N−{Theta,f_N}/2 is recovered exactly from
     
    M C_N=Z_N−(3/2) M f_N Theta−(1/2) M Theta f_N .
     
This is a physically de-densitized residual on Q which differs from the earlier regular norm only by the measured physical normalization. The exact total N=1 residual still vanishes.

## Actual symmetric source-vector moments, not operator-norm smallness

Use the actual symmetric local class state families (layered or congruent conical) from the previous packets. Class permutations are exact symmetries of the true raw chart, the global Q and the true scalar frequency, so any actual evolved positive state and its true smoothly compact energy-wing reweightings are still class invariant. Let P be a compact physical positive-energy collar with sqrt(Theta) between fixed a,b>0; on it K=sqrt(Theta). Consider an actual incoming state psi(phi)=exp(−i phi K/eta) psi(0) supported inside P. For each site separately define f_i=V_i M, E_i=delta f_i, H_i'=QH_iQ. For each damped weight exp(−sK) define the ACTUAL vectors (all operators on Q)
     
    xi_i^(1) = M X M f_i Theta exp(−sK) psi(phi),
    xi_i^(2) = M [E_i,V] M Theta exp(−sK) psi(phi),
    xi_i^(3) = (i/eta) W [H',H_i'] W exp(−sK) psi(phi).
     
They can be large; their squared norms are explicit positive spectral moments of raw operators on the actual physical positive sector, with the true global inverse retained. They involve local volume-source responses, the common volume current, and the true global extinction-boundary commutator. The third one is absent if the relevant global zero-volume transitions are absent. No auxiliary Fourier dynamics or proxy trajectory is present.

For each fixed s,phi and a source family xi_i, permutation within a class takes xi_i to xi_l, since the operators transform covariantly and the weighted actual state is invariant. For distinct i,l in that class, their inner product is a constant real e_c (the transposition exchanges the vectors and takes the conjugate); the diagonal d_c=||xi_i||² is constant. Between distinct classes the complex inner product is constant under the two independent permutations. For any real weights with zero sum in every actual class, the squared norm of their vector sum is therefore exactly sum_c(d_c−e_c) sum_(i∈c) N_i², with all cross classes canceling. |e_c|<=d_c by Cauchy–Schwarz. In particular
     
    ||sum_i N_i xi_i|| <= sqrt(2) sup|N| (sum_i ||xi_i||²)^(1/2).
     
This applies to these NONCOMMUTING source operators just as to the earlier commuting V_i distributions. No product independence or assumption that X commutes with a local volume is needed. For a fixed lapse whose exact class means differ from its target by at most d_mesh, subtract those tiny class means and bound the extra vector sum by d_mesh sqrt(q) (sum_i||xi_i||²)^(1/2). In the actual congruent conical family its deterministic moment-typed populations give d_mesh=O(n^-51+n^-72+m^-51), so d_mesh sqrt(q)→0; its all-smooth-orbifold-lapse class is covered. In the layered family the same conclusion applies to the transverse-zero-average class from increasing translation quotients.

Define the raw physical source moment (with q actual stars)
     
    B(phi)= integral_0^infty e^(−a s)
                  [sum_(i,k=1,2,3)||xi_i^(k)(s,phi)||²]^(1/2) ds .
     
It is finite for each true finite chart. On the positive band the Sylvester inverse of the exact raw delta Z_N gives the physical derivative (i/eta)[K,P Z_N P]; the projection P on the output is a contraction and the left damping has norm <=e^-as. Thus for every bounded centered/approximately class-centered lapse,
     
    ||(i/eta)[K,P Z_N P] psi(phi)|| <= C B(phi)
     
with a constant uniform under refinement. Integrating the TRUE raw unitary on that physical positive band (no smooth Hamiltonian in this statement) yields
     
    ||P Z_N P psi(phi)|| <= ||P Z_N P psi(0)||+C integral_0^|phi| B(±s) ds .
     
No growth factor involving the unrestricted raw small-volume norm appears. This is a direct sufficient condition expressed on actual true dynamically measured source moments. The high-spin regular proxy bounds would give B=O(ell^0.5) plus negligible order corrections; but this theorem permits other actual full dynamics for which those proxy bounds or its all-cell joint guard fail.

## Recover a physically normalized true residual on the same trajectory

For the two additional terms in M C_N define true local vectors
     
    zeta_i^(1)=P M f_i Theta psi(phi),
    zeta_i^(2)=P M Theta f_i psi(phi) .
     
They are also class-covariant actual operator vectors. In contrast with the previous regular proof we make no claim that M and Theta commute enough outside regularity, nor that the intermediate Theta in the latter expression is bounded on arbitrary f_i outputs. Apply the same exact symmetry quadratic identity to both vectors before summing their weights. Hence if
     
    sup_(|phi|<=T) [sum_(i,k)||zeta_i^(k)(phi)||²]^(1/2) ->0,
    integral_(−T)^T B(phi) dphi ->0,
    sup_N ||P Z_N P psi(0)|| ->0
     
on the true refined physical states (with N in the corresponding bounded smooth class), then
    
    sup_(|phi|<=T,N) ||P M C_N P psi(phi)|| ->0 .
     
This is genuine fixed-duration raw-original weak Hamiltonian residual propagation, under THREE explicit physical measured moment conditions, without first proving that every local radial spin or volume remains in a high regular collar. The two moment conditions can be evaluated on the exact raw positive wave and its smoothly positive frequency wings as above. The last condition includes the inverse-volume behavior of the prepared initial state; it is known on the chosen regular positive leading chart but not automatically true for an arbitrary raw inverse-volume tail. One can also use the displayed finite initial norm as the error budget. No hidden uniform bound on M, raw H or unmeasured output state is taken.

For comparison, in the earlier genuine regular chart the estimates give xi_i^(1)=O(ell²) on the physical energy wings (M=O(1), X=O(ell^-1), f_i=O(ell³)), xi_i^(2)=O(ell^5/j) from a single local commutator, xi_i^(3)=0 since global volume is guarded nonzero with ample local margin, and zeta_i^(k)=O(ell³) with the small [Theta,f_i] correction. Summing square norms over q=Theta(ell^-3) gives the expected O(ell^.5) source scaling and O(ell^1.5) recovery moments. Thus these conditions are quantitatively natural, yet much weaker than requiring a joint no-leakage statement for every microscopic cell: some cells can hit degenerate volume if the weighted physical source moments and the global extinction contribution remain sufficiently small. It is the first comparison in this progression formulated directly on the raw original positive scalar path with no smooth-proxy transfer hypothesis. It is still CONDITIONAL: the required true raw dynamical moments have not been controlled uniformly over these fixed physical windows. It does not analyze graph erasures outside the specified exact chart or prove arbitrary-lapse Einstein continuum evolution. Lean checks the noncommutative global-positive-range compression correction, densitized product expansion, integrating-factor correction and squared-source scale powers; the true vector symmetry and physical positive Sylvester/norm propagation are analytic.
