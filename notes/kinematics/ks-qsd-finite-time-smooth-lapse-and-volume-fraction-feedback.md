[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The actual finite-time smooth-lapse residual and its volume-fraction feedback law

A vanishing constraint derivative at the chosen CMC clock event is not propagation, and even the preceding genuine regional clock history did not show that local Hamiltonian balance remains controllable. In the same original QSD plus one homogeneous scalar model the exact finite chart admits a particularly useful dynamical identity. A regional **densitized** Hamiltonian residual is driven by the measurable derivative of its volume fraction and an explicit term proportional to the residual itself, with the genuine two-sided clock ordering kept. This gives a finite nonzero initial-time constraint-retention estimate on the same inhomogeneous curved prepared data, and a more useful conditional longer-time diagnostic than simply extrapolating the first initial tangency calculation.

## An ordering that makes the total lapse vanish exactly

Use actual safe-depth chart words S_i=H_i/ell, V_i=V_i,AL/ell³ with the same geometric conversion in the matter units, real smooth bounded regular extensions in the proof, S=sum S_i, V=sum V_i, W=sqrt(V), M=V^-1. The extensions may be taken positive for V_i on the entire proof chart so W is bounded below. Let Lambda=−2 W S W be the normalized clock squared. For any fixed spatial weights N_i define
     
    S_N=sum N_i S_i,   V_N=sum N_i V_i,   f_N=V_N M,
    Lambda_N=−2 W S_N W,
    C_N=Lambda_N−{Lambda,f_N}/2 .

The operators V_i commute exactly, thus f_N is self-adjoint. C_N is a region-weighted densitized residual of the same homogeneous scalar constraint: the scalar kinetic energy is distributed by actual volume fraction, with the symmetric anticommutator. For N=1 it is identically zero, even before imposing positive frequency. It is not a new independent matter constraint, nor the unsandwiched initial lapse expression of the earlier packet by definition. On the regular leading chart C_N=−2v(S_N−r_N S), r_N=v_N/v, so its divided physical residual is exactly the same weak smooth-lapse comparison as before. Multiplying by the actual volume on a regular fixed graph makes the two chosen orderings asymptotically equivalent on the tested initial phase; keeping C_N itself avoids claiming a raw finite-spin R_1 vanishes away from sum-density ordering.

## An exact noncommutative feedback identity at every finite depth

For any observable B use the dimensionless squared-frequency derivation delta B = j i[Lambda,B]. Define ordinary local volume currents J_N=j i[S,V_N] and J=j i[S,V]. The disjoint actual old-star chart gives [S,S_N]=0 and [S,V_N]=[S_N,V] EXACTLY. This relies on genuine disjoint radial regulator balls and opposite magnetic endpoints of each unchanged middle link; it is not an assertion about unrelated arbitrary embedded LQG regulators.

Let X_N=delta V_N=−2 W J_N W and X=delta V=−2 W J W. By the common-volume product identity,
     
    [Lambda,Lambda_N] = 4 W(S V S_N−S_N V S) W .
     
Since S and S_N commute, replace the difference in the parentheses by S[V,S_N]−S_N[V,S]. Use J_N,J and W S=−(Lambda W^-1)/2 to obtain the exact finite regular-chart response
     
    delta Lambda_N = Lambda_N M X − Lambda M X_N .
     
No W or Lambda has been replaced by an expectation value. Write E_N=delta f_N. Differentiating V^-1 exactly gives delta M=−M X M. Since f_N=V_N M,
     
    E_N=(X_N−f_N X) M,       X_N= E_N V+f_N X .
     
Then substitute into the previous equation, differentiate the symmetric term in C_N (Lambda is conserved), and keep all order corrections. The result and its Hermitian conjugate are

    delta C_N = C_N M X + [f_N,Lambda] M X/2
                         − Lambda M E_N V − {Lambda,E_N}/2
              = X M C_N + X M [Lambda,f_N]/2
                         − V E_N M Lambda − {Lambda,E_N}/2 .

The feedback term can thus be placed with the residual on the RIGHT, important for controlling a state with small constraint norm but without a small residual operator norm. This is an equation of ACTUAL finite regular-chart operators (on the smooth proof extension when needed), not a classical stress-tensor analogy. The only additional spatially weighted force is the actual measured volume-fraction response E_N. In the commuting classical slow-data rewriting delta C_N approximately equals (X/V) C_N−2 Lambda E_N, or delta(C_N/V) approximately equals −2 Lambda E_N/V. This rewriting is illustrative, not a substitution in the main quantum bound.

## Norm propagation using the same physical positive root

At each sufficiently fine then FIXED physical graph the smooth total-Y full-word bounds on the original genuine histories give
    
    ||C_N||+||E_N||+||X|| <= C_mesh sup|N| + C_mesh,
    ||[Lambda,C_N]|| <= C_mesh sup|N|/j,
    ||[E_N,M]|| <= C_mesh sup|N|/j .
     
For the C_N commutator, the displayed identity explicitly reduces it to 1/j times bounded terms. The commutator [f_N,Lambda] itself is O(1/j). For the third bound use E_N as the fixed-length bounded normalized response of slow functions of the true local AL volumes to the original E/T word, including the actual two common volume wings. Commuting a smooth slow M through each resulting differentiated coefficient/true changed slot once more contributes O(1/j), by the same total-Y and finite fresh-factor commutator rules (smooth divided-difference integrals on the bounded chart preserve the estimate). Thus V E_N M Lambda = E_N Lambda+O_mesh(1/j) in operator norm, while the fast angular operator E_N need not almost commute with Lambda.

Choose an interior positive physical input band and two-leg larger positive collar P for the measured operators, K=sqrt(Lambda) on it. Take a globally positive smooth continuation k with lower a>0 for the proof. Let psi(phi)=exp(−ij phi K) psi(0) on the inner band. Since C_N has small commutator with Lambda and hence with k, it almost preserves this band in the following precise sense: if h(k) equals 1 on the input support and is compactly inside P, then (1−P)C_N psi=(1−P)[C_N,h(k)]psi has norm O_mesh(1/j). Likewise all smooth exponentially damped inner-band inputs. We do not assume E_N has the same slow commutator.

The exact physical scalar-time derivative of P C_N P is the Sylvester inverse of the two-leg delta C_N. Insert the SECOND line of the feedback equation, apply positive exponential damping and put C_N on the right. Moving C_N through the first damping function costs O_mesh(s exp(−a s)/j) by bounded spectral Duhamel. The raw-to-band C_N error just proved is similarly harmless. These operations bound the feedback term by C_mesh ||P C_N P psi|| in the physical differentiated vector. The source term containing E_N is not estimated by commuting it through the energy. Instead define a directly constrained measured family, for a fixed finite mesh and band,
     
    Q_N(phi) = integral_0^infty e^(−a s)
       [ ||E_N exp(−sK) psi(phi)|| 
         + ||E_N Lambda exp(−sK) psi(phi)|| ] ds .
     
All incoming wings are smooth compact positive-frequency weightings on the initial energy support. The detector E_N is the actual squared-frequency derivative of the geometrical volume fraction and bounded on the regular chart. Its full outputs may be retained for this bound, or measured with a larger regular chart collar; no claim of an independent normal local scalar frequency is made. Since each damping is at least exponentially integrable, Q_N is uniformly bounded by C_mesh sup|N|. It can be much smaller if the physical volume proportions do not evolve appreciably on those weighted states. The remaining explicit [Lambda,f_N] term is O_mesh(1/j), as is the M commutation surplus. Thus
     
    ||j i[K,P C_N P] psi(phi)|| <= C_mesh ||P C_N P psi(phi)||
                                    + C_mesh Q_N(phi)+o_j(1).
     
The same follows for the actual true measured regular operators: use the old all-order signed-volume/proportional-depth guard to transfer Schrödinger states and all compact inner frequency wings to the smooth proxy, and retain the genuine bounded regular detector insertions. For E_N measured as a derivative with the TRUE raw Lambda, separated magnetic windows and fixed polynomial bound on the true raw graph generators ensure that their difference on the propagated true inputs, after one bounded smooth volume-fraction insertion and the factor j, is o_j(1). This is the same guard step as for the actual corrected clock derivative, not formal differentiation of an arbitrary norm error. C_N itself may be measured by its actual raw words in the interior or by smooth bounded extensions having that limiting response. The equation above is a norm estimate on those true physical regular measurements, not a general identity outside the regular volumes.

For the true Heisenberg evolution of this finite chart integrate the derivative on the incoming state. If c_N(phi)=||P C_N P psi(phi)||, then the norm variation is bounded by integrating the right side (unitary invariance). Gronwall gives on the allowed regular positive window
     
    c_N(phi) <= e^(C_mesh |phi|)
                [ c_N(0)+C_mesh integral_0^|phi| Q_N(s) ds+o_j(1) ] .
     
The same result applies for negative field times with their reversed integration. Thus **actual local residual propagation can be diagnosed by changes of measured volume fractions on the energy wings**, without independently following every microscopic local E/T amplitude. This is a conditional longer-time diagnostic within the true guarded regime, not a proof that Q_N stays small for all such times.

## A nonzero interval for every bounded fine smooth lapse on the curved prepared data

For the prior warped CMC fixed physical-volume data one can choose one sufficiently fine mesh such that c_N(0)/(2vE_*) is uniformly small for every N with bounded C^51 norm, by the actual polynomial weighted-energy filter and regular geometry transfer. Indeed Lambda=-2v S and f_N=r_N at the reference, so no new initial fit is needed. At this subsequently fixed mesh all the propagation constants above can be chosen uniformly over this class, since every finite sum and its commutator is linear in the finitely many bounded N_i. If desired one may use the simpler uniformly bounded Q_N estimate rather than monitoring its actual small values.

Given any prescribed residual tolerance choose this mesh first, then a nonzero field-time length T_* small enough for the above finite-graph bound and the existing true positive regularity guard. For all sufficiently large actual old spins, on that same evolving state the true smooth-lapse residuals stay uniformly below the prescribed tolerance throughout the nonzero time window (compare physical H_N by the fixed regular normalization, instead of comparing dimensionless residuals across different volume scales). This is a finite-duration statement, not merely the initially small derivative or a formal order-two Taylor calculation. The same fixed finite curved torus can be used for the earlier corrected local clock transport; take the minimum of their positive time windows. No constant uniform in spatial mesh size is proved, and no off-shell closure or independent lapse evolution has been introduced. The exact feedback identity cleanly identifies the remaining physical issue: control unequal evolution of the local volume fractions, including their genuinely noncommuting frequency wings, on a mesh-uniform duration. The Lean leaf verifies commuting-star product reduction, inverse fraction algebra, the doubled noncommutative feedback relation and finite tolerance algebra; the true smooth-word propagation and spectral estimates are analytic.
