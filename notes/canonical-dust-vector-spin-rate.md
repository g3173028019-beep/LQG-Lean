[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Quantitative true spin-moment propagation and rectangular vector-square resolvent approximation at fixed graph and fixed Planck

The preceding essential self-adjointness of the actual original vector square and the unique signed regular vector unitaries establishes genuine dynamics and spectral domains. Their LINEAR growth in the actual spin cap now also gives a quantitative approximation rate, not merely strong resolvent convergence with unknown boundary leakage. True signed vector propagation preserves every finite polynomial spin moment with an exponential-in-time bound, and exact enlarged-output vector-square resolvents admit an explicit convergent finite-spin error budget on finite input geometry blocks. The full nested Lorentzian scalar does not have this linear growth estimate here; no such general tail bound is inferred for its original positive physical Hamiltonian.

## Linear band spin-shell estimate for the actual original self-adjoint vector words

Use either the actual doubled self-adjoint A=closure [[0,W₀^†],[W₀,0]] of the original vector column W, or the actual self-adjoint gauge-invariant signed coordinate B[X] with the explicitly bounded covariant regular frame extension established earlier. Denote either by L. Scale physical time by the fixed microscopic action if needed; all constants in what follows may depend on that fixed graph, action and, for a signed spatial control, the chosen bounded frame extension. Label half-integer spin caps by integer t= max_e (2j_e) and let N=1+t be the positive diagonal operator on the true full representation direct sum (with the same N on doubled components if used). Write E_k for exact shells N=k. Finite bandwidth means E_l L E_k=0 when |l−k|>r, for some fixed integer r. The proven original vector estimate gives ||L E_k||≤C k. Separating the finite shifts d, each L_d=Σ_k E_(k+d)L E_k sends mutually orthogonal input shells into mutually orthogonal output shells. Consequently L_d N^−1 is bounded with norm ≤C, and L N^−1 is bounded by (2r+1)C in the indicated closure sense on its natural weighted domain. This is a true operator estimate on the whole graph, not on a regular wavepacket.

Fix p≥0 and let N_R^p be the bounded positive weight min(N,R)^p. For a fixed shell shift |d|≤r, the scalar relative weight change

    | min(k+d,R)^p/min(k,R)^p−1 | ≤ C_(p,r)/k

uniformly in k≥1, R≥1, k+d≥1. For k≥2r this follows from the mean-value theorem for positive powers and the fact that the clipped ratio differs from one by at most O(r/k); finitely many smaller k are harmless. The same bound holds using unclipped N^p. By orthogonality of each shift component the relative commutator [L,N_R^p](N_R^p)^−1 is a uniformly bounded genuine operator, with norm ≤C_p independent of R. The finite spin compressions L_J=P_J L P_J satisfy the same bound because the cap commutes with every diagonal N_R^p. Here we can also use the rectangular doubled cap P_J^in⊕P_(J+r)^target, which likewise commutes with the diagonal weights.

For any finite compression the exact differentiation of its bounded unitary e^(it L_J) gives

    ||N_R^p e^(it L_J)ψ|| ≤ e^(C_p |t|) ||N_R^p ψ||.

Indeed the self-adjoint L_J part contributes no real change in the norm derivative of N_R^p ψ(t), and the commutator factor just bounded gives Gronwall. This proof works on the whole Hilbert space (the finite compression acts by zero outside its cap). The actual true essential self-adjointness on finite tests implies L_J→L in strong resolvent sense: for any finite test the full output is eventually kept and L_J agrees there, and the finite tests form the actual operator core. For a direct verification, use the resolvents at i with uniform norm ≤1 and convergence of (L_J+i)u→(L+i)u on the core to conclude convergence on the dense range (L+i)core and then in the whole Hilbert space. The corresponding unitaries converge strongly at fixed times. Passing the bounded N_R weights first and then monotone R→∞ proves the true weighted result

    ||N^p e^(itL)ψ|| ≤ e^(C_p|t|) ||N^p ψ||,      ψ∈Dom N^p.        (1)

Thus the real vector unitary preserves every finite polynomial spin moment, including the exact unclipped original vector evolution on the full Hilbert space. This derivation needs no assumption of tails of the actual physical state and no quantum phase-space compactness.

## Explicit finite-spin norm error for true signed vector evolution

Choose p>1. The true closure L is bounded from the N graph norm to ordinary Hilbert norm by the finite-shell estimate. For any u∈Dom N the difference L−L_J is supported in its **input** on shells above J−r (up to the harmless fixed convention shifts for rectangular P_J), with norm≤C ||N 1_(N>J−r)u|| by the same finite shift decomposition. The ordinary weighted tail bound then yields

    ||(L−L_J)e^(itL)ψ|| ≤ C (J−r)^(1−p) e^(C_p |t|) ||N^p ψ||.

All actual evolved states here lie in Dom L by (1) with p≥1 and the weighted graph bound. Duhamel between exact self-adjoint L and bounded self-adjoint L_J (or the corresponding strong norm comparison on the common dense weighted domain) gives the explicit rate

    ||(e^(itL)−e^(itL_J))ψ||
                 ≤ C |t| (J−r)^(1−p) e^(C_p |t|) ||N^p ψ||.             (2)

In particular on any fixed finite geometry input range this is a norm bound on that finite block, not just pointwise convergence. It uses finite shifted spin outputs and a true unitary, and does not justify a generic analogous approximation for higher-order scalar or full physical Brown/Gaussian evolution outside the previous regular packet hypotheses.

## Quantitative original positive vector-square resolvent on finite regular input ranges

For L=A doubled original vector column, choose the precise **rectangular** cap input P_J and target P_(J+r). Its bounded off-diagonal compression A_J has input-to-target block W_J=P_(J+r) W P_J, i.e. the entire true signed vector output of every allowed input spin is retained. Then (A_J²)|_input=W_J*W_J is exactly the genuine rectangular positive Gram matrix, zero on the outside input. The unrestricted A² input is the true essentially self-adjoint vector square Y=W*W. Thus use the scalar spectral identity for any self-adjoint A and s>0,

    s/(A²+s) = sqrt(s) ∫₀^∞ e^(−sqrt(s)t) cos(tA) dt,

with the same expression for A_J. For ψ in the input finite geometry range, split the integral at T. The difference of the two cosine evolutions is bounded by (2) for t≤T and by 2||ψ|| thereafter. Consequently the exact original vector-square resolvent error satisfies

    ||[s/(Y+s)−s/(W_J*W_J+s)] ψ||
      ≤ C_p sqrt(s) T² (J−r)^(1−p) e^(C_p T) ||N^p ψ||
           +2 e^(−sqrt(s)T)||ψ||.                                    (3)

The inequality for the initial segment follows by integrating t up to T and dropping the decaying exponential; the tail is the explicitly integrated positive weight. For each FIXED s>0 take T=(p−1)log(J−r)/(2(C_p+1)) for J sufficiently large. The first term is then bounded by a logarithmic square factor times (J−r)^(-(p−1)/2), and the second by 2(J−r)^(-sqrt(s)(p−1)/(2(C_p+1))). This is an explicit convergent finite error bound on any fixed finite input geometry cap, with known abstract shell constants from the original vector coefficient bounds. It is robust to degeneracy of volume eigenvalues; no lower bound of AL at high spin is required. It permits certified upper/lower estimates for the true finite compressed vector-square resolvent if the finite matrix entries and the coefficient envelope constants are evaluated rigorously. The method retains the correct output enlargement and gives an actual truncation rate rather than assuming that low finite eigenvalues stabilize. The rate deteriorates as s↓0; the actual vector kernel projector is obtained by subsequently taking the positive resolvent parameter to zero, and its nontrivial regular overlap has NOT been classified. Nothing here proves a convergence rate uniform down to that unknown kernel or an exact vector/scalar commutator algebra.

**Proof scope:** Lean verifies the scalar shell compensation, weighted-tail and logarithmic error exponent algebra and rectangular norm positivity. The actual finite-band operator bounds, weight-commutator proof, strong/weighted unitary passage, Hilbert-space Duhamel and true resolvent integral are the full analytical proof above.
