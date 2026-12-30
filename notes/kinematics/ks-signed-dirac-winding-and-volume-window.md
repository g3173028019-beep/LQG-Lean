[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A signed, gauge-invariant gravitational winding tests the positive-volume endpoint

The missing signed generator in the [area-clock Kasner reduction](ks-relational-kasner-circle-and-halfline-endpoint.md) is not just an auxiliary mathematical variable. A primitive noncontractible torus holonomy, dressed by the physical transverse-frame orientation, gives a bounded classical **Dirac observable of modulus one** that measures its *sign*. Quantizing even one such true winding is incompatible with keeping both exact unitarity and exact translation of the positive physical volume. There is an explicit isometric/POVM alternative whose defect, noise and physical volume window are all determined, not fitted.

## The closed gravitational observable

Use the same nonstatic LRS vacuum branch. At the chosen transverse clock T=log b let x=e^Q>0, p=P/e^Q and V_T=e^{3T/2}x. Along a primitive, oriented transverse x-axis orbit of coordinate length L, start and end at the same marked base point and let h be its ordinary SU(2) holonomy. Let n be the unit internal direction of the densitized triad contracted with the oriented transverse Killing-plane normal to that cycle at its base. It transforms in the adjoint just where h is conjugated; homogeneity removes dependence on the arbitrary base point. The two marked periodic directions/orientations are part of this reduced system. With τ_i=−iσ_i/2 the genuine gauge-invariant signed combination
  Z_T=½ tr h − i tr[(n·τ)h]
is exactly exp[i L A_x^1/2]=exp(−i μ_T p),   μ_T=γκ L e^(−T/2)/4 .
The equality and unit modulus use the aligned nondegenerate LRS orbit, not an arbitrary SU(2) matrix and unrelated n. Both sines and cosines are measurable classically; replacing this by the trace alone deletes genuine data. T is a clock reading, so Z_T and V_T are complete observables on the explicitly constrained vacuum branch, not gauge-variant kinematical open links. The signed complex quantity need not itself be self-adjoint; its real and imaginary parts are the two physical readings.

## Even one exact winding cannot be unitary on x>0

Put a=ℏ μ_T>0. The natural exactly covariant quantization would require Z† x Z=x+a on their spectral domains. If Z were unitary this is impossible: x has spectrum [0,∞), whereas x+a has spectrum [a,∞). Equivalently the nonzero projection onto 0<x<a would have to be taken to zero by unitary conjugation. This conclusion requires neither differentiation at zero winding nor continuity of the family, and it is sharper than the deficiency-index statement alone. It excludes these *joint* demands, not all quantizations of the classical signed observable.

The positive component has a canonical unilateral realization
  (S_a ψ)(x)=0 for 0<x<a,       (S_a ψ)(x)=ψ(x−a) for x≥a .
It is an isometry with S_a† x S_a=x+a, S_a†S_a=1, but S_a S_a†=1−P_a with P_a=1_{(0,a)}(x). On normalized states the order defect is exactly the probability mass in the bottom interval. This interval corresponds to a **physical** longitudinal-volume window
  0<V_T < e^{3T/2}a = (γκℏ/4)·(L e^T),
i.e. area-scale constant times the actual proper length of the chosen transverse winding. It is not a universal minimum volume or a statement that all LQG states bounce there. A quantization with a doubled signed-orientation degree of freedom would be a different branch model.

## A definite measurement prescription for both the signed winding and the curved circle

Extend ψ by zero from ℝ₊ to the full x-line (isometry J). Compress the ordinary full-line momentum spectral PVM to M(Δ)=J† 1_Δ(p_full) J, a positive normalized POVM on this physical Hilbert space. Its first moment for exp(−i μ_T p) is exactly S_a. For any bounded *even* symbol F(p), its first-moment operator is
  M(F)=½[F_D+F_N],
where F_D/F_N are the corresponding sine/cosine (Dirichlet/Neumann) half-line functional calculi. This follows by decomposing the zero extension into its even and odd parts on the full line. Thus if the previous closed circular Wilson is to be measured as a function of this same signed-momentum POVM, it has a distinguished compressed first moment **(W_D+W_N)/2**, not a choice of one reflecting endpoint by fiat. The POVM for the outcome is the image of M under the true Wilson symbol; it is not automatically the spectral PVM of that first moment. This is one explicit physical measurement scheme, not a uniqueness theorem for all covariant POVMs.

The loss of sharp joint measurement can itself be tested algebraically. Set C=(S_a+S_a†)/2, Y=(S_a−S_a†)/(2i). With the obvious sign of the sine fixed by the complex exponential convention,
  M((Re Z)²)−C²=P_a/4,       M((Im Z)²)−Y²=P_a/4,
  [C,Y]=P_a/(2i).
These are exact operator identities, not generic uncertainty inequalities. On a packet whose physical support is above the quoted volume edge the intrinsic extra variances vanish; on a packet entirely below it each is exactly 1/4. Distinguish the isometry of the first-moment winding from a reversible unitary evolution: the displayed order defect is not identified with a dynamical transition probability for the universe.

**Verification.** Decomposing x=ja+u, 0<u<a identifies the physical half-line exactly with an arbitrary L²(0,a) amplitude on each nonnegative integer cell. KSKasnerWinding proves the two winding orders, real/imaginary commutator and the cosine moment noise for *all* cell sequences. The physical SU(2) dressing, clock reduction, volume conversion, compressed measurement and spectral interpretation are analytical.