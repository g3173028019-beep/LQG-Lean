[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual tetrahedron-volume insertions at the longitudinal EPRL support edge

The previous packet identified the exact least linear-spin cost in the limit. This note connects that *global* cost of the unconstrained transfer graph to a true quantum-geometry observable on its actual intermediate tetrahedra: not just a bound on spin labels, and not a stationary Regge picture. The dimensionless observable is V=√|Q|, Q=J₁·(J₂×J₃) on a normalized four-leg SU(2) singlet; fixed volume prefactors may be restored. We neither posit positivity of the Lorentzian amplitude nor read a Born probability from a signed integral.

## Exact excess identity and quantum-volume budget

Use the previous ten supporting link edges e=xy, weights μₑ=1/2 or 1, with incident weights summing to one at every vertex. At arbitrary fixed admissible exterior spins put C=Σₛₓrˢₓ, L*=Σₑ μₑ |mᵏₑ−m⁰ₑ|, E=C−L*. Choose σₑ as the sign of each endpoint spin difference (either sign when zero). For each *true* support side tetra let p=rˢₓ+rˢᵧ, Δ=mˢ⁺¹ₑ−mˢₑ, g=p−|Δ| and h=max(0,−σₑ Δ). Then

   E = Σₛ,ₑ μₑ (g + 2h).

This is exact (endpoint telescoping), not merely a consequence of the asymptotic minimum. The four-face Gauss projector requires g to be a nonnegative INTEGER, and 2h is a nonnegative integer. In particular E is a nonnegative half-integer, Σg≤2E and total backward spin flow on these ten actual trajectories is at most E. In the pairing (rₓ,rᵧ)|(mˢ,mˢ⁺¹), the admissible intermediate spin s ranges in [|Δ|,p] with unit spacing and therefore the genuine intertwiner dimension is ≤g+1. At E=0 every one of the 10k selected side tetra is one-dimensional, with no backward flow anywhere.

Use the exact tridiagonal physical triple-grasp formula from [Schliemann, CQG 30 (2013) 235018](https://arxiv.org/abs/1307.5979) and the project's earlier generic-four-spin-volume.md. If α_s is the off-diagonal magnitude of Q at cut spin s between s−1 and s, q=|mˢ⁺¹−mˢ|, d=|rₓ−rᵧ|, b=mˢ⁺¹+mˢ, then
   
  16 α_s² = (s²−d²)(s²−q²)((p+1)²−s²)((b+1)²−s²)/(4s²−1).
   
Here layer superscripts on m are not cut-spin powers. Every nonzero bond has s≥1 and q≤s≤p. Put T=1+p+b. Using s²−d²≤s², s²−q²≤2sg, (p+1)²−s²≤2T(g+1), (b+1)²−s²≤T² and 4s²−1≥3s² gives 16α_s²≤(4/3)T⁴g(g+1). Zero diagonal and the two-neighbor Schur bound give ∥Q∥≤2 max α_s≤T² g, including g=0 where no bond exists at all. Hence for T*=1+2maxₑm⁰ₑ+3C (the previous Gauss telescope ensures T≤T*):

   Σₛ,ₑ∈support ∥V²ₛₑ∥ ≤ 2 (T*)² E,        Σₛ,ₑ∈support (dim Invₛₑ−1) ≤ 2 E.
   
These inequalities are independent of refinement depth. At C=O(J), E=o(J), the *sum across the whole depth* of the selected squared-volume norms divided by J³ vanishes. Conversely a tetra among those ten channels with dimensionless volume v J^(3/2) requires a positive order-J cost excess at fixed macroscopic label budget. No near-real saddle, signature test, quantum-to-classical angle assumption or lower bound for the total amplitude is involved. A statement about all 36 edge types, or an operator applied before individual Lorentz integrations with absolute-value positivity, would not follow.

## An actual nonzero first excitation of the volume readout

Keep one support side tetra at bounded integer slack g, with rₓ/J→a>0, rᵧ/J→b>0, mˢ/J→c>0, mˢ⁺¹/J→d>0 and λ=a+b=|c−d|>0. The opposite pair inequalities are then strict for large J. Its *full* intertwiner space contains exactly g+1 cuts q+l, l=0,…,g. On the bond 1≤l≤g the previous exact formula gives
 
  α_(q+l)/J² → √(abcd) √[l(g+1−l)].
 
Specifically the four numerator factors have leading terms 4ab J², 2λl J, 2λ(g+1−l)J, 4cd J²; 4s²−1∼4λ²J². Thus, up to the common diagonal phase putting signed grasp into real Jacobi form, the entire finite matrix Q/J² tends in norm to 2√(abcd) times the x-component of spin g/2. Its signed eigenvalues tend to √(abcd) times −g,−g+2,…,g. These are the actual channels selected by the global transfer budget, not fictitious independent oscillators. In particular at g=1, already at finite spins, V=√α_(q+1) times the identity on the true two-dimensional invariant space, not an average over unknown intertwiners.

This reading can be realized on explicitly admissible boundary families rather than a conjectural continuous infimum. For the inversion-even exterior near the prepared solution, round all m,h to even INTEGER spins within O(1) of their target and do so consistently under cap inversion. Strict exterior tetrahedral shape inequalities make all these cap intertwiner spaces nonzero for large J. On the active slab of the earlier optimizer, the three equations on each active matching triangle now have integer solutions (differences of even integers divided by two); choose r₂,r₃ as nearby integers, determine r₆ and r₄ from the two integer saturated edges, and reflect. All other constraints have an order-J margin on the documented chamber, giving exact E=0 for all sufficiently large J of this family, with all other layers inactive. A V insertion in ANY of its ten support-side tetra identically annihilates the physical contracted tensor term.

Now raise just r₂ on that active slab by one ordinary integer spin, keeping the actual exterior fixed. Admissibility is maintained by the nonsupport margins. Exactly the one supported tetra at (2,6) now has g=1 (the only positive-weight edge at vertex 2); all nine other supported tetra on that slab and all supported inactive-layer tets retain g=0. The linear cost excess is exactly one. At b=0 its four spin ratios are 0.028, |√(839/3900)−√(199/1200)|−0.028, √(199/1200), √(839/3900). Hence its V/J tends to (abcd)^(1/4)=0.1108918625… rather than zero. Replacing the actual identity sew at that side tetra by its V insertion multiplies the fixed-label EPRL component by √α_(q+1) exactly, irrespective of the chosen contractions and uncut Lorentz integrations elsewhere. This identity is valid even when that component happens to vanish; it does not prove a nonzero dynamical matrix element, a probability for the selected labels or universality for other boundary preparations.

Verification boundary: ThresholdTetraVolume.lean checks the weighted defect identity, arbitrary-depth signed telescope, true bond factorization/normalization and a pair of physical half-spin channel counts. Operator-norm estimates, representation identification, insertion statements and the asymptotic spectrum are analytic, not independent full Lean proofs.
