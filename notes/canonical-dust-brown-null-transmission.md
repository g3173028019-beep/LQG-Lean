[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Strict timelike Brown–Kuchař data reach a nonzero null clock in finite actual lattice time, with an exact Λ=0 bracket certificate

This is the original full cubic Brown physical Hamiltonian, not the Gaussian |C| sign cusp or a hand-chosen null starting slice. At nonzero volume, β=1, Λ=0 there are regular Gauss states of the classical graph with BOTH layer radicands strictly positive and both scalar branches negative, whose actual forward evolution reaches a single material layer with |C|=|D|≠0 in finite proper time. The other layer stays timelike and the total physical energy remains positive. The physical timelike branch ends. On the full absolute-value Hamiltonian of Han–Li–Liu v3 (https://arxiv.org/html/2005.00883v3#S2.SS2, Eqs. 30–37), the symmetry-preserving orbit has a unique locally absolutely continuous continuation into R<0, with a square-root cusp in an unaffected energy readout. The latter side is not ordinary positive-density timelike Brown dust.

**Original graph and finite witness.** Use any fixed even n≥4, translations in y,z and by two in x, proper/internal C4 rotations about x. Do NOT impose the additional x-reflection of the pancake examples. Each layer i=0,1 has dimensionless canonical pairs (Θ_i,w_i) and (b_i,ρ_i) at physical Gauss G_i=0. The complete clover, total-volume bracket K' and normal insertion, BEFORE setting G=0, are those of `canonical-dust-axial-helicity.md`. For β=1, Λ=0, in this common raw normalization C_i=E_i−4L_i, and R_i=C_i²−D_i². The vector is purely axial by C4. The coefficient is the physical one: the vector/scalar prefactor in HLL Eqs. (32),(33) is 2/β, the defining radicand in (31),(37) divides its square by four, and the SU(2) trace with τ selects the cross product instead of the dot product with the same absolute normalization. A common positive unit/multiplicity affects no transversality.

Take w₀=w₁=1, ρ₀=2u, ρ₁=4u and the indicated exactly unit pairs:
    
    (cos Θ₀, sin Θ₀)=(4/5,3/5),      (cos Θ₁, sin Θ₁)=(20/29,21/29),
    (cos(b₀/2),sin(b₀/2))=(20/29,−21/29),
    (cos(b₁/2),sin(b₁/2))=(3/5,−4/5).
    
Let u be the positive root, isolated in (711/1000,712/1000), of Q(u)=199667028127u²−142060131712u−1327104. Both volumes are positive and the transverse fluxes are aligned, so vertex Gauss is exact. The third-order rational Taylor replay constructs the true total E,V in TEN variables (including both independent normal G_i). It takes their canonical bracket, then all actual K insertions, then the two local gravitational constraints, then the real four-pair Poisson bracket BEFORE restricting derivatives to the witness. In particular one cannot obtain this bracket by differentiating only along the single parameter u. Layer results are
    
    D₀=−256/4205, D₁=1008/21025,
    C₀=(119000354555196u²−251977344608256u−5898240000)/(312654008100625u),
    C₁=(1797003253143u²−1384507185408u−11943936)/(2210253125000u).
    
Here C₁+D₁=0 exactly. Reducing the numerators of the computed bracket and regular layer radicand modulo Q gives rational sign enclosures on that root:
    
    −0.54 < C₀ < −0.52,   0.28 < R₀ < 0.29,
    −0.014 < {R₁,R₀}_can < −0.013.
    
The last enclosure is the genuine reduced bracket, with [Θ,w]=[b,ρ]=+1. Its numerator is supplied in the Lean leaf; Horner reduction modulo the same quadratic gives strictly negative constant and linear coefficients and the denominator is positive. The replay independently verifies the stronger enclosures with exact rational endpoint arithmetic. The canonical G bracket is included in the K velocity ∂_G, not erroneously in the final physical reduced Poisson pairs. Translations/rotations preserve the full Hamiltonian, so the orbit constructed within this invariant family is an orbit in the original full graph. With an opposite overall Poisson/dust-time sign, negate ALL angles, leaving w,ρ fixed. In the C4 formulas this flips Z and D, preserves E,V,L,R and is anti-symplectic, so one of the two witnesses gives a future incoming timelike contact in either convention.

**Finite time and actual continuation.** Write R=R₁, J=sqrt(R₀), A={R,J}. At the witness A={R₁,R₀}/(2sqrt(R₀))≠0, and dR≠0. On a small neighborhood J is a regular analytic function, C₀,C₁<0, both volumes positive, and A has one definite sign. In the physical timelike region H=J+sqrt(R), up to the constant units above. Crucially its actual proper-time derivative of R is A: the singular self-bracket vanishes, but the other layer contributes a genuine nonzero normal speed. Introduce u_s=sgn(R)sqrt(|R|), distinct from the algebraic witness parameter. On each side of zero solve for the true graph point z and proper time:
    
    dz/du_s = [2|u_s| X_J + sgn(u_s) X_R]/A,
    dτ/du_s = 2|u_s|/A.
    
This one-sided smooth ODE from the displayed regular point is locally unique; differentiation forces R(z(u_s))=u_s|u_s|. On the positive side it constructs strictly timelike initial conditions an arbitrarily short but nonzero proper time before their transverse contact. On the negative side it gives the full |R| Hamiltonian continuation (the physical cone itself does not continue). For A_*<0, R decreases across zero with R(τ)=A_*(τ−τ*)+o(|τ−τ*|), and
    
    z(u_s)−z_* = |u_s| X_R(z_*)/A_*+O(u_s²).
    
Thus the phase curve is continuous and locally absolutely continuous/Hölder-1/2 in proper time; selected velocities diverge as |τ−τ*|^(−1/2). Every such symmetry-preserving solution crossing the contact with no waiting is this one by its one-sided reparametrization; imposing the energy equations or the continuous identity dot R=A rules out waiting/sliding. No arbitrary definition of the instantaneous infinite vector field is required. The unchanged layer yields a concrete observable: its energy J=H_total−sqrt(|R|) has a strict cusp maximum at the contact and opposite divergent one-sided slopes, with the same feature for bounded J/(1+J). This is not a generic uniqueness theorem for nonsymmetric simultaneous crossings of many vertices.

Continuum material Brown densities commute and pointwise rest density is conserved under their continuum total Hamiltonian. The exhibited finite graph therefore does NOT preserve its entire open timelike sign sector: the issue here is actual positive-time dynamics from strictly admissible data, not just the fact that Eq. (37) defines its quantization on an enlarged domain. This finite non-smooth-family configuration is not a continuum contradiction, a zero-energy vacuum, a zero-volume singularity, or a theorem about fixed-ℏ passage of the true quantum unitary.

**Status.** Companion Python independently evaluates original clovers and both K insertions with exact third-order jets and a rational function field. Lean checks the contact polynomial, bracket sign reduction and small scalar identities. The symmetry reduction and physical-time transmission theorem are analytical.
