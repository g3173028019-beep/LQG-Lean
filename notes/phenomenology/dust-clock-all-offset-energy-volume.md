[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Energy-sign geometric volume obstruction on every original dust-clock superselection lattice

This removes the distinguished-lattice restriction of the genuine dust-clock domain result proved in dust-clock-positive-energy-volume-obstruction.md. Use the same original Husain–Pawłowski [arXiv:1108.1147v1](https://arxiv.org/html/1108.1147v1), Class. Quantum Grav. 28 225014, Eqs.11,15. On every strictly shifted original lattice v=2(n+s), 0<s<1, n∈Z, the actual operator connects the two orientations across the nonzero central bond (unless an additional sign-decoupling ordering absent from Eq.11 is imposed). We prove a full-line limiting absorption and spectral analyticity theorem and show that the earlier severe volume-domain obstruction survives *all* these offsets, including symmetric orientation restrictions if defined. The actual mathematical hyperbolic branch is still characterized by the true diagonal coefficient |a|<2, independent of the source's inconsistent Λ notation. No claim about a modified ordering or a different volume observable is made.

## 1. Original all-offset physical dust Hamiltonian

On the full original lattice let q_n=|n+s|>0 and physical diagonal V_n=2α q_n. From Eq.11, dividing by the same positive 2A=3πG/(4α) and conjugating by the alternating phase on n yields the actual full-line Jacobi matrix
    (J_a ψ)_n=a q_n ψ_n+√(q_n q_(n+1))ψ_(n+1)+√(q_n q_(n−1))ψ_(n−1).
The cosmological linear term changes only a. Both original ends have off-diagonal ∼|n| and satisfy Carleman's divergent sum. The self-adjoint full-line closure follows by cutting at the central bond (two half-line essentially self-adjoint matrices) and restoring that finite bounded rank-two perturbation. The actual Hilbert space remains ℓ²(Z), and dust time before any energy-sign restriction is exp(−iτJ_a). In weighted variables U_n=√q_n ψ_n, the exact generalized energy recurrence simplifies to
    U_(n+1)+U_(n−1)+aU_n=(E/q_n)U_n.
It is therefore a discrete long-range Coulomb recurrence, and crucially not a fixed-step shift of the special Laguerre/Meixner polynomial formulas. We prove its actual spectral estimates directly. The previous even lattice s=0 has a decoupled v=0 state and two half-lines already analyzed; the volume-zero isolated state is outside the nonzero-volume claim.

## 2. Uniform complex-energy tail solution bounds

Fix |a|<2 and choose φ∈(0,π) with −a=2cosφ. On either end, reindex j→∞ along that tail, q_j=j+s' for some fixed real shift plus a harmless choice of starting index. The exact tail transfer on (U_j,U_(j−1)) is
    T_j(E)=T₀+(E/q_j)B₀,
    T₀=[[-a,−1],[1,0]], B₀=[[1,0],[0,0]].
The eigenvalues λ±=e^(±iφ) are distinct, and the fixed constant diagonalizer V₀ has columns (λ±,1). In these coordinates T_j=D+(E/q_j)B, D=diag(λ+,λ−), B=V₀^-1 B₀ V₀. The diagonal parts relative to D are exact:
    (D^-1 B)_(++)=1/(2i sinφ)=:d_+,
    (D^-1 B)_(--)=−1/(2i sinφ)=:d_-.
Indeed the roots obey λ+λ^-1=−a+ρ when the perturbation is ρ B₀, so the derivative of log λ at ρ=0 is 1/(λ−λ^-1); equivalently this follows by direct multiplication of the displayed two-by-two matrices.

The first-order non-diagonal Coulomb term can be removed analytically: choose the constant off-diagonal matrix C with C_ij=−B_ij/(λ_i−λ_j), C_ii=0, and apply the conjugation I+(E/q_j)C, invertible for all sufficiently large j uniformly on any compact complex E set. Its transformed transfer is
    D_j(E)+R_j(E), D_j=D[I+(E/q_j)diag(d_+,d_-)],
    ||R_j(E)||≤C_K q_j^-2.
This uses q_(j+1)=q_j+1, so replacing q_(j+1)^-1 by q_j^-1 makes only a second-order error, and the commutator DC−CD exactly cancels the off-diagonal B. Products of the diagonal D_j have entries
    Π_j^±(E)=C_±(E) λ_±^j q_j^(d_± E)(1+O_K(j^-1)),
with nonzero analytic C_± on each compact E region after fixing the large starting index. To justify the product, choose the start so |d_± E/q_j|<1/2, expand its analytic logarithm d_±E/q_j+O_K(q_j^-2), and use the shifted harmonic-sum asymptotic. In particular their moduli are bounded above and below by fixed constants times q_j^(±Im E/(2 sinφ)).

In the variable after removing this exact diagonal product, the remaining transfer is I+Ω_j with
    ||Ω_j(E)||≤C_K j^(-2+|Im E|/sinφ).
This follows by conjugating R_j by Π_(j+1)^-1 and Π_j. Fix a strip |Im E|≤h<sinφ/2 and any bounded real E range. The errors are uniformly summable, all factors are invertible, and the infinite product and its inverse converge uniformly on compact sets. Thus every actual fundamental solution with bounded analytic initial data has the uniform physical tail estimate
    |ψ_j(E)|≤C_K (j+1)^(-1/2+h/(2 sinφ)),
on both tails, using U_j=√q_j ψ_j. This is the needed analyticity estimate in complex energy and does not require a high-energy numerical fit. It follows just from the actual off-diagonal 1/q cancellation and exact harmonic powers.

More specifically, choose the inverse tail product so the residual transformed vector tends to (1,0) or (0,1). The residual error is O_K(j^-1+h/sinφ). This constructs actual Jost-type solutions which, on real E, have U_j asymptotic nonzero C_± λ_±^j q_j^(d_±E), with the other component smaller. For Im E>0 in the stated small strip take the λ_- solution, since Re(d_-E)=−Im E/(2sinφ). The mixing into the growing branch is smaller relative to the decaying one by O_K(j^-1+2h/sinφ), which tends to zero with our strict choice of h. Therefore this is the genuinely square-summable Weyl solution on that end, with physical amplitude asymptotic q_j^-1/2−Im E/(2sinφ) times a bounded oscillatory phase and nonzero factor. The construction is analytic in the upper strip and continuous to the real axis by its uniform tail products, followed by the exact finite inverse recurrence to the cut. No unproved real-to-complex WKB continuation is used.

On real E the outgoing tail is independent of its complex conjugate by its actual flux:
    U_j conjugate(U_(j+1))−conjugate(U_j) U_(j+1) → 2i sinφ |C_-(E)|² ≠0
up to the orientation sign. The same quantity is constant by the real determinant-one recurrence, so it remains nonzero at every finite tail index. This is the original physical discrete flux after converting U, not a proxy norm.

## 3. Actual coupled full-line spectral measure, positive definite at every real energy

First cut the single original central bond between n=0 and n=−1, obtaining two actual positive-q half-lines. Their first-site diagonal a q_end is retained. For each half-line let m_±(E) denote the scalar Weyl resolvent of its endpoint δ. At Im E>0 in a small local strip it is determined by the true decaying solution just constructed, by solving the first-site forced equation:
    m(E)=ψ₀^+(E)/[(a q₀−E)ψ₀^+(E)+√(q₀q₁)ψ₁^+(E)].
The denominator and numerator cannot vanish on real E by the nonzero flux: at a zero of ψ₀ the Wronskian would be zero, and at a zero of the denominator the ratio of the adjacent physical entries would be real and the flux again zero. The continuous upper-plane boundary value thus exists and is nonzero at all real E. The imaginary part is strictly positive: the standard Weyl sign is nonnegative by self-adjointness in the upper energy plane, and its real-axis boundary expression is nonzero by the same constant Wronskian. Stone inversion then gives the actual scalar normalized endpoint spectral measure a strictly positive continuous density on every real compact interval, with no singular part there. This applies to both ends with their own outward orientation.

Now restore the actual central bond of positive strength b=√(q₀ q_-1)>0 in the parity-conjugated J_a. Let the two-site root matrix of the cut resolvent be D_m(E)=diag(m_+(E),m_-(E)) in the basis δ₀,δ_-1, and B_c=[[0,b],[b,0]]. The exact finite-rank resolvent identity gives the two-site root matrix of the full original resolvent
    G(E)=[D_m(E)^(-1)+B_c]^-1.
Indeed this is the two-site restriction of R=R_cut−R_cut B_c R, or the equivalent inverse form on the two-dimensional support of the restored bond. For real E use the upper boundary values just established. The diagonal inverse has strictly negative-definite imaginary part since each m has strictly positive imaginary part. Adding the real self-adjoint B_c does not affect this property, hence the inverse exists and has strictly positive-definite imaginary part:
    Im G=G^*[-Im(D_m^-1)]G >0.
The matrix is continuous on every real compact interval. Stone inversion gives the actual matrix spectral measure of δ₀,δ_-1 exactly W(E)dE=(1/π)Im G(E+i0)dE, a continuous positive-definite matrix weight at each real E and no singular part on any compact interval. No exceptional bound state or zero atom can be hidden because each interval has this result and the two adjacent root vectors are a cyclic pair, as follows directly by solving the original nonzero-bond recurrence outward from them. In particular the original all-offset two-orientation spectrum is the full real line, purely ac of multiplicity two before an orientation symmetry quotient. This differs from the simple even-lattice separated spectrum but will not remove the domain obstruction.

## 4. Finite physical volume moment again forces analytic spectral components

The cyclic pair gives the exact matrix spectral representation into L²(W(E)dE;C²), sending δ₀→e₁, δ_-1→e₂. Because their neighboring bonds are all nonzero, each original δ_n corresponds to a two-vector of polynomials P_n(E) by the exact Jacobi recurrence, with the stated constant initial vectors. The physical components of each P_n solve the actual recurrence of section 1 with these bounded analytic finite initial values. Thus the complex-energy estimate proved in section 2 applies uniformly on compact strips:
    ||P_n(E)||≤C_K (1+|n|)^(-1/2+h/(2 sinφ)).
For a physical state ψ with any finite positive volume moment of order p>0,
    Σ_n (1+|n|)^p |ψ_n|²<∞,
since q_n=|n+s| and V_n=2α q_n are comparable to 1+|n| at fixed nonzero shift. Choose 0<h<min(sinφ/2,p sinφ). Then the spectral expansion Σ_n ψ_n P_n(E) converges absolutely and uniformly on compact subsets of the complex strip |Im E|<h by Cauchy–Schwarz; the bounding second-square sum has power −p−1+h/sinφ<−1. It is therefore a two-component holomorphic function F(E). On real energy it is the exact Hilbert spectral transform almost everywhere: finite expansions converge in the matrix L² representation by unitarity, and on any compact real interval the strictly positive-definite continuous W has a positive lower eigenvalue bound, enabling a componentwise almost-everywhere subsequence; the unique locally uniform analytic limit identifies it.

If the state lies in either strict spectral energy-sign subspace of the full original J_a, multiplication by the corresponding energy indicator represents that projection. Vanishing in L²(WdE) on the other open half-line, with strictly positive-definite W, forces both analytic components zero almost everywhere on that half-line. Continuity and the identity theorem force each identically zero. Thus ψ was zero. We conclude on **each shifted original lattice** 0<s<1 and |a|<2,
    Ran 1_(0,∞)(J_a) ∩ Dom(V^(p/2))={0},
    Ran 1_(-∞,0)(J_a) ∩ Dom(V^(p/2))={0}  for every p>0.
The two components and true cross-orientation bond do not weaken the physical observable-domain obstruction. In the special s=0 lattice the previously proven result holds on both separated nonzero half-lines, with the isolated zero-volume state at zero energy irrelevant to either strict sign; direct sums preserve the same conclusion. For an orientation-symmetric identification that intertwines H and V, restricting the above result is immediate, since it is already a statement about the full original space before such projection. Likewise countable superpositions of orthogonal superselection sectors cannot restore a finite positive moment with strict sign: the positive volume form is a sum of nonnegative sector contributions.

This is a full original-lattice robust impossibility result across the actual ordering, not a family of offset parameter numerics. It does not apply if one replaces the published original ordering with an altered orientation decoupler or changes the observable, and does not remove the valid full-Hilbert semiclassical effective bounce established separately. Nonunitarity is not the issue; the actual uniquely self-adjoint dust time generator is unitary on every full lattice. The obstruction is a singular relation between strict energy sign and true geometric volume domains.

## Status

The finite Lean companion DustClockAllOffsetEnergyVolume verifies the exact weighted recurrence, determinant and off-diagonal elimination algebra. The limiting absorption, matrix spectral density and all-original-offset analytic no-moment theorem are mathematical analytical proofs. No external fit or finite truncation of the actual Hamiltonian, and no claim of full Lean proof of the infinite spectral analysis.
