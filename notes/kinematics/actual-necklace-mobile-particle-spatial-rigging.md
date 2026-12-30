[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Is nonzero relative spatial momentum possible after genuine AL graph rigging?

Yes, with a mobile **regular** matter reference. Its momentum is not a hidden strongly continuous generator of absolute translation on AL. The preceding normal-state obstruction and the following reduced positive construction hold at the same time. The spin labels, geometric measurement and matter coordinate in this example are actual, not an abstract circle representation inserted in place of a graph.

## Real cyclic necklace and positive spatial rigging

On flat T³ give the periodic x-coordinate angle period 2π. Choose m≥2 equal small analytic Wilson circles in parallel yz planes, each a copy of the first translated by kα, α=2π/m, and with distinct x coordinates. They are disjoint. Translation along x preserves their uncolored union exactly by C_m. On its SU(2) Haar Gauss graph form T_k: loop k carries the normalized positive-spin character χ_(j'), all other loops χ_j with j'≠j also positive. Actual product Haar gives ⟨T_k,T_l⟩=δ_kl, and a translation by α sends T_k to T_(k+1). At other x displacements the moved union has private nontrivial spin edges and is orthogonal. The normalized internal Fourier vector

    T_r=m^(-1/2) Σ_k exp(−ir kα)T_k

transforms by exp(irα) under the order-m stabilizer. This phase is derived from bona fide spin configurations, not assigned to a bare geometric circle.

The quantum matter particle moves on a parallel guide circle, with Hilbert space L²(S¹,dq/2π) and spatial translation (V_t f)(q)=f(q−t). The graph orbit under x translations is polymer, orthogonal across distinct cosets; the material position is **ordinary Schrödinger**, not a normal delta at one point. For an algebraic finite graph-position packet with trigonometric-polynomial particle waves, quotient by simultaneous translations as follows. Transport each occupied position back to a common origin using the same spatial operation on both graph and particle; sum these values, then project by the actual finite stabilizer average

    P=(1/m)Σ_(k=0)^(m−1) (S_(kα)⊗V_(kα)).

The rigged inner product is the usual inner product of these projected sums, times m if using the component-counting normalization. It is independent of the chosen coset representatives because of P, positive, and invariant. For this orbit the completion is P(C^m⊗L²(S¹)); finite waves give a dense subspace. Summing the original matrix elements over the graph's cosets has only finitely many nonzero contributions on these packets; an ordinary Haar integral over the continuously moving graph label would instead give zero and is not the rigging. Intertwiners preserving this orbit and the finite test packets with their adjoints satisfy the usual adjointness identity by translating to the representative and commuting with P.

One can work just with this specified subgroup of spatial translations on ordinary AL. There is also a confined full-spatial realization within the nondegenerate KS little-group framework of ks-nondegenerate-isometric-rigging.md: choose the flat oriented triad and joint, nondynamical scalar background labels (cos y,sin y,cos z,sin z). Their joint spatial orbit is included, not held fixed under active diffeomorphisms. At this representative the two marked transverse coordinates are fixed pointwise by its little-group isometries; flatness forces x→±x+constant and orientation picks plus. The guidetrack is defined at a fixed pair (y,z), and Schrödinger wavefunctions move with that guide and its arclength. The only residual nontrivial spatial operation is then this actual compact x-translation; the inherited internal central ambiguity acts trivially on the closed Wilson loops and colorless particle. The full-rank KS phase must first be removed by the previously stated Cartan rephasing. This construction does not solve the unrestricted unmarked spatial problem or the Hamiltonian constraint.

The exact physical basis is

    T_r ⊗ exp(inq),     n∈Z,     n ≡ r (mod m).

Indeed the stabilizer multiplier is exp[i(r−n)α]. Without the particle the positive projection annihilates r≠0; here its physical momentum can compensate precisely that graph character. With fixed r, P_rel=−i∂_q has spectrum r+mZ on its quasi-periodic component; the lowest free kinetic energy is min_k(r+mk)²/(2I). This nonzero relative momentum is a regular self-adjoint observable after rigging even though translating the kinematic moving graph is not strongly continuous. If the particle were instead polymer position on the same circle, the same finite stabilizer calculation leaves a polymer relative-coordinate space; it would not manufacture a regular momentum.

## A real geometry × matter observable changes both channels

At each loop use a small oriented disk that cuts it once and misses all other loops; transport the entire disk family with the geometry. Let C_k=(area/area unit)² be the corresponding loop Casimir. Define the relative Fourier component of area read against the **measured mobile position**,

    O_l = Σ_k exp[i l(q−x_k)] C_k,     l∈Z.

The absolute x origin cancels, and the construction is invariant under the simultaneous spatial group and under internal color. The modulus-one phase is a bounded particle position function; on the stated finite-spin necklace all C_k are bounded. Its real and imaginary parts are Hermitian, O_l*=O_(-l). Outside the sector with a unique diagram one must specify which geometric loops are included; this assertion is confined to the designated orbit.

Write c=j(j+1), Δc=j'(j'+1)−j(j+1). On the actual physical basis |n⟩=T_(n mod m)⊗e^(inq) one obtains

    O_l |n⟩ = [Δc + m c 1_(m divides l)] |n+l⟩.

The homogeneous base c gives the finite geometric sum, and the impurity at k contributes the phase e^(−i l kα), shifting the graph character r→r+l at exactly the same time as n→n+l. No fixed internal stabilizer charge is a superselection sector once this real joint observable is admitted. Since O_1/Δc is the bilateral shift and P_rel has one-dimensional spectral projections, the algebra generated by the **actual area sidebands plus particle momentum** is B(ℓ²(Z)) on this physical block: translating a single spectral projection gives every matrix unit. Thus the stabilizer projection retains relationally measurable transitions among all the allowed momentum labels.

As an optional explicit probe dynamics, the chosen physical Hamiltonian P_rel²/(2I)+λ Re O_1 on this block is exactly the ordinary periodic rotor with potential λ Δc cos q. It is self-adjoint on the free domain; the isolated ground energy is −I λ²(Δc)²+O(λ⁴) near zero. Both neighbors n=±1 contribute; odd orders vanish by the half-circle translation. This is a specified material/geometric probe, not a claimed LQG dust or vacuum gravitational Hamiltonian.

Native LQG.Kinematics.ALRelationalNecklace, SHA 1ae8626b748ad82c56ce8dd09e77c4bce931247860e1bc1404221267ef32b507, checks the finite cyclic sum, actual Fourier change from the marked spin, Casimir splitting and the resulting matrix units. The AL orbital orthogonality, Hilbert completion of the particle, operator closure and optional perturbation are analytical arguments. For comparison, resolved-spatial-momentum-and-the-al-limit.md proves the separate normal-state absolute-translation obstruction.
