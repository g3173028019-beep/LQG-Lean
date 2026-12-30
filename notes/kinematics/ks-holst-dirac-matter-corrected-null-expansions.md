[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# What a real Holst–Dirac holonomy measures on a null screen

The torsion-free reconstruction of two metric null expansions from a tangential real Barbero holonomy and the electric surface normal does **not** survive coupling to a spinor unmodified. We identify the exact additional observable and distinguish the canonical and noncanonical choices of connection. The correction is needed already on smooth classical data satisfying the sourced constraints. It is not an assertion that the free Dirac stress obeys a modified focusing theorem.

## Which connection actually labels the holonomy?

Use a positive oriented triad and the convention K=+½ Lie_ν q for the metric extrinsic curvature, with ν a future unit normal to a spacelike hypersurface. Let s be the outward unit spatial normal to an oriented two-surface, n=e(s), and JX=n×X the quarter turn on its tangent plane. We identify tangent vectors with internal vectors by the oriented triad e. The spacetime axial current in the time gauge is (j⁰,j); z=j·n. A tilded connection or extrinsic curvature is torsion-free. These statements concern the connection after solving the algebraic Cartan relation, not independent torsion variables on an unconstrained kinematical phase space.

Use [Bojowald and Das, *Canonical Gravity with Fermions*, Eqs. (20), (22), (30)](https://arxiv.org/pdf/0710.5722). In their nonminimal convention α and κ=8πG write g=γκ/4, d=g/α. Their fully split spatial real connection before the half-density change is

    A_raw(X) = Γ̃(X)+γ K̃(X)+g e(X)×j − d j⁰ e(X).

With the fermionic canonical half-densities the holonomy variable is instead

    A_h(X) = A_raw(X)+d j⁰ e(X) = Γ̃(X)+γ K̃(X)+g e(X)×j.

In particular at α=γ it is not correct to set the full matter term to zero: the torsionful K in their partially split Eq. (30) is then still different from the metric K̃. Nor should one add the j⁰ correction a second time to the canonical holonomy. The α-independent relation for A_h does not say the Hamiltonian or its four-fermion term is α-independent. Minimal coupling corresponds here to 1/α=0.

## Metric focusing versus the measured screen derivative

Denote by S and K_T the symmetric spatial shape and restricted metric extrinsic curvature, with all indices on the screen raised by its induced metric. Put W_h X=e⁻¹ D_X^{A_h} n. The triad identity (X×j)×n=(X·n)j−(j·n)X gives, for tangent X,

    W_h = S − γ J K_T − g z I,
    W_raw = W_h + d j⁰ J.

It follows for *any* oriented smooth screen and γ≠0 that

    tr K_T = tr(J W_h)/γ,              tr S = tr W_h+2g z,
    θ_± = tr(J W_h)/γ ± (tr W_h+2g z).

In the raw convention the numerator of the first formula is tr(J W_raw)+2d j⁰. The numerator of the second remains tr W_raw+2g z. The local normal axial component, a genuine contraction of a matter bilinear with the electric normal transforming covariantly under internal SU(2), is the only new matter datum for the two canonical *traces*. The shear ambiguity of the torsion-free construction is unchanged: a scalar multiple of I has no trace-free part. These are the expansions of the **metric** future null normals ν±s of inner product −2. The Hawking mass or the optical expansion of minimally coupled Maxwell rays uses this Levi–Civita object; no identification of arbitrary torsionful autoparallels with light rays is used.

There is also a direct sourced Gauss check. In an orthonormal frame ∑ᵢ(eᵢ×j)×eᵢ=2j, whereas the contribution of symmetric K̃ to the divergence of the electric triad vanishes. For electric momentum P=E/(γκ), the corrected covariant divergence is therefore (√q/2)j. It precisely cancels the spinor term in the total Gauss generator, in agreement with the torsion-free split after Eq. (23) of the primary source. Setting the spin density to an arbitrary passive label on a vacuum gravitational connection would fail this check.

## A real sourced Cauchy datum where a true marginal sphere appears half-positive

This example uses the classical, commuting-spinor Einstein–Dirac system with a real mass m_f>0 (add the algebraic usual mass term to the action) and minimally coupled Holst term after integrating out Cartan torsion. This explicit c-number configuration is **not** interpreted as the classical value of a Grassmann body or as a solution of quantized LQG. Take a large periodic Euclidean three-torus, flat spatial triad, constant rest spinor of density n₀, fully polarized in a fixed z direction. For the conventional rest spinor with only its first positive-energy component nonzero, V⁰=n₀, spatial vector current=0, j⁰=0 and |j|=n₀. The torsion-free four-fermion interaction is local and quadratic in the axial density. Hence the energy constraint contains ρ=m_f n₀+O(κ n₀²)>0 at sufficiently small fixed n₀. No sign choice for the higher-order term is needed. Spatial derivatives and the curl of the homogeneous spin density vanish. More directly, the diffeomorphism constraint of the half-density formulation, Eq. (38), has only spatial derivatives modulo Gauss, and all the Cartesian initial variables are constant. Choose K̃_ab=H q_ab with H=−sqrt(κρ/3), giving the ordinary torsion-eliminated Hamiltonian constraint 6H²=2κρ. The actual Gauss source was checked above. These homogeneous finite-dimensional Einstein–Dirac data admit a local homogeneous development; isotropy at later times is not required. Choose the torus periods after H so the Euclidean ball of radius −1/H embeds.

For a round sphere in this slice, tr K_T=2H and tr S=2/r. Writing j=j e_z in global Cartesian axes, the canonical tangential readout is tr W_h=2/r−2g j cosθ. Thus on the true round future marginal sphere r*=−1/H, the torsion-blind apparent θ₊ equals −2gj cosθ. It is negative on one hemisphere and positive on the other, while the *metric* θ₊ is identically zero and θ₋<0. Reversing spin reverses this apparent split without changing the initial metric, its K̃, or the constraint energy. On any of these spheres the uncancelled quadratic term even biases a rotationally averaged scalar: with mass in length units, m=(r/2)[1+(r²/4)⟨θ₊θ₋⟩_sphere],

    m_blind − m_metric = −g²j² r³/6 .

The average linear term vanishes, but ⟨cos²θ⟩=1/3. In particular m_metric=r*/2 on the true marginal sphere. This is a difference between two operational readouts on one Cauchy datum, not a sign change of geometric mass, new matter energy, or an observational estimate.

## Finite quantum check and scope

In a normalized one-spin doublet localized in a proper cell of volume V, define the dimensionless axial spin density operator on this finite sector as σ·n/V. A second doublet connected by a gauge-covariant holonomy permits the two-endpoint singlet; after transport to the same frame the reduced one-spin state is I/2. Its normal component has zero mean but second moment 1/V². Hence correcting a quadratic optical readout merely by the *mean* normal current cannot be a general operator identity. With noncommuting geometric and matter readouts the cross term must be the anticommutator, not a product of separate means. This finite algebra test does not equate an operator-valued Cartan relation in full quantum gravity to an exact classical identity or give an entropy correction.

KSDiracSurfaceCurrent imports the actual three-vector product and preceding measured W; it checks the sourced Gauss identity, both connection conventions, the corrected optical product, the angularly reduced mass-bias algebra and the marginal cancellation. The canonical split is the cited primary analytical result; surface geometry, the angular integral, the example's continuum development and the finite-doublet interpretation are analytical. No claim of a generally defined unsmeared quantum expansion operator.
