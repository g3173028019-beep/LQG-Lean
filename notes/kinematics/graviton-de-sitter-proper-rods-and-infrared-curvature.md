[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Which soft de Sitter gravitons are visible to a real Barbero Wilson loop?

**Result.** A fixed coordinate rectangle and a rectangle specified by local rulers are different experiments. In a spatially flat expanding de Sitter patch, a homogeneous **time-independent** tensor strain drops out of *every* local contractible Wilson polygon specified by proper rods. For a free Bunch–Davies tensor mode of physical wave number p=k/a, the non-Abelian local curvature sampled by an infinitesimal proper rectangle starts at order p², not p⁰. A homogeneous *time-dependent* shear is different. This comparison fixes what the earlier file ALTTdeSitterUVSoftGraph (34a18cfc) does and does not demonstrate.

## Setup and check on the previous covariance

Use the expanding flat slicing, a=-1/(Hη), η<0, H>0 constant, spatial orientation +xyz, K=+½ Lie_n(q), real Barbero parameter γ≠0, A=Γ+γ K. Work at linear order in transverse-traceless metric strain h; a spatially flat torus can be used for any nonzero Fourier mode. Let v=a h, ignore the common gravitational normalization, and set P=v'. The conformal BD positive-frequency mode is v=(1-i/(kη))exp(-ikη)/sqrt(2k), solving v''+(k²-2/η²)v=0. In a spatially symmetric coframe the coordinate connection is 2δA=(σk v+γv')/a at helicity σ=±1; Π=-av/γ is its canonical conjugate. With z=1/(kη) its phase-stripped amplitudes for 2δA in units sqrt(k/2)/a are (σ-γz, -γ-σz+γz²). Squaring gives precisely the earlier physical_BD; the equal-time covariance determinant is 1/4 by its Wronskian. That is a *coordinate connection covariance*, not a divergent local proper-loop observable. The earlier 3-rectangle quartic cross identity accurately computes a constant matrix commutator on prescribed edges; by itself it neither defines which physical edges stay fixed as the metric changes nor establishes an IR/UV scaling theorem.

## Independent cancellation: the area bivector must move too

Write eᵢₐ=a(δᵢₐ+uᵢₐ), u=h/2, and align a nonzero spatial wave vector with z. Its xy strain block is S(U,V)=[[U,V],[V,-U]], with no z entries. Denote J(U,V)=(-V,U), D=a⁻¹∂z and a dot proper time. When applied to a TT mode on this slice, the proper spatial curl acts as JD. The torsion equation gives δΓ/a=JDu. The electric-extrinsic piece in the **coordinate** connection includes the coframe: δK/a=dot u+H u. Put t=γH. The spin-2 coefficient α of δA/a and the dual magnetic curvature computed using the *unperturbed coordinate* area are therefore

    α=JDu+γ(dot u+H u),              δB_coord=JDα-tα.

The second term uses the real SU(2) bracket: the trace-free linear term of cof(tI+α) is -tα, not zero. For an actual orthonormal area bivector the magnetic matrix is det(e)⁻¹ e B_coordinate_density, since dualizing the two rod legs is the cofactor transformation. Its TT determinant variation vanishes but its e factor contributes +t²u because the background curvature is t²I. Substituting these two formulas, J²=-I:

    δB_proper = -D²u + γ J D(dot u) - γ²H dot u.

This holds for arbitrary linear TT spatial jets; it does not assume the tensor satisfies the propagation equation. It also follows in the proper frame from F=R[Γ]+γD_ΓK+γ²K∧K and K=H e+Σ e, Σ=dot u: the torsion equation kills D_Γ(H e), the intrinsic magnetic curvature gives -D²u, and the cofactor of H I+Σ supplies -HΣ. A stationary homogeneous strain gives δB_coord=-t²u, δB_proper=0. A homogeneous *shear* dot u≠0 instead contributes -γ²H dot u. A residual spatial rotation of the measuring frame does not change the isotropic background, hence does not change this first-order tensor. No lapse refoliation invariance is claimed: H here refers to the given cosmological slicing.

There is a nonperturbative homogeneous check. On a flat homogeneous slice with e=aM dx, M constant in both space and time and invertible with positive determinant, Γ=0, K=H e exactly. A contracted rod direction with proper length l and proper unit direction n is dx=e⁻¹n dl; its holonomy generator is just γH n dl, independent of M. The trace of the *actual group commutator* of two such homogeneous legs with proper side lengths l,m and directions n,n' is

    (1/2) tr [U,V] = 1-2 sin²(γH l/2) sin²(γH m/2) [1-(n·n')²].

Thus no fixed proper local polygon sees a time-independent global strain in this flat patch. Fixing lattice torus windings or fixing coordinate endpoints instead can detect global shape/changed proper lengths; it is not a counterexample. This check uses actual ordered SU(2) transports, not exponentials of an abelian surface field.

## Finite wavelength: a calculable tidal Wilson readout, not a strain zero mode

For helicity σ and p=k/a, twice the mode coefficient of δB_proper is

    2δBσ = p² hσ +(γσ p-γ²H) dot hσ.

With x=p/H=-kη, absorb a constant complex normalization into C. The actual de Sitter mode is h=C(1-i x)e^(ix), dot h=-C H x² e^(ix). Hence at *every* wavelength on this linear background,

    2δBσ = Cp²e^(ix) [(1+γ²) -(i+γσ)x].

The sum of the squared reduced transfers over the two helicities is 2(1+γ²)(1+γ²+x²); their difference at fixed γ is -4γ(1+γ²)x. This splitting concerns the real Barbero curvature on a particular slice, not chiral metric-graviton production. For the BD covariance |C_k|²∝H²/k³ and fixed scale factor, the angularly averaged local linearized curvature variance contributed by physical momenta 0<p<μ≪H scales as ∫₀^μ p³ dp=O(μ⁴). At fixed nonzero directional polarization its leading coefficient is nonzero. This is an infinite-volume infrared statement; below a fixed finite torus's first nonzero momentum there are no radiative modes. It is not an assertion that the full equal-point curvature variance is ultraviolet finite.

For a smooth classical mode, an infinitesimal proper rectangle with area S, side lengths of the same order l, and normal n has normalized fundamental Wilson trace 1-S² |B_proper(n)|²/8+O(l⁵). The first-order tensor signal is -S² γ²H² nᵀδB_proper n/4. Some orientations are blind (n along k for a pure TT mode); an orientation with nᵀδB n≠0 reads it. This is a *closed*, locally gauge-invariant readout rather than a measured internal open-edge potential. Smear or restrict to a smooth spectral band before taking a quantum coincident-loop limit. We establish neither a nonlinear quantum-gravity observable nor a finite-ε full stochastic Wilson law in a simultaneously infrared- and ultraviolet-singular state.

Background on the local tidal nature of long tensor modes: L. Dai, E. Pajer and F. Schmidt, [Conformal Fermi Coordinates](https://arxiv.org/abs/1502.02011). The Barbero sign convention, proper-frame cancellation and explicit transfer above are derived here and not attributed to that paper.

**Formal boundary.** ALTTdeSitterProperRodTidal encodes both independent XY tensor components, the coordinate and actual-area jets, evaluation on the BD time mode, sum/difference of powers and the SU(2) finite commutator trace. The continuum torsion computation, the mode ODE, area/cofactor interpretation and infrared integral are analytic derivations in this note. The earlier ALTTdeSitterUVSoftGraph already has its native Lean receipt; the new source requires its own receipt.
