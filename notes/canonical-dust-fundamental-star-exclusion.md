[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# No isolated all-fundamental-spin vacuum on the fully occupied cubic lattice; actual Gaussian energy is extensive there

The fresh-link condition of the preceding explicit noncollapsed example is not necessary. On the standard periodic cubic graph (sides n≥7), assign spin 1/2 to **all** edges. The original graph-preserving Gaussian HLL Hamiltonian has a strictly positive energy lower bound per vertex on this fixed-spin Gauss subspace. This includes arbitrary entanglement of the intertwiners and the all-vertices-positive AL-volume sector. No unit state supported wholly there is Gaussian zero, hence none is a common Gaussian/Brown vacuum. This is a compression statement in the original graph Hilbert space, **not** a positive gap for the uncut Hamiltonian; exact vacuum states in spin superpositions can have overlap. We give the reason for the bound rather than generalizing from a few magnetic tests.

## The four plaquette traces determine the traceless coframe without an empty edge

Fix a vertex and direction x for its coframe. The four (+/− y,+/− z) elementary faces have distinct edge-parity boundaries. From a fixed edge-parity sector, the four corresponding parts of the FULL signed scalar C_c are orthogonal outputs; each is a fixed nonzero factor times tr[(U_f−U_f⁻¹) M_x], where M_x=(E_(x,+)−E_(x,−))ψ is the SAME matrix field for all four faces, independent of the signs in the prefactor. (An overall sign on an individual face is harmless.) The rightmost coframe conjugations preserve every edge-spin parity. The volume term preserves parities and two plaquettes in every term of the nested Lorentzian scalar have a boundary xor of 0,6 or 8 edges, not this four-edge face. In particular no Lorentzian or cosmological truncation is made here.

Select any three of the four transverse faces, and on each choose one outer link not incident at c. These three links are distinct, each occurring in only its selected face. Conditional on ALL other edge coordinates in product Haar, the three U_f are independent Haar group elements (a left/right translate of that face's variable or its inverse). Write each U_f=u₀I+i u_f·σ. For Haar SU(2), u_f has an absolutely continuous distribution in the open unit ball of R³. Thus the three real row vectors u_f span R³ almost surely. If all the original scalar outputs vanish, all three traces vanish at almost every common configuration, so the pointwise traceless part of M_x vanishes; its components can depend on all three U_f. Orthogonality comes first from input parity; this is not an averaging-independence assumption about the state. Repeating for y,z gives the three traceless-coframe constraints. For fixed spin labels these words are strong finite-band operators, so no distribution supported on a measure-zero exceptional face set is allowed.

There is a uniform norm version on this actual fully occupied input. Let B be the Haar event that the least singular value of the real three-by-three row matrix is <a. Choose a fixed a>0 so that Pr(B)<1/128, possible by almost-sure invertibility. This probability is independent of all other link coordinates. For fixed other variables, each component of M_x is in the tensor product of the spin-1/2 Peter–Weyl coefficient spaces on the three outer links: the coframe only acts at c, so their spins do not change. This coefficient space has dimension 4³=64 and constant reproducing-kernel diagonal 64 for normalized Haar (on one SU₂ link use the normalized entries √2 D^1/2_mn). Hence a complex or vector-valued coefficient function h has ||h||_∞²≤64||h||²_{L²} on the three outer links. This applies componentwise to m_j=tr(σ_j M_x), without assuming that M_x is independent of the plaquettes. Therefore at most half the conditional squared norm of m lies in B. Integrating the three traces gives

    Σ_{f selected} ||tr[(U_f−U_f⁻¹)M_x]||²
      =4∫||[u_f]m||² ≥ 2a² ∫Σ_j|m_j|²
      =4a² ||(M_x)_traceless||²_HS.

This is a genuine norm estimate even though pointwise inverse frames can be arbitrarily ill-conditioned. The constant and the finite outer harmonic dimension are independent of the size of the cubic lattice. Analogous estimates hold for y and z. Nine selected parity channels (three per plane) are all distinct.

## Genuine six-valent local spectrum, all five physical intertwiners

Label the two opposite spin-1/2 legs of each axis (0,1),(2,3),(4,5); 6 is the auxiliary half-spin. Let (j_x,j_y,j_z) be the resulting pair spins 0 or 1. Admissible triples with a singlet are precisely 000, 111 and the three permutations of 110, each multiplicity one. Let u be the product of the three singlets, use L on the six PHYSICAL spins such that the unshifted signed Q=iL/4, and put w=Lu/8. The actual finite result is Lu=8w, Lw=−12u, ||u||²=8, ||w||²=12. Thus these span the strictly positive-volume sector (|Q|=√6). The three other channels have zero volume: the cubic Q flips every opposite pair's exchange sign and leaves their complementary singlet channel absent. For a representative r of 110 take r=(2P₀₂−I)u, obtained by a scalar contraction of the x and y triplet excitations. Its norm squared is 24. The companion certificate checks the three exchange signs on u,w,r and the action of the actual cubic. All vectors are tensor auxiliary-up for the following coframe computation.

For x, define X_±=−(L±L₆)² where L₆ is the cubic with auxiliary 6 replacing the x factor; Q_{shifted}=i(L±L₆)/4. The true coframe is the difference of these shifted fourth roots with the physical scale, not the difference of classically assigned mean volumes. On the three representative vectors the finite certificate gives the cyclic identities:
* on u: X²−176X+3648=0;
* on w: X³−176X²+3648X=0;
* on r: X³−100X²+1408X−1024=0,
each valid for BOTH signs. For each vector take the following auxiliary-down magnetic coordinate g and moment differences Δ_j=⟨g,(X_+^j−X_-^j)vector⟩:

| vector | down-mask g | Δ₁ | Δ₂ if needed |
|---|---:|---:|---:|
| u | 84 | −128 | |
| w | 69 | 128 | 20992 |
| r | 81 | 64 | 4352 |

These coordinates test a truly off-diagonal auxiliary entry and so detect the traceless part. To verify nonvanishing after taking the ACTUAL positive fourth root, use λ^(1/4)=sin(π/4)/π ∫₀∞ t^(−3/4) λ/(λ+t) dt for λ≥0. For the u difference the integrand after extracting the common positive t^(1/4) factor is Δ₁/(t²+176t+3648), strictly negative. In either cubic case with coefficients A,B,C (polynomial X³−A X²+B X−C), the analogous integrand is

    ((A+t)Δ₁−Δ₂)/(t³+A t²+B t+C).

This follows by multiplying (X+t) by X²−(A+t)X+(t²+A t+B)I on the actual cyclic vector. In the w row the numerator is 128t+1536>0, in the r row 64t+2048>0; denominators are strictly positive for t>0. A possible zero spectral atom for w is legitimate in the integral; the endpoint behaves at worst like t^(−3/4), integrable. Thus all three signed row differences are strictly nonzero without approximating roots.

Mixing the five physical intertwiners cannot cancel this result. Swapping the x pair interchanges X_+ and X_- (the common signs disappear upon squaring), while swapping either transverse pair leaves each X_± fixed. Hence the coframe difference flips the x exchange sign and preserves y,z exchange signs. Projection to a particular auxiliary entry respects this identity. The five distinct input exchange-sign triples therefore have orthogonal outputs for the x coframe (and the corresponding statement holds in either other axis). The two remaining 110 permutations are detected by proper cyclic permutations of the axes applied to the checked r row. On this actual five-dimensional local singlet space the sum over axes of squared traceless-coframe norms is consequently ≥c_star times the squared state norm for some c_star>0. This follows also for arbitrary exterior-entangled coefficients by the fixed-spin Peter–Weyl factorization and orthogonality. It is not a lower bound inferred just from nonzero matrix elements on nonorthogonal test states.

## Original Gaussian energy density and precise boundary

Restoring the true finite fixed ħ,β coefficients and combining independent true plaquette channels gives ||C_c x||≥s||x|| for every Gauss state x supported in the all-spin-1/2 graph block, with s>0 independent of vertex, torus size and exterior entanglement at the same local regulator normalization. The local proof uses only the star, the selected outer link spins, and the parities separating the scalar words. Thus homogeneous graph size plays no role in the local constant.

Let M and K bound ||C_c x|| and ||C_c* C_c x|| on normalized vectors in that block. They can be chosen independent of n at the same local input parameters: the local rightmost HLL words and their finite adjoint products touch only a fixed number of neighboring links, each starting with spin 1/2 and each shifted only a fixed bounded number of times. The commutators with the total Euclidean scalar/total volume in the nested Lorentzian word have only intersecting finite supports; terms wholly away commute. On this finite local spin cap all factors and true outputs are bounded. This uses no cap on the represented Hamiltonian evolution, and no approximation by the compression R C R (which would actually discard the face outputs).

For normalized x supported in the block, polar pairing with the test C_c x gives
q_{h_G,c}(x)≥q_{|C_c|}(x)≥||C_c x||³/||C_c* C_c x||≥s³/K. Summing the actual positive local Gaussian root forms produces

    q_HG(x) ≥ n³ s³/K.

This is for the UNmodified physical Hamiltonian and any normalized state in this particular completely occupied fixed-spin subspace; the same compression bound applies to normal mixtures supported there. A pure positive-volume eigenprofile is available at each vertex, and all vertex choices can be made simultaneously, since the finite graph fixed-spin Gauss space factors over vertex intertwiners. By the preceding near-kernel estimate applied at one vertex, the actual Gaussian spectral subspace below δ also has maximum probability in the all-fundamental subspace ≤1−([s²−√(MKδ)]_+/K)². Thus the limiting maximum is strictly below one, not just a statement that finite tests usually have some positive energy.

This is an explicit microscopic fixed-spin obstruction. It does not exclude regular states with amplitude across different edge spins/parities, does not make a claim about the Brown-only kernel, and does not imply an extensive lower bound for general states or a continuum cosmological constant. In particular a true zero superposition can have nonzero projection on the all-fundamental block. The large-volume fixed-Planck near-zero families already constructed are not made of these homogeneous fixed spins. Uniformity in n holds with unchanged local physical coefficients; a change of regulator normalization or units in a continuum limit needs its own analysis.

**Verification boundary.** CubicDustFundamentalStarExclusion checks all finite magnetic identities, exchange labels and moments used in the three sign tests. The original scalar parity and ordering, Haar-frame argument including the finite harmonic bound, positive-root spectral integration, pairing estimates and physical energy statement are analytic. These results concern the regular vacuum question, not a claimed error in a paper.
