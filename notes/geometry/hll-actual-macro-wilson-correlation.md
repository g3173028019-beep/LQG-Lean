[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual equal-area coherent macroscopic contractible Wilson correlation changes under the original HLL positive Gaussian clock at zero Λ

This extends [the fixed-size original positive HLL geometry construction](hll-actual-positive-clock-macro-geometry.md) from a stable non-Haar holonomy diagnostic to a genuinely **time-dependent** bounded bare Wilson correlation. It uses the actual positive Gaussian dust prescription of Han–Li–Liu [2005.00883v3](https://arxiv.org/html/2005.00883v3#S2.SS2), Eqs.(30)–(36), Λ=0, fixed microscopic ℏ, fixed β>0 and fixed material torus size. Both initial coherent branches are true eigenstates with the same positive whole transverse averaged area, and their ordinary total volume is bounded away from zero by a separate positive-volume anchor. Free evolution of the unmodified full positive clock changes the value of a product of two **contractible fixed-material-size** Wilson traces at the same finite proper time on all sufficiently resolving graphs. This is a genuine bounded macroscopic holonomy-correlation evolution, not just a Wilson witness on a shrinking local plaquette. It is not a smooth curvature field, a propagating signal between the separated loops, a density-controlled GR background or a result for the different signed 2101.07659 Hamiltonian.

## 1. Actual fixed material contours, equal-area coherent state and energy

Choose three simple macroscopic material rectangular contours A,B,C with rational fixed positive side lengths in a fixed unit three-torus. A runs in the outgoing positive x,y plane at c, B in the outgoing negative x,positive z plane at the same c. Choose their lengths less than 1/8 of the torus periods, so they share only this one vertex, no edge. C is a translated copy of A inside a disjoint distant material ball, with precisely the same side lengths/perimeter as A. Resolve by actual N-site cubic tori with subdivisions exactly fitting all three loops. Thus each loop physically traverses order N fine edges and spans a fixed nonzero material area. All vertices of each contour alone are bivalent with a completely missing axis. The full A,B contact at c is the same original noncollapsed four-half-spin intertwined geometry as in [canonical-dust-wilson-contact-entanglement.md](../canonical-dust-wilson-contact-entanglement.md). Its true local couplings and local finite-word action are independent of how many ordinary bivalent vertices lie on the remote portions of its long contours. The normalized Wilson states 1_A=χ_(1/2)(U_A), 1_B=χ_(1/2)(U_B), 1_C=χ_(1/2)(U_C) and corresponding constants 0_i=1 use the actual ordered holonomy products along the full fine chains. Their norm and orthogonality are exactly Haar because the product of independent fine Haar edges is Haar. The loops have disjoint edge sets, and the Gauss condition closes within each character.

In another disjoint material ball choose the original fixed finite fine-cell two-loop contact geometry R of the preceding macro theorem. Its sharp ordinary total AL volume is v_*>0 (all at its center d) and it has eight half-spin fine edges. It is a positive-volume spectator, not presumed stationary. All its relevant local stencils and those of the A/B contact are separated by an arbitrarily large number of fine bonds as N increases. All unused edge factors are the true Haar vacuum.

Define normalized full physical spin-network states
    s_N = 0_A 1_B 1_C ⊗ R,
    f_N = 1_A 1_B 0_C ⊗ R,
and the genuine coherent initial state
    ψ_N=(s_N+i f_N)/sqrt(2).
They are orthogonal (the A and C physical loop spin colors differ). Because A and C have equal material perimeter, the two states have exactly the same physical total area eigenvalue Abar_N of the standard averaged transverse area observable. If A's sides are a,b and B's sides a_B,b_B, this is
    Abar_N = 2(a+b+a_B+b_B) a_(1/2) + 8 a_(1/2)/N,
where a_(1/2)>0 is the original fixed physical single-edge area. This equality is at every resolving N, not a limiting coincidence. Thus ψ_N itself has sharp whole averaged area with a fixed strictly positive and finite limit. It has no area difference between its coherent branches. Its exact ordinary total-volume spectral support is {v_*,v_*+v_contact}, where v_contact>0 is the true four-half-spin contact volume, since B,C alone are disjoint and bivalent but A,B together contact at c. Both branches are genuinely nonzero-volume geometries.

Use the genuine original Λ=0 positive Gaussian H_G=Σ h_(G,w), in the form-sum/root domain specified in the previous theorem. The original rightmost missing-axis annihilation is exact whenever an entire axis is empty, independently of what the global leftward K might do on other inputs. Consequently every site except the contact center c and positive spectator center d annihilates the relevant input states. The c contribution is exactly zero on s_N (only B present near c), and on f_N has true positive finite mean
    m = ⟨f_N,h_(G,c) f_N⟩ > 0.
The earlier contact activation proves C_c f_N ≠0 at all fixed β>0 and Λ=0 by the actual exterior single-plaquette scalar channel; its original positive Gaussian root therefore has strictly positive first mean. The exact value m does not depend on N because all physical spin/intertwiner data in its fixed local stencil are the same. This uses the original forward scalar and the true positive root, not a signed surrogate.

The two whole-state actions H_G s_N,H_G f_N have norm bounded independently of N by the sum of the two active local root norms. The justification is the previous genuine finite-Peter–Weyl bound ||h_w ξ||²≤||T_w ξ||||ξ||, together with membership in the full positive form-sum operator domain via its represented sesquilinear form. It applies to all the physical finite-PW vectors below. In particular ψ_N∈Dom H_G and ||H_G ψ_N||≤M uniformly. No H_G² domain assumption is made and no artificial cutoff is inserted during evolution.

## 2. A true macroscopic curvature-sensitive correlation and its exact initial derivative

Take the actual bounded multiplication operator
    O_N = χ_(1/2)(U_A) χ_(1/2)(U_C)/4 .
This is the product of two normalized fundamental Wilson trace observables on the full physical fixed-size **contractible** A,C contours, not an auxiliary marker or a coarse algebra copied into the fine Hilbert space. Its norm is at most one, since each fundamental trace lies in [−2,2]. It is gauge invariant and real. The bare Wilson character is a curvature-sensitive macroscopic transport observable; their product probes a correlation of two such actual loop holonomies. It is not a local curvature tensor.

Character multiplication on the actual full chain holonomy obeys the exact identity χ_(1/2)(U)²=χ_0(U)+χ_1(U). Accordingly
    O_N s_N = (f_N+u_N)/4,
    O_N f_N = (s_N+w_N)/4,
where u_N=1_A 1_B (j=1)_C ⊗ R and w_N=(j=1)_A 1_B 1_C ⊗ R. Each j=1 means the genuine normalized spin-one character on that entire actual subdivided physical loop. These are true physical finite-color spin networks, not formal logical operators replacing holonomy multiplication. Both u_N,w_N are orthogonal to s_N,f_N by their actual edge colors. On them every contour star except c remains bivalent with a missing axis, even at spin one. Their only active positive roots are again at c and d with fixed bounded-spin data. Thus O_N ψ_N is itself in Dom H_G and ||H_G O_N ψ_N||≤M_O independent of refinement. This domain statement holds for the actual full Wilson multiplication applied to the inputs, not merely its compression to the two selected branches.

Initially the two diagonal O expectations vanish by actual different loop colors. The offdiagonal entries are real 1/4. The initial phase therefore gives exactly
    ⟨ψ_N,O_N ψ_N⟩=0.
The actual local operator h_(G,d) at the spectator acts on a stencil disjoint from A and C and c; it commutes with O_N. More explicitly it acts on the same factored R in both coherent branches, so its contribution to ⟨O_N ψ_N,H_G ψ_N⟩ is the product of the real spectator mean with the vanishing initial O mean. This checks the spectator cancellation for a potentially active nonstationary positive-volume anchor. We are not dropping its dynamics in the full unitary.

For the c contribution h_c s_N=0. Moreover h_c f_N cannot act on any C link, because that entire contour is far outside its true physical spatial support. Hence ⟨u_N,h_c f_N⟩=0 since u_N has C spin one while f_N and its h_c image have C vacuum; also ⟨O_N f_N,h_c f_N⟩=0 since O_N f_N has C half while the latter image has C vacuum. It follows exactly, with all spin leakage of h_c f_N otherwise unrestricted,
    ⟨O_N s_N,h_c f_N⟩=m/4,
    ⟨O_N ψ_N,H_G ψ_N⟩=i m/8.
No positive-root operator was inserted only in a two-state projected code. The actual unrestricted H_G action has the needed matrix element by physical spatial locality and actual spin orthogonality.

For the true unitary U_N(T)=exp(−iT H_G/ℏ), its actual derivative is therefore
    d/dT|_(T=0) ⟨U_N(T)ψ_N,O_N U_N(T)ψ_N⟩
       = 2 Re(−i⟨O_Nψ_N,H_Gψ_N⟩/ℏ)=m/(4ℏ)>0 .
It is independent of N. It measures time-dependent actual macro Wilson holonomy correlation, not merely a spectral contact entanglement witness.

## 3. Fixed finite proper-time change and the whole spatial geometry budgets

Let Δψ=(U_N(T)−I)ψ_N. The genuine full-state identity
    ⟨U_Nψ_N,O_N U_Nψ_N⟩
       = 2 Re⟨O_Nψ_N,Δψ⟩ + ⟨Δψ,O_NΔψ⟩
uses the exactly zero initial expectation. The one-H-on-each domain estimate of the previous theorem, with test O_Nψ_N, applies directly to the first term: its remainder relative to the genuine derivative is ≤T² M_O M/ℏ² after the factor two. The quadratic term in absolute value is at most ||O_N|| T² M²/ℏ² because ||Δψ||≤|T|M/ℏ. Therefore the exact original full-unitary expectation satisfies
    ⟨U_N(T)ψ_N,O_N U_N(T)ψ_N⟩
       ≥ m T/(4ℏ) − T²(M_O M+M²)/ℏ²
for T≥0. Choose a fixed strictly positive T satisfying T(M_O M+M²)≤mℏ/8. Its true macro Wilson correlation is then at least m T/(8ℏ)>0 in every sufficiently fine resolved graph, at the same physical ℏ and same material proper time. Neither ψ_N nor O_Nψ_N was assumed in Dom H_G². There is no truncation of the full positive Hamiltonian nor insertion of a logical phase gate. The initial source was an explicitly coherent physical spin-network superposition and the only subsequent evolution is its original unitary.

For every intermediate t∈[0,T] the true commuting joint spectral effect that the whole Abar_N lies in a chosen fixed bounded positive interval containing its sharp limiting value and all spatial ordinary total AL volume lies in a chosen bounded interval containing the two positive initial values fixes ψ_N for large N. Its probability on U_N(t)ψ_N is at least 1−(T M/ℏ)² by the same true whole-vector norm estimate. For any desired small failure tolerance choose the fixed nonzero interval short enough, still with the actual positive Wilson-correlation lower bound. Thus the evolving nonzero bounded macroscopic Wilson correlation, positive absolute geometric area and positive ordinary volume are true joint experimental records of the full evolving state, with only the stated probability control on ordinary area/volume. The actual original absolute positive energy has uniformly bounded mean and second moment (by M), conserved in free evolution. No common sharply measured noncommuting area/Wilson event is claimed: the interval tests on A/V and the Wilson correlation are distinct physical measurement settings on the same prepared state and time.

The coherent branches differ by entire distant contours, so their phase-dependent correlation is a deliberately nonlocal preparation/readout. It is NOT evidence of information or curvature propagating across the separating material distance at this time. It also does not produce a smooth local connection at every region, evade the ordinary bare Wilson Haar obstruction for a dense family of resolving contours, or establish finite-ℏ continuum Einstein dynamics. It is actual time dependence of a bounded contractible macroscopic holonomy correlation at fixed absolute geometric scale under the original published Λ=0 positive Gaussian clock. Together with the separate fixed-cosmological-coupling volume transition and Λ=0 contact NPT results, this identifies what can be demonstrated without changing the original physical generator.

Verification: Lean checks equal contour-count arithmetic, the coherent complex cross calculation and the positive first-order remainder margin. The actual whole-chain Haar/character multiplication, original root-domain action, separated spectator/locality and true-unitary one-H-on-each estimate are analytical. The certified local contact activation and exact rightmost-missing-axis identity are the earlier original HLL results.
