[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Finite deterministic SU(2) spectroscopy of every core link, including after graph-symmetry averaging

The marked Wilson length theorem uses the *upper edge* of a genuine Wilson state's energy support. If the target graph is available for state preparation, rare high-energy tails are unnecessary: each individual edge stiffness is the difference of two sharp Gauss energy lines. Only two fixed spin labels anywhere on the graph suffice.

Take an arbitrary connected finite graph core; prune dangling edges and treat maximal bivalent paths as single weighted links. In rank one the sole circle can be treated directly by characters. Otherwise all vertices have valence ≥3 (a self-loop has two incident ends). On the reference spin network put j=2 on every edge. In experiment e put j=4 on exactly edge e, j=2 otherwise. Choose the *actual*, naturally symmetric intertwiners described below, not assumed nonzero test vectors. For H=−∑a_eΔ_e the two states are exact eigenstates:
    E₀=6∑a_e,     E_e−E₀=14a_e.
So a reference plus one measurement per distinguished edge (or edge orbit) reconstructs all measurable core lengths. This uses no magnetic frame and no norm extrapolation to a high-spin tail. A bivalent path measures its total weight, not its individual subdivisions. A fully dangling tree has only spin zero in a Gauss network with no matter sources, as expected.

## Why all the required symmetric vertex tensors actually exist

Use the integer SO(3) irrep of degree j to realize SU(2) spins j=2,4 by real spherical harmonics. Let v_j(n) be its unit zonal vector for n∈S², with v_j(n)·v_j(m)=P_j(n·m). At a vertex with incident spin labels j_h choose
    T_v = ∫_{S²} ⊗_h v_{j_h}(n) dn
in the product of those *actual* half-edge irreps. Haar area is normalized. This is rotationally invariant and natural under every permutation of flags, including swapping the two ends of the marked self-loop; no vertex ordering is needed. By the addition kernel,
||T_v||²=½∫_{−1}¹∏_h P_{j_h}(t)dt.
The Legendre product coefficients are nonnegative squared m=0 Clebsch–Gordan amplitudes. The following explicit nonzero recoupling channels suffice:
- Two ordinary ends: P₂²=1/5+(2/7)P₂+(18/35)P₄.
- Passing another ordinary end through a marked spin: the P₄ coefficient in P₄P₂ is 20/77.
- Two marked ends at the SAME vertex: P₄² has coefficients 1/9 at degree 0 and 100/693 at degree 2.

All ordinary at valence d≥2: start spin 2, stay at 2 for all but the last pair, then 2×2→0. One marked end plus at least two ordinary: 2×2→4, stay at 4 through any extras, then 4×4→0. Two marked self-loop ends plus n≥1 ordinary: 4×4→2, stay at 2 as necessary, finally 2×2→0; for the isolated loop use 4×4→0. Thus T_v is nonzero for all valences simultaneously. The tensor product of the chosen vertex tensors has nonzero norm, and compact group Schur orthogonality identifies the magnetic contractions with a nonzero Gauss spin-network function on actual edge holonomies.

Contraction with the true Dʲ(g_e) on edges is real and invariant under edge flips, since Dʲ(g⁻¹) is the transpose in these real orthogonal models. Transporting by any graph symmetry sends these *particular* normalized tensors exactly to the state with transported edge labels, never to minus itself. Different marked edges give mutually orthogonal magnetic spin assignments. Therefore a finite symmetry projection (or the prior compact KS stabilizer acting through a finite graph permutation) cannot kill the probe, even on extremely symmetric graphs or a self-loop whose ends exchange. If the measured weights are invariant under that symmetry, the surviving orbit state still yields the exact energy of its marked-edge orbit.

With no usable edge marking at all, prepare the equal-amplitude superposition of the individually normalized one-edge-raised states over all edges. It is automatically graph-symmetric. In the unquotiented graph Hilbert space its electric spectral lines at E₀+14a have probabilities #{e:a_e=a}/|E|, by mutual Schur orthogonality. The same probabilities hold when the state space is the normalized finite symmetry-invariant projection within that graph Hilbert sector. If a different rigging convention separately reweights orbit components, prepare the corresponding normalized orbit combination with known orbit multiplicities; do not infer an unchanged measure across an arbitrary reweighting. A single energy distribution thus returns the entire stiffness multiset; marked-orbit preparations additionally identify which graph edge carries which value. In the KS spatial application these are fluctuations about a specified background, covariant together with that background; in bare background-free AL the three-circle obstruction prevents an everywhere positive universal choice.

**Kernel boundary.** ALGaussZonalElectricTomography (7e8e4a605cf54fb36df20938e73df1e0c33fbcf5d77d8ed01eab113e7eec4941) checks the actual Legendre P₂P₂, P₄P₂, P₄P₄ expansions through degree eight, constructive nonzero fusion routes at all valences including the double-ended marked loop, and the spectator-independent energy gap. ALRealGraphElectricTomography.lean directly applies the existing derived SU(2) Cartesian Casimir to the true symmetric-power matrices on every private edge, reconstructs its action on finite magnetic contractions, and uses true product Haar to separate changed edge labels. It is **source-only, no Mathlib receipt** under the existing pinned dependency block. Positivity of general recoupling, Hilbert normalization, projection, and the operational interpretation above are analytic.

