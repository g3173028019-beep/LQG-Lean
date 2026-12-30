[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual directional null optics recovers both electric and magnetic Weyl geometry

The previous genuine Han–Liu material response results constructed actual resolved scalar and tensor causal fronts, with physical proper time and rod metric recovered operationally. Their leading null-ray pencil measures optical focusing on the actual evolving nonzero scalar/dust background. The complete transverse Jacobi response, rather than its intensity alone, also determines the ten independent Weyl curvature components at a regular event. Here six oppositely directed optical pencils in that actual material frame are sufficient. This uses neither a separately imposed vacuum curvature equation nor a parity assumption about the physical state.

At an event choose the physically reconstructed oriented orthonormal frame e0=U and e1,e2,e3 from the true material metric and unit reference clock. For each cyclic (a,b,n)=(1,2,3),(2,3,1),(3,1,2), choose the future null directions k_±=e0±e_n, with same unit affine initial material time normalization. Use the actual null pencil construction of the preceding optical result, initially parallel at the event with unit screen Jacobi matrix D(0)=I, D'(0)=0. It is valid in sufficiently small smooth two-dimensional screen patches before their first caustic. The real nearby ray trajectories are labeled by the actual material rods, and the physical time/rod metric from the local causal fronts gives their invariant transverse separation in parallel screen frames. Specifically, the derivative in initial screen displacement of the actual ray endpoint is the transverse Jacobi field: metric null curves are fixed by the actual local scalar front eikonal, and smooth dependence of the regular geodesic flow on that initial displacement gives D. In the local high-frequency physical response this corresponds to the neighboring beam phase/ray directions; amplitude intensity alone would fix only det D, not the shape matrix. The transverse Jacobi equation gives
    −D''_AB(0)=R(E_A,k,E_B,k)
for this initial unit pencil in the parallel screen convention of the preceding focusing result. This is a leading genuine resolved geometric-optics dictionary for real material tidal geometry; it does not presume sharp graph-scale rays. For the plus and minus directions take the SAME initial screen axes e_a,e_b, so that their orientation is specified relative to the original spatial material frame rather than independently reoriented.

In four dimensions the Riemann/Weyl decomposition gives
    R(E_A,k,E_B,k)=C(E_A,k,E_B,k)+δ_AB Ric(k,k)/2,
since k is null and perpendicular to both screen vectors. In particular the screen tracefree part T_± is the actual Weyl screen contraction, regardless of the genuine nonzero scalar and dust Ricci sources. Define electric and magnetic Weyl tensors at this event by
    E_ij=C_{i0 j0},   B_ij=(1/2)ε_{ikl} C_{kl j0}, ε_123=+1.
Both are spatial symmetric tracefree tensors. These facts follow directly from the pair and skew symmetries, Weyl tracefreeness and the algebraic Bianchi identity: symmetry of E is pair exchange, its trace is the 00 Weyl contraction; contraction of ε with the Bianchi identity gives tr B=0 and its antisymmetric dual is proportional to the mixed Weyl trace, which vanishes. Inverting the ε contraction and applying pair exchange gives
    C_{ik j0}=ε_{ikm} B_mj,
    C_{i0 jk}=ε_{jkm} B_mi.
For the purely spatial components, any tensor with three-dimensional curvature pair/skew symmetries is a double ε contraction of a symmetric matrix S, since each antisymmetric pair is three-dimensional. Its spatial Ricci contraction determines S uniquely: sum_k C_{ki kj}=δ_ij tr S−S_ij. Weyl tracefreeness with signature −+++ gives this sum E_ij; tracing again yields tr S=0, and hence S=−E. Thus
    C_{ik jl}=−ε_{ikm} ε_{jln} E_mn.
This derives the signs without an independent magnetic-tensor convention.

For the cyclic oriented screen (a,b) and direction n, expand the actual Weyl null contraction in k_±. Its diagonal screen component and off-diagonal component are
    T_{±,aa}= E_aa−E_bb ∓2 B_ab,
    T_{±,ab}= 2 E_ab ±(B_aa−B_bb),
with T_{±,bb}=−T_{±,aa}. E.g. for n=3, ε_132=−1 and ε_231=+1, giving the magnetic signs shown. The same calculation applies to the other cyclic triples. Therefore the actual opposite-direction optical tidal measurements separate
    E_aa−E_bb=(T_{+,aa}+T_{−,aa})/2,
    B_ab=(T_{−,aa}−T_{+,aa})/4,
    E_ab=(T_{+,ab}+T_{−,ab})/4,
    B_aa−B_bb=(T_{+,ab}−T_{−,ab})/2.
The three cyclic triples recover all three off-diagonal entries of each tensor and all successive diagonal differences. For any tracefree diagonal (x,y,z) with d=x−y, e=y−z, inversion is x=(2d+e)/3, y=(e−d)/3, z=−(d+2e)/3. The third cyclic difference provides a physical consistency condition: the three measured differences sum to zero. This gives the full ten-component Weyl tensor and an exact directional check independent of code-line counts.

The same actual optical Ricci focusing and physical scalar background from the preceding result determine ρ; the genuine Einstein equations then determine the full Ricci tensor at this chosen J=0 background (with the independent scalar gradient recovered from smooth material scalar smears). Hence those genuine resolved ray, beam-shape and independent scalar probes determine the complete local Riemann tensor in the actual material frame. The sign of the magnetic part depends on the specified common spatial orientation, as it should. No spatial inverse Laplacian TT projection, conformally underdetermined lightcone metric, or hypothetical alternate matter model is required.

This remains a local leading physical geometric-optics/tangent-sector reconstruction: finite wavelength conversion, caustics, finite graph localization and full nonperturbative operator tomography are not inferred. The actual optical screen Jacobi matrix is essential; six scalar intensity numbers alone cannot reconstruct Weyl.

**Verification.** HanLiuActualNullWeylTomography.lean checks direction parity separation, Weyl tracefree diagonal inversion, cyclic consistency, Ricci screen trace removal and initial Jacobi tidal sign. The true spacetime Weyl double-ε identities and actual physical Jacobi reconstruction are the analytic arguments above, not claims that the entire optical PDE is Lean-checked by these rational identities.
