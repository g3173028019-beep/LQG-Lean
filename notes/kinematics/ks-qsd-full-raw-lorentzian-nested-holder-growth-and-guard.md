[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Improved raw growth bound for the full original Lorentzian QSD word at zero AL volume

The actual Euclidean ordinary matrix's linear grade bound and essential self-adjointness were obtained from a global rectangular square-root Hölder estimate, not regularized fractional powers. Applying the same idea one step more reduces the previously conservative polynomial bounds for the full ordinary Lorentzian word on the enlarged true no-erasing histories. This yields a quantitatively weaker required leakage budget for genuine finite physical positive-root transfer. It is not a proof of full Lorentzian essential self-adjointness: the new worst-case grade growth is still superlinear.

## A second genuine cubic commutator costs only two further spin powers

Use fixed true no-erasure graph charts and exact raw signed AL cubic Q. On each finite local block write J=1+j_*+n with n its genuine current radial history degree, bounding every true total-inner spin generator plus the finitely many temporary spinors inserted by one actual original word. Let X be one fixed-rank genuine holonomy/temporary representation multiplication rectangular between the input/output angular graphs. Its norm is O(1); the true normalized magnetic shift before restoring physical spins is fixed. As proved before,
     
    ||Q_out X−X Q_in||=O(J²) .
     
Write Y=Q_out X−X Q_in. We also require its next rectangular difference:
     
    ||Q_out Y−Y Q_in||=O(J⁴) .
     
To verify it explicitly, expand the first cubic commutator by exact rectangular telescoping into finitely many products with two genuine old spin factors and one fixed spinor shift insertion. The commutator of a signed cubic with one genuine old generator is O(J³) by the exact SU2 brackets and fixed number of terms. Commuting through two old spin factors therefore costs at most O(J⁴). Commuting Q through the fixed spinor insertion has again at most O(J²), since the additional temporary representation has bounded size and its product with an actual holonomy shifts each total old generator by a bounded finite matrix. Together with the two remaining old factors this is also O(J⁴). The estimate uses exact rectangular product identities rather than subtracting two uncontrolled J³ tensors. Uniformity on the true no-erasure charts follows from their bounded row/column graph-branch degree for every fixed-length word, not their ever-growing magnetic dimension. The same proofs apply to slightly enlarged intermediate temporary graph blocks with J enlarged by a fixed constant.

Let v=√|Q| denote the dimensionless actual AL volume. By the rectangular global half-Hölder integral estimate already proved,
     
    ||v_out X−X v_in||=O(J),       ||v_out Y−Y v_in||=O(J³) .
     
The second bound follows from sqrt(||Y|| ||Q_out Y−Y Q_in||)=sqrt(J² J⁴). This works at zero signed AL cubic as well as either sign of its spectrum. No differentiated classical inverse volume is used. Because v is an exact spectral function of the true Q on each corresponding block, its cubic commutator is exactly
     
    Q_out(v_out X−X v_in)−(v_out X−X v_in) Q_in
        =v_out Y−Y v_in .
     
This is the important nested raw cancellation: a naive use of ||Q|| ||[v,X]|| would have cost J⁴ rather than the proven J³.

## The real inner commutator K and the outer Lorentzian word

Write the dimensionless ordinary Euclidean forward graph word as a finite sum of norm-bounded true curvature/segment multipliers F around a volume difference (vX−Xv), with the fixed original spinor contraction and wedge weights. The leading source shape is irrelevant to this bound. For Q's commutator with the entire Euclidean word e, the rectangular product rule gives the sum of two types:
     
    [Q,F] times (vX−Xv)           : O(J²·J)=O(J³),
    F times [Q,(vX−Xv)]           : O(J³).
     
If a fixed multiplier occurs on the other side it is handled by the same product rule. All actual magnetic finite factors and all true output graph paths are retained. Thus ||e||=O(J), ||[Q,e]||=O(J³). Apply the same rectangular half-Hölder inequality to the entire true Euclidean graph block e:
     
    ||[v,e]||=O(sqrt(J·J³))=O(J²).
     
This is the dimensionless genuine original inner K word (up to its physical scale), not an approximation using a smooth classical volume. Its bound includes both endpoints' actual volume matrix actions. When the exterior Lorentzian holonomy factors act on this K, a plain bounded-factor commutator estimate gives O(J²) for EACH of the two genuine outer K differences even without further cancellation. The exterior ordinary volume difference has the O(J) bound proved above. Therefore the genuine full dimensionless ordinary Lorentzian two-arc block obeys
     
    ||t||<=C J^5 .
     
With physical v_phys=eta^(3/2) v, H_E_phys=eta^(1/2) e, inner K_phys=eta times k, the standard exterior Lorentzian factor has eta^(-3) times two K differences and one volume difference. Hence
     
    ||H_T,phys|| <= C sqrt(eta) J^5 .
     
All constants absorb the fixed actual original orientation, Barbero convention and tetrahedral weights. The separate Master exterior density is not inserted here; this is the exact ordinary Lorentzian word relevant to the selected positive scalar. Adding adjoints, and using the bounded genuine graph-parent and child counts on the no-erasure chart, gives the same grade-growth norm on the full actual symmetrized E/T finite matrices. Rectangular estimates apply after the true finite graph compressions with genuine spin-channel support. No artificial smooth volume derivative bound is used at zero.

## Improved original physical time comparison criterion

On the enlarged actual true depth charts R_i<=C_mesh,T j, all J/j are bounded by fixed constants (possibly depending on the chosen physical mesh/time, not on j). With ell=√(eta j), the true normalized ordinary S=H_phys/ell then has raw unrestricted norm O_mesh,T(j^4.5), in particular O_mesh,T(j^5), rather than the previous conservative degree-seven exponent. The actual normalized ordinary V/ell³ and its square-root wings are bounded there by the spin ratio J/j. Thus the raw normalized global squared-frequency matrix on a fixed mesh has the bound
    
    ||Lambda_true||<=C_mesh,T j^5 .
     
The number of stars is fixed before the high-spin limit; its finite factors are included in C_mesh,T. At fixed physical scale the actual positive-frequency evolution follows exp(−ij phi sqrt(Lambda_true)) on the chosen positive band. The preceding direct physical regularity leakage proof used only a fixed polynomial raw norm bound and separated resolvents. Hence its sufficient condition can now be sharpened to
    
    integral_(−T)^T ||(1−Q_regular) psi_proxy(phi)|| dphi = o(j^-6),
    
with the previous exact normalization and initial leakage condition. Uniform NORM leakage O(j^-7) (probability O(j^-14)) suffices, rather than O(j^-9) under the older integer-degree-seven conservative estimate. If using the exact half power j^4.5, the threshold before rounding is one half power less, but the safe integer inequality suffices for the actual multi-star comparison. This is a strictly better guard requirement, directly over physical positive scalar time; no auxiliary Fourier trajectory regularity is reintroduced. It is still a conditional actual full ordinary result, not proof that those state leakage estimates hold on the desired fixed-volume refined data.

The full raw Lorentzian word may still have genuinely superlinear norm growth near degenerate volume. The above J^5 bound does not prove failure of self-adjointness or lack of a stronger true cancellation; it merely does not meet the earlier Euclidean linear Carleman criterion. It narrows the actual operator-theoretic cost of the nested original K terms rather than offering a proxy as the physical solution. The Lean leaf checks the exact commuting cubic/volume rectangular identity and doubled power bookkeeping through the physical normalization and leakage threshold. The genuine nested finite shift commutator bounds, global operator-Hölder estimates and positive physical comparison are mathematical analysis tied to the original word.
