[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The entire regular homogeneous flat geometry, including nonorthogonal material axes, is excluded from the actual normalizable Gaussian kernel at high spin

The anisotropic nearest-neighbor result treated every positive diagonal homogeneous co-triad. Here we remove that diagonal hypothesis completely, by using a different genuine signed scalar lapse combination. At identity holonomies and an arbitrary constant nonsingular triad, use the original constant lapse and a single real standing lapse whose wavevector is (κ,κ,0), κ=2π/n on the fixed periodic n³ cubic graph n≥8. One corresponding **nested original scalar bracket is nonzero for every nonsingular homogeneous coframe**, with a closed Gram-minor formula. In particular the regular flat kernel obstruction is NOT a peculiarity of a special lattice aspect ratio, choice of material-axis angles, or spin parity pattern. The actual non-smooth volume microlocal proof from canonical-dust-mixed-parity-flat-microlocal-exclusion.md now covers a neighborhood of this whole homogeneous-flat classical family. Nonhomogeneous curved geometries and general finite lower-spin quantum solutions remain open.

## True constant-lapse direction and flat homogeneous K' Hessian

Use the original density-one HLL scalar normalized as F=E_scalar+a_β L with a_β=−2(1+β²)/β² and nonzero common physical and Poisson coefficients, exactly as in the nearest-neighbor replay. At h=I let the original centered homogeneous flux matrix P be any invertible real 3×3 matrix, not assumed diagonal or symmetric. Write V=sqrt(|det P|) and E=V P^(−T) for the actual coframe derivative, up to the common fixed physical factors. Then det E has nonzero magnitude V. The shifted left/right lattice centered-flux conventions and two nested K insertions are unchanged. At these data the regular Gauss constraints are satisfied, curvature plaquettes vanish identically, and the homogeneous K' first variation vanishes by the signed discrete curl. Thus signed scalar and vector constraints vanish classically at each site for Λ=0.

For an arbitrary centered row variation X define the real linear matrix map

    D(X) = [tr(E^T X) E/2 − E X^T E]/V.

This is the actual derivative of the local AL regular coframe at P, also for the negative determinant component because the derivative of sqrt(|det P|) off zero is V tr(P⁻¹X)/2. Under the ordinary real Frobenius pairing D is self-adjoint. All link midpoint averaging and clover curl matrices act on material rows.

Let C=diag(cos(k_i/2)), T=C², s_i=sin k_i, and J_{ij}=ε_imj s_m, a real skew matrix. For the true elementary oriented clover the connection derivative multiplier is

    B(k) = (i/2) J C.

This follows directly by summing the four orientations of each face with their original signed 1/8 coefficient: the two endpoints averaged in the transverse link give cos(k_j/2), the centered difference of the two face rows gives i sin k_m, and the Levi-Civita cyclic factor gives the displayed coefficient. It is the same multiplier independently obtained in canonical-dust-lorentz-stencil.md and used for the previous exact rational directed-edge replay; it does not depend on the triad. At identity holonomies the actual total-volume momentum derivative is (1/2) C E in midpoint Fourier notation (cell V derivative E/2, then average both incident cells). The true flat K' bilinear in coframes is consequently −(i/4) ⟨E, J T E⟩, in each Fourier mode, with the real spatial sum understood. The homogeneous background lies at k=0 where J=0. Hence its Hessian comes from the two first coframe derivatives; terms involving the second coframe derivative pair with the zero background curl. BOTH orders of differentiating the quadratic pairing must be retained: its gradient variation in E is −(i/4)(J T+T J) δE.

For a real scalar lapse whose Fourier amplitude at k is N̂, the actual original scalar Hamiltonian momentum pulse at the homogeneous flat point comes from the Euclidean connection derivative. The Lorentzian term is quadratic in the zero background Y, so contributes no first derivative of F. The centered flux pulse is (i/2) T J E N̂ (up to the common convention sign), using B(k)^* on the homogeneous coframe then the second midpoint average. Applying D to it, then the displayed Hessian of K', then the adjoint D and the TWO endpoint averages for the original K gradient and rightmost split coframe, gives

    Ŷ(k) = (1/8) T D[(J T+T J) D(T J E)] N̂.

The factors i from the pulse and −i from the Hessian give the real multiplier. This is for the full local Y, not a normal mode of a symmetry-reduced model. As an algebraic check, at E=I one obtains exactly the prior independently computed components M_xx=t_x[−d_x²(t_y+t_z)²+d_y²(t_x²−t_z²)+d_z²(t_x²−t_y²)]/16 and M_xy=−d_x d_y t_x²(t_y+t_z)/8. The arbitrary E enters only through the genuine D. The constant lapse has k=0 and therefore P^(1)=0 exactly at the homogeneous point: summing all signed clover connection derivatives cancels, with the actual homogeneous triad common at every vertex.

For an arbitrary real lapse profile M (now a smearing, not the quadratic matrix), the nested signed scalar bracket {{F[1],F[M]},F[M]} at this phase point is, up to the nonzero physical normalization and possible overall convention sign,

    2 g² a_β Σ_v Q_E(Y_v[P^(M)]),
    Q_E(A)=Σ_cyc E_k·(A_i×A_j).

Indeed each scalar's momentum differential vanishes there, and the constant-lapse scalar also has zero connection differential. The only derivative of the first bracket along the scalar-M Hamiltonian direction is the Hessian of the total scalar contracted twice against the actual flux pulse P^(M); the momentum–momentum bracket correction vanishes to this order as it contains two initially zero momentum gradients. The total scalar's momentum Hessian on identity holonomies is exactly 2a_β Σ Q_E of the two genuine K derivatives, since the Euclidean curvature vanishes on that entire slice. This argument deliberately uses unequal nonconstant lapse variations on the full graph, not Poisson brackets taken only inside the homogeneous phase-space ansatz.

## A closed positive-minor calculation for nonorthogonal homogeneous geometry

Let G=EE^T be the real symmetric positive definite coframe Gram matrix. For any X=A E,

    D(A E)= [tr(G A) I/2 − G A^T] E / V.

Take the actual allowed wavevector k=(κ,κ,0) with κ=2π/n. Put p=cos²(κ/2)∈(0,1). The real sine vector is (sin κ,sin κ,0). Thus T=diag(p,p,1). A PROPER matrix-basis change in the first two directions can align this sine vector to (r,0,0), r=√2 sin κ>0, while T is unchanged. This is NOT replacing the lattice by a physically rotated lattice: it is an orthogonal conjugation of the finite Fourier matrix evaluation, valid because of the equal transverse t_i for this particular allowed mode. Transform G by the same basis change, keeping it an arbitrary positive definite matrix

    G = [[a,d,e],[d,b,f],[e,f,c]].

No Gram off-diagonal entry is set to zero. In this basis J has only entries J₂₃=−r, J₃₂=r. Let S=JT+TJ and put

    H=tr(G T J) I/2 − G (T J)^T,
    N=T [tr(G S H) I/2 − G (S H)^T].

Then the coefficient matrix of the actual standing-wave Y is `Y_*=N E/(8 V²)`, transformed back to the original matrix basis if needed. The determinant identity of the genuine coframe gives Q_E(AE)=(det E) e₂(A) for every A, with e₂ the sum of its three principal second minors.

The focused kernel certificate now checks EXACTLY the entries of N. Factor out r²(p+1)/2. The remaining matrix is upper block triangular:

    B = [
       −p(p+1)(bc−f²),   p(2cdp−efp−ef),     p(2be−dfp−df);
                      0,   bcp(p−1),        −bfp(p−1);
                      0,   cf(p−1),           −bc(p−1)].

Note that the offdiagonal Gram entries d,e still occur in the ORIGINAL matrix; its triangular block is a consequence of the local algebra, not a diagonal geometry hypothesis. Its lower-block trace is bc(p−1)², its determinant is −bcp(p−1)²(bc−f²). It follows by summing the second principal minors (or directly from the certified symbolic product) that

    e₂(N)=−(r²(p+1)/2)² b c p (p−1)² (p+2)(bc−f²) < 0.

The strict sign holds for EVERY SPD Gram matrix since b>0,c>0,bc−f²>0, p∈(0,1), r>0. The top-row offdiagonal entries cannot cancel this sign because the first column's lower components are exactly zero. This supplies a strictly nonzero standing-mode Q_E(Y_*), with the sign of det E if orientation is reversed:

    Q_E(Y_*) = (det E)/(64 V⁴) e₂(N) ≠ 0.

The actual real smearing M_v=cos(κ(v_x+v_y)) has modes ±k. J changes sign under full k reversal, but the computed N is quadratic in J and hence the same at both modes. Thus Y_v[P^(M)]=Y_* M_v with the actual original linear connection pulse phase convention above. It follows that Σ_v Q_E(Y_v) = Q_E(Y_*) Σ_v M_v² is nonzero. No continuum replacement of the discrete sine/cosine symbol is made. The mode exists for every n≥8 (no divisibility by four needed); p and r are neither zero nor degenerate, and Σ cos² is positive. This proves the claimed single nested scalar obstruction at every homogeneous nonsingular triad including arbitrary shear angles. In the original material basis the sign of the Gram factors corresponds to the positive 2×2 principal minor on the plane spanned by (1,−1,0) and e_z, rather than diagonality of the local metric.

## Uniform genuine quantum consequence and exact remaining scope

The full original signed quantum smeared scalar is the finite linear combination C_t[M]=Σ_v M_v C_{v,t}, and C_t[1] is the actual constant-lapse sum. Any true normalized Gaussian zero satisfies C_{v,t}ψ=0 for all v, so it annihilates arbitrary such smearings and their finite products distributionally on the actual Peter–Weyl smooth test domain, for every t>0. No commutation of positive clock generators is assumed. Use the genuine P_t=(it)⁻²[C_t[M],[C_t[M],C_t[1]]], whose smooth-localized principal symbol is the nonzero nested bracket just calculated. All derivatives in its full symbolic word are original signed words with original non-smooth AL spectral roots.

On every compact subfamily of nonsingular homogeneous coframes (with physical normalized fluxes/spins in a fixed compact band and nonzero volume margin) the nonzero symbol has positive minimum absolute value by the explicit positive-minor formula and continuity. It remains elliptic in an open surrounding regular phase-space collar, which includes small nonhomogeneous perturbations. The preceding proof using exact spin spectral caps and local smooth functional-calculus replacement of every actual singular volume root applies, giving B_t P_t=A_t+O(t^∞) on arbitrary L² inputs distributionally for all smooth detectors A_t supported on the smaller collar. Thus ||A_t P_ker(H_G)||=O(t^∞) for the actual kernel at fixed Planck. The previous first-form polar pairing applies as well: the smeared signed word and each adjoint test are finite linear combinations with real bounded lapse weights on this fixed graph; the finite sum of their actual local first-energy norms is ≤C t^(1/4) √E_G. The true t⁻² factor then gives the same bound

    ||A_t ψ|| ≤ C t^(−7/4) √q_HG,ħ₀(ψ)+ O(t^∞)||ψ||.

No edge parity restriction or domain assumption on input outside the localized collar is needed. The obstruction also holds with the eight protected central twists of flat holonomies, by the exact symmetry of the original scalar. It rules out a normalized exact kernel microlocally approximating the entire homogeneous flat regular GR geometry in this actual fixed-graph high-spin sense, not merely a flat isotropic preparation. The original strictly positive common near-zero families remain possible and already explicitly constructed.

The lattice is fixed throughout. For κ→0 with n→∞ the factor (p−1)² r⁴ tends to zero, and no uniform continuum commutator obstruction was established. This is not an argument against recovery of continuum GR through an independent continuum limit. The existence of normalizable finite-volume noncollapsed mixed-parity kernel states in completely different regular characteristic regions, or at finite low spin, is not decided here. The next essential issue would be analyzing the nonhomogeneous characteristic set of the original simultaneous constraints, not merely writing more homogeneous variant calculations.

**Verification boundary.** The exact Gram-matrix symbolic multiplication, positive-minor factorization, and strict sign are kernel-checked in CubicDustGeneralFlatKernel. The actual clover Fourier coefficients, coframe Hessian and physical lapse bracket, index rotation, and original singular microlocal operator estimate are analytical as derived in this note. No full formalization of finite-dimensional classical dynamics or semiclassical operator calculus in Lean is claimed.
