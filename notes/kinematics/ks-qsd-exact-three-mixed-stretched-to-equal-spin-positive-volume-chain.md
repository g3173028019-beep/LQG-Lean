[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact true ordinary Euclidean three-step nonzero graph channel from a bare stretched vertex to the equal-color spin-3/2 quartet

The earlier large-spin actual near-stretched growing mixed channel reached only a controlled sublinear deficit regime. Here evaluate a complete concrete finite small-spin path all the way from the exactly stretched zero-AL-volume source to equal inner colors, still using the ORIGINAL ordinary Euclidean volume word and genuine projected graph history (not a replacement angular ladder). The final actual four-dimensional angular kernel has strictly positive AL volume on its entire fiber. The calculation is exact rational spectral certification of nonvanishing, not floating diagonalization/fitting. This gives a genuine finite quantum geometric target for the original full positive-frequency measured path; it does not by itself prove an autonomous large-spin regular path.

## Actual radial history/color choices

Choose actual surrounding tetrahedral four-ray orientation signs +,−,+,− and the true original bare stretched invariant with spins (1,1,1,3), unique Gauss fiber. In order select the genuine mixed wedges (0,3),(1,3),(2,3), each ordinary new fundamental arc nested strictly nearer the vertex on the common large ray, raising its involved small ray by 1/2 and decreasing the large ray by 1/2. The actual colors in doubled integer notation are

    (2,2,2,6) → (3,2,2,5) → (3,3,2,4) → (3,3,3,3).

Every selected central and older radial segment remains strictly nonzero. The genuine radial history labels distinguish their order because they share the large ray. The actual true successive central invariant angular dimensions are 1,2,3,4. Other actual possible erasures from unrelated color choices at this SMALL old spin are NOT claimed absent. For a physical finite chart one retains the original non-erasing graph labels through depth three and all their allowed angular/radial channels; these particular selected histories and their exact transition amplitudes are included. No erased path is used here.

For each step cycle the three small physical germs to turn the driven wedge into (0,3), preserving their oriented tetrahedral sign structure. The actual original mixed E word uses the difference of the two genuine complementary temporary-volume spinor insertions (on old small germs 1 and 2). Any common old-volume subtraction cancels in this complementary difference (and its spinor identity part is removed by the tracefree arc contraction). This applies also to the two later, not initially Gauss-volume-zero, source fibers. No volume eigenvalue of the intermediate state is substituted for these original temporary operators.

## Exact rational representation of the real open-spinor matrices

The companion script qsd_stretched_to_equal_small_spin_exact_chain.py computes all relevant magnetic coefficient vectors using the standard weighted rational monomial representation. For doubled spin N, k=0,...,N,

    J_+ e_k=k e_(k−1),  J_- e_k=(N−k)e_(k+1),
    J_z e_k=(N−2k)e_k/2,  ||e_k||²=1/binom(N,k).

It constructs the actual old Gauss singlet highest kernel by exact nullspace of the ordinary total raising map in total M=0. At a temporary auxiliary fundamental spinor, the relevant closed old singlet times spinor has genuine total spin 1/2. Work in the exact highest M=1/2 kernel of the total raising map on all five real magnetic factors. This has dimension 4,8,11 at the successive selected old colors, not a truncation of its angular modes. Because the true temporary AL signed cubic Q_temp is a rotation scalar, it preserves this entire highest space; the program checks the exact rational coefficient identity for this preservation on every basis column.

Using 2J_x, (2J_y)/i, 2J_z the exact real integer cubic A is the true oriented triple sum with the appropriate actual complementary temporary ray generator J_c+S. The actual Q_temp=i A/8; thus R=−A²=64 Q_temp². It is self-adjoint nonnegative in the genuine weighted magnetic inner product (the rational basis need not be Euclidean orthonormal). Its true actual nonnegative spectral matrices in the three steps have exact characteristic polynomials:

* Source (2,2,2,6), either complement: x² (x−6608)².
* Cyclically written (2,2,3,5), complement 1: x² (x−2972)² (x²−24796x+124658944)².
* Same second source, complement 2: x² (x−3888)² (x²−20880x+89786880)².
* Cyclically written (2,3,3,4), either complement: x (x²−12880x+34812160)² (x³−36048x²+314876160x−73741860864)².

These are full exact actual total-spin-1/2 characteristic polynomials; no fitting of selected numerical eigenvalues occurs.

## True fractional volume with certified rational approximation

For each R, exact rational real-root isolation of its characteristic polynomial gives disjoint intervals of width at most 10^(-52), including all algebraic multiplicities (checked), all nonnegative. Since R is physically self-adjoint, this accounts for its entire actual spectrum on the required carrier. On their rational midpoints c_i approximate c_i^(1/4) by the exact lower integer fourth-root construction at denominator 10^13: the error is <10^(-13). Then form the exact rational interpolating polynomial p taking those rational values at the midpoints. On the actual spectrum,

    |p(λ)-λ^(1/4)| ≤ L_der |λ-c_i| +
                           |λ-c_i|^(1/4) + 10^(-13),

where L_der is the explicit exact monomial-coefficient derivative bound on [0,L] with L the rational upper spectral bound. The script verifies the RHS is <10^(-10) at every step/complement. All fourth-root bounds, derivative estimates, and the comparison are exact rational inequalities; no conversion to floating point. Because R is truly self-adjoint on the weighted space, this scalar error is exactly a uniform bound on the physical operator norm ||p(R)−R^(1/4)||. The omitted common 64^(-1/4) in physical sqrt|Q_temp| is a fixed nonzero scalar for each of the actual two complements.

Apply p(R) to each actual old singlet tensored with auxiliary up: the complementary down column is obtained by exact total J_- action, which commutes with p(R), and equals the corresponding down spin-half source column. Thus the full true spinor matrix is represented. The original actual fresh fundamental arc coefficient is the tracefree transposed component 2 B_(b,a)−δ_ab tr B for the two complementary volume difference, up to fixed nonzero common conventions. The first endpoint is dual fundamental: ordinary effective up maps to dual index 1, ordinary effective down to minus dual index 0. This specific sign/dual structure is retained.

The physical final color projection is by the adjoints of the true real Clebsch embeddings. For an ordinary spin N plus fundamental, its maximal doubled-spin N+1 embedding sends

    e'_k → [(N+1−k)/(N+1)] e_k⊗e_0
                 + [k/(N+1)] e_(k−1)⊗e_1.

For the ordinary minimal doubled-spin N−1 embedding use the unnormalized genuine intertwiner

    e'_k → e_k⊗e_1−e_(k+1)⊗e_0.

Its norm is sqrt(1+1/N), a fixed nonzero scalar; using the adjoint without normalizing it multiplies the true projected reduced map by only that known scalar. The program uses BOTH true physical weighted magnetic adjoints, with the stated dual-basis sign on the small ray. It checks exact Gauss invariance of the entire output at each step, not just one chosen magnetic coordinate. The intermediate resulting whole vector is the input to the next actual projected E matrix; no angular state is re-prepared.

The tracefree contraction and color embeddings have uniformly fixed physical norm factors. In the companion script conservative map error at a step is bounded by 16 times the sum of its two complementary fractional-volume spectral errors; the true map norm is similarly bounded by 16 times the sum of integer upper bounds on the two actual fourth roots. These bounds follow from two spinor source columns (norm sqrt2), the tracefree orthogonal projection and its factor 2, and the actual known Clebsch embedding adjoint norms ≤sqrt2; the factor 16 is more than enough. Thus the exact telescoping product estimates rigorously bound the difference between the true selected E E E and the computed rational vector (with the same fixed common omitted scalar factors).

The script verifies: initial unnormalized genuine norm²=7; final computed rational vector norm²>1 (44 nonzero magnetic coordinates after the final exact projection); strict true selected three-map product operator error <10^(-3). Hence the normalized initial source's resulting approximate vector norm is >1/sqrt7 and the true output differs by <10^(-3), proving the actual three-step E product is nonzero. The exact root isolation, positive function estimates, and true magnetic norm inequality are the certificate, not the printed coordinates alone.

## True equal-area nonzero AL output geometry

The final genuine quartet has inner spin 3/2 on ALL four rays. Its true invariant angular Hilbert dimension is 4, with recoupling intermediate r=0,1,2,3. For this regular equal-color case the true signed AL cubic is Phased Jacobi: diagonal zero, three consecutive off-diagonal links a,b,c with all strictly nonzero magnitudes by the standard exact four-spin Heron coefficients (at these interior links no triangle factor vanishes). Its characteristic zero determinant is a² c²>0 by the tridiagonal recurrence. Thus no final zero signed cubic eigenstate exists on this whole actual angular fiber. The genuine AL physical volume spectrum there is strictly positive, and all four actual inner areas are the same positive value. The final actual nonzero output has that equal-area quantum geometry and positive AL volume, not just an artificially selected classical tetrahedron or a zero-volume angular state with equal labels. Equal areas alone do not imply a semiclassically regular tetrahedron shape.

The product proved here is of the genuine projected one-grade E matrix elements. At each step the ordinary full H's one-grade block between these exact selected non-erasing histories is the actual E block, since T changes grade by two. This gives a real ordered original channel (including true nonzero final angular state) that can be addressed by physical complete observables, but the raw unmeasured H³ also has other grading histories involving T and is not identified with this single E chain. The positive physical scalar/proper time measured construction is separate. The old j=1 choice is actual half-integer finite quantum geometry, not a proof uniform up to a large spin D∼j or an infinite history support statement.

Lean checks actual spin labels and strict rational norm margin, and the final Jacobi determinant's positivity. The accompanying script carries the exact rational angular polynomial and projection calculation; its physical interpretation follows from the actual original operator/weighted representation above.

