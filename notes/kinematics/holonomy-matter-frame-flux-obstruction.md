[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A genuine dressed spin-1 matter state: exact private-area spectrum and a finite-energy obstruction to full color frames

## 1. Specify the state and the physical surface
Use two independent **actual based graph cycles** U,V with distinct private edges (their basing trees can overlap), normalized AL graph Haar and one real spin-1 matter fibre at their common marked vertex. In unit-quaternion notation take
\[
 m(U,V)={\operatorname{Im}U\times\operatorname{Im}V\over
                |\operatorname{Im}U\times\operatorname{Im}V|}.
\]
The excluded reducible locus is Haar-null on this graph; see [the measured two-cycle calculation](manifold-wilson-measured-handle.md). Pair with the adjoint matter index in an orthonormal basis. This is a genuine norm-one Gauss-invariant Hilbert vector: both factors rotate by the same Ad, or equivalently use the dual representation in the contraction. There is no background internal direction or localized source of color. Take a small physical disk cutting a private edge of V exactly once in its interior and missing all other edges. In area units \(8\pi|\gamma|\ell_P^2=1\) its squared area is the edge Casimir \(A_S^2=j(j+1)\). For a function of the true product V with all other paths fixed, changing the private edge is left/right translation (possibly inversion) of V, all Casimir isometries. Splitting the punctured edge into two arcs therefore does not change the following spectrum. This is the actual area of a surface in the graph/refinement model, not a formal angular momentum acting on a dummy label. The exchange U↔V changes only the dressing sign, so the other private disk has the same marginal, not necessarily an independent reading.

## 2. Full probability law
Condition on U noncentral. By Haar invariance fix the axis of Im U as z. Write the unit four-vector V in Hopf coordinates
\[
 (V_0,V_3)=\sqrt{1-x}\,(\cos\psi,\sin\psi),\qquad
 (V_1,V_2)=\sqrt{x}\,(\cos\phi,\sin\phi).
\]
Normalized Haar is \(dx\,d\psi\,d\phi/(2\pi)^2\); \(0<x<1\) a.s. Here \(m=(-\sin\phi,\cos\phi,0)\). Its two circular polarizations are the opposite weights \(e^{\pm i\phi}\) of equal norm; they have identical scalar spectral measures. On \(S^3\) the positive squared-area operator is \(-\Delta/4\). On the weight \(e^{i\phi}\), independent of \(\psi\), the Laplacian without its minus sign is
\[
 4\,\partial_x[x(1-x)\partial_x]-1/x .
\]
Putting \(f=\sqrt{x}\,P(x)\) reduces it to
\( \sqrt{x}[4x(1-x)P''+4(2-3x)P'-3P]\).
Let \(P_n(x)=P_n^{(0,1)}(2x-1)\). Its shifted Jacobi equation yields eigenvalue \(-(2n+1)(2n+3)\). The normalized radial eigenfunction is \(\sqrt{2n+2}\sqrt{x}P_n\); this means \(l=2n+1\), \(j=l/2\), not \(j=n\).

For a self-contained normalization set \(H_n=x^{n+1}(1-x)^n\). Rodrigues gives \(xP_n=(-1)^n H_n^{(n)}/n!\). All unwanted boundary terms vanish. Orthogonality for weight \(x\,dx\) follows for every lower-degree polynomial by integration by parts; with the leading coefficient \((2n+1)!/[n!(n+1)!]\), the squared norm is that coefficient times \(\int H_n=1/(2n+2)\). Completeness here is elementary: polynomials are dense in \(L^2([0,1],x\,dx)\); multiplication by \(\sqrt{x}\) maps it unitarily onto \(L^2([0,1],dx)\). Equivalently the probabilities below already exhaust unit mass.

The unnormalized overlap of constant radial profile 1 is
\[
 M_n=\int_0^1\sqrt{x}P_n(x)\,dx
 = {(-1)^n(1/2)_n\over n!}B(3/2,n+1)
 ={(-1)^n2\over (2n+1)(2n+3)}.
\]
The singular factor in the IBP is \(x^{-1/2}\); all endpoint terms at x=0 still vanish as positive powers. In particular this is not a guessed inverse-power weighting. The exact spectrometer reads
\[
 \Pr(j=n+\tfrac12)=(2n+2)M_n^2
 ={1\over(2n+1)^2}-{1\over(2n+3)^2},\qquad
 \boxed{\Pr(j\ge n+\tfrac12)={1\over(2n+1)^2}}.
\]
Consequently \(\mathbb E[A_S^p]<\infty\) precisely for \(0\le p<2\). In particular \(\langle A_S\rangle\) is finite, while this vector is not in the operator domain of \(A_S\) and \(\langle A_S^2\rangle=\infty\). In the usual spectral-form sense a finite mean is still well-defined there. The second-moment partial sums have atom \(\frac12[(2n+1)^{-1}+(2n+3)^{-1}]\). As an independent check, outside a tube \(x<\delta^2\) about the reducible circle the Dirichlet integral for m is exactly \((1/2)\log(1/\delta)\). That is the integral of the smooth derivative on the truncated domain, not the energy of a discontinuous cutoff.

## 3. Comparison: a single axis does not have this variance problem
The normalized adjoint direction \(a(U)=\operatorname{Im}U/|\operatorname{Im}U|\) paired with the same matter is itself Gauss invariant, Haar-a.e. It has \(\mathbb E A_S^2=1\) on its own private puncture. For \(U=(\cos\alpha,\sin\alpha\,a)\), the sphere angular gradient satisfies \(|\nabla a|^2=2/\sin^2\alpha\) and Haar radial density is \((2/\pi)\sin^2\alpha\), giving this normalization after division by 4. The two poles are Sobolev-removable, as is also independently verified by the following expansion.

Indeed for a left unit quaternion generator \(X_i\), \(X_i\alpha=a_i\) almost everywhere. The class characters \(\chi_l=\sin((l+1)\alpha)/\sin\alpha\) are orthonormal, and \(-\Delta\chi_l=l(l+2)\chi_l\). Since \(\alpha\) is Lipschitz (distance to 1), its character expansion converges in \(H^1\). At \(l>0\) its Fourier coefficient is zero for l even, and \(-2[l^{-2}-(l+2)^{-2}]/\pi\) for l odd, by the ordinary sine product integral. Generators commute with the biinvariant Laplacian, and the vector \((X_i\chi_l)_i\) has squared norm \(l(l+2)\). Thus
\[
 \Pr_a(2j=l)={64(l+1)^2\over\pi^2 l^3(l+2)^3},\quad l\ \hbox{odd},\qquad
 \Pr_a(2j=l)=0\quad l\ \hbox{even}.
\]
This time area moments are finite for \(0\le p<3\), including the variance, but not for \(p=3\). The result distinguishes one normalized polarization from an entire internal frame.

## 4. Any complete holonomy-only body frame has an obstruction on a finite graph
First on two cycles consider any measurable oriented orthonormal frame \(F(U,V)\in SO(3)\) which transforms by left Ad at the base under Gauss. With U, \(x>0\), and \(\psi\) fixed, its azimuthal dependence must be \(F(\phi)=R_z(\phi)F_0\), a.e., because the centralizer of U rotates the azimuth. For a.e. covariance, first Haar-average \(R(k)^{-1}F(C_kA)\) over the *full constant gauge group* as a real matrix. This Borel representative agrees with F a.e. by Fubini and is exactly equivariant for all k by invariance of Haar. The subset where it is in SO(3) is an invariant conull Borel set, so now the U-dependent residual circle may be used without invalid conditioning on a null orbit. Every true orthonormal frame has \(\|\partial_\phi F\|_{\rm Frobenius}^2=2\). It pays at least \(\log(1/\delta)\) in the truncated second-loop squared-area Dirichlet integral \(x\ge\delta^2\). Gram–Schmidt with first column \(a\), the radial in-plane orientation and the cross product saturates this angular bound. Merely switching the frame convention cannot remove it.

**Arbitrary finite graph (including extra Wilson loops and any private-edge-coordinate choice).** Let \(X=SU(2)^E\) be the actual graph AL configuration manifold and suppose an almost-surely oriented full internal frame \(F:X→SO(3)\) transforms at a marked vertex under Gauss. Finite second moments of private areas of *every* edge on all matrix coefficients of F would give \(F\in W^{1,2}(X;SO(3))\): the finite product elliptic Dirichlet form is the sum of the individual three-generator edge Casimirs above. If there are no edges a covariant full frame plainly does not exist. Otherwise X is compact connected and simply connected. By the \(p=2\) Sobolev covering theorem for \(SU(2)→SO(3)\), obtain a \(W^{1,2}\) lift \(L:X→SU(2)\). This is an external theorem, not assumed smoothness of the lift: see [Bethuel–Chiron, Theorem 1](https://doi.org/10.1090/conm/446/08628) and the [precise first-order lifting range](https://ems.press/content/serial-article-files/28406).

Already the constant vertex gauge subgroup \(k\in SU(2)\) suffices. Its action \(C_k\) is simultaneous conjugation on all raw independent edges. Gauss covariance implies
\[
 L(C_kA)=\epsilon_k(A)\,k L(A),\qquad \epsilon_k(A)\in\{\pm1\}\quad\hbox{a.e.}
\]
For each k, multiplying the two Sobolev maps in the compact group shows that \(\epsilon_k\) is \(W^{1,2}\). Such a map into a discrete two-point set is constant a.e. on connected X (scalarize the sign, apply the Sobolev chain rule to \(\epsilon_k^2=1\), then Poincaré). No simultaneous choice of representatives for all k is required. Thus \(D(k)=\int_X |L(C_kA)-kL(A)|_{\mathbb R^4}^2\,dA\) takes only 0 or 4 for every k. It is continuous: conjugation acts strongly continuously on \(L^2(X)\), first on continuous test functions and then by Haar-density/uniform boundedness. But \(D(1)=0\) while \(D(-1)=4\) since \(C_{-1}\) fixes every graph configuration. This contradicts connectedness of SU(2).

The theorem concerns complete SO(3) frames made solely from finitely many holonomies in the AL representation. It does not exclude ordinary polynomial Gauss observables, one adjoint direction, smooth finite-norm charged wave packets, independent matter references, or a frame with small or zero amplitude near degeneracies. Nor does it make a claim about a Hamiltonian, an infinite-coordinate Sobolev domain, or research priority.

**Receipts and scope.** Stock Lean ALAdjointDressingAzimuth verifies the real adjoint cross product and exact full-frame azimuthal displacement; ALBodyFrameLiftSign verifies both central endpoints, the two-lift dichotomy on actual noncommuting spin axes and Hilbert-integrand values; ALHopfMagneticAreaTail proves from the Rodrigues half-power and beta recurrences the all-n signed overlap, normalized atom, finite cutoff mass and area-squared atom over any ordinary ordered field. The Hopf differential operator, analytic integrations, finite-graph Sobolev argument and interpretation are the written derivations above, not full new Lean receipts. ALRealMagneticFrameObstruction is an additional ordinary real interval/connectedness adapter, source only pending the locked dependency gate.
