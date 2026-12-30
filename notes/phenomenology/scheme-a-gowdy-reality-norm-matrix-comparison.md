[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original Gowdy scheme A: operator-valued initial half-density is genuinely necessary, and a precise link to the reality-condition Hilbert representation

In [arXiv:1005.5654, Eqs. (45),(46), §V.2](https://arxiv.org/html/1005.5654#S5), the original authors identify formal first-volume solution coefficients and assign \(L^2(\mathbb R^2,d\omega_\sigma\,d\omega_\delta)\otimes\mathcal F_p\) by independent initial-observable reality conditions. They explicitly state that their common finite-occupation domain is not invariant and do not derive equality with ordinary group averaging. In the preceding [true matrix-measure initial-data theorem](scheme-a-gowdy-initial-spectral-data-physical-hilbert.md) we instead constructed the first-volume test and actual weak solution amplitude norms of the genuine original selfadjoint signed constraint by ordinary rigging, including possible singular joint spectral components. Here establish two precise refinements: **no identity or scalar pointwise rescaling of the raw ordinary group-averaged first-volume amplitudes can implement the standard flat Fock norm on the genuine AC scattering part**; but an actual operator-valued half-density and spectral multiplicity basis give a unitary \(L^2\)-Fock representation of that AC part, with the conserved transverse and charge observables represented exactly as in the source. A joint singular sector, if present, is a separate obstruction to the complete reality-condition representation. This does not assert the original paper claimed the false direct identification, or that its alternative reality-condition quantization is inconsistent.

## 1. Genuine AC component of the initial matrix measure, not an assumed full joint density

Use the true \(s=|S|>0,\ D=\omega_\sigma-\omega_\delta\), \((S,D)\) Lebesgue normalization \((1/2)dS\,dD\), and the actual selected reducing fields \(R_s\) of the preceding theorem: the full small-\(s\) interval, fixed high-charge sectors on arbitrary compact nonzero \(s\), or the uncut defect-free reducing complement on such compact intervals. A further fixed conserved charge projection can always be imposed. The exact first-volume matrix spectral measure is
\[
 M_s^{ij}(d\lambda)=
 \langle R_s E_0^* e_i,E_{K_s}(d\lambda) R_s E_0^*e_j\rangle,
 \qquad d\tau(S,\lambda)=dS\,{\rm Tr}M_s(d\lambda),
\]
with actual locally finite trace and a measurable positive trace-one matrix derivative \(G(S,\lambda)=d(dS\,M_s)/d\tau\). No statement about joint Lebesgue absolute continuity is built into this definition.

The original true wave channels, proved in the canonical Gowdy source note, are isometric intertwiners from a reference scalar Jacobi continuum times the actual balanced Fock space, with strictly positive scalar absolutely continuous density on \(\mathbb R\). They preserve each fixed charge word \(\mathbf d=(N_m^+-N_m^-)_m\). Each such charge fibre is infinite dimensional because arbitrary matched pairs can be added without changing the word. Thus at every nonzero \(s\), on every original charge sector the actual AC spectral multiplicity is countably infinite almost everywhere on all real energies. In the selected defect-free complement this remains true, since only a cyclic subspace of finite multiplicity was removed. This was proved in the large-\(s\) finite-defect theorem. The first-volume cyclic representation means this multiplicity is exactly that of the first-volume matrix measure; it cannot be lost through an unobserved first-volume channel.

For clarity take the ordinary Lebesgue decomposition of the **joint** trace measure on compact transverse and energy sets,
\[
 d\tau(S,\lambda)=\rho(S,\lambda)\,dS\,d\lambda
                  +d\tau_{\rm sing}(S,\lambda).
\]
It does not suppose \(\tau_{\rm sing}=0\). This AC part agrees almost everywhere in transverse parameter with the respective fibre AC trace measures. For example the joint singular part has support on a product-Lebesgue-null Borel set, whose slices are \(\lambda\)-null for almost every \(S\) by Fubini. Outside it, comparison of the joint absolutely continuous measure on countably many test rectangles gives by uniqueness of integration in \(S\) the density \(\rho(S,\lambda)\) in almost every fibre. This is also an elementary uniqueness of disintegration argument, valid locally where the measures are finite and hence on their exhaustion. The actual cyclic spectral multiplicity of the fibre therefore implies \(\rho>0\) and
\[
 {\rm rank}\,G(S,\lambda)=\aleph_0
\]
for \(dS\,d\lambda\)-almost every \((S,\lambda)\) in the considered selected AC charge sector. The finite local trace makes \(\rho\) finite almost everywhere there. This is the key distinction between infinite physical multiplicity and a locally finite detector trace, not an assumed spectral-density identity for each fixed fibre.

Push the **AC** part only to the two actual clock branches \(D=\pm\sqrt{-2\gamma^2\lambda}\), \(\lambda<0\). By the true physical weight \(\pi\gamma^2/|D|\) of the preceding matrix-measure theorem (lapse \(2\pi\), transverse \(1/2\), clock derivative), its matrix density with respect to ordinary \(dS\,dD\) becomes exactly
\[
 \mathcal R(S,D)
 =\pi\,\rho\left(S,-D^2/(2\gamma^2)\right)
         G\left(S,-D^2/(2\gamma^2)\right),\qquad D\ne0 .         \tag{1}
\]
Indeed the coordinate derivative \(|d\lambda/dD|=|D|/\gamma^2\) cancels the coarea inverse Jacobian. The remaining scalar transverse change back to the paper's \((\omega_\sigma,\omega_\delta)\) Lebesgue normalization is a fixed harmless constant. Thus \(\mathcal R\) is an actual measurable positive trace-class matrix with finite trace and infinite rank almost everywhere on the AC shell. The singular part of the genuine joint spectral measure, if nonzero, remains separate; no value of (1) is used to represent it.

## 2. Direct comparison of the actual raw solution coefficient with the flat initial-data norm

In the Lebesgue AC representation just identified, a normalized physical state is a measurable field \(v(S,D)\) in the support \(\overline{\operatorname{Ran}\mathcal R^{1/2}}\), with norm \(\int\|v\|^2\,dS\,dD\). More precisely it is the preceding trace-measure representation translated to the ordinary Lebesgue AC base by scalar trace half-density. The actual raw weak first-volume solution amplitude in the same kinematically normalized transverse/clock coordinates as the probe has Lebesgue coefficient
\[
 a(S,D)=\mathcal R(S,D)^{1/2}v(S,D)
\]
on this AC part. This identity is the exact adjoint of the first-volume rigging test map, not a normalization stipulated in advance: pairing a first-volume Fock test \(g\) with a physical state is \(\int\langle\mathcal R^{1/2}g,v\rangle\,dS\,dD
=\int\langle g,a\rangle\,dS\,dD\) on regular compact tests. The physical norm of such raw amplitudes is accordingly
\[
 \int\|\mathcal R(S,D)^{-1/2}a(S,D)\|^2\,dS\,dD
\]
on their exact supported inverse-half domain. All statements can first be made on regular negative shells and bounded trace-density regions, where these vector amplitudes are ordinary square integrable; density extends the corresponding physical representation. This avoids any assumption that arbitrary raw physical amplitudes are themselves ordinary \(L^2(dS\,dD)\) vectors.

Suppose one were to identify these **raw first-volume amplitudes** directly, with no nontrivial change of data, with the plain flat Fock norm used in Eq. (46). Even allow a scalar multiplicative renormalization \(c(S,D)\), absorbing any constant convention of the measure or a scalar generalized-eigenstate normalization. The required norm equality on the AC physical states would be
\[
 \int |c(S,D)|^2\|\mathcal R^{1/2}v(S,D)\|^2 dS\,dD
 =\int\|v(S,D)\|^2 dS\,dD .                                  \tag{2}
\]
Testing supported measurable vectors in the spectral support of \(\mathcal R\), on subsets where the scalar and matrix norms are bounded, forces the pointwise operator identity
\[
 |c|^2\mathcal R=I
 \quad\text{on }\overline{\operatorname{Ran}\mathcal R^{1/2}}
\]
almost everywhere. To justify the pointwise conclusion one may use the countable family obtained by projecting fixed basis vectors and their finite rational combinations to the support, multiplying by arbitrary measurable subset indicators, and then polarization and closure. But the support has infinite dimension almost everywhere on the true AC sector, whereas \(\mathcal R\) has finite trace and is nonzero. An identity times a nonzero scalar on that support has infinite trace. The scalar zero value does not satisfy (2) either. This is a direct contradiction, on the actual original physical sector:
\[
 \boxed{\quad
 \text{No mere pointwise scalar normalization of raw first-volume amplitudes
 makes the ordinary spectral rigging norm the flat bare Fock norm.}\quad}
\]

One can give an explicit norm discrepancy on genuine physical states without discussing all amplitudes at once. On the positive trace-class infinite-rank AC support, infinitely many positive eigenvalues of \(\mathcal R\) accumulate at zero. Thus the measurable spectral subspaces \(1_{(1/k,1/2)}(\mathcal R)\) are nonzero for some \(k\) at each point of a full-measure AC region, and on a positive-measure regular compact subset one fixed \(k\) suffices. Choose one fixed Fock basis vector whose projection to that subspace is nonzero on a positive-measure subset, restrict it to a finite-measure portion, and normalize the resulting measurable field to physical norm one. It is an actual AC physical state. Its raw amplitude \(a=\mathcal R^{1/2}v\) lies in ordinary flat \(L^2\), but has squared norm strictly at most \(1/2\). This witnesses the failure of the identity normalization directly. Applying the same argument to \(|c|^2\mathcal R\) on points where \(c\) is finite and nonzero witnesses failure of any scalar rescaling on the full physical support. The norm discrepancy is an actual source spectral consequence, not a comparison limited to one artificial Fock truncation or a vacuum scalar example.

This does not refute the original paper's independent reality-condition construction. It shows that equality of that Hilbert norm with the ordinary group-averaged norm requires a genuinely **operator-valued initial-data transformation** (and attention to the spectral measure), not just identifying the symbols \((\psi_\omega(\varepsilon_\theta)|\) or multiplying them by a scalar energy weight. On the AC part the true inverse-half normalization \(\mathcal R^{-1/2}a\) exactly performs the needed transformation on its supported domain. Interpretation of the resulting observables is a further physical normalization issue, not resolved by a scalar Jacobian.

## 3. Positive equivalence as a representation of the conserved transverse and charge observables on the AC part

There is also a genuine **positive** Hilbert identification close to the paper's stated space. The support fibres of the actual \(\mathcal R\) have measurable countably infinite orthonormal bases on each charge sector. To construct one, apply Gram–Schmidt to the countable fixed Fock basis projected onto the support \(1_{(0,\infty)}(\mathcal R)\), skipping dependent/zero vectors in order. The indices and norms in this recursion are measurable, the support dimension is countably infinite almost everywhere, and the resulting unitary field identifies each support fibre with the corresponding ordinary countably infinite balanced-charge Fock space. This applies in the chosen true high-charge direct sum or each fixed low-charge defect-free complement, not to an unproved full large-\(s\) ordinary rigging.

Using this measurable unitary field after the actual half-density \(a\mapsto\mathcal R^{-1/2}a\) produces an exact unitary of the selected ordinary **AC physical Hilbert component** with the flat \(L^2\) in the actual transverse/clock labels and corresponding Fock multiplicities (use \(S,D\leftrightarrow\omega_\sigma,\omega_\delta\) with its fixed Jacobian). This unitary acts fibrewise in \(S,D,\mathbf d\). Therefore the true commuting transverse momenta \(\Theta_\sigma,\Theta_\delta\), their bounded spectral observables, the actual conserved charge projectors and the transverse relational clock phases are represented as precisely the same multiplication operators. This is a genuine spectral equivalence of these observable representations, not merely an abstract isomorphism of separable Hilbert spaces of the same dimension.

It does not follow that a bare operator on raw first-volume Fock coefficients is already the corresponding reality-condition observable in this representation. To preserve adjoints, one would in general need to transport the Fock operators through the computed matrix half-density and measurable multiplicity map; the relation of those transported operators to the primary paper's specific classical initial-data observables is a separate requirement. For instance any assertion that *all* ordinary bounded matrix units acting directly on the raw initial Fock amplitudes and their standard adjoints preserve the physical norm would force the local matrix density to be scalar on the irreducible same-charge Fock representation, contrary to the infinite-rank finite-trace obstruction above. We are not assuming all such raw operators have been established as physical Dirac observables by the source.

Finally, if the actual selected joint spectral measure has a nonzero singular component, its image under the regular negative \(D\)-shell coordinate map is still singular in the joint transverse/clock Lebesgue variables, since the map is a local smooth diffeomorphism away from the excluded endpoint. Such a physical subspace has nonzero spectral projection for some Lebesgue-null Borel set of the commuting transverse momenta, impossible in the flat Lebesgue multiplication representation. Thus for the **complete** selected physical Hilbert space, equivalence to the flat representation of these same commuting observables also requires absence of that genuine joint singular part. We do not assert its presence or absence. The earlier ordinary zero-density after smearing S,D is not a proof of joint AC. This identifies exactly the additional spectral issue, while the AC half-density/unitary construction already supplies a rigorous physical-sector realization with the desired transverse and charge observables where it applies.

Lean checks the exact clock Jacobian cancellation and scalar weight comparison. The actual joint spectral decomposition, infinite-multiplicity detector trace, operator half-density obstruction, and measurable unitary equivalence are analytic. The work concerns the original scheme-A gauge-invariant vacuum Gowdy model, not the separate massive LQC coefficient domains or full scheme-B physical data.
