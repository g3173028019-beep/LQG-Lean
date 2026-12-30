[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original normalized massive MS constraint: dense common homogeneous graph and full renormalized perturbative form by constructive all-mode pair recursion

The true unbounded combined normalized mass now has a real selfadjoint extension \(A\) of the checked original joint Hilbert weak domain, and the full renormalized perturbation direct-integral selfadjoint operator \(T\) for this chosen mass realization. The previous full coupled distributional construction does not require a simultaneous original homogeneous Hilbert row on every vector of \(D(T)\). Here use the actual quantitative neutral damped-domain approximation theorem to construct a **dense simultaneous original homogeneous Hilbert graph and full renormalized perturbative absolute-form domain**. This produces a densely defined real symmetric full coupled renormalized sesquilinear form, with genuine finite-cutoff recovery, without assuming that the exact controlled squeezing preserves the homogeneous graph or that \(A^2\) exists on bare physical test profiles. It is not a selfadjoint Hilbert sum of the two unbounded constraints.

## 1. Actual quantitative source interface and what it is used for

Use the actual source spaces \(\mathscr Y\) of the quantitative neutral damped-domain theorem [polynomial common-graph approximants](../kinematics/hybrid-ms-polynomial-common-graph-approximants.md). Each is a fixed positive translated or reflected scalar-half-line family: its vectors are genuine entangled volume--scalar solutions of the original compact inverse-congruence equation using the actual physical-output derivative damping as a chosen source, with smooth finite-geometry threshold-neutral external physical source, and exact translation back to that fixed physical scalar region. Its weighted physical-source Sobolev norm is \(\|\cdot\|_{\mathscr Y}\) from that theorem. The original normalized mass and homogeneous Hilbert rows act on these vectors and obey the genuine graph estimate
\[
 \|f\|+\|Af\|+\|B_0f\|\le C_{\mathscr Y}\|f\|_{\mathscr Y},
 \qquad f\in\mathscr Y,\quad B_0=G_{\rm norm}|_{\mathscr D_{\rm joint}}.
\]
The family of such spaces is dense collectively in the full original background Hilbert space, with no assertion about approximation of arbitrary scalar traces in a homogeneous extension graph.

The essential new input from that actual theorem is a sequence of real linear maps \(P_N:\mathscr Y\to\mathscr Y\), \(N\ge2\), with
\[
 \|P_N f\|_{\mathscr Y}\le C N^c\|f\|_{\mathscr Y},
 \qquad \|(A-P_N)f\|\le C N^{-d}\|f\|_{\mathscr Y},
 \qquad c>0,\quad d=1/12 .
\]
They are not spectral cutoffs of \(A\), and need not be symmetric. They are genuine original source-domain approximants to its Hilbert output, obtained by the physical finite neutral target correction, exact finite neutral inverse, and quantitative actual damped forcing approximation. In particular no assumption that \(Af\in D(A)\) is hidden in this interface. Constants depend on the fixed source family and its translated scalar region, not \(N\) or the individual profile. The approximation error is only the physical Hilbert norm, whereas its growth cost is the stronger source norm. The proof below uses arbitrarily small positive exponents and does not require strong convergence of those approximants in the \(A\) or homogeneous graph.

A useful consequence of this **quantitative** actual interface is an extra positive fractional mass moment on the source space, not a second mass power. For the spectral projector \(E_{|A|>L}\), \(L\ge2\),
\[
 \|E_{|A|>L}Af\|
 \le \|(A-P_N)f\|+L^{-1}\|A P_Nf\|
 \le C(N^{-d}+L^{-1}N^c)\|f\|_{\mathscr Y}.
\]
Choosing \(N\) comparable to \(L^{1/(c+d)}\) yields \(C L^{-\rho}\|f\|_{\mathscr Y}\) with \(\rho=d/(c+d)>0\). Integrating this spectral tail (or dyadically summing it) gives
\[
 \||A|^{1+\sigma}f\|\le C_\sigma\|f\|_{\mathscr Y},
           \qquad 0<\sigma<\rho .
\]
This step uses the spectral measure of the chosen genuine selfadjoint \(A\), whose action on these source-domain vectors is exactly the original mass row. It remains compatible with failure of \(A^2f\). It provides, in particular, the mass-square logarithmic moment needed when the actual number of unstable low oscillators grows with the background mass value.

## 2. Construct physical all-mode vectors with controlled common background graph

Fix one such \(\mathscr Y\). Let \(f\otimes\xi\) be a source-family vector times a Fock occupation basis vector with only finitely many occupied modes. Choose a cutoff beyond all its occupied modes. The high real torus modes are enumerated by nondecreasing frequency \(\omega_k\), with their original multiplicities. The only mode counting estimate used is \(\#\{k:\omega_k\le R\}\le C(1+R)^3\), from the actual three-torus lattice.

Choose a small \(\varepsilon>0\) so that \(\delta=\varepsilon c<1/4\), and use
\(P_k=P_{\max(2,\lfloor\omega_k^\varepsilon\rfloor)}\) on the sufficiently high modes. Thus
\[
 \|P_k\|_{\mathscr Y\to\mathscr Y}\le C\omega_k^\delta=:M_k,\qquad
 \|(A-P_k)f\|\le C\omega_k^{-\varepsilon d}\|f\|_{\mathscr Y}
              =:e_k'\|f\|_{\mathscr Y}.
\]
Here \(e_k'\) is an approximation error bound, not the oscillator vacuum energy. Extend \(P_k\) coefficientwise on finite previous Fock occupations. Starting from the prescribed finite seed \(F_0=f\otimes\xi\) and with all subsequent modes initially vacuum, append each new mode by the exact finite algebraic update
\[
 F_k=F_{k-1}\otimes|0_k\rangle
       -\frac{1}{\sqrt2\,\omega_k^2}
          P_kF_{k-1}\otimes|2_k\rangle .
\]
The background maps need not commute. This vector construction is not asserted to be the exact conditional spectral squeeze. Its purpose is to produce **true** physical vectors in a compatible form domain.

For a finite vector, put \(\|F\|_{\mathscr Y,\mathscr F}^2=\sum_{\mathbf n}\|f_{\mathbf n}\|_{\mathscr Y}^2\) on its Fock occupation coefficients. Orthogonality of the newly appended \(|0\rangle,|2\rangle\) gives
\[
 \|F_k\|_{\mathscr Y,\mathscr F}^2
 \le (1+\tfrac12\omega_k^{-4}M_k^2)
       \|F_{k-1}\|_{\mathscr Y,\mathscr F}^2.
\]
The product of these factors is finite because
\(\sum_k\omega_k^{-4+2\delta}<\infty\). Moreover the increments \(F_k-F_{k-1}\), with vacuum extension of not-yet-appended modes, have mutually disjoint Fock support according to the highest occupied appended mode. Their squared source-graph norms are summable by the same estimate. Thus they give an actual limit \(F\) and convergence in the coefficientwise source-norm completion, and hence in the original Hilbert, mass, and homogeneous graph norms. In particular, if \(S\) is the closure of the actual symmetric homogeneous test row \(B_0\otimes1\) on \(\mathscr D_{\rm joint}\otimes_{\rm alg}\mathscr F_{\rm fin}\), the closed graph gives
\[
 F\in D(S)\cap D(A\otimes1),\qquad F_k\longrightarrow F
         \ \text{in both graphs}.
\]
The same coefficientwise spectral estimate of §1 and closedness give \(F\in D(|A|^{1+\sigma}\otimes1)\). These limits use the actual Hilbert actions of the original source on every constructed finite member. They make no separate literal inverse-factor assertion on the limit. In every appended mode the occupation is only 0 or 2; in the finitely many seed modes it is its fixed finite occupation. In particular there is a uniform finite occupation bound per mode on this constructed vector, even though it need not have finite bare Fock energy.

## 3. Actual renormalized square control with noncommuting approximants

For each true mode define the physical-square annihilator
\[
 L_i=b_i+\omega_i^{-2}(A\otimes1)b_i^\dagger .
\]
On the vectors just constructed these are genuine Hilbert rows: the occupation in that fixed mode is bounded and the background mass graph is available. More intrinsically, each \(L_i\) is the decomposable closed linear oscillator row of the chosen mass spectral representation, with its maximal oscillator-domain realization; only the explicit bounded-occupation rows will be required below. For the exact normalized scalar gauge-invariant interaction there is the algebraic square identity
\[
 \omega_i N_i+\frac A{\omega_i}(b_i^{\dagger2}+b_i^2+2N_i)
                 +\frac{A^2}{\omega_i^3}
 =\omega_i L_i^*L_i+
       (2A/\omega_i-A^2/\omega_i^3)N_i .
\]
Here and throughout \(A^2\) on the input is interpreted as the quadratic form \(\langle A\cdot,A\cdot\rangle\); the identity holds by expanding the actual square on mass-domain finite-occupation vectors. There is no extra term or omission of the number correction.

At its own appended step \(i\), cancellation of the true \(|1_i\rangle\) row is explicit:
\[
 L_iF_i
 =\omega_i^{-2}(A-P_i)F_{i-1}\otimes|1_i\rangle
 -\sqrt{3/2}\,\omega_i^{-4}A P_iF_{i-1}\otimes|3_i\rangle.
\]
Consequently
\[
 \sum_i\omega_i\|L_iF_i\|^2
 \le C\sum_i(\omega_i^{-3}(e_i')^2+\omega_i^{-7}M_i^2)
                    \|F_0\|_{\mathscr Y,\mathscr F}^2<\infty .
\]
Both series use the true three-dimensional mode multiplicity. The finitely many seed modes have their own ordinary finite rows and cause no ultraviolet issue.

The earlier-mode leakage from each later noncommuting approximation must be controlled as well; it cannot be dropped. For \(i<k\) the \(L_iF_k\) contribution in the new \(|2_k\rangle\) column is exactly \(-(\sqrt2\omega_k^2)^{-1}L_iP_kF_{k-1}\). The \(|0_k\rangle\) column is unchanged. For each appended earlier \(i\), the same orthogonal-update estimate and the fact that \(b_i\) commutes with all later background maps imply
\[
 \|b_i F_{k-1}\|_{\mathscr Y,\mathscr F}
       \le C \omega_i^{-2}M_i\|F_0\|_{\mathscr Y,\mathscr F},
 \qquad
 \|b_i^\dagger F_{k-1}\|_{\mathscr Y,\mathscr F}
       \le C\|F_0\|_{\mathscr Y,\mathscr F}.
\]
Indeed its annihilation acts only on the originally introduced \(|2_i\rangle\) column, and later orthogonal updates multiply the squared norm by at most the same convergent product; the creation norm on occupations \(0,2\) is bounded by \(\sqrt3\). The actual background graph bound then gives, without commuting \(A\) with \(P_k\),
\[
 \|L_iP_k F_{k-1}\|
 \le C M_k \omega_i^{-2}(M_i+1)\|F_0\|_{\mathscr Y,\mathscr F}.
\]
For the finitely many original seed-mode \(i\), use the ordinary finite bound \(C_i M_k\|F_0\|_{\mathscr Y,\mathscr F}\) instead.

The total additional weighted squared earlier-mode leakage at step \(k\) is therefore at most
\[
 C\omega_k^{-4}M_k^2
       \left(1+\sum_{i<k}\omega_i^{-3}(M_i+1)^2\right)
       \|F_0\|_{\mathscr Y,\mathscr F}^2
 \le C'\omega_k^{-4+4\delta}\|F_0\|_{\mathscr Y,\mathscr F}^2 .
\]
The last bound follows by dyadic shell counting with \(M_i=O(\omega_i^\delta)\), \(\delta>0\), which bounds the partial sum by \(C(1+\omega_k^{2\delta})\). Its sum in \(k\) converges precisely because \(\delta<1/4\). The successive columns are orthogonal in Fock space, so these are squared leakage estimates, not an invalid sum of first powers. For fixed earlier \(i\) the Hilbert row \(L_iF_k\) converges to \(L_iF\) by the mass graph and bounded occupation in that mode. Combining the new-row and all old-row estimates, including seed modes, proves the genuinely unmeasured full-mode bound
\[
 \boxed{\quad \sum_i\omega_i\|L_iF\|^2<\infty .\quad}
\]
No creation row at a high mode was simply discarded after appending another mode.

There is a further genuine bound for the number terms in the square identity. The same occupied-column estimate gives
\(\|N_i^{1/2}F\|_{\mathscr Y,\mathscr F}\le C\omega_i^{-2}M_i\|F_0\|_{\mathscr Y,\mathscr F}\) on appended modes. Therefore
\[
 \sum_i\omega_i^{-1}\||A|^{1/2}N_i^{1/2}F\|^2
    +\sum_i\omega_i^{-3}\|A N_i^{1/2}F\|^2<\infty .
\]
The first and second bounds respectively follow from \(\sum\omega^{-5+2\delta}\) and \(\sum\omega^{-7+2\delta}\); the finitely many seed modes are again ordinary. These estimates justify absolute convergence of the residual number-form terms, including the negative \(A^2N_i/\omega_i^3\).

## 4. Membership in the true signed perturbative absolute-form graph

The preceding square estimates can now be identified with the **actual** selfadjoint perturbation \(T\), not just a finite-mode quadratic expression. Work in the genuine spectral representation of \(A\), with mass value \(\alpha\). The constructed vector has globally bounded occupation in each mode and
\[
 \int (1+\alpha^2\log(2+|\alpha|))\|F(\alpha)\|^2<\infty
\]
by §1--2. The exact renormalized signed scalar fibre is the oscillator spectral sum from the previous source proof. Split its modes at \(\omega_i^2> 8|\alpha|\) for its high stable part, also keeping any fixed finite set of lowest modes in the low part. This is only a measurable fibrewise threshold in the analysis of \(T\), not a modification of the source's spectrum.

On those stable high modes the true annihilator for \(\Omega_i(\alpha)=\sqrt{\omega_i^2+4\alpha}\) is
\[
 b_i'=\cosh r_i\,b_i+\sinh r_i\,b_i^\dagger ,
 \qquad r_i=\tfrac14\log(1+4\alpha/\omega_i^2).
\]
The exact comparison \(\cosh r_i\le C\),
\(|\tanh r_i-\alpha/\omega_i^2|\le C\alpha^2/\omega_i^4\)
follows from the scalar Taylor remainder uniformly on this high region. Since \(\Omega_i\asymp\omega_i\),
\[
 \Omega_i\|b_i'F(\alpha)\|^2
 \le C\omega_i\|L_i(\alpha)F(\alpha)\|^2+
        C\alpha^4\omega_i^{-7}\|b_i^\dagger F(\alpha)\|^2 .
\]
Every individual mode occupation is bounded by a fixed finite number on the constructed vector, so the last creation norm is at most a fixed constant times \(\|F(\alpha)\|^2\). The actual mode shell estimate gives
\[
 \sum_{\omega_i^2>8|\alpha|,\ {\rm high}}
       \alpha^4\omega_i^{-7}\le C(1+\alpha^2).
\]
For large \(|\alpha|\), the sum is at most \(C\alpha^4(\sqrt{|\alpha|})^{-4}\); the small-\(\alpha\) case uses the fixed positive lowest frequency. Hence the genuine high dressed positive energy form, integrated over all mass values, is finite by the full square estimate. The actual high renormalized scalar shift satisfies
\(|e_i(\alpha)+\alpha^2/\omega_i^3|\le C|\alpha|^3\omega_i^{-5}\)
there, and its absolute sum is likewise bounded by \(C(1+\alpha^2)\). Thus the true high signed fibre part is in its absolute form graph. This does not require any finite bare \(H_0\) expectation of \(F\).

The low oscillators may be inverted or critical. Retain their actual signed selfadjoint quadratic Schrödinger operators including the counterterm. On the constructed bounded-occupation fibre their individual ordinary Hilbert action has norm bounded by
\[
 C_{\rm occ}(\omega_i+|\alpha|/\omega_i+\alpha^2/\omega_i^3)
                   \|F(\alpha)\|.
\]
This uses only the true oscillator matrix elements on the fixed bounded local occupation span, not stability of their frequencies; pair creation may take that span into larger finite occupation, which the norm estimate includes. For a selfadjoint individual oscillator \(h_{i,\alpha}\), Cauchy's inequality on its spectral measure yields \(\langle F,|h_{i,\alpha}|F\rangle\le\|F\|\|h_{i,\alpha}F\|\). The low set consists of the actual finite \(\omega_i^2\le8|\alpha|\) modes and the fixed lowest additional set. Summing these true low absolute-form bounds costs at most
\[
 C(1+\alpha^2\log(2+|\alpha|))\|F(\alpha)\|^2,
\]
since the \(\omega_i\), \(\omega_i^{-1}\), and \(\omega_i^{-3}\) sums through \(O(\sqrt{|\alpha|})\) grow at most as its fourth power, its square, and its logarithm. This is integrable by the genuine positive fractional mass moment.

The actual fibre low and high operators commute strongly as separate oscillator factors; absolute value of their signed spectral sum is bounded in the joint spectral representation by the sum of their absolute forms. The preceding two finite estimates therefore give, for the direct integral of the **actual** signed operators,
\[
 \boxed{\qquad F\in D(|T|^{1/2})\cap D(S).\qquad}
\]
Moreover the true signed form of \(T\) on such constructed vectors equals the absolutely convergent oscillator-square plus number form in §3. This follows on each mass fibre by the exact oscillator square identity, where the absolute-form membership just established validates the actual signed spectral-sum expectation; integrate the convergent square and residual forms over all mass values. By polarization the identity also holds between any finite linear combinations of these constructed vectors. This identification does not mean every vector of \(D(|T|^{1/2})\) separately belongs to the bare Fock energy form or to each individual oscillator absolute form. Only this constructed dense family and its displayed bounds are used.

## 5. Density, true finite-cutoff recovery, and the common symmetric form

For the particular seed \(F_0=f\otimes\xi\), the tail-update norm difference from the seed tends to zero when the construction starts beyond an increasingly large initial high frequency. Indeed
\[
 \|F-F_0\|_{\mathscr Y,\mathscr F}^2
 \le C\|F_0\|_{\mathscr Y,\mathscr F}^2
        \sum_{\omega_i>R_0}\omega_i^{-4+2\delta}
       \longrightarrow0 .
\]
The multiplicative product can be bounded uniformly for all those starting thresholds. Thus the span of the constructed vectors approximates every such seed in the physical norm. The genuine source-space families are collectively dense by the actual neutral damped-domain theorem, and the finite Fock occupation seeds are dense in the full original Fock space. This proves that the simultaneous graph/form domain \(D(S)\cap D(|T|^{1/2})\) is dense in the entire original background--Fock Hilbert space, not only on a fixed large scalar half-line.

There is also true finite-cutoff recovery of the quadratic form on the constructed dense span. At a cutoff \(R\) append precisely all the modes \(\omega_i\le R\) from the chosen starting threshold (including all degeneracies at a shell). Interpret the still higher spectators as actual vacuum on \(F_R\). The exact finite-cutoff source form uses the genuine homogeneous row of \(F_R\) and the actual perturbative square/number identity of §3; its counterterm is \(c_R\langle AF_R,AF_R\rangle\), not \(A^2F_R\). Each such vector has the required actual background and ordinary finite-occupation cutoff form factors. In particular it belongs to the actual finite-cutoff signed absolute-form domain: fibrewise there are finitely many ordinary oscillator rows with bounded local occupation, the high spectators are vacuum, and their integrated absolute forms are bounded by a cutoff-dependent constant times \(1+\alpha^2\), using the true mass graph. No \(A^2 F_R\) Hilbert row is needed. The finite-cutoff square sums converge to the complete square sum: for each fixed mode, \(L_iF_R\to L_iF\); the total missing/new and later-column contributions are controlled by the two absolutely summable leakage series in §3. The finite number terms converge by the occupied-column estimates and mass graph convergence at each mode; the omitted high spectators are exactly vacuum at each such cutoff. The homogeneous pairing converges by the actual \(S\)-graph convergence. For cross pairings between constructed vectors use polarization, or the same square Cauchy bound and tail estimates for each member; the cutoff sequences can be taken for all \(R\) simultaneously. Thus the limiting symmetric form on this dense span is the true finite-cutoff renormalized source form limit, not an artificial bounded-mass Hamiltonian or a fixed reference Fock squeeze.

On the full dense common domain
\[
 \mathscr X=D(S)\cap D(|T|^{1/2}),
\quad
 \|\Psi\|_{\mathscr X}^2
   =\|\Psi\|^2+\|S\Psi\|^2+\||T|^{1/2}\Psi\|^2 ,
\]
the comparison graph is complete by closedness of \(S\) and \(|T|^{1/2}\). The actual full coupled signed sesquilinear form
\[
 Q_{\rm full}(\Phi,\Psi)=
   \langle\Phi,S\Psi\rangle+
   \langle |T|^{1/2}\Phi,\operatorname{sgn}(T)|T|^{1/2}\Psi\rangle,
 \qquad \Phi,\Psi\in\mathscr X ,
\]
is continuous and symmetric on this dense complete comparison graph. It is the actual renormalized perturbative form plus the genuine original normalized homogeneous row, and agrees with the previous coupled distributional action on their common operator-domain tests/inputs where that action is Hilbert-valued. A real choice of \(A\) and the real source approximants give a real comparison graph and form. The construction allows unbounded mass, a noncommuting homogeneous term, the complete original oscillator spectrum including unstable low modes, and all ultraviolet modes. No scalar multiplier is falsely asserted to preserve the literal mass domain.

There is a useful extension-independence on the constructed dense span, even though the full perturbative spectral operator is selected. Let \(\bar a_0\) be the closure of the original normalized symmetric mass on \(\mathscr D_{\rm joint}\). Each finite recursion member lies in that genuine domain, and the mass-graph convergence in §2 therefore puts \(F\) in \(D(\bar a_0\otimes1)\), not just in the domain of one chosen extension. The same graph argument applies modewise to the occupied and creation columns (their fixed-mode occupations are bounded). Thus all the quantities \(AF\), \(AN_i^{1/2}F\), and \(L_iF\) used in the convergent square and number form are the same for every selfadjoint extension \(A\) of that original closed mass. The fractional spectral-moment proof of §1 is valid for each such extension with the same constants, because its approximants and their Hilbert mass actions are those of the actual original graph. Hence the constructed span lies in the corresponding absolute perturbative form domain for *each* extension, and their signed perturbative form values agree there, by the exact square identity and its convergent sums. Cross pairings agree by polarization. The dense recovered coupled form on this span is consequently fixed by the original common Hilbert weak rows and the specified counterterm, independently of that mass extension ambiguity. This does not assert extension-independent spectra, dynamics, or coincidence of the whole direct-integral form domains.

The result is a **dense genuine simultaneous homogeneous Hilbert graph and full signed renormalized absolute-form domain**, with a common symmetric full form and explicit actual cutoff recovery on a dense span. Because the source is signed, this is not a semibounded Friedrichs-form theorem: completeness in the comparison graph is not claimed to imply closedness in a nonexistent lower-bounded constraint-form norm, nor a uniformly positive ellipticity estimate. We do not establish that \(D(T)\cap D(S)\) is dense, that the form-associated Hilbert operator has dense domain or selfadjoint closure, or that a selected homogeneous spectral extension commutes with the mass squeeze. The unbounded original-lapse congruence and physical zero-spectrum density are also not proved. These are the remaining actual coupled Hilbert/rigging questions, distinct from this unprojected full ultraviolet weak-form construction.


## 6. A complete intrinsic comparison graph independent of the mass selfadjoint-extension choice

The extension-independence can in fact be extended from the constructed span to a genuine complete dense comparison graph, without using the spectral measure of any selected mass extension in its definition. Write \(\mathcal A=\bar a_0\otimes1\) for the closed minimal original symmetric mass on the coupled Hilbert space (the coefficientwise closed action with identity Fock factor). Let
\[
 \mathcal R=1+\mathcal A^*\mathcal A
\]
be its true positive selfadjoint graph operator, so \(D(\mathcal R^{1/2})=D(\mathcal A)\) with graph norm. Neither \(\mathcal A\) itself nor a chosen extension is asserted positive. The extra logarithmic graph term needed below is the genuine closed spectral function of \(\mathcal R\), not a function of a choice of mass selfadjoint extension.

Define \(\mathscr Z\) to be the set of physical coupled vectors \(F\in D(S)\cap D(\mathcal A)\) such that \(\mathcal A F\in D(\log(1+\mathcal R)^{1/2})\), each \(N_i^{1/2}F\in D(\mathcal A)\) with \(F\in D(N_i^{1/2})\), and the following actual squared norm is finite:
\[
 \begin{split}
 \|F\|_{\mathscr Z}^2={}&\|F\|^2+\|SF\|^2+\|\mathcal A F\|^2
       +\|\log(1+\mathcal R)^{1/2}\mathcal A F\|^2\\
 &+\sum_i\omega_i\,\|\mathcal L_iF\|^2
   +\sum_i\omega_i^{-1}\big(\|N_i^{1/2}F\|^2
                              +\|\mathcal A N_i^{1/2}F\|^2\big),
 \qquad \mathcal L_i=b_i+\omega_i^{-2}\mathcal A b_i^\dagger .
 \end{split}
\]
The per-mode rows in this definition are genuine: the number and mass-number domains imply \(b_i F,b_i^\dagger F\) are Hilbert, and
\[
 \|\mathcal A b_i^\dagger F\|^2
       =\|\mathcal A N_i^{1/2}F\|^2+\|\mathcal A F\|^2 .
\]
This identity follows coefficientwise in the occupation basis for that mode, since the same closed background action acts on each coefficient; Fock creation contributes the factor \(n_i+1\). Thus \(\mathcal A b_i^\dagger F\) really exists, with precisely the displayed norm. No commutation of unbounded background operators with each other is involved.

This graph is complete. A Cauchy sequence converges in the physical Hilbert norm, the \(S,\mathcal A\) graphs, and the logarithmic factor graph of its \(\mathcal A\) output because these are closed operators. For each \(i\), the number graph and the graph of \(\mathcal A\) on its number-weighted output pass by closedness in that order. The actual \(\mathcal L_i\) row is continuous in just these individual number and mass graphs by the coefficient identity above and the \(b_i\) norm identity. All weighted row sums are Hilbert direct sums, so their Cauchy limits are exactly the component rows of the physical limit. This proves completeness of \(\mathscr Z\) without assuming closedness properties of a formal sum of indefinite constraints.

It is dense. In addition to the source graph estimates of §1--3, apply the same polynomial approximants to the true minimal mass graph operator on the background alone, \(R_b=1+\bar a_0^*\bar a_0\). The genuine \(R_b^{1/2}\)-spectral tail of \(y=\bar a_0f\) is bounded by
\[
 \|1_{(L,\infty)}(R_b^{1/2}) y\|
 \le\|y-P_N f\|+L^{-1}\|R_b^{1/2}P_N f\|
 \le C(N^{-d}+L^{-1}N^c)\|f\|_{\mathscr Y}.
\]
Thus \(y\) has a positive fractional \(R_b\)-graph moment, and in particular
\(\|\log(1+R_b)^{1/2}y\|\le C\|f\|_{\mathscr Y}\). This logarithmic graph is intrinsic: it uses only the actual minimal closed mass and its graph norm estimates. Its tensor-identity counterpart \(\mathcal R\) satisfies the same coefficientwise estimate. Hence all the constructed finite Fock vectors and their coefficient-norm limits have this logarithmic output norm, by the same summable orthogonal-increment proof and closedness. The ordinary mass-number sums required by \(\mathscr Z\) are finite for those limits by \(\sum\omega^{-5+2\delta}<\infty\); the other graph terms were already proved in §2--3. Therefore the earlier physically dense constructed span belongs to \(\mathscr Z\).

We next prove extension-independent absolute-form control on the **entire** \(\mathscr Z\), no longer restricting to finite occupation per mode. For any selfadjoint mass extension \(A\), suppress its Fock identity notation. For \(y=\mathcal A F=AF\), \(s\ge1\), its genuine mass spectral projector satisfies
\[
 \|E_{|A|>s}y\|^2
 \le2\inf_{h\in D(\mathcal A)}
       \left(\|y-h\|^2+s^{-2}\|\mathcal R^{1/2}h\|^2\right)
 =2\left\langle y,\frac{\mathcal R}{s^2+\mathcal R}y\right\rangle .
\]
The inequality follows because every such \(h\) has the same actual mass action under \(A\) as under \(\mathcal A\), and its high spectral norm is at most \(s^{-1}\|Ah\|\). The exact minimizer of the displayed positive graph functional is \(h=(1+s^{-2}\mathcal R)^{-1}y\in D(\mathcal R)\), by the spectral theorem or completing the square in its positive graph (the positive operator \(\mathcal R\) here is intrinsic). Integrate both sides in \(ds/s\) and use Tonelli for nonnegative spectral integrals. The scalar identity \(\int_1^\infty r/(s^2+r)\,ds/s=\tfrac12\log(1+r)\) gives
\[
 \int \log^+|\alpha|\,\|y(\alpha)\|^2
       \le\|\log(1+\mathcal R)^{1/2}y\|^2 .
\]
As \(y(\alpha)=\alpha F(\alpha)\) in any chosen mass spectral representation, this controls
\(\int(1+\alpha^2\log(2+|\alpha|))\|F(\alpha)\|^2\)
by the intrinsic \(\mathscr Z\) norm, uniformly over all mass extensions.

For each \(F\in\mathscr Z\), the exact stable high-annihilator comparison of §4 holds on its genuine number domains. The previous creation error on the high stable region is now controlled without any bound on individual occupation:
\[
 \alpha^4\omega_i^{-7}\|b_i^\dagger F(\alpha)\|^2
  =\alpha^4\omega_i^{-7}
              \big(\|N_i^{1/2}F(\alpha)\|^2+\|F(\alpha)\|^2\big).
\]
The vacuum part sums to \(C(1+\alpha^2)\|F(\alpha)\|^2\) as before. In the number part, the genuine stable condition \(\omega_i^2>8|\alpha|\) gives
\(\alpha^4\omega_i^{-7}\le C\alpha^2\omega_i^{-3}\).
Its integrated sum is at most a fixed multiple of the intrinsic \(\sum\omega_i^{-1}\|\mathcal A N_i^{1/2}F\|^2\) because the actual lowest mode frequency is strictly positive. The high shifts have the same absolute \(C(1+\alpha^2)\) sum as before. The full intrinsic \(\sum\omega_i\|\mathcal L_iF\|^2\) thus controls the true high dressed energy absolute form for every mass extension.

For the finitely many low oscillators in each mass fibre, one also needs a genuine bound for arbitrary occupation, not the finite-column argument of §4. Let \(h^0_{\alpha,i}\) be the actual scalar quadratic signed oscillator of the normalized source without its scalar counterterm. On its finite Hermite test span the exact ordinary oscillator matrix elements give
\[
 \|h^0_{\alpha,i}\psi\|
       \le C(\omega_i+|\alpha|/\omega_i)\|(N_i+1)\psi\|.
\]
This follows term by term from \(N_i,b_i^2,b_i^{\dagger2}\) and their exact number coefficients. Finite Hermite approximation in the \(N_i\) graph and closedness of the actual signed selfadjoint oscillator extends the estimate to \(D(N_i)\), even for an inverted or zero-frequency low mode. Consequently, in the order of positive closed forms,
\((h^0_{\alpha,i})^2\le C^2(\omega_i+|\alpha|/\omega_i)^2(N_i+1)^2\).
The operator-monotone square root (positive resolvent form order) gives the actual absolute-form inequality
\[
 |h^0_{\alpha,i}|
       \le C(\omega_i+|\alpha|/\omega_i)(N_i+1).
\]
Adding the actual scalar counterterm changes its absolute form by at most \(\alpha^2/\omega_i^3\) times identity, by scalar spectral calculus. This argument is valid for arbitrary states in the number form, not just direct finite rows and not an inequality that incorrectly asserts \(|P-Q|\le P+Q\) for unrelated noncommuting positive operators.

For the true low set \(\omega_i^2\le8|\alpha|\) plus the fixed finite lowest modes, its number coefficient \(\omega_i+|\alpha|/\omega_i\) is bounded by \(C(1+|\alpha|)/\omega_i\). Its integrated number contribution is thus controlled by the intrinsic \(\sum\omega_i^{-1}(\|N_i^{1/2}F\|^2+\|\mathcal A N_i^{1/2}F\|^2)\), using \(1+|\alpha|\le C(1+\alpha^2)\). The sum of its constant terms (including the actual scalar counterterm) is bounded by \(C(1+\alpha^2\log(2+|\alpha|))\) as in §4. The genuine spectral absolute-form bound for the signed commuting fibre sum now proves
\[
 \||T(A)|^{1/2}F\|\le C\|F\|_{\mathscr Z}
                    \qquad(F\in\mathscr Z)
\]
for every actual mass selfadjoint extension \(A\) used to build the exact perturbation \(T(A)\). The proof constants are independent of that choice. It uses no artificial stable low approximation and no \(\mathcal A^2 F\) domain.

Finally the exact square identity of §3 on each actual mass fibre and these absolute-form estimates give, on the whole \(\mathscr Z\), the same signed renormalized form
\[
 \begin{split}
 Q_{\rm can}(\Phi,\Psi)={}&\langle\Phi,S\Psi\rangle
       +\sum_i\omega_i\langle\mathcal L_i\Phi,\mathcal L_i\Psi\rangle\\
 &+2\sum_i\omega_i^{-1}\langle N_i^{1/2}\Phi,
                                  \mathcal A N_i^{1/2}\Psi\rangle
       -\sum_i\omega_i^{-3}\langle\mathcal A N_i^{1/2}\Phi,
                                   \mathcal A N_i^{1/2}\Psi\rangle .
 \end{split}
\]
All the sums are absolutely convergent by the defining graph and Cauchy's inequality; the last sum uses \(\omega_{\min}>0\). Fibrewise it is exactly the actual normalized signed perturbative absolute-form pairing plus the same homogeneous Hilbert row. One may verify the quadratic identity first on the actual number-form domain by approximation in each fixed mode's number graph and its absolute form inequality, then use the finite total absolute-form and the displayed convergent residual sums; cross pairings follow by polarization. Because every occurrence of the mass in this expression is an actual closed minimal mass action, the form is independent of any mass selfadjoint extension choice. It is continuous and real symmetric on the complete dense original comparison graph \(\mathscr Z\), with the preceding actual cutoff recovery on its constructed dense physical span. We do not claim that span is dense in the full \(\mathscr Z\) topology, nor infer strong-resolvent convergence for the full coupled Hilbert constraint.

Thus there is a canonical extension-independent **complete comparison graph** for the full signed weak form on arbitrary vectors of that graph, not merely agreement of finite test matrix elements. This still does not identify the domain of a Hilbert-valued operator associated with the indefinite form, or imply selfadjointness of such an operator; no semibounded representation theorem is invoked.
