[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Physical shape fluctuations after genuine Gauss projection

This is an analytic finite-to-large-spin argument, not a claim that its
analysis has all been kernel-checked. It specifies ordered (possibly
complex) moments and gives actual single-observable Born distributions.
Use a fixed strictly positive closed noncollinear configuration of L
legs, doubled spins k m_i, unit normals n_i (m_i positive integers),
even kΣm_i, and normalized actual SU(2) Haar state. Put f_i=m_i n_i/2.
A fixed polynomial F in ordered Cartesian J_i/k is assumed *invariant*
under simultaneous rotations and Hermitian (or complex linear combinations
when computing ordered mixed moments). F(f) is its commutative classical
symbol. Write t_i=∇_{f_i} F(f), ordinary real gradient for Hermitian F.
Its infinitesimal rotation identity implies Σ_i m_i n_i×t_i=0.
Different orderings with the same symbol have the same leading fluctuation.
An unprojected product gives a different answer.

Define on real covector lists
 K(t,u)=Σ_i (m_i/4)[ t_i·u_i−(t_i·n_i)(u_i·n_i)
                            +i(t_i×u_i)·n_i ],
 G=Σ_i(m_i/4)(I−n_i n_iᵀ), b(t)=Σ_i (m_i/4)(I−n_i n_iᵀ)t_i.
G is positive definite by noncollinearity. Then the ordered centered
variables √k [F(J/k)−F(f)] have limiting Gaussian/Wick moments with

 C(t,u) = K(t,u) − b(t)ᵀ G^{-1} b(u).

In particular a single physical D_ij=J_i·J_j has a *measured* real
limit law (D_ij−k² f_i·f_j)/k^{3/2} ⇒ N(0,C(t,t)), t_i=f_j,t_j=f_i.
Zero variance means a point mass on this scale. The analogous exponent
for the signed grasp J_i·(J_j×J_l) is 5/2, not 3/2. The imaginary part
is preserved; do NOT read ordered moments as a joint classical law of
noncommuting shape operators.

## Proof of the generating limit (including the projected insertion)

Let Y(t)=Σ_i t_i·(J_i−k f_i)/√k. For *noninvariant* intermediate Y use
the linear functional Ω(B)=⟨ψ| B P |ψ⟩ / Z; do not mistake this for the
physical state on arbitrary operators. For actual invariant polynomials B,
P commutes with B and Ω(B)=⟨Pψ|B|Pψ⟩/Z exactly. To control ordered
moments to any fixed order consider Ω(∏_{p=1}^r exp(i s_p Y(t_p))).
The numerator is precisely the single Haar integral over
 ∏_i ⟨z_i|(∏_p exp(i s_p t_{pi}·σ/(2√k))) (aI+i b·σ)|z_i⟩^{km_i},
times the c-number phase exp(−i√k Σ_p s_p Σ_i t_{pi}·f_i).
All products over p have the indicated order. The expansion
σ(t)σ(u)=t·u I+iσ(t×u) gives K above from the centered one-spin
two-point function; cumulants of order ≥3 on each fixed spinor are bounded.
For b=x/√k insert g=exp(i x·σ/√k)+O(k^{-3/2}) at fixed x. Closure
kills its linear term. For c_x the repeated covector (2x,...,2x) the
finite log, after removing linear terms, tends to

 −(1/2)Σ_p s_p²K(t_p,t_p)−Σ_{p<q}s_ps_q K(t_p,t_q)
 −Σ_p s_p K(t_p,c_x)−(1/2)K(c_x,c_x).

There is no term with Haar to the left of t: the order in Ω is B P!
For invariant gradients, K(t,c_x)=2b(t)·x is real by the infinitesimal
rotation identity. For intermediate noninvariant covectors it is
complex, which is harmless for coefficient bounds. K(c_x,c_x)=4xᵀGx.
Dividing the Gaussian x-integral by its source-free value adds
+(1/2)(Σ_p s_p b(t_p))ᵀG^{-1}(Σ_q s_q b(t_q)) in the invariant case.
This yields the stated ordered K→C replacement.

For rigor differentiate *after* establishing locally uniform holomorphic
convergence in the finitely many complex s_p. On the north hemisphere
|b|≤1/2 the uninserted single-spin factor u=a+i b·n obeys |u|≥√3/2.
Log of the inserted/uninserted ratio there is
 (i/2√k)Σ_p s_p ⟨σ(t_{pi})g⟩/u + O(1/k)
uniformly on fixed bounded polydiscs; the quotient of the one-inserted
factor differs from t_{pi}·n_i by O(|b|). After removing the common
linear phase the entire absolute-value enhancement is bounded by
exp(C+C√k|b|). The unperturbed product is ≤exp(−2k bᵀG b); consequently
rescaling gives an integrable Gaussian times exp(C|x|). On |b|≥1/2,
the perturbed squared modulus is ≤|u|²+C/√k ≤ exp(−|b|²+(b·n_i)²+C/√k).
The whole tail, including the centering factor and chart Jacobian, is
O(exp(−ck+O(√k))). Center −I is handled by the same parity argument as
for the norm. Dominated convergence locally uniformly (or the Cauchy
integral formula on a compact polytorus) proves convergence of *all*
fixed mixed ordered derivatives. Consequently Ω is bounded on every
fixed word in the centered coordinates (taking arbitrary real test
covectors along the individual axes), despite not being positive there.

Now expand each finite ordered monomial F about kf; constants commute.
√k[F(J/k)−F(f)] equals Y(∇F) plus finitely many fixed ordered words in
the centered coordinates, each with a factor k^{-1/2} or smaller. The
bounded word moments justify dropping these terms inside every fixed
product, including when gradients vanish. The full product of invariant
F's is itself invariant, so its Ω equals the true projected expectation.
Reading derivatives gives Wick's rule with the displayed ordered C.
For one Hermitian F the Gaussian moments determine the measure, including
variance zero (tightness follows already from the bounded second moment).

## Rank, uncertainty, and a concrete tetrahedron

At leg i choose an oriented orthonormal tangent pair e_i,v_i with
e_i×v_i=n_i. The complex number
 ℓ_i(t)=√(m_i)/2[e_i·t_i+i v_i·t_i]
gives K(t,u)=⟨ℓ(t),ℓ(u)⟩ in C^L. Let E consist of the three columns
ℓ(all legs along Cartesian axis a). By closure E†E=G is real and
invertible. For invariant t, E†ℓ(t)=b(t) is real. Thus C is *exactly*
the Gram matrix of (I−E G^{-1} E†)ℓ(t), in complex dimension L−3.
Repeated directions, if represented as independent positively weighted
macroscopic legs, count as distinct legs for this fluctuation statement.
This gives rank at most L−3 for the entire matrix of limiting ordered
shape covariances. At a four-face noncollinear node any two real invariant
shape observables therefore satisfy
 Var(A)Var(B)−Cov_sym(A,B)² = [Im C(A,B)]².
This is leading Schrödinger–Robertson saturation in a projected coherent
state, not exact finite-spin saturation. Nor does it say that every
projected state (e.g. mixed or different entangled tetrahedra) is coherent.

For four m_i=1 regular tetrahedral normals (pair dot −1/3), G=2I/3.
The raw pair D01 and D02 have classical centers −k²/12. For D01,
b=(n0+n1)/6, K(t,t)=1/9 and bᵀG^{-1}b=1/18, leaving C=1/18.
The other pairs have the same variance. Opposite paired angles are
equal on the singlet sector; the three gradients from any one face
sum to zero in the reduced space. Thus the symmetric adjacent covariance
is −1/36. The ordered imaginary part is
 (n0·(n1×n2))/16=±1/(12√3).
Compare (1/18)²−(1/36)²=1/432: precisely the squared imaginary part.
In physical cosine units (D/[j(j+1)] with j=k/2) the marginal fluctuation
√k(cos θ+1/3) has variance 8/9; for the angle itself about arccos(−1/3)
the delta method gives variance 1 in radians². This concerns one common
large-spin ray, not fixed microscopic faces, a full spacetime metric, or
an interacting LQG Hamiltonian.

These finite-to-limit analytic results may be compared with established
coherent-intertwiner literature; no novelty or paper refutation is claimed.
