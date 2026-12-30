[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Open triaxial two-ended Kasner basin of the full K-quantized Bianchi-II overlap dynamics

The paired bianchi-ii-overlap-global-kasner-scattering.md proves actual two-sided Kasner asymptotics for the symmetric LRS full quantum-wall overlap family of the original K-quantized Bianchi-II effective Hamiltonian (Wilson-Ewing, arXiv:1711.10943 Eqs.36,41). The present result removes the exact LRS and reflection restrictions from the **existence of scattering**: there is an open neighborhood of actual full non-LRS constrained initial data near those symmetric solutions, with genuine asymptotic Kasner ends and continuous scattering data, including neighborhoods of the local three-directional-turning-point overlap. We also derive exact physical impulse relations for these full two-ended histories. They are not a separated Kasner map approximation. Equality of the individual spatial exponents in the exactly reflection-symmetric LRS family is not claimed in generic perturbed data.

## 1. True general diagonal K-model and exact physical charge evolution

Use the original canonical equations already derived from the proper-time lapse Hamiltonian, now with b1,b2,b3 independent and no rotational symmetry assumption. In dimensionless proper time z=t/(γλ), set S(b)=Σ_{i<j}\sin b_i\sin b_j, D_i=∂S/∂b_i, h_i=(ΣD_j−2D_i)/2, Θ=Σ h_i=(ΣD_j)/2. The dimensionless scalar and curvature terms are M_s=\kappaγ²λ²P_\phi²/(2v²)>0, L=\gamma²\lambda² a_1^4/(4v²)>0, and the true physical Hamiltonian constraint is S=M_s+L. On this shell the original evolution is
\[
 (\ln a_i)'=h_i,\qquad v'=v\Theta,\qquad
 b_i'=-S+\tfrac12\sum_j(b_j-b_i)D_j+2s_i L,\quad
 s=(-1,+1,+1).
\]
All actual finite-time solutions with positive triads and P_\phi\ne0 continue through finite proper time, as in the earlier construction: \ln p_i derivatives bounded, constraint gives L≤3 and M_s≤3, and phase derivative growth at most affine in b differences on finite intervals.

In the small-phase future branch define the actual **volume weighted phase momenta** K_i=v b_i (proportional to the original directional K_i p_i momenta, with polymer length included) and physical wall weight Q=v²L=(γ²λ²/4)a_1^4. Their exact equations are
\[
 K_i'=v\mathcal Q(b)+2s_i vL,\qquad
 \mathcal Q(b)=-S+\tfrac12\sum_j b_j D_j,\qquad
 Q'=4h_1 Q.
\]
The common term's quadratic part cancels identically since S_2 is homogeneous of degree two; the original trigonometric S has only even total degrees near zero. Thus |\mathcal Q(b)|≤C|b|^4 on a fixed small-phase neighborhood. Unlike a generic assumed effective recollapse model, this is checked directly in the actual Hamiltonian. Moreover the true h_i=b_i+O(|b|³) with uniform errors. These give
\[
 v'=\sum K_i+O(v^{-2}),\qquad
 h_i=K_i/v+O(v^{-3}),\qquad
 K_i'=O(v^{-3})+2s_i Q/v
\]
uniformly whenever K_i stay in a fixed bounded set and v large.

## 2. Proven open low-curvature future basin

Let K^* be any limiting triple of one of the established symmetric Bianchi-II orbits (past reflected or future) in the small-phase expansion branch. It has K_1^*<0, Σ K_i^*=\mathcal S^*>0, with K_2^*,K_3^*>0 in that LRS family. Choose a closed small ball of K values around K^* on which
\[
 K_1\le-\eta,\quad \sum_i K_i\ge\eta,\quad |K_i|\le B
\]
for fixed η>0,B<∞; also choose a strictly smaller concentric ball. Take sufficiently large v_0>0 and sufficiently small Q_0>0 as the entrance conditions, with K in the inner ball. These conditions are genuine open inequalities on the original constrained phase-space states. The exact error estimates give, as long as K remains in the outer ball,
\[
 v'_-\le v'\le v'_+,\qquad h_1\le-\eta/(2v)
\]
with constants v'_->0, v'_+ finite, after increasing the common lower bound on v_0. Thus v increases and remains large on this interval. Since Q'=4h_1Q, integration in v yields
\[
 Q(v)\le Q_0(v/v_0)^{-\beta},\qquad \beta=2\eta/v'_+>0.
\]
Use the exact phase momenta equation to bound the total drift up to any such time:
\[
 |K_i-K_i(z_0)|\le
 C\int_{z_0}^z v^{-3}ds+2\int_{z_0}^z Q/v\,ds
 \le \frac{C}{2v'_-\ v_0²}+\frac{2Q_0}{v'_-\beta}.
\]
Choose the physical entrance thresholds so this bound is less than the distance of the inner ball to the outer boundary. A standard first-exit argument now closes the bootstrap for **all** future times; no future low-curvature trajectory is assumed. It is an actual open basin in the full non-LRS constrained phase space. In particular the exact wall term remains nonzero, but Q/v is globally integrable and truly decays on these orbits. The result gives a transparent criterion: sufficiently far into an expanding Kasner-like sector with strictly negative wall-direction momentum, small actual integrated curvature impulse and small holonomy corrections.

Both K_i derivatives are absolutely integrable, hence K_i→K_i^∞ in the ball, with error O(v^{-2}+v^{-\beta}) from the same estimates performed over the tail. Let \mathcal S=\sum K_i^\infty>0. Then v'= \mathcal S+O(v^{-2}+v^{-\beta}), so v/z→\mathcal S, and more precisely v=\mathcal S z plus a term O(z^{1-\beta'}) for some β'>0 after harmlessly reducing the exponent (also covering logarithmic borderline). Each actual directional rate h_i=(K_i^\infty/\mathcal S)z^{-1}+O(z^{-1-\beta''}) with β''>0. Integration gives
\[
 a_i(t)=A_i^+\,t^{k_i^+}[1+o(1)],\qquad
 k_i^+=K_i^\infty/\mathcal S,\quad \sum k_i^+=1,\quad k_1^+<0 .
\]
The scalar is \phi(t)=k_\phi^+\log t+\phi_++o(1), where k_\phi^+=γλ P_\phi/\mathcal S in dimensionless proper-time convention (since dφ/dz=γλ P_\phi/v; changing units of t only shifts the additive constant). Multiplying the original Hamiltonian constraint by v² and taking the proven limit,
\[
 \sum_{i<j}K_i^\infty K_j^\infty=\kappa\gamma²\lambda²P_\phi²/2,\qquad
 \sum_i(k_i^+)²=1-\kappa(k_\phi^+)².
\]
Thus the genuine physical expansion exponents satisfy the classical massless Kasner relation, not an imposed fitting condition. By the uniform small-tail estimates in a smaller entrance neighborhood, the limiting K_i^\infty depend continuously on those actual initial data: truncate the convergent impulse integrals at any large time, use finite-time continuous dependence, and use the uniform tail bound. The resulting exponents and logarithmic scalar rates are continuous as well.

## 3. Open two-ended scattering near the actual symmetric overlap

The earlier global LRS result at every w∈(0,1/2] and some interval above 1/2 supplies a genuine base solution with both time ends: the actual K_i→K_i^*, v→∞, Q∝a_1^4→0, where k_1<0. Hence choose a common sufficiently large dimensionless time Z so that the base solution at z=Z is strictly inside all entrance conditions for the future basin just proved. At past time z=−Z use the exact reversal transformation valid for the general full diagonal equations:
\[
 \widetilde b_i(\zeta)=\pi-b_i(-\zeta),\quad
 \widetilde a_i(\zeta)=a_i(-\zeta),\quad
 \widetilde L(\zeta)=L(-\zeta).
\]
S invariant, D and directional rates reverse, and phase differences reverse. Thus the transformed variables obey the same exact original Hamiltonian constrained equations; choose the scalar sign/clock reflection consistently. Near an incoming small-curvature branch the physically small phases are indeed π−b_i, not b_i near π. The reflected base solution enters the same true future basin at time Z. Smooth finite-interval dependence of the original constrained Hamiltonian on initial values then implies an **open neighborhood of the physical initial data at z=0**, including non-LRS phase/shape data, such that both the evolved solution at Z and its reflected solution at Z satisfy their respective strict basin entrance conditions. One can smoothly solve the original constraint for the nonzero P_\phi in this neighborhood, or stay in its smooth fixed-P_\phi constraint surface. Both choices give a genuinely open constrained neighborhood in the corresponding physical sector.

The result is the actual two-ended scattering data for all such neighboring solutions:
\[
 a_i(t)=A_i^-|t|^{k_i^-}[1+o(1)]\ (t\to-\infty),\qquad
 a_i(t)=A_i^+t^{k_i^+}[1+o(1)]\ (t\to+\infty),
\]
with negative axis-1 Kasner exponent in both ends and generalized massless Kasner relations. Define K_i^+ using future limit of v b_i and K_i^- from past limit of v(\pi-b_i). Both sums \mathcal S^\pm>0, exponents k_i^\pm=K_i^\pm/\mathcal S^\pm. The continuous dependence result from each basin and finite-time flow proves continuous outgoing/incoming scattering data on this neighborhood. If the symmetric base w is chosen in the open three-turning-point interval above 1/2, the earlier local simple-root stability also holds after shrinking the neighborhood: an open full non-LRS family has both the actual local overlapping directional bifurcation and these global Kasner endpoints. We have not assumed that generic nearby phase data preserve the exact time-reflection of the LRS orbit.

## 4. True integrated wall scattering and transverse relational invariant

From the original exact momenta equation, not its small-phase limit, one gets
\[
 [v(b_1-b_2)]'=-4vL,\quad
 [v(b_1-b_3)]'=-4vL,\quad
 [v(b_2-b_3)]'=0 .
\]
The integral \mathcal J=\int_{-\infty}^\infty vL\,dz converges: both tails were proved integrable in their actual past/future basins, and the middle interval is smooth. It is strictly positive (the wall term remains positive). The past reflected phase convention is essential for the observed scattering identities:
\[
 (K_1^+-K_2^+)+(K_1^--K_2^-)=-4\mathcal J<0,\quad
 (K_1^+-K_3^+)+(K_1^--K_3^-)=-4\mathcal J,\quad
 (K_2^+-K_3^+)+(K_2^--K_3^-)=0 .
\]
These are exact physical integrated wall impulses from the actual full Hamiltonian, including curvature/quantum interference in the middle, not the separated BKL reflection coefficient. The transverse relational exponent ratio in particular obeys
\[
 \frac{k_2^+-k_3^+}{k_\phi^+}
   =\frac{k_2^--k_3^-}{k_\phi^-}
   =\frac{v(b_2-b_3)}{\gamma\lambda P_\phi},
\]
where k_\phi^-=−γλ P_\phi/\mathcal S^- because φ is globally monotone in t but \log|t| decreases toward the bounce from negative t. This is an actual relational scattering invariant for triaxial solutions; it does not imply equality of the outgoing and incoming exponent triples. The nonzero wall impulse also shows why applying only the isolated Bianchi-I momentum translation would miss a mandatory directional effect in this neighborhood. The remaining nontrivial wall impulse \mathcal J depends on the trajectory; an explicit closed form for it or the full general Bianchi-II scattering map is not asserted here.

## Verification boundary

BianchiIITriaxialKasnerBasin.lean checks finite exact algebra for actual leading directional rates, Euler quadratic term cancellation, wall and transverse momenta conservation identities, past orientation and impulse sums, the relational clock ratio cross-multiplication and generalized Kasner square relation. The global open-basin bootstrap, two-ended continuous dynamics and physical integrated impulse proofs are the analytic argument, not claimed kernel-checked. No parameter sweep, no source correction or full Bianchi IX/quantum constraint theorem.