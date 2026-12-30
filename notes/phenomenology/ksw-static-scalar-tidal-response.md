[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Static minimal-scalar response and logarithmic running of the actual KSW effective vacuum geometry

## Scope and actual exterior

Consider the original improved-dynamics vacuum solution of Kelly, Santacruz and Wilson-Ewing [arXiv:2006.09302](https://arxiv.org/abs/2006.09302), Eq.4.16–17, which has exact lapse-one PG line element with F(r)=1−R_S/r+γ²Δ R_S²/r⁴ and shift N satisfying F+N²=1. Use physical areal radius r and positive geometrized mass M=R_S/2=G M_adm. In the strict nondegenerate outer exterior F>0, a shift of the stationary time coordinate removes the PG cross term and gives exact static form ds²=−F dT²+F^{-1} dr²+r²dΩ² with the same Killing field and normalization. This exterior is within the actual KSW vacuum domain in their model; no extra continuation through its inner region is used. We compute the **minimally coupled test scalar** static tidal multipoles (not gravitational Love numbers, whose equation may require knowledge of the full covariant quantum corrections). The dipole has a strictly nonzero scalar response with exact sign for every nondegenerate allowed black-hole polymer correction. The quadrupole has an exact induced logarithmic running of its far response, and higher multipoles have a closed leading-small-polymer running coefficient.

Set z=r/M−1 and α=4γ²Δ/M². Then the true dimensionless static radial factor p(z)=r² F/M² equals
\[
 p=z²-1+\frac{\alpha}{(z+1)^2}.
\]
The strictly nondegenerate range is 0<α<27/16, where the outer root z_H∈(1/2,1) and p>0 for z>z_H, p'(z_H)>0. Indeed the equivalent polynomial (z+1)^4−2(z+1)^3+α=0 has its positive double-root threshold at r/M=3/2. This is the source's outer horizon branch. The scalar equation \Box\Phi=0, separated with time-independence and spherical harmonic degree l, is exactly
\[
 (p R_l')'-l(l+1)R_l=0 .
\]
It is the actual static scalar equation because the inverse radial metric and determinant give r²F and the spherical Laplacian; the static time transformation does not affect a time-independent field. The physical outer-horizon boundary is the regular Frobenius branch. At z=z_H a simple zero of p yields one analytic branch R_l and one logarithmically singular branch; choose R_l(z_H)=1, R'_l(z_H)=l(l+1)/p'(z_H), then normalize its growing far-field coefficient to the specified source. The constancy of the monopole regular mode gives zero scalar monopole response. All multipoles with l≥1 have a nontrivial increasing positive regular solution: (pR')'=l(l+1)R>0 implies pR'>0 for z>z_H until a hypothetical first zero, impossible from R_H=1. The asymptotic regular singular expansion has exponents l and −l−1. Positivity/increase excludes a purely decaying solution, so the growing normalization is well-defined. The source metric's interior or unknown source material is not being used to select the regular external response.

## 2. Exact nonperturbative scalar dipole sign and leading value

Choose l=1 and normalize the growing source to coefficient one in z. The classical Legendre solution is P_1=z. At large z, the exact Frobenius expansion has the structure
\[
 R_1(z)=z+B_1(\alpha)z^{-2}+O_\alpha(z^{-3}).
\]
There is no forced logarithm at exponent −2: the correction α/(z+1)² to p changes the classical recurrence only four inverse powers below the leading exponent, while the dipole's exponent gap is three. Thus the coefficients above the resonance equal the classical P_1, and there is a pure decaying homogeneous branch z^{-2}(1+...). The coefficient B_1 in this actual areal-radius expansion is a definite scalar response once the source coefficient is fixed. The induced response is not confused with a horizon normalization effect.

There is an exact weighted Wronskian identity entirely at finite α:
\[
 W(z)=p(z)[zR_1'(z)-R_1(z)],\qquad
 W'=R_1(z)[2z-p'(z)]=\frac{2\alpha}{(z+1)^3}R_1(z)>0 .
\]
Here regularity at the actual, α-dependent horizon gives W(z_H)=0, and the far expansion gives \lim_{z→∞}W=−3B_1. The integrand is strictly positive and integrable because R_1~z. Hence in the entire nonextremal black-hole domain:
\[
 B_1(\alpha)=-\frac{2\alpha}{3}
         \int_{z_H}^\infty \frac{R_1(z)}{(z+1)^3} dz<0 .
\]
This proves a true nonzero physical test-scalar dipole response without any power expansion in α (not just a numerical sample). From W>0 we obtain (R_1/z)'=W/(p z²)>0 and R_1/z→1, so 0<R_1<z throughout the strict exterior. In particular this gives the explicit magnitude bound
\[
 0<-B_1(\alpha)<\frac{2\alpha}{3}
 \left[\frac1{z_H+1}-\frac1{2(z_H+1)^2}\right].
\]
As α→0+, z_H→1 and R_1(z)→z on every fixed z>1. For a rigorous parameter continuity statement, the regular Frobenius solution in z−z_H has analytic coefficients in α for a neighborhood of α=0 (simple horizon); extend to fixed finite matching z by ODE uniqueness. At infinity the two Frobenius branches with the above vanishing resonance obstruction may also be chosen analytically there (fix the unforced decaying coefficient of the source basis to zero). Matching at a fixed large radius proves continuity of the actual growing normalization, which is nonzero at α=0. Combined with R_1<z, dominated convergence in the exact Wronskian integral gives
\[
 B_1(\alpha)/\alpha\to-\frac23\int_1^\infty
                       \frac{z}{(z+1)^3}dz=-\frac14.
\]
The leading scalar response beyond the normalized external dipole is therefore −α/(4z²). If the coefficient of physical r is normalized to one rather than z, multiply R_1 by M; the physical r^{-2} multipole coefficient is M³ B_1∼−γ²Δ M in the source's geometric units. We define response by this signed field coefficient itself, independent of differing conventional Love-number signs.

## 3. Exact quadrupole logarithm, and why a single finite Love coefficient is not the whole response

Normalize l=2 to classical growing coefficient 3/2 in z (P_2=(3z²−1)/2). The classical operator L0=( (z²−1)R')'−6R has indicial roots 2 and −3. Applied to a monomial z^n it gives [n(n+1)−6]z^n−n(n−1)z^{n−2}. The true correction first affects the growing P_2 at order z^{-2}, since
\[
 (p_1 P_2')'=3\frac{1-z}{(z+1)^3}
       =-3z^{-2}+12z^{-3}+O(z^{-4}),\qquad p_1=(z+1)^{-2}.
\]
Thus through the first resonant orders the true normalized exterior solution has
\[
 R_2(z)=P_2(z)+C_{-2}z^{-2}
        +[C_{\log}\log z+C_{-3}]z^{-3}
        +O_\alpha(z^{-4}\log z).
\]
At order z^{-2}, the full equation is −4C_{-2}−3α=0. At order z^{-3}, the homogeneous indicial factor vanishes while L0(C_{\log}z^{-3}\log z) has leading −5C_{\log}z^{-3}; hence −5C_{\log}+12α=0. Contributions from reapplying the α perturbation to the already corrected z^{-2} term start at order z^{-6}, beyond this resonance. These are exact Frobenius coefficients at every fixed allowed α; they are not only first-order Taylor estimates:
\[
 C_{-2}=-3\alpha/4,\qquad C_{\log}=12\alpha/5.
\]
A true horizon-regular normalized quadrupole source therefore has a universal nonzero logarithmic induced tail for every α>0. The horizon selection fixes the homogeneous finite coefficient C_{-3} in this chosen log convention, but rewriting log z as log(z/z_ref) shifts it by C_{\log}\log z_ref. Thus a finite scalar quadrupole response requires specifying a subtraction/reference scale, whereas the logarithmic running coefficient is unambiguous. If the source coefficient of physical r² is one, multiply by 2M²/3; the physical r^{-3}\log(r/M) coefficient is (8/5)α M^5= (32/5)γ²Δ M³. Areal r=M(z+1) ensures the same leading logarithmic coefficient under this coordinate conversion. We do not assert that the ordinary gravitational electric/magnetic quadrupolar Love numbers have these test-scalar values.

## 4. General fixed-l first-order logarithmic coefficient

For any fixed l≥2, use classical P_l and Q_l of the Legendre equation and the actual normalized solution differentiable in α at zero. Parameter dependence up to the regular horizon and fixed-radius solution follows as above; the two infinity Frobenius basis series, including possible logarithm at the integer exponent gap, can be normalized analytically in α. In particular the regular source derivative obeys
\[
 L_0 R_l^{(1)}=S_l=-(p_1 P_l')',\qquad
 (z²-1)(P_l Q_l'-P_l'Q_l)=-1 .
\]
Variation of constants gives coefficient of Q_l in the derivative equal to −∫_1^z P_l(s)S_l(s)ds, up to the boundary homogeneous Q_l piece; analyticity in z−z_H removes a horizon log at first order, so the lower limit 1 is correct for the regular branch. A constant in this coefficient contributes only to the finite decaying solution and does not affect the running. The coefficient of P_l is the convergent integral of \(Q_l S_l\) chosen to fix the growing normalization. Since Q_l~q_l z^{-l-1} and S_l=O(z^{l-4}) (possibly faster cancellation), the latter tail integrates a pure power series starting at z^-5 and generates no log at infinity. The logarithm in the Q_l coefficient is controlled by the residue of P_l S_l:
\[
 P_l S_l= -[P_l p_1 P_l']'+p_1(P_l')² .
\]
The derivative of a rational function has zero simple-pole residue. The nonderivative rational function has only the finite pole at z=−1; its simple-pole coefficient is 2P_l'(-1)P_l''(-1). Exact endpoint Legendre derivatives, from Rodrigues's formula, are
\[
 P_l'(-1)=(-1)^{l+1}l(l+1)/2,\qquad
 P_l''(-1)=(-1)^l(l-1)l(l+1)(l+2)/8 .
\]
Thus the primitive log coefficient is −l²(l+1)²(l−1)(l+2)/8 for every l≥2. The negative integral in the actual Q_l coefficient reverses that sign. With q_l=2^l(l!)²/(2l+1)! as the leading asymptotic of Q_l, the first-order actual far response is
\[
 \alpha\frac{q_l\,l²(l+1)²(l-1)(l+2)}8\,z^{-l-1}\log z .
\]
For l=2 this is 12α/5, reproducing the independent exact recursion. For l=1 the residue vanishes, consistent with the finite dipole result. The formula is a fixed-l linear response in α for general l, not a claim of uniform large l asymptotics or absence of additional higher-order logs at high multipoles. Its physical normalized r^l unit-source coefficient follows by multiplying by M^l/p_l with p_l=(2l)!/[2^l(l!)²] and converting the leading log tail z^{-l-1} to r^{-l-1}; in particular the scale dependence is not an arbitrary finite choice of asymptotic basis.

## Verification boundary

KSWStaticScalarTidalResponse.lean certifies exact finite rational Wronskian differentiation, far dipole extraction polynomial, small-α coefficient arithmetic, indicial polynomial factorization, quadrupole resonance and general residue signs. The actual effective metric scalar equation, horizon and infinity Frobenius control, exact positive Wronskian integral, dominated parameter limit and general fixed-l Legendre variation are analytic derivations. No full-build, no paper correction or full gravitational Love-number claim.