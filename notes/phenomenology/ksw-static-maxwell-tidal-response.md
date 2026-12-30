[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Physical static electric and magnetic tidal response of the KSW vacuum exterior

The actual Kelly–Santacruz–Wilson-Ewing metric arXiv:2006.09302 Eq.4.16–17 has exterior static form F=1−2M/r+4γ²ΔM²/r⁴, with r the physical areal radius and M the geometrized ADM mass. As in the companion static scalar packet, strict nondegenerate black holes have α=4γ²Δ/M²∈(0,27/16) and x=r/M>x_H∈(3/2,2); F(x)=1−2/x+α/x⁴>0. Here use actual source-free minimal Maxwell theory on that exterior, a distinct physical spin-one gauge field with electric/magnetic duality. We establish strictly nonzero mutually related dipole responses and exact quadrupole logarithmic tails. These are physical test-Maxwell observables, not inferred spin-two gravitational Love numbers or a claim of quantizing Maxwell on the full LQG state.

## 1. Actual axial and polar gauge-invariant multipoles

Let Y_lm be the unit-sphere scalar harmonics, l≥1, and X_A=\epsilon_A{}^B D_B Y_lm the coexact angular one-form. In static gauge the magnetostatic sector A_A=\mathcal A_l(x)X_A (no radial or time component) gives field strength with radial-angular derivative and angular curl. Direct substitution in ∂_μ(√−g F^{μν})=0 using the physical exterior metric and the angular eigenvalue λ_l=l(l+1) yields
\[
 (F\mathcal A_l')'-\lambda_l \mathcal A_l/x²=0 .
\]
Equivalently the positive static functional is proportional to ∫(F|\mathcal A'|²+λ_l|\mathcal A|²/x²)dx. The regular outer-horizon branch has finite \mathcal A_l, with \mathcal A_l'=\lambda_l\mathcal A_l/(x_H²F'_H) at the simple horizon; the second log branch has singular physical field and derivative energy. Taking \mathcal A_l(x_H)>0 gives an increasing positive solution by integration of the actual equation. Its far Frobenius exponents l+1 and −l ensure a nonzero growing normalization; positive increasing cannot be purely decaying. This is a gauge-invariant magnetic multipole for l≥1.

For the electric static sector A_T=\mathcal E_l(x)Y_lm, the actual Maxwell radial equation is
\[
 (x²\mathcal E_l')'-\lambda_l F^{-1}\mathcal E_l=0 .
\]
The physical regular electric branch has \mathcal E_l=0 at the horizon for l≥1 and finite derivative. The vanishing electrostatic multipole there removes its angle-dependent singular A_v and radial gauge representative in regular ingoing coordinates, or follows directly from its Maxwell field regularity. The exact electromagnetic duality map is independent of F:
\[
 \mathcal E_l=\frac{F\mathcal A_l'}{l+1},\qquad
 \mathcal E_l'=\frac{l\,\mathcal A_l}{x²}.
\]
The second identity follows from the true axial equation; differentiating x²\mathcal E'_l then verifies the polar equation identically. The normalization 1/(l+1) chooses unit electric growing coefficient whenever the leading magnetic coefficient of x^{l+1} is one (a global field-strength normalization, not a claim of identical physical source units). It respects physical horizon regularity: F=0 and \mathcal A'_l finite imply \mathcal E_l=0, while \mathcal E_l' finite and nonzero; the electric field in ingoing coordinates is smooth. The resulting regular source solution is unique up to its normalization. The relations describe observable field multipoles and are not a gauge artefact from using a radial potential.

## 2. Exact nonzero dipole responses for the whole strict black-hole sector

For l=1 the classical Schwarzschild magnetic profile is \mathcal A_{1,0}=x². Normalize the actual regular magnetic solution at α>0 to a leading x² coefficient one. Because the inverse-power perturbation enters four orders below the leading exponent and the exponent gap is three, the true far expansion admits
\[
 \mathcal A_1=x²+B_M(\alpha)x^{-1}+O_\alpha(x^{-2}),
\]
with no forced first resonant logarithm. This follows from the actual regular singular recurrence: the coefficients through the resonance before the free x^-1 term equal those of x², which solves the classical ODE exactly. The signed coefficient B_M is the physical magnetic dipole response of the axial mode in this fixed areal-radius normalization.

Define the actual weighted Wronskian
\[
 W=F(x²\mathcal A_1'-2x\mathcal A_1).
\]
Using the physical axial equation gives W'=2\mathcal A_1(1−F−xF')=6\alpha\mathcal A_1/x⁴>0 exactly. Regularity at the true horizon makes W(x_H)=0, and the physical far asymptotics give W(∞)=−3B_M. Therefore
\[
 B_M(\alpha)=-2\alpha\int_{x_H}^{\infty}\mathcal A_1(x)x^{-4}dx<0 .
\]
Also (\mathcal A_1/x²)'=W/(F x⁴)>0 and its limit is 1, whence 0<\mathcal A_1<x² and 0<−B_M<2\alpha/x_H. This strict sign is fully nonperturbative in allowed α, not only a numerical response.

At α→0 the regular solution tends locally to x² after normalizing the growing branch. One may prove parameter continuity by shifting to the analytic simple horizon x−x_H(α), using its ordinary regular Frobenius branch and matching to the two analytically varying infinity branches; the resonance below the first perturbation has zero forced log identically, and the leading classical coefficient is nonzero. Dominated convergence in the exact integral gives B_M/\alpha→−2∫_2∞x^{-2}dx=−1. For physical source normalization r² one multiplies by M²; the physical axial r^-1 response coefficient is M³B_M∼−4γ²Δ M.

The exact dual normalized electric dipole is \mathcal E_1=F\mathcal A_1'/2. Its expansion is
\[
 \mathcal E_1=x-2+B_E x^{-2}+O(x^{-3}),\quad B_E=-B_M/2>0.
\]
This yields B_E/\alpha→1/2 and, normalized to physical source r, the induced electric-potential r^-2 coefficient M³B_E∼+2γ²Δ M. The opposite signs of the signed potential coefficients are required by the exact duality and normalization, not an inconsistency. The actual electromagnetic tensor observable is the dual field strength, not the sign of an arbitrary potential coefficient by itself. These two values differ from the minimally coupled scalar dipole response computed before.

## 3. Quadrupole logarithmic electromagnetic response, exact in α

For l=2, the classical regular magnetic profile is \mathcal A_{2,0}=x³−3x²/2, solving the classical axial equation directly. The actual source correction F=F0+α/x⁴ acting on this polynomial produces
\[
 (x^{-4}\mathcal A_{2,0}')'=-6x^{-3}+9x^{-4}.
\]
The classical magnetic operator maps x^n to [n(n−1)−6]x^{n−2}−2n(n−2)x^{n−3}; its roots are n=3 and n=−2. Therefore the actual normalized far solution has
\[
 \mathcal A_2=\mathcal A_{2,0}+C x^{-1}+(B_{\log}\log x+B_0)x^{-2}
                           +O_\alpha(x^{-3}\log x).
\]
The x^-3 order gives −4C−6α=0, hence C=−3α/2. At x^-4 the n=−2 resonance gives −5B_log−6C+9α=0, so B_log=18α/5 exactly. Reapplying the α perturbation to the already corrected x^-1 term begins at a lower inverse power and cannot change these resonant coefficients. Hence this magnetic quadrupole logarithmic response is exact for every strict allowed α, independently of the horizon-dependent finite B_0.

Taking the exact physical electric dual, direct multiplication gives the inverse-square coefficient \(-C/3+\alpha=3\alpha/2\):
\[
 \mathcal E_2=\tfrac13 F\mathcal A_2'
  =x²-3x+2+\frac{3\alpha}{2x²}
        +\frac{-12\alpha\log x/5+C_E}{x³}+O_\alpha(x^{-4}\log x).
\]
In particular the electric log coefficient is −2B_log/3=−12α/5. The electric finite resonant coefficient is fixed relative to B_0 and the chosen log reference by duality: derivative of B_log x^-2 log x contributes both the log and a finite x^-3 term; remaining power corrections supply further finite terms. Thus changing the logarithm reference in either channel must be accompanied by the linked finite multipole shift, not independent electric and magnetic choices. The log coefficients are unambiguous, but a single finite quadrupolar response must specify the reference scale.

In physical r normalization the log coefficients receive the respective factors of M^{2l+1} as in the scalar case (source normalization x³ for magnetic axial potential and x² for electric potential), and are linked by the physical duality stated above. None of these static scalar/Maxwell responses make a claim about the vector's backreaction on the effective LQG geometry.

## Verification boundary

KSWStaticMaxwellTidalResponse.lean checks finite rational magnetic Wronskian differentiation, exact polymer source, normalized magnetic/electric dipole coefficient relation, Schwarzschild quadrupole polynomial and resonant coefficient algebra. The actual Maxwell reduction and duality, horizon boundary, far Frobenius recursion, strict Wronskian sign and dominated parameter limit are analytic arguments, not claimed kernel-checked. No whole build, no literature-error pursuit.