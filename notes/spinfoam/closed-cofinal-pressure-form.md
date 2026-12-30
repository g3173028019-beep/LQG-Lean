[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Closed positive cofinal pressure form and rigorous lower moment limits for the ORIGINAL complete transfer

The genuine cofinal low-geodesic scaling kernel now has square-summable full columns on its dense physical finite-source domain (CofinalPhysicalColumns). We exploit this to define a CLOSED positive form and self-adjoint modulus-squared on the actual cofinal low-color space, even if that kernel turns out to be unbounded or not essentially self-adjoint on finite support. We prove a direct variational comparison to the exact entire original pressure and its all-even-depth moments from a fixed physical finite low source, with the true unconditioned original output. This is stronger than finite cutoff matrix pressure evidence, but it remains a lower comparison: no proof of boundedness, upper convergence or full global principal geometry occupation is asserted. The closed form is not incorrectly interpreted as a self-adjoint raw one-band evolution.

## 1. A universal physical area normalization and the true cofinal domain

Use the actual matched growing-h family and the fixed designated matching twelve edges, with each matched high physical spin a_e at its two adjacent puncture cells. The original low-color limit was proved on this physical color subset with ALL longitudinal spin sums restored, and coherent low matrix limits independent of the comparable ratios a_e/J apart from the explicit high triangle and slice normalization product. Thus it is convenient to use the exact positive area-label normalization

    Z_h = product_(twelve actual matched edges e) d_(a_e)^4.

This differs from J^48 by the explicit finite-h area ratio factor, and avoids introducing an arbitrary pressure reference such as the bivalent diagonal fitted separately to each family. With that normalization the limiting fixed low-color matrix is universal for the same actual matching/spin parity convention and fixed gamma, independent of those comparable macroscopic puncture ratios. This follows directly from two a_e high triangles with scale d_(a_e)^-5 each together and the actual one d_(a_e) matched exterior face weight. One can maintain the earlier a_e/J and J^48 convention by restoring its fixed ratio product at the end. The uniform and previously nonuniform curved matched h cases are both covered; no additional h sectors or unknown asymmetric matching pattern are assumed.

Let H_low be the true Hilbert completion of the inductive union of all actual fixed low-color blocks (with their exact tags and mirror phase identification), and D_fin its finite-supported vector domain. For the normalized limit Z_h Phi_h, denote the cofinal matrix operator on D_fin by T_0. The physical joint column estimate in CofinalPhysicalColumns proves T_0 x∈H_low for every x∈D_fin, with joint radial/exterior truncation tails in Hilbert norm depending on that fixed source. Matrix equality is inherited from the genuine original self-adjoint transfer, so T_0 is densely defined and symmetric. Its closability is a standard operator fact (D_fin lies in the adjoint domain by symmetry). Its closure C=cl(T_0) need not be self-adjoint: no deficiency index work was done. The actual finite-source positive-operator CP cone property in the previous construction is likewise distinct from positivity of a Hilbert quadratic form; we do not assume the raw self-adjoint original transfer or T_0 has nonnegative scalar spectrum.

## 2. A genuine closed positive quadratic form without raw-transfer semiboundedness

On D_fin define

    q_0[x,y] = <T_0 x,T_0 y>,      q_0[x]=||T_0 x||².

This positive form is closable because T_0 is closable. Explicitly its form norm is the graph norm (||x||²+q_0[x])^(1/2). If x_n→0 in Hilbert norm and T_0 x_n is Cauchy in Hilbert norm, then its limit is zero by the closability of T_0. Thus the form closure is exactly

    dom q = dom C,      q[x]=||C x||²,

with D_fin a form core. The standard closed-operator positive form representation gives the actual nonnegative self-adjoint operator

    A = C^* C,       dom A^(1/2)=dom C,       q[x]=||A^(1/2)x||².

In particular one can use the genuine self-adjoint modulus |C|=A^(1/2) to speak about its positive spectrum and spectral projections even if the raw C symmetric operator's self-adjoint extension has not been identified. The operator A is a modulus square, NOT a claim A=C² when C might fail self-adjointness. Its interpretation here is the natural positive second-norm form of the actual cofinal low kernel, not a substituted real-time dynamics and not the complete original transfer squared with a cofinal intermediate projection inserted.

Let P_L denote the actual finite low-color block projection, and M_L=P_L T_0 P_L on that block. These are precisely the finite physical CP scaled limits previously proved, now in the area normalization Z_h, with all genuine radial histories restored. For any fixed x∈D_fin and L large enough to contain its support,

    M_L x=P_L T_0 x,
    q_L[x]=||M_L x||² ↑ ||T_0 x||²=q_0[x].

The monotonicity is elementary orthogonal output-norm monotonicity. It does NOT require monotonicity in the truncated signed radial kernel. The previous genuine joint column bound gives a fixed-source estimate q_0[x]-q_L[x]=||(I-P_L)T_0x||² tending to zero at a controlled inverse-power rate in L. Likewise the genuine jointly truncated finite matrices with any radial and exterior budgets approaching infinity give the same q_0[x], by column convergence, although a radial partial sum is not necessarily monotone. Every fixed-core form value therefore has a meaningful finite verification scheme in the actual model, with the original restored radial, group and output-color errors accounted for. The earlier CP finite matrices and pressure limit are not being inserted as intermediate projections in the original time evolution.

The exact cofinal pressure scale is characterized by this positive form:

    p_* := sup_L ||M_L||
         = sup_(x∈D_fin, ||x||=1) ||T_0x||
         = ||A^(1/2)||,                                  (1)

allowing +infinity as any of these values. The first inequality in one direction is the ordinary compression norm bound. Conversely for a fixed finite x, ||T_0x|| is the limiting norm of P_L T_0x=M_L x and is therefore bounded by sup_L||M_L||. Because D_fin is a graph/form core for C the second equality follows, including the possibility of unbounded norm. In particular a finite uniform bound of all M_L is exactly the boundedness criterion of this closed modulus. If p_*<infinity, T_0 has bounded closure on the entire H_low, and by symmetry and full domain its bounded extension is self-adjoint. Finite compressions and positivity approximation also then imply the actual bounded CP extension on this low-color algebra. If p_* is infinite, the form detects its true unboundedness on finite physical sources. Neither alternative is asserted to hold by the existing joint column proof alone.

## 3. Direct original full pressure and all-even moment lower from the closed form

Take a fixed actual finite-source x∈D_fin with ||x||=1 and let x_h be its actual finite-color physical lift at matched large h via the stabilized normalized low shape basis. The norm remains exactly one; there is no extrapolated classical distribution. For any fixed L containing this source, the proved full radial low matrix convergence is

    Z_h P_L^(h) Phi_h x_h -> M_L x

in the actual finite identified low block. The original full output outside that block is NOT replaced by zero in the physical norm. Hilbert orthogonality gives

    Z_h² <x_h,Phi_h² x_h>
      = Z_h² ||Phi_h x_h||²
      >= || Z_h P_L^(h) Phi_h x_h ||² .

Here Phi_h=F T_h F is the genuine complete self-adjoint mirrored CP transfer on the full unbounded cap space. Its exact ordinary square is used on the left, without any intermediate spin/color/shape observation or cutoff. The right is just an inequality on the final vector norm (a true physical output corner). Taking liminf at fixed L and then taking its cofinal supremum yields the rigorous actual comparison

    liminf_(growing matched h) Z_h² <x_h,Phi_h² x_h>
          >= q_0[x].                                     (2)

Both previous hard steps are essential here: full local/radial restoration at fixed low-color blocks ensures the convergence at fixed L, and true joint column summability identifies its cofinal norm with q. We have not interchanged J→∞ with arbitrary growing exterior labels; (2) is deliberately an inequality and does not require control of missing channels.

For every integer n>=1 the true full spectral measure of x_h for Phi_h is a probability measure. Convexity of the nonnegative spectral variable lambda² gives the actual even-moment inequality

    <x_h,Phi_h^(2n) x_h> >= <x_h,Phi_h² x_h>^n.

Equivalently one can prove it by the normalized even-moment sequence's log convexity from finite spectral Cauchy-Schwarz and carry the ratio bound through; the finite normalized-logconv-power arithmetic is verified natively. This uses no nonnegative scalar-spectrum assumption. Since Z_h>0 and the right-hand side of (2) is nonnegative, it follows

    liminf_(h) Z_h^(2n) <x_h,Phi_h^(2n) x_h>
                 >= q_0[x]^n.                            (3)

This gives a physical fixed-source whole even-return lower at the actual area-pressure scaling and every finite integer depth. It is a true statement about the original complete unmeasured powers, not the iterated effective low cutoff. It is a lower that is valid whether or not the original raw scaling eventually dominates this cofinal contribution. For example the genuine spin-one all-cap-volume preparation in the stable low block has a nonzero actual limiting normalized cross to the bivalent source, so q_0 of that physical macro-area quantum-volume tag is strictly positive and yields these actual true whole even-return floors. We do not claim a uniform joint h,n limit with arbitrary n growing, nor that the normalized whole pressure 1 decay has a given value: dividing by the actual rho_h retains the separate scale Z_h rho_h.

Taking the full norm pressure rho_h=||Phi_h|| on the left of (2) gives, for each such source,

    liminf_h Z_h rho_h >= sqrt(q_0[x]).
 
Taking the supremum over fixed finite unit sources and using (1) gives the real variational pressure lower

    liminf_h Z_h rho_h >= ||A^(1/2)||=p_* .               (4)

This recovers the true cofinal finite-matrix comparison, now as a form of a well-defined closed positive physical operator. In particular if a future proof certifies the closed positive modulus is UNBOUNDED, then (4) forces the scaled original whole pressure Z_h rho_h to tend to +infinity in liminf (for any large target select a finite source witnessing it). This conclusion does not rely on diagonal divergence of an individual bivalent coefficient. If p_* is finite, (4) still need not be an equality because the actual original transfer admits arbitrary unmatched exterior growth, deviations of matching slice spins from a_e, and all other full physical source sectors. The closed low form does not estimate those omitted contributions in the necessary upper comparison.

Note the use of scalar positive self forms in (2)-(3) is essential: in general for two positive half operators A,B, <A,B> does not dominate <PAP,PBP> for an arbitrary projection P due to possible off-diagonal contributions. Thus the exact full cross comparison is NOT obtained simply by polarizing the separate inequalities (2); this avoids another hidden intermediate-projection claim. Nor does the existence of A=C^*C imply convergence of the actual full rescaled second operator in norm or strong resolvent topology.

## 4. A rigorous finite verification protocol for lower scales and near-principal weight criteria

For a chosen finite unit source x and fixed sufficiently large L, one may compute any actual finite approximation F to the true normalized limiting low matrix M_L, including certified radial tail and local Lorentz integral errors. Let e bound ||F-M_L|| on the genuine finite physical Hilbert basis. Then

    sqrt(q_0[x]) >= ||M_L x|| >= ||F x||-e.

The positive part of that explicit computable expression is a rigorous lower on the *original whole* scaled liminf pressure by (4). Its square is a genuine original full two-band return lower by (2). One does not need to calculate the complete original principal eigenspace, nor a complement pressure gap, to certify such a lower bound. The explicit cofinal effective radial tail estimates from LowGeodesicPressureKernel and the finite actual CP1 representations supply the appropriate error budget; no actual new finite matrix numerical values are claimed here. A certified sequence of such finite normalized values tending to infinity would settle the unbounded alternative in (4). Likewise a true uniform *upper* bound on all M_L would settle boundedness of this cofinal low modulus, but not by itself an original full-pressure upper.

There is a quantitative near-principal interpretation once an actual whole upper becomes available. Suppose one independently establishes a whole original bound limsup_h Z_h rho_h <= Q with finite Q>0. For any fixed unit x with q_0[x]>0, the true normalized original spectral second norm satisfies

    liminf_h ||(Phi_h/rho_h) x_h||² >= q_0[x]/Q².

For 0<t<1, the true original spectral probability of x_h in |lambda(Phi_h/rho_h)|>=t is at least (its second moment minus t²)/(1-t²), by the actual spectrum in [-1,1]. Thus a strictly positive limiting lower follows whenever the verified q_0[x]/Q² exceeds t². This is a genuine conditional criterion and not a present positive global spectral-weight measurement: the required whole upper at this normalization is UNKNOWN. It also does not decide the positive sign of an arbitrary self-adjoint eigenvalue (the even spectral variable is intentional). For the actual positive cone special arguments about the positive endpoint may be used independently, but this criterion claims only the absolute near-peripheral window.

The positive form and the actual lower tests therefore cleanly isolate the remaining physical pressure question: either construct a divergent sequence of finite physical Rayleigh/return lower bounds for this cofinal operator, or prove a uniform cofinal upper AND a true whole-matrix upper including the other scale/color sectors. Fixed-source joint cutoff convergence, a closed positive modulus, real all-even moment lower scale, and actual finite physical numerical witness interfaces now exist regardless of which alternative eventually holds. No artificial projected-time process, full build or claim of global principal occupation has been made.

## Verification

ClosedCofinalPressureForm.lean proves the finite output-corner positivity inequality, normalized log-convex sequence power lower (the genuine even moment log convexity is checked earlier), and cleared norm-error squared lower. The actual infinite positive form closure and self-adjoint modulus use the standard graph-norm closed-operator theorem on the genuine joint-column kernel just proved, and the physical original moment comparisons use only Hilbert orthogonal output norm and ordinary original self-adjoint spectra. They are not a formalization of an assumed bounded cofinal operator or full pressure equality.