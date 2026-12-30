[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original Ω-deformed LQC massive scalar constraints: smooth complete physical rank-two evolution through simultaneous φdot, H and Ω zeros

Use the exact original anomaly-free deformed-algebra scalar equations (Cailleteau et al. arXiv:1111.3535 Eqs.(99),(102),(104),(106),(107),(125),(128)–(130)). The earlier massless scalar packet divided by the nonzero homogeneous u=φ' and established regular physical propagation. For an actual massive inflaton u turns through zero, potentially exactly at the Ω=0 signature surface or a potential-dominated bounce with H=0. Here derive the actual no-division constrained system for **all finite k>0 and every regular massive quadratic-potential effective background**, a smooth canonical two-form covering all such zeros, and the exact continuum ultraviolet rate even when Ω has a higher-order turning point. This concerns mathematical Cauchy continuation of the original constrained effective equations, not an obligation to propagate arbitrary continuum data through an elliptic band.

## 1. Exact constraint cancellation and full regular system without dividing by u, H or Ω

Use conformal H=𝓗=a'/a, homogeneous u=φ', potential V, Newton factor G4=4πG, and Ω=1−2ρ/ρc. The actual background identities are
```
H'=H²−G4 Ω u²,   u'=−2H u−a² V_,φ.
```
Original longitudinal gauge for nonzero Fourier k identifies the two metric potentials Ψ. Put δ=δφ, w=δ'. The actual diffeomorphism and Hamiltonian constraints Eqs.(104),(106) are
```
Ψ'+H Ψ=G4 Ω u δ,
−Ω k² Ψ−3H Ψ'−(H'+2H²)Ψ=G4 Ω(u w+a² V_,φ δ).
```
Substitute the first and the true background identity into the second. Every term obtains a common Ω; for nonzero Ω the remaining exact algebraic constraint is
```
F = u w+(H u−u')δ−(u²−κ)Ψ=0,  κ=k²/G4>0,
```
using u'=−2H u−a²V_,φ. This is the smooth continuation of the original constraint at zeros of Ω, not division by u or an additional matching condition. Since for massive quadratic potential Ω=0 occurs at isolated times (proved below) a continuous solution of the original constraint away from those times must satisfy this continued relation there.

Use the actual matter equation (107) together with the diffeomorphism equation directly, not the divided second-order Bardeen form:
```
Ψ'=−H Ψ+G4 Ω u δ,
δ'=w,
w'=−2H w−(Ω k²+a²V_,φφ−4 G4 Ω u²)δ+2u' Ψ.
```
All are exact polynomial linear combinations of the stated source ODEs and background. Their coefficients are smooth on every finite conformal interval of the true massive background, including u=0, H=0 and Ω=0. In particular the diagonal metric equation (102) follows by differentiating Ψ'+HΨ and substituting the original background, with the seemingly singular Ω'/Ω multiplying the known factor Ψ'+HΨ=G4Ωuδ; its continuation is smooth. Original δK in (99) is −(G4uδ+bar k Ψ) (diagonal), finite. The scalar canonical momentum perturbation reconstructs from original first matter Hamilton equation (89) with only smooth coefficients, no division by u. Thus no original degree is being supplied by an unrelated gauge transformation.

The full no-division system propagates the actual constraint exactly:
```
F' = −H F.
```
Differentiate F, use u''=−2H'u−2H u'−2H a² V_,φ−a² V_,φφ u and H'=H²−G4Ωu²; all terms cancel to this result. Consequently every initial datum on F=0 remains on the actual constraint subbundle. Its defining row (κ−u²,H u−u',u) is never zero for k>0: if u=0 its first entry is κ. Thus F=0 is a globally smooth rank-two subbundle over the true background trajectory. The smooth 3×3 linear system restricts to an invertible smooth two-physical-dimensional mode transfer on every finite interval and across all zeros. It gives the unique continued original regular physical variables (and hence the original linear matter and metric constraints) independent of the singular eliminated longitudinal Bardeen or MS coordinates. At u=0, one has κ Ψ=u'δ and w is independent; even if Ω=0 and u=0 simultaneously there is no rank loss or extra physical scalar datum.

## 2. Actual global canonical two-form, not only coordinate regularity

At regular points H≠0 the source MS coordinate is v=a(δ+(u/H)Ψ). Its Wronskian is the canonical physical two-form dv∧dv'. Using the above exact equations,
```
v'/a = Hδ+w+(u/H)' Ψ+ G4 Ω u²/H ·δ.
```
On the patch u≠0 we may solve the constraint for w and use the regular (Ψ,δ) coordinates. The determinant of (v,v') relative to them is
```
det= a² κ/u.
```
Compute it from v/v' given above with w=[(u²−κ)Ψ−(H u−u')δ]/u and H'=H²−G4Ωu²; the terms in H denominator cancel exactly. Thus the physical two-form in this patch is a²κ/u dΨ∧dδ, as the earlier massless expression with actual u.

On the complementary patch u²−κ≠0 solve instead Ψ=(u w+(H u−u')δ)/(u²−κ). Direct determinant of (v,v') relative to (δ,w) gives
```
a²[1−u²/(u²−κ)] = a² κ/(κ−u²).
```
For clarity put r=u/H, α=(H u−u')/(u²−κ), β=u/(u²−κ). Then determinant divided by a² is
1+rα+[r'−rH−G4Ωr²u]β
=1+rα+(u'/H−2u)β
=1−u²/(u²−κ)
using the exact background relation. The two patches overlap compatibly by the derivative ∂Ψ/∂w=u/(u²−κ), including wedge orientation. They cover every finite time because u=0 implies u²−κ≠0; when u²=κ>0 the first patch applies. Neither physical expression divides by H or Ω. Their nonzero area elements are smooth even at simultaneous scalar/Hubble/signature turns, defining a genuine physical symplectic form on the constraint bundle. Conservation follows from the exact Wronskian on regular intervals and continuity across the isolated zeros (or direct trace calculation in either patch). The MS v chart itself can be singular at H=0; ℛ=v/z may be undefined as a comoving-gauge coordinate at u=0. These coordinate failures are not failure of this physical phase-space evolution.

## 3. Global high-k physical scalar chart and actual smooth canonical dual equation

On any compact propagation interval choose k sufficiently large that κ>max u², true because bounded background. Then the (δ,w) chart applies globally and has positive canonical coefficient M_k=a² κ/(κ−u²), with smooth lower and upper bounds for high k. The constrained equation becomes exactly
```
δ'' + (M_k'/M_k) δ'
 + [Ω k²+a²V_,φφ−4 G4 Ω u²
       −2u'(H u−u')/(u²−κ)] δ =0,
P_δ=M_k δ'.
```
Indeed the original w coefficient is −2H+2u'u/(u²−κ). The scalar oscillator variable y=√M_k δ has true unit canonical Wronskian and equation
```
y''+[k² Ω+g_k(η)] y=0,
g_k=a²V_,φφ−4G4Ωu²−2u'(H u−u')/(u²−κ)
                  −(√M_k)''/√M_k.
```
Both are exact high-k physical canonical charts with smooth g_k; on compact intervals all fixed derivatives of g_k are uniformly bounded as k→∞, and M_k→a² smoothly. At fixed regular Lorentzian endpoints (H≠0), the usual MS positive quadrature differs from this physical δ-normalization by bounded and inverse-bounded matrices, indeed asymptotically matches up to O(1/k): Ψ is O(k^-2) times δ,w and w scales k on positive canonical endpoint data. Hence UV Bogoliubov growth and asymptotic leading coefficient for the standard endpoint MS modes can be calculated with this smooth y equation. There is no spurious singular potential at a massive scalar turning even if u and Ω share their zero. Tensor regular dual equation similarly has smooth order-zero potential by the previous source proof.

## 4. Actual massive signature zeros: simple generally, cubic at a scalar turnaround

Use cosmic time τ and the exact massive background of the preceding full propagation packet. At any density Ω=0, ρ=ρc/2 and cosmic Hubble H_c is nonzero (standard effective H_c²=(8πG/3)ρ(1−ρ/ρc)). Since Ωdot=6H_c φdot²/ρc, if φdot≠0 its zero is simple. If simultaneously φdot=0, then V(φ*)=ρc/2>0, quadratic m>0 implies V_,φ(φ*)≠0. The actual scalar equation gives
```
φdot=−V_,φ(φ*)(τ−τ*)+O((τ−τ*)²),
ρ=ρc/2−H_c(τ*)V_,φ(φ*)²(τ−τ*)³+O((τ−τ*)⁴),
Ω=(2H_c(τ*)V_,φ(φ*)²/ρc)(τ−τ*)³+O((τ−τ*)⁴).
```
Conformal Ω has the same nonzero cubic coefficient times a(τ*)³. Thus these actual combined turning points are cubic sign changes, not generic simple Airy zeros; all other density crossings are simple.

Such a source trajectory is not merely hypothetical: choose initial data at ρc/2 with φ=±√ρc/m, φdot=0 and the positive expanding H root. The smooth actual homogeneous ODE gives the cubic crossing locally. Evolve backwards while ρ increases and H>0. If it never reached the bounce at finite past τ, either ρ tends a strictly subcritical positive limit, so H bounded away from zero and ∫φdot² finite forces φdot→0 and then φ→0, contradiction; or ρ tends ρc, so H→0 and H_cdot=−4πG φdot²(1−2ρ/ρc)≥positive const·φdot² sufficiently far past, forcing ∫φdot² finite and the same contradiction. Thus the actual regular trajectory reaches its bounce in finite past and has the physical contracting branch. The ordinary massive bounce endpoints likewise have no interval of constant density (that would require φdot=0 and V'=0 with positive ρ). On each expanding/contracting side density is strictly monotone apart from isolated turns, giving one Ω crossing; the scenario here shows why a proof restricted to simple zeros is not the entire massive physical sector.

## 5. Actual Cauchy UV transfer rate does not rely on simple zeros

For either physical scalar y or the original regular tensor dual, on any compact time interval containing the Euclidean band bounded by its two actual sign changes use scaled canonical coordinates (y,y'/k). Their true system is k times [[0,1],[−Ω,0]] plus uniformly bounded lower-order terms. In Euclidean interiors the off-diagonal entries are positive for all sufficiently high k; use its positive left eigenrow and bounded derivative terms to obtain the matched lower exponent k∫√(-Ω)dη exactly as in the prior massless argument. In the Lorentzian interiors smooth skew normalization yields bounded transfer and inverse factors. Small excluded strips around each zero have actual uniformly bounded regular coefficients, giving exp(Ck·strip length) norm/inverse bounds regardless of its root order. Taking k→∞ then shrinking strips yields
```
lim (1/k)log||T_(scalar/tensor,k)|| =
        S=∫_(Ω<0)√(-Ω) dη >0.
```
The endpoint physical canonical equivalence supplies the same exponent for normalized Bogoliubov coefficients, hence the ordinary continuum Cauchy prescription fails finite-loss Sobolev and ordinary Fock-unitary full propagation across the elliptic band also for these genuine massive scalar turns. This does not rely on simple Airy prefactors, which require separate cubic turning-point analysis, nor does it prohibit a distinct elliptic boundary-value prescription or source microscopic regulator. Most importantly the true scalar rank-two constrained phase-space continues uniquely and smoothly at every finite mode, including u=0 at Ω=0, even where eliminated MS/Bardeen charts are singular.

## Scope

This is the actual original massive anomaly-free scalar constrained dynamics and its globally regular physical canonical pair, including the physically possible degenerate cubic signature surfaces, and full continuum Cauchy transfer rate. It is not the hybrid scalar/tensor propagation (which had positive speeds and a distinct massive tail resonance) and not a claim that an elliptic Cauchy continuation is the unique underlying LQG dynamics.

Lean boundary: DeformedMassiveScalarGlobalConstraints.lean checks the exact source constraint cancellation, regular matter reduction, exact constraint propagation F'=−H F, canonical determinant and cubic coefficient algebra. Actual smooth phase-bundle evolution, source reconstruction, massive turning point existence and whole UV norm argument are analytic proofs.
