[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Singular weak-curvature limit of actual K-quantized Bianchi-II combined scattering

The paired Bianchi-II local-overlap, global LRS and triaxial-basin results use the **original full** K-quantized Bianchi-II effective Hamiltonian Wilson-Ewing arXiv:1711.10943 Eqs.36,41. Here we establish the separated-wall limit of its actual exact symmetric LRS initial family as the central curvature w→0+, without assuming separated Kasner transitions in the proof. The true outgoing negative Kasner exponent tends to −1/5 with transverse +3/5, although the exact w=0 solution is isotropic forever. The integrated actual wall impulse tends to a nonzero constant as the initial wall goes to zero, and the true proper-time wall event is parametrically delayed by a precise logarithmic power exponent 3/4. This is a nonuniform asymptotic physical scattering limit, not a scan of different parameter values or a correction of the original separated-map approximation. It is one precise regime in which its classical wall result is recovered from the full effective dynamics.

## 1. Actual family and true approximate invariants

Continue notation of the preceding two packets: L normalized actual spatial curvature, Q=v²L=(γ²λ²/4)a_1^4, M_s=\kappaγ²λ²P_\phi²/(2v²), dimensionless proper time z=t/(γλ), h_i=(\ln a_i)', \Theta=v'/v. The symmetric LRS family at z=0 has b1=b2=b3=π/2, curvature L=w, M_s=3−w with fixed v_B>0 and positive massless scalar momentum determined by this constraint. The spatial scale-factor ratio is selected by w, so a_1(0)→0 and a_2(0)→∞ if one keeps the Bianchi-II invariant frame and v_B fixed as w→0. This does not claim a pointwise metric limit in that fixed frame. The exact dynamical variables b_i,L,M_s,v and the normalized scale ratios a_i(z)/a_i(0) are smooth at the w=0 face of the reduced ODE, whose actual zero-curvature flow is the standard flat isotropic LQC solution. This is the physically relevant limiting chart, not changed coordinates pretending a finite fixed-frame Bianchi-II metric is isotropic. With all w>0 the initial metric remains positive and regular; the limit in curvature variables is what is used.

The paired invariant proof established for 0<w≤1/2 all finite-time continuation, future strict 0<c=b2=b3<π/2, −1/2<r=b1/c<1, L decreasing, actual v→∞ and small phases b_i→0. Its future asymptotic physical momenta K_i=v b_i have limits K_1^\infty<0, K_2^\infty=K_3^\infty>0, with Q→0 and genuine spatial Kasner exponents. Exact reflection gives identical spatial past exponents in this family.

From the full original Hamiltonian the exact momenta equations are
\[
 K_1'=v\mathcal C(b_i)-2Q/v,\quad K_2'=K_3'=v\mathcal C(b_i)+2Q/v,\quad
 \mathcal C=-S+\tfrac12\sum b_i D_i,\quad Q'=4h_1Q .
\]
The common term's quadratic part cancels by Euler's identity, so \mathcal C=O(|b|^4) uniformly for small phases. Also h_i=b_i+O(|b|³); these are Taylor identities of the actual K-holonomy dynamics. Define the low-curvature sums
\[
 U=K_1+K_2=v c(1+r),\qquad I=K_1²+Q .
\]
The exact derivative identities, without dropping the wall, are
\[
 U'=2v\mathcal C,\qquad
 I'=2K_1v\mathcal C+4Q(h_1-K_1/v).
\]
The wall force cancels in these two quantities' derivative. Their variation in a sufficiently late low-curvature domain can thus be controlled without assuming the wall itself small. The second expression is precisely the deformation of the classical one-wall conserved energy.

## 2. Uniform bounds even while the wall becomes important

Fix a large positive proper time T on the w=0 reduced solution, then let w>0 sufficiently small. Finite-time smooth dependence of b_i,L,v implies convergence at T to that w=0 solution: absolute phases small, v(T) large, U(T) near a finite positive value and K_1(T)>0. The actual Q(T)=w v_B² exp[4∫_0^T h_1dz] is proportional to w with a strictly positive finite limiting ratio Q(T)/w. These statements concern the exact reduced variables; no limit of the individual invariant-frame scale factors is required.

We need bounds on the whole future interval, not just fixed T. Choose a small fixed c_max>0, take T so c(T)<c_max/2 in the isotropic solution, and then w small. Subsequent L≤L(T) by the invariant region already proved. At c=c_max, if b1≥0 then S≥sin²c_max so c'≤−sin²c_max+2L(T)<0. If b1<0, the bound |b1|<c gives c'≤−c_max cos c_max sin c_max+2L(T)<0. Thus c stays uniformly small after T as w→0; this argument does not require Q=v²L to remain small.

For c<c_max and −1/2<r<1, vc is comparable to U=v c(1+r), specifically U/(2)<vc<2U. The original directional rates give \Theta between positive fixed multiples of c (as established in the invariant proof); hence v' between positive constants times U. Also
\[
 |U'|≤C U^4/v³ .
\]
Bootstrap U inside [U(T)/2,2U(T)]. On that interval v'≥C_1 U(T)>0, so integrating v^-3 yields
\[
 |U(z)-U(T)|≤C_2 U(T)^3/v(T)^2 .
\]
Taking T large (then w small) makes this less than U(T)/2. Thus the first-exit argument closes for the entire future, giving uniform v' bounds and U bounded above/below. It follows K_1,K_2 bounded uniformly since r is bounded and vc comparable to U. Also Q≤v²S≤C(vc)^2 is uniformly bounded by the true constraint, despite possible substantial wall action. The second exact derivative identity now gives |I'|≤C v^-3. Therefore
\[
 \sup_{z≥T} (|U(z)-U(T)|+|I(z)-I(T)|)\le C/v(T)^2 ,
\]
where the constant is independent of all sufficiently small positive w for the chosen late-time regime (choose the original uniform compact range of U(T) around its positive isotropic limit). This is the key uniform holonomy-error estimate: the late integral of the quantum common impulse is small even as the wall's integrated classical kick becomes large.

## 3. Exact singular limit of the spatial scattering data and wall impulse

At w=0 the original reduced flow is exactly the standard isotropic massless solution
\[
 v(z)=v_B\sqrt{1+9z²},\quad \sin b=(1+9z²)^{-1/2},\quad
 \cos b=3z/\sqrt{1+9z²},\quad K_{\mathrm{iso}}(z)=v(z)b(z)\to v_B
 \quad(z\to+\infty).
\]
At fixed T, as w→0+ we have U(T,w)→2K_{\mathrm{iso}}(T) and I(T,w)→K_{\mathrm{iso}}(T)² since Q(T)→0. In the actual w>0 future Kasner regime Q→0 and K_1^\infty<0; hence I(∞)=(K_1^\infty)^2. The uniform all-future bounds give, taking w→0+ with T fixed and then T→∞,
\[
 U^\infty\to2v_B,\qquad (K_1^\infty)^2\to v_B²,\qquad
 K_1^\infty\to-v_B,\quad K_2^\infty=U^\infty-K_1^\infty\to3v_B .
\]
The strict negative branch is already proved for every positive w; it cannot be replaced by the other root of the approximately conserved I. Thus the actual outgoing physical exponents have the singular limit
\[
 k_1^\infty(w)\to-\tfrac15,\qquad k_2^\infty(w)=k_3^\infty(w)\to\tfrac35 .
\]
Exact reflection gives the same limit on the incoming spatial exponents. By contrast at w=0 the exact isotropic flow has all asymptotic exponents 1/3. The limit w→0+ does not commute with going to the distant Kasner end. The exponents −1/5,3/5,3/5 are precisely the classical Bianchi-II single-wall transition of an expanding isotropic massless Kasner segment, here obtained as the limit of *full* evolution, not used as its premise. The scalar coefficient tends \sqrt6/(5\sqrt\kappa) in the future and its negative in the past, from the exact momentum P_\phi²→6v_B²/(κγ²λ²) and limiting sum 5v_B. This also obeys the exact Kasner relation.

The actual integrated curvature impulse is published in the paired open-basin packet:
\[
 2(K_1^\infty-K_2^\infty)=-4\mathcal J(w),\quad
 \mathcal J(w)=\int_{-\infty}^{+\infty}vL\,dz
\]
for the exactly symmetric family. Therefore \mathcal J(w)→2v_B>0 as w→0+, although at w=0 the wall is absent identically. This quantitatively demonstrates the long-dynamical-time nonuniformity of dropping an initially tiny physical wall.

## 4. The vanishing initial curvature genuinely delays the wall by a definite scale

Define z_wall(w) as the first future zero of K_1 after the late positive isotropic-like segment. For w sufficiently small no such zero occurs before any fixed finite T, by finite-time smooth convergence to the w=0 positive K_{\rm iso}. On the actual positive-w future history K_1^\infty<0, so the first zero exists. We prove the precise power exponent
\[
 \lim_{w\downarrow0}\frac{\log z_{\rm wall}(w)}{\log(1/w)}=\frac34 .
\]
Let any small accuracy tolerance ε>0 be given. Choose T large so the above uniform U and I deviations from 2v_B and v_B² are as small as desired on z≥T, then choose a fixed positive threshold Q_* much smaller than v_B² (but independent of w). At T, Q(T)=Θ_T(w)<Q_*. Until Q reaches this threshold, K_1²=I−Q remains close to v_B² and K_1 cannot cross zero: choose errors so it stays positive close to v_B. Furthermore v'=2U−K_1+O(v^-2) close to 3v_B, and v h_1=K_1+O(v^-2) close to v_B, uniformly on this entire interval, including the relative quantum correction estimate. Therefore the actual logarithmic growth rate satisfies
\[
 \frac{d\log Q}{d\log v}=\frac{4 v h_1}{v'}
 \in(4/3-\epsilon,\,4/3+\epsilon).
\]
It is strictly positive and v grows unbounded; Q must reach Q_*. At that time z_*, v_*=v(z_*), integrating gives
\[
 (4/3-\epsilon)\log(v_*/v(T))
 \le \log(Q_*/Q(T))
 \le (4/3+\epsilon)\log(v_*/v(T)).
\]
The middle logarithm is log(1/w)+O_{T,Q_*}(1) because Q(T)/w tends nonzero finite value. Since v(T) has fixed finite limit, the ratio \log v_*/\log(1/w) is squeezed between reciprocals of 4/3±ε. Now compare the actual wall phase zero after threshold to this hitting time. Until K_1 first reaches zero, h_1=K_1/v+O(v^-3)≥−C/v³. With uniformly positive v', the integrated possible decrease of log Q after z_* and before that event is at most C'/v_*². For small w (so v_*→∞), Q≥Q_*/2 there. The exact equation implies
\[
 \frac{dK_1}{d\log v}=\frac{v K_1'}{v'}=
        \frac{-2Q+O(v^{-2})}{v'}\le -c_*<0
\]
with c_*>0 depending only on the chosen Q_* and fixed uniform bounds. Therefore the first zero occurs after a bounded log-increase of v (otherwise K_1 would be negative before its first zero), and \log(v_{\rm wall}/v_*)=O_{Q_*}(1) as w→0. The same uniform v' upper/lower bounds give z_wall comparable to v_wall up to multiplicative constants independent of w, at these divergent large times. Let ε→0 (choosing T and Q_* accordingly) to obtain the claimed exponent 3/4.

This is an actual dynamical time scale, not an assumed instantaneous Planck threshold. The central quantum bounce remains at fixed proper time zero and at w→0 its finite-time reduced dynamics converge to the isotropic bounce; the curvature wall instead moves to proper time of order w^{-3/4+o(1)} in units γλ. It is this delayed but finite kick that changes the limiting Kasner exponents. We do not claim the prefactor, complete finite-w closed scattering map or the analogous multiwall Bianchi IX dynamics.

## Verification boundary

BianchiIIWeakWallSingularScattering.lean checks finite exact algebra for the true impulse cancellation in U and I, volume-rate identity, limiting momentum/Kasner ratio and integrated wall impulse. Uniform late estimates, reduced w→0 continuity, singular limit, and actual wall time comparison are analytic derivations on the physical ODE already proved globally. No full-build, no parameter sweep, no source refutation.