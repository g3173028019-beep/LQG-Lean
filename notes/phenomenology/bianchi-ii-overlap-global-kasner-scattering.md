[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual global Kasner scattering through a coincident curvature wall and LQC bounce

## Result and physical model
The local overlapping-wall construction in bianchi-ii-coincident-wall-bounce-bifurcation.md used the **original full** K-quantized Bianchi-II effective Hamiltonian of Wilson-Ewing [arXiv:1711.10943](https://arxiv.org/abs/1711.10943), Eq.36 and Eq.41 (proper-time lapse). Here we prove its actual two-ended global Kasner scattering for the symmetric LRS massless-scalar family with central dimensionless curvature 0<w≤1/2 and also an open interval of w slightly above 1/2 by stability of entrance into an invariant sector. The latter includes the local three-directional-turning-point bifurcation already established. The asymptotic incoming and outgoing Kasner exponent triples are **equal**, not related by the isolated Bianchi-I quantum-bounce reflection alone. This is the full combined wall+bounce dynamics for this exact symmetric family; it does not contradict the original source's explicitly separated-wall approximation. No numerical integration or assumption that the curvature wall ends outside a chosen window is made. Not a statement about all Bianchi II or Bianchi IX histories.

Retain the definitions of the paired note: positive triads and v=a_1 a_2 a_3, L=−(γλ)²R^(3)/2>0 is the dimensionless physical wall term, M_s=κγ²λ² P_φ²/(2v²)>0 its scalar contribution (P_φ fixed nonzero). Dimensionless proper time z=t/(γλ), prime d/dz. On actual LRS diagonal solutions b=b1, c=b2=b3, the exact constraint and equations are
\[
 \begin{split}
 S&=2\sin b\sin c+\sin²c=M_s+L,\\
 D_1&=2\cos b\sin c,\quad D_2=\cos c(\sin b+\sin c),\\
 h_1&=\sin(b-c)+\sin c\cos c,\quad h_2=h_3=\cos b\sin c,\quad
 \Theta=(\ln v)'=h_1+2h_2,\\
 b'&=-S+(c-b)D_2-2L,\qquad c'=-S+\tfrac12(b-c)D_1+2L,\\
 L'&=L(2h_1-4h_2),\qquad M_s'= -2M_s\Theta .
 \end{split}
\]
At z=0 take b=c=π/2, L=w, M_s=3−w, and regular positive triads with v_B specified by the earlier construction. The original Hamiltonian preserves the constraint. Its solutions extend through every finite proper time by the bounded-log-triad and bounded-affine-phase estimates in the paired note. In particular M_s>0 at every finite time. They have exact reflection symmetry b(-z)=π−b(z), c(-z)=π−c(z), a_i(-z)=a_i(z). We first prove the future asymptotics, then use this reflection.

## 1. A genuine invariant region following the wall+bounce

For 0<w≤1/2, initially b'<c'<0 since b'(0)=−3−2w and c'(0)=−3+2w. Along the future solution consider the region
\[
 0<c<\pi/2,\qquad -\pi/6<b<c,\qquad 0<L≤1/2,\quad S=M_s+L>0 .
\]
It is entered immediately after z=0. The strict inequalities remain valid at every positive finite z:
* At b=c the difference derivative is b'−c'=−4L<0, pushing back into b<c.
* c=0 would imply S=0 against M_s>0. At b=−π/6 one has S=\sin c(\sin c−1)≤0, again impossible.
* In the region, if b≥0 then h1=\sin b\cos c+\sin c(\cos c−\cos b)≤\sin c\cos c≤h2. If b<0, the positive constraint implies \sin b>−\sin c/2, hence |b|<c so \cos b>\cos c and h1<0<h2. Thus always h1≤h2 and h2>0. Consequently L'/L=2h1−4h2≤−2h2<0, and wall contribution decreases with proper time.
* At c=π/2 with b≥0, c'≤−S+2L≤−1+2L<0 after the initial time because L has strictly decreased. At c=π/2 with −π/6<b<0, the exact c'≤1−S−(π/2-b)\cos b. Since 1−S=−2\sin b≤1 and (π/2-b)\cos b≥π√3/4>1, this is strictly negative. Thus this upper phase boundary is invariant. These inward boundary signs and continuity provide the invariant region even though the full wall term is nonzero throughout its derivation.

The region also applies if entered at any later time with the stated strict shape inequalities and 0<L<1/2, regardless of the initial value of w. This extension will be used below.

In the invariant region, the actual volume rate is
\Theta=\sin b\cos c+\sin c(\cos b+\cos c)>\sin c(\cos b+\cos c/2)≥h2>0
(the inequality uses S>0). Later c is uniformly bounded away from π/2: choose any positive time with L≤L_1<1/2. At c=π/2 the just-established strict bounds are uniform over b∈[−π/6,π/2]; by compactness c' is bounded above by a negative constant in a fixed neighboring strip. Hence eventually c≤c_max<π/2. As |b|≤c in the region, h2 is then uniformly comparable from below to c, and Θ≥h2. If ∫_0^∞c dz were finite, the volume rate also bounded above by a constant times c would make v tend to a finite value, so M_s would stay positive. But c has bounded derivative in the invariant region, and finite integral of c≥0 would force c→0 and hence S→0 (since |b|≤c), a contradiction. Therefore
\[
 \int^\infty c(z)\,dz=\infty,\quad v\to\infty,\quad
 L\to0,\quad M_s\to0 .
\]
Indeed integrate the bounds on Θ and L'/L. To prove c→0 pointwise, fix any ε>0 in its range. If c≥ε and b≥0, then c'≤−\sin² c+2L, eventually uniformly negative. If c≥ε and b<0, then c'≤(b−c)\cos b\sin c+2L≤−ε\cos(c_\max)\sin ε+2L, also eventually uniformly negative. Thus it enters and cannot leave every small c subregion for sufficient late time. Consequently c→0 and b→0. This gives actual approach to the low-curvature branch, not an imposed previous/future Kasner regime.

## 2. Exact monotone ratio and strict negative final radial exponent

Define r=b/c, \ell=L/c² at late times. By \sin b>−\sin c/2 and 0<c<π/2 we have r>−1/2 when b<0 (since sin(c/2)=sin c/[2 cos(c/2)]>sin c/2); also r<1. The exact ratio numerator simplifies to
\[
 c\,r'=(1-r)\mathcal B-2(1+r)L,\quad
 \mathcal B=-S+cD_2+\tfrac12bD_1
 =\sin b(c\cos c-\sin c)+
  \sin c(b\cos b-\sin b)+\sin c(c\cos c-\sin c).
\]
Its uniform small-c expansion over −1/2≤r≤1 is
\[
 \mathcal B=-\tfrac13 (1+r+r³)c^4+O(c^6).
\]
Here 1+r+r³≥3/8 strictly on the interval (monotone polynomial). Hence for all sufficiently late times \mathcal B<0, and r'≤−\ell c<0 since 1−r≥0, 2(1+r)≥1. The ratio has a limit r_*≥−1/2 and ∫^\infty \ell c\,dz<∞. These inequalities use the exact wall force; dropping it would lose the mechanism.

The uniform actual low-curvature equations are obtained by Taylor-expanding the bounded sine/cosine functions with b=rc:
\[
 \begin{split}
 c'&=[-(r+2)+2\ell]c²+O(c^4),\\
 \Theta&=(r+2)c+O(c³),\\
 (\log\ell)'&=4(r-\ell)c+O(c³).
 \end{split}
\]
The error bounds are uniform over the compact ratio range; wall terms appear exactly and not in the error. Since r≥−1/2 and c→0, eventually c'/c≤−c+2\ell c. Define Q(z)=\exp[-2\int_{z_0}^z\ell c\,ds], positive with nonzero limit by the finite integral. Then (cQ)'/(cQ)≤−c≤−cQ, implying cQ=O(1/z), hence c=O(1/z) and ∫ c³ finite. Also \ell is bounded by the constraint since L≤S=O(c²). The same c equation gives c'≥−C c² and hence c≥const/(1+z) for sufficiently late time.

We can now exclude a nonnegative final r. If r_*≥0 then eventually r≥0 by monotonicity, and (\log\ell)'≥−4\ell c−C c³. The RHS has finite integral, so \ell stays bounded away from zero, contradicting ∫\ell c<∞ with ∫c=∞. Thus r_*<0 strictly. Then for sufficiently late time (\log\ell)'≤−ε c for some ε>0. The lower bound c≥const/(1+z) proves a polynomial decay \ell=O(z^{-β}) for some β>0.

Finally the upper endpoint r_*=−1/2 is excluded by the actual massless scalar. Since
\[
 (\log(vc))'=\Theta+c'/c=2\ell c+O(c³)
\]
has an absolutely integrable RHS, v c→V_c>0. Then M_s/c²=[κγ²λ²P_φ²/2]/(vc)² has a strictly positive limit. Dividing the full constraint by c² gives
\[
 1+2r_*=\lim(S/c²)=\lim(M_s/c²)+\lim\ell
    =\frac{\kappa\gamma²\lambda² P_\phi²}{2V_c²}>0 .
\]
Therefore the final interval is exactly −1/2<r_*<0, not a conditional bound that allows a vacuum limit despite the nonzero matter.

## 3. Actual Kasner asymptotics and complete symmetric scattering

The phase equation implies (1/c)'→r_*+2>0, so z c(z)→1/(r_*+2). Also from the exact ratio numerator and the bounded expansion, |r'|≤C(c³+\ell c) for late z. Using the polynomial \ell decay and c=O(1/z) yields
r−r_*=O(z^{-β}+z^{-2}), replacing β by a smaller positive exponent if convenient. Integrating (1/c)'=(r_*+2)+O(z^{-β})+O(z^{-2}) then gives
c(z)-[(r_*+2)z]^{-1}=O(z^{-1-\eta}) for some η>0 (at a borderline logarithm choose smaller η). The true rates expand as h1=b+O(c³), h2=c+O(c³), hence
\[
 h_1(z)=\frac{k_1}{z}+O(z^{-1-\eta}),\quad
 h_2(z)=h_3(z)=\frac{k_2}{z}+O(z^{-1-\eta}),\quad
 k_1=\frac{r_*}{r_*+2},\quad k_2=k_3=\frac1{r_*+2}.
\]
Integration gives actual positive constants A_i with
\[
 a_i(t)=A_i|t|^{k_i}\,[1+O(|t|^{-\eta})]\quad (t\to+\infty),\qquad
 -1/3<k_1<0,\quad k_2=k_3>0,\quad \sum k_i=1.
\]
Changing dimensionless time to proper t only changes A_i. The curvature contribution dies relative to the scalar/low-curvature phase scale as \ell→0; indeed a_1 decays with the strict negative exponent. The massless clock is monotone and asymptotically logarithmic since v∼const·|t|; its coefficient satisfies the classical massless Kasner relation via the just-derived limiting constraint. The exact reflection a_i(-t)=a_i(t) makes the incoming past endpoints have the same A_i and the same exponent triple. Thus the actual combined curvature-wall/holonomy bounce scattering for this symmetric family is identity on the spatial Kasner exponents; the scalar logarithmic coefficient reverses sign between the ends because φ is odd. This does not treat the wall and bounce as separate events or assert the isolated-reflection formula for this overlapping orbit. It gives the actual two-sided scattering observable with all curvature terms retained.

## 4. The global result extends past the local directional bifurcation

At w=1/2, choose any sufficiently positive finite z_* at which the proven solution strictly lies in the invariant region and L<1/2. The original analytic Hamiltonian flow at z_* depends continuously on its parameter w and remains on the original constrained LRS family. Hence there is an interval w∈(1/2,1/2+\delta_0) with \delta_0>0 sufficiently small for which the actual symmetric solutions at z_* enter all the same strict inequalities. The invariant-region and entire future asymptotic argument above then applies with the same reflection to their past. This gives a nonempty open interval of curvature strengths strictly above the local threshold, with the genuine nearby double directional minima/central directional maximum and still complete two-ended spatial Kasner scattering. We do not claim \delta_0's optimal value or that every w<3 has this asymptotic. Both the analytic past/future Kasner comparison and explicit local overlap now hold on the same actual full dynamical model, not merely a formal juxtaposition of two separated maps.

## Verification boundary

BianchiIIOverlapKasnerScattering.lean checks independent finite exact algebra for the original LRS volume/curvature rates, exact ratio numerator and sine bracket, uniform cubic leading sign, and leading phase/wall/volume normalized identities and Kasner sum. The global invariant-region argument, integrability, exponent limit, physical solution and asymptotic scattering are the analytic proof here, not yet claimed kernel-checked. No full build; the prior local Bianchi II result and independent global proof keep their scopes separate.