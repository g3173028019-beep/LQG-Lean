[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The center sector: a measured Z₂ lattice gauge specification

For the actual real signed Han vacuum, growing physical even tori,
fixed gamma and t in the certified band with eta(t) != 0, let
q=|eta(t)|. For original compact links set sigma_p=sign Re tr(U_p)/2;
this means the sign of the real half-trace (values ±1). Ties have
zero compact Haar measure. For any fixed finite collection S of links,
flip their central signs by xi∈{±1}^S; keep boosts and all other
links. Let N_S(xi X) count the negative measured plaquette signs among
all faces incident on S. Then the original SIGNED expectation I_m
satisfies, for every test |F|≤1 on any specified fixed patch,

 I_m(F) = I_m(K_S F)+ O_{S,patch,t,gamma,ε}(m^(−1+ε)),
 (K_S F)(X)= Σ_xi q^N_S(xi X) F(xi X) / Σ_xi q^N_S(xi X).

One can insert any additional bounded flip-invariant observable by
multiplying F, still on the fixed enlarged patch. This is a real
positive *conditional orbit kernel*, not an assumption that the
whole signed path measure is positive. It is the finite-volume,
finite-link conditional specification of 4D projective center-flux
Z₂ Wilson gauge theory with beta=−(1/2)log q, not a fit, and not
independent plaquette signs. We claim neither uniqueness of the
infinite-volume center Gibbs phase nor tightness/positivity of every
signed marginal. It complements the unique projective law in
continuum-han-projective-law.md.

**Physical derivation, without assuming an independent center action.**
Write Q_p=d([U_p],1)^2+Σ_v min(D_v,1)^2 for the four incident sites.
Its fixed local signed TV moments of arbitrary a>0 are
O_ε(m^(−a+ε)). It is unchanged under any link center flip. On a fixed
sufficiently small Q_p neighborhood, for every spin label n=2j≥1,
w_n=sigma_p^n z_n denotes the actual centered, compressed real row.
There is a uniform-in-n bound

  0≤1−w_n ≤ C_gamma (n+2)^2 Q_p.                   (1)

Here is one explicit verification. At an arbitrary relative half-frame
g=P_i^{-1}P_j, its polar rapidity and the distance of its compact
polar factor to 1 are each O(D_v): both P's differ from identity
by O(D_v), since one frame/site is pinned, and polar decomposition
is smooth there. Write the KAK factor as a compact conjugate
of the axial pure boost followed by that small compact polar factor.
Compression respects left/right K rotations. In the actual symmetric
axis chart the magnetic matrix is diagonal, a normalized positive
beta integral with kernel

 K=exp[(iρ/2)log(A(r,u)/A(−r,u))]
       / [A(r,u)A(−r,u)]^((n+2)/2),
 A=cosh r+u sinh r, |u|≤1, rho=gamma(n+2).

This is the unmodified Han corner (BoostJetFactor.magnetic_factor;
r=half rapidity). A(r)A(−r)=1+(1−u²)sinh²r and
|log(A(r)/A(−r))|≤2|r|. Bernoulli/mean value and 1−cos x≤x²/2 yield
0≤1−Re K≤C_gamma(n+2)^2 r² for |r|≤1. For a spin-n compact factor
at distance d from 1, the corresponding real-trace loss is ≤ C n²d²:
each magnetic torus angle has magnitude ≤n times the fundamental
angle. Pull out the actual compact transports, leaving conjugates
of the small corner matrices and the final compact word sigma_p U_p.
A normalized trace loss L(C)=1−Re tr C/(n+1) for contractions obeys
L(AB)≤2(L(A)+L(B)): ||I−A||_HS²≤2(n+1)L(A); expand
(I−A)(I−B) and bound the cross term by half the two squared norms.
A fixed number of factors proves (1) with one constant for all n.
This second-order *real trace* estimate matters: the error is order
m^{-1+ε}, not just m^{-1/2+ε} from operator Lipschitz estimates.

Let ell=m−N_1 be the depletion from the fundamental condensate.
Actual cap 3m+1 implies Σ_{n≥2} n(n+2)N_n ≤3ell+1.
On the good neighborhood w_1≥100/101. Telescoping the higher spin
product using |w_n|≤1, (n+2)^2≤2n(n+2) for n≥2, and bounding
1−w_1^ell≤ell(1−w_1), give

 |(Π_{n≥2}w_n^N_n)/w_1^ell−1|
      ≤ C_gamma (ell+1) (101/100)^ell Q_p.

The actual positive occupation measure before spin insertions has
uniform bounded moment E[(102/100)^ell]. Since
sup_ell (ell+1)(101/102)^ell<∞, insert either real parity tag in this
expectation at the same cost. Thus the normalized face amplitude
divided by |z_1|^m equals 1+O(Q_p) on the plus face and
chi_m+O(Q_p) on the minus face, uniformly in m, where the *actual*
signed residue chi_m=F_{3m+1}(−1)/F_{3m+1}(1)
=(-1)^m eta(t)+O(theta^m), theta<1, from PhysicalCenterBalance.
This remains valid for all center-flipped representatives: a flip
multiplies the n-th spin row by (−1)^n on its affected plaquettes.
The magnitude |z_1|^m can be tiny but cancels exactly on every orbit.

On the good neighborhood (sum of Q_p over S's incident faces below
a fixed sufficiently small number), every |face quotient| is bounded
below by c_t>0. The number of sign-toggled faces under any xi is
even: each distinct flipped link is incident on six faces and
coincident toggles cancel in pairs. Consequently the number of
negative faces modulo two is constant on an orbit. Products of the
real face quotients have COMMON sign, even on the unfavorable parity
where chi_m<0. Orbit averaging, keeping the other faces exactly,
is therefore a positive finite kernel there. Its probabilities differ
from the normalized q^N_S by at most C_{S,t}(Σ Q_p+theta^m), uniformly
in xi. The equality for the exact orbit kernel inside the good set is
ordinary Haar change of variables for each center flip. After this
equality all errors are integrated against the TV of ONE local signed
marginal: not global |W|. On the invariant bad set, both |F| and
|K_S F|≤1; the variation there is O(m^{-A+ε}) for arbitrary A by
the measured Q_p moments and a fixed positive threshold. This proves
the stated physical Ward estimate.

**Readout.** For one link put k=#negative faces among its six incident
faces. The heat bath chooses the unflipped orientation with probability
q^k/(q^k+q^(6−k)); its complementary orientation has 6−k. In
particular I_m(1_{k=6})=q^6 I_m(1_{k=0})+O_ε(m^(−1+ε)), also
with bounded flip-invariant spectators. The projective flat limit
therefore CANNOT additionally have all fundamental plaquette signs
identically positive: for signed local variation a_m on {k>0},
1−a_m≤I_m(k=0), I_m(k=6)≤a_m give
liminf a_m ≥ q^6/(1+q^6)>0. This is variation, not an unconditional
defect probability estimate. No macroscopic Wilson area or compensated
double-box vacuum noncollapse follows yet.

Stock proof HanLocalCenterHeatBath, a7c953c4, checks complex Frobenius
cross estimate in arbitrary finite dimension, signed occupation product
deficiency, even-star Casimir phase cancellation and local variation
obstruction. The real analytic proof is detailed above; the old
Mathlib installation has not been rechecked this cycle.
