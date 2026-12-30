[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Arbitrary four SU(2) spins: the true cut readout and an unclamped limit

Let the four half-integral spins be admissible, with an actual singlet.
In the (12)|(34) pairing let u=max(|j₁−j₂|,|j₃−j₄|),
v=min of the same two, a=1+min(j₁+j₂,j₃+j₄), b=1+max of the sums.
Then n=a-u-1 is a nonnegative integer. The allowed cut spins
u,u+1,...,u+n can be genuinely half-integral. The signed triple
Q=J₁·(J₂×J₃) is dimensionless here. On X=4Q the squared bond at
cut spin k=u+s, 1≤s≤n, is

 L_s = [(k²−u²)(k²−v²)/(4k²−1)] [(a²−k²)(b²−k²)].

For normalization and the physical matrix see Johannes Schliemann, CQG
30 (2013) 235018, https://arxiv.org/html/1307.5979#S2 , eqs (2), (5)–(9).
The primary paper gives alpha for Q, not 4Q; squaring 4 alpha gives the
expression above. No AL vs RS volume normalization is read from this
formula: Q itself is the actual triple on the singlet. The two-pair
specialization u=v=0 agrees with the independent full magnetic Schwinger
derivation already checked in this project.

## Another derivation, without fitting any volumes

For a two-spin pair, put T=J₂, K=J₁+J₂ and c_j=j(j+1). The rank-one
tensor selection rule says P_l T P_k vanishes unless |l−k|≤1.
The vector component within the spin-k irrep equals alpha_k K by the
multiplicity-one spin-1 component of End(V_k). Dotting with K shows
alpha_k=(c_k+c₂−c₁)/(2c_k), k>0; at k=0 the diagonal vector is zero.
Let D_k=Σ_i Tr(P_k T_i P_(k−1) T_i P_k), a nonnegative square norm.
At the lower boundary it vanishes. Hermiticity identifies the up and down
traces, hence Casimir resolution gives
 D_k+D_(k+1)=(2k+1)[c₂−alpha_k² c_k].
Its exact unique solution (k>0) is
 D_k=[((j₁+j₂+1)²−k²)(k²−(j₁−j₂)²)]/(4k).
This vanishes automatically at the upper forbidden link and, if u_pair>0,
at the lower edge. For u_pair=0 one sets D_0=0 directly and D_1=c₂.
The finite-difference identity follows by clearing 4k(k+1); the boundary
conditions fix the normalization. The other pair, using J₃, is identical.

Each singlet |k> is the normalized invariant pairing of two V_k's.
The one-leg vector transition blocks between k and k−1 on the two sides
are proportional after duality: Hom_SU2(V_k,V_(k−1)⊗V_1) is 1 dimensional.
Their summed square norms are precisely D_k^(12),D_k^(34). Contracting
with these TWO normalized invariant pairings thus gives
 |<k−1|J₂·J₃|k>|² = D_k^(12)D_k^(34)/[(2k−1)(2k+1)].
The commutator i[K₁₂²,K₂₃²]=4Q kills the diagonal. On neighbors the
difference c_k-c_(k−1)=2k and K₂₃² off diagonal equals 2J₂·J₃, giving
the above L_s. This derivation only invokes standard two-spin SU2
decomposition and vector multiplicity; it is not a derivation from a
numerical table. The paired magnetic-kernel receipt does not automatically
make the arbitrary-spin Wigner–Eckart identification kernel checked.

## Singular tail barrier: no equal spins required

Write L_s=F_s G_s, where F_s=(k²−u²)(k²−v²)/(4k²−1),
G_s=(a²−k²)(b²−k²). G is decreasing. F is increasing because it is
k⁴/(4k²−1) times (1−u²/k²)(1−v²/k²), three nonnegative increasing
factors on k≥u+1≥1. Also F_s≥s²/4: each k²−v²≥k²−u²=(k+u)s≥ks
and 4k²−1≤4k². Similarly G_s≥a²(a−k)²=a²(n+1−s)².

Consequently the proof in unclamped-bianchi-limit.md, now relabeling
s=1..n, gives (uniformly in the other three shape parameters)
 ||T^{-1}||_F² ≤16/a²
and |Q|≥a/16 for every NONZERO actual signed eigenvalue. A possible
zero in odd dimension is not removed. n=0 has only that zero. Taking
the maximum of a over the three ways of pairing the four faces only
strengthens the bound because the spectrum of |Q| is independent
of pairing (permutations change at most its sign on the singlet).
The constant is deliberately nonsharp and this argument does not concern
a general vertex with five or more faces. This is a lower bound for
the SIGNED TRIPLE. A four-valent geometric volume scales as √|Q|.

For any fixed nondegenerate closed shape with positive base spins,
scaling by k gives a=1+k min(j₁+j₂,j₃+j₄), hence the Moore–Penrose
inverse of V_B/k^(3/2) is O(k) globally. The actual Haar-invariant
moment/functional-calculus proof in unclamped-bianchi-limit.md therefore
carries over word for word: arbitrary four NON-paired shape-compatible
spins, genuine (not regularized) Bianchi length, mean-square convergence
and all fixed inverse moments on nondegenerate coherent tetrahedra.
Small valence is essential: no all-valence or continuum statement.

**Status:** paired physical Schwinger to eigenvalue gap is kernel checked.
This general result uses the established recoupling matrix above,
independently recovered algebraically as explained, and the analytic
saddle for the final convergence in both cases.

## Direct magnetic derivation without a Wigner/6j formula

In each degree (a,b) (doubled spins) use Bargmann oscillators x,y on
the first leg and z,w on the second. The orthogonal squared Fock norm
of each monomial is the product of its four factorials. B=xw−yz.
For 0≤r≤min(a,b), put A=a−r,C=b−r,d=A+C (physical k=d/2),
and h_r=B^r x^A z^C. The total raising generator annihilates h_r,
and its weight is d. Generate its SU(2) representation by total lowering.
These representations are mutually orthogonal by different Casimir;
their dimensions Σ_(r=0)^min(a,b)(a+b−2r+1)=(a+1)(b+1) exhaust the
magnetic product. The elementary sl₂ ladder proves dimension d+1 and
positivity: [E,F]=H and E h=0, Hh=dh give E F^t h=t(d−t+1)F^(t−1)h;
B is invariant and no y/w degree can exceed d under lowering x^Az^C.
This gives a direct product decomposition and a complete, not restricted,
four-spin singlet when the two pair spectra overlap.

Write D=∂x∂w−∂y∂z, the exact Fock adjoint of B. Direct derivatives give
 D(B^r x^A z^C)=r(A+C+r+1) B^(r−1)x^A z^C.
Thus N(a,b,r)=||h_r||²=r! A! C! (A+C+r+1)!/(A+C+1)!.
The actual raising on leg 2 gives z∂w h_r=r h_(r−1); on leg 1 it is
−r h_(r−1), with the old fixed a,b (the residual A,C both increase by
one). This already measures the up-transition normalization without any
Clebsch–Gordan table.

More explicitly, embed the auxiliary homogeneous spin-d/2 polynomials
in the pair magnetic space by I_r: X^d ↦ h_r and extend by lowering.
The induced Bargmann norm factor is N(a,b,r)/d! (unitarity and irreducibility,
or the same elementary ladder norm recursion). The projected one-leg
up-transition operator from d to d+2 has its three components exactly
 c(X²,−XY,−Y²) as multiplication, in order (J_+,J_z,J_-),
with c=r or −r in these unnormalized auxiliary coordinates. Indeed weight
forces J_+ to send X^(d−h)Y^h to c_h X^(d+2−h)Y^h. Commutation with
total X∂Y gives h c_h=h c_(h−1) for h>0. Thus c_h=c_0, and commutation
with total Y∂X successively fixes the other two components. Boundary
projections commute with total rotations, as they project individual
Casimir eigenspaces; no reduced-matrix-element convention is needed.

For the scalar crossed dot J₂·J₃, the up-up part on the two auxiliary
pairs therefore multiplies the polynomial by −c_A c_B [XW−YZ]²/2.
The singlet at common d is [XW−YZ]^d, unique by the ladder conditions;
its auxiliary squared norm is d!(d+1)!. Hence in the *physical* singlet
basis unnormalized by this factor D has upwards coefficient −c_Ac_B/2,
and normalized squared coefficient is r_A² r_B²/4 times the ratio
 of [N(a,b,r_A)N(c,e,r_B)(d+1)] between the new and old cut spins:
 N_total(d)=(N_A/d!)(N_B/d!)d!(d+1)!=(d+1)N_A N_B.
This yields the previous reduced-strength expression directly. The
diagonal Casimir commutator kills the undetermined diagonal of D.
The absent transitions |k−l|>1 follow from the vector selection theorem
(alternatively highest-weight multiplication and elementary ladder).
This proves the full generic matrix on paper, independently of its
published formula, and explains why testing just one or two spins is
not sufficient. The full embedding-to-four-magnetic equality is not
labeled as a Lean theorem unless its implementation verifies every step.
