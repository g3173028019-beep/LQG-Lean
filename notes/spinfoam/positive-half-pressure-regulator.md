[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A smaller genuine finite CP pressure regulator from the untruncated positive principal state

Use the original matched reflected h family, with all 24 puncture spin dimensions comparable to J, and its exact full self-adjoint CP transfer Phi=F T_h F in the ordinary true half-HS algebra. Write rho=||Phi||>0 for the actual complete pressure. The untruncated PSD norm eigenoperator Y has ||Y||_2=1 and Phi Y=rho Y. We prove a sharper *pressure* approximation via a genuine finite CP half-cap compression, plus an actual finite-source near-principal spectral certificate. There is no assumed uniform gap, and neither this regulator nor its resulting finite state is inserted into the ordinary repeated physical map.

## 1. True CP finite cap compression

Take the actual half color budget K=2I+C of growing-perron-half-budget.md, where I is the sum of 15 real internal dimension logs, C the sum of six genuine common seam logs. Use the real half projection Q_L onto K<=L, including every physical compact tag. The finite cap projection

    B_L(X)=Q_L X Q_L

is orthogonal on the full HS space and completely positive in that half algebra. It preserves the genuine seam blocks, as does the original reflection phase F. Thus Phi_L=B_L Phi B_L restricted to its finite range is self-adjoint and CP (both regarded on the half algebra and as a bounded Hilbert operator). Its pressure rho_L=||Phi_L|| is its positive top, and 0<=rho_L<=rho. No h or spin cutoff occurs inside the previously established Phi before this explicit endpoint regulator. For two retained half matrix indices, K_left,K_right<=L, their true common physical full cap budget M=(K_left+K_right)/2<=L. Consequently B_L is a subprojection of the actual ordinary full cap projection P_L.

If one merely wants a full operator norm comparison Phi_L≈Phi, every omitted B_L component has either K_left>L or K_right>L, implying M>L/2. This gives the straightforward ordinary omitted full tail at L/2, not at L. The positive norm state permits a substantially stronger estimate of the pressure itself.

## 2. Positive block and Rayleigh proof using the FULL exact principal Y

Let tau_L denote a proved upper on ||(I-P_L)Phi|| from the actual original absolute full shell estimates. In the comparable h family we have

    tau_L <= C J^-3 (1+H+L)^B 2^(-L/9),     H=floor(log2 J).

For the genuine full Y, ||(I-P_L)Y||_2<=tau_L/rho. In the ordinary true half block decomposition relative to Q_L, write

    Y=[A B*; B C],   c=||C||_2,   a=||A||_2.

Both diagonal corners are PSD, a,c<=1, and the double high block C has both K indices>L, so all its actual entries satisfy M>L. Hence c<=min(1,tau_L/rho). The positive-block factorization/Schatten Cauchy proof already established gives ||B||_2²<=ca. Thus the actual HS projection error is

    d² = ||Y-B_L Y||_2² = c²+2||B||_2² <= 3c.

If B_L Y is nonzero, normalize U=B_L Y/||B_L Y||_2. This is a true finite-support positive HS state. Orthogonality of the projection gives |<Y,U>|²=1-d². Since Y is an exact unit eigenvector of the genuine full S=Phi/rho at +1 and the rest of S has lower spectrum >=-1, splitting U along Y and its perpendicular gives

    <U,S U> >= (1-d²)-d² = 1-2d².

On this finite support the Rayleigh pairing with Phi_L equals the exact full pairing with Phi. The finite positive top is at least this value times rho. Therefore

    0 <= rho-rho_L <= 2 rho d² <= 6 tau_L.                    (1)

If B_L Y=0 then d²=1<=3 tau_L/rho, so (1) follows directly from rho_L>=0. No simplicity or approximation of the true principal vector was inserted into the proof; the actual PSD full eigenoperator supplies a variational trial for the finite CP half pressure. In particular the *raw absolute pressure error* uses the actual omitted full tail at L, not L/2.

## 3. Concrete sufficient true cap budgets and actual near-principal finite sources

At matched h, rho>=cJ^-48 so (1) bounds the relative pressure error by C J^45 (1+H+L)^B 2^(-L/9). Put u=log2(1/delta), 0<delta<1. For fixed large C1,C2 choose

    L=ceil(405H+9u+C1 log2(2+H+u)+C2).

Then (1) ensures rho_L/rho>=1-delta. Up to fixed log and constant allowances this uses 405H, instead of the 810H necessary in the straightforward norm estimate from the omitted B_L endpoint at L/2. Its actual cap range lies in P_L with true cap rank <=const J^24 2^L(1+L)^36, so the sufficient finite cap rank is at most

    const J^429 delta^-9 polylog(J/delta).

The underlying ordinary half rank is at most const J^(1269/4) delta^(-27/4) polylog(J/delta), by exactly the seam-weighted rank bound. These are conservative theoretical regulators, not claims of a tractable numeric matrix of that size.

Let V>=0 be a unit true finite-cap principal state of Phi_L at rho_L. Its embedding is an actual physical cap source, and <V,S V>=rho_L/rho>=1-delta, because it lies in B_L's range. By the true spectral theorem for S and scalar inequality (1-lambda)^2<=2(1-lambda) for -1<=lambda<=1,

    ||(I-S)V||_2 <= sqrt(2 delta).

For every epsilon>0 the probability of its true FULL spectrum below 1-epsilon obeys

    ||1_(S<1-epsilon) V||_2² <= delta/epsilon.

These are actual near-principal finite-source certificates against the original complete S, not eigenvector convergence in a nonexistent assumed uniform gap. A finite CP eigenvector with this verified Rayleigh lower is therefore a constructive family of finite-support genuine sources with most norm on the desired actual positive near-top window. It need not be a regular geometrical coherent state.

Any additional ordinary radial spin regulator can be compared separately by the already proved full absolute radial tail; for example true total radial budget R has raw omitted norm <=C J^(-11/5)poly(H,R)2^(-4R/15) in the comparable family. If the radial regulator itself is not CP under its chosen joint ordering, use the largest self-adjoint eigenvalue of the finite regulated half-cap matrix and a rigorous operator perturbation bound, not a false positivity assumption. If its raw radial error is tau_R, then its largest eigenvalue ell satisfies

    ell-tau_R <= rho <= ell+tau_R+6 tau_L.

All ordinary noncompact Lorentz integrals of the retained finite physical labels still require their genuine analytical or numerical evaluation/error controls. We do not report an evaluated finite eigenmatrix or a new exponent for the actual unknown rho_h, only this concrete and strictly improved pressure certificate with the original model unchanged.

PositiveHalfPressureRegulator.lean checks the true full/half retained-budget implication and cleared regulator rank exponents. Complete positivity of B_L, the actual untruncated PSD Rayleigh argument and genuine full spectral residual estimates are analytical as above.
