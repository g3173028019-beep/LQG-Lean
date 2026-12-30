[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Nondegenerate compact curvature readout of the original signed Han box

In addition to the seven noncompact Gaussian modes, an entire family
of microscopic compact curvature currents now has a fixed joint law.
Use the boost-dressed compact links U' of continuum-han-physical-boost-
gaussian.md. Take any finite family of finitely supported real
three-color link 1-cochains a on Z⁴ and put ω=d a (ordinary oriented
cubical coboundary). On a bounding fixed box transport compact
plaquettes to one root using a tree of U'. Set
 F_{p,m}=sqrt(m) log_vec(sigma_p h_v U'_p h_v^{-1}), where
sigma_p is its nearest center and log_vec uses exp(i f·σ/2).

Under the ORIGINAL real signed vacuum on physical growing even boxes,

  X_a=Σ_p F_{p,m}·(da)_p
       → centered joint Gaussian,   Cov(X_a,X_b)=4 Σ_p (da)_p·(db)_p.

Thus the single oriented dual-divergence current J_e=(d*F)_e,
a signed sum of six actual transported face curvatures, has three
independent color components of variance 24. Two distinct edge-current
components have covariance +4 or −4 if their signed stencils meet
in one face, zero if they share none. This is not the false statement
that plaquettes are independent. The linear Bianchi identity dF=0 also
holds on every fixed cube in the local limit. Changes of bounded
root paths alter each F by o(1), since projective plaquettes converge
to 1 and center factors disappear in the adjoint action. Arbitrary root
gauge rotates all three colors together; current lengths and scalar
products in this statement are gauge invariant.

**Actual Ward identity, not postulating Maxwell dynamics.** Enclose
all touched faces in a larger finite cube with a collar where a=0.
Choose a rooted spanning tree T containing a tree of the connected
boundary collar. Add a scalar coboundary to a to set all its T-edge
values to zero: integrate a along T; the potential can be chosen
zero on the entire collar and off the cube, hence still has finite
support and leaves ω=da unchanged. The same T handles any fixed
family by changing representatives separately. Gauge U' to the tree
frame h_v; G_e=h_v U'_e h_w^{-1} equals 1 on T. Holding these tree
links fixed, on the remaining finitely many changed chords make the
exact Haar translation

       G_e → exp(i t a_e·σ/(2 sqrt(m))) G_e.

Reversing an edge takes its inverse. This transformation preserves
the full ORIGINAL product integration measure at fixed boosts; the
dressing which preceded it also preserved that measure. It does not
require inversion of a Faddeev–Popov determinant. Only finitely
many face weights are affected. All seven boosts and all tree links
remain unchanged. On the local good set, all relevant boosts have
size O(log m/sqrt(m)) and projective compact plaquette distances are
O(log m/sqrt(m)). The same is then true for every gauged compact
chord using its tree-path filling. The signs of affected plaquettes
are stable under the fixed translation, while the Baker–Campbell–
Hausdorff expansion in this common frame gives

       F'_{p,m}=F_{p,m}+t(da)_p+O_{B,a,t}((log m)^2/sqrt(m)).

The noncompact residual fundamental corner E in the dressed word is
I+O((log m)^2/m), and its real trace at order two is the *scalar*
magnetic leakage from its two boosts. Conjugation by the compact
partial paths leaves that trace unchanged and proximity of the
remaining compact product to the center costs O((log m)^3/m^(3/2)).
The face log thus has compact part −|F_{p,m}|²/8, plus the
boost leakage term which cancels between the two integrands.
The higher-spin occupation prefactor on each face is its actual
nonzero central coefficient up to O((log m)^2/m). That coefficient
also cancels. The translated finite local weight ratio is consequently

  exp{−[2t X_a+t²||da||²]/8}
       · [1+O_{B,a,t}((log m)^3/sqrt(m))].

On the bad set never divide the original signed integrand: use the
exact inverse Haar change of variables for the translated part. The
complement of either good set has local signed variation O_A(m^−A)
for every A by the uniform tails; a fixed translation changes the
compact threshold by O_{B,a,t}(1/sqrt(m)). All exp(C|F_{p,m}|)
are uniformly integrable against the variation of one common fixed
local marginal, by the sub-Gaussian center-distance tails and the
fact that a projective principal angle is bounded even when a boost
escapes. Hölder controls the exponential readout on the discarded
bad set. Hence for every fixed real t,

 I_m[exp(−t X_a/4)]=exp(t² ||da||²/8)
                 +O_{B,a,t}((log m)^3/sqrt(m)).

The same identity with the right side multiplied by I_m(H) holds for
any bounded local spectator H invariant under these chord translations
(e.g. fixed tree fields and all raw boost fields), as well as center
flux signs which are invariant on the good set. Constants depend
only on the spectator's finite support and uniform bound. Laplace
uniqueness for finite signed measures with exponential moments plus
uniform TV/tightness (not an unjustified probability-limit argument)
now determines the stated joint Gaussian weak limit using arbitrary
real linear combinations. For dF=0, expand the exact nonabelian cube
identity in the same tree gauge: six transported center signs have
product +, transport conjugations differ from ±I by O(log m/sqrt(m))
and all commutator errors vanish after the sqrt(m) scaling.

**Boundaries.** This fixes only the tested dA sector of the microscopic
dressed compact curvature and its Bianchi constraint. It does not fix
possible stationary harmonic/background flux, all individual
fundamental plaquette fluctuations at finite physical scale, the
SU(2) continuum Yang–Mills measure, or the signed physical vacuum
double ratio. At fixed nonzero lattice momentum the Maxwell
identification is a distributional statement on such test cochains;
it is not identification of particle states or a graviton pole.

Stock HanMaxwellExactProbe b8d15123 verifies actual oriented stencils,
examples of all four covariance cases, exact cubical closedness d²=0
and Gaussian action shift. Nonlinear Haar translations, error
bounds and signed Laplace uniqueness above are analytic.
