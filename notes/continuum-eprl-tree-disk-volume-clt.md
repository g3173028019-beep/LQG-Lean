[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A strict central limit law for the genuine physical comb-cut volume

CP16 continuum #343. On the exact full positive zero-exterior comb-disk amplitude and its real entire spacelike-cut intrinsic volume of #342, the macroscopic volume density not only satisfies a law of large numbers: its actual finite-graph quantum measurement distribution has nondegenerate Gaussian fluctuations at the square-root number-of-centers scale. Proof uses the characteristic marked transfer made from the original vertex matrices and their real quantum volume spectral insertion, its true weighted Hilbert–Schmidt regularity, the isolated physical Perron branch, and the exact original finite end leaves. This is a controlled statistical coarse-graining of one actual geometric observable at fixed Planck normalization; not a Gaussian ansatz for the entire original dynamics or a proper-time/continuum conclusion.

## Physical characteristic transfer, all inner labels and quantum spectral outcomes retained

Use the original complete positive comb partition Z_n=<u,B^n u> with its actual degree-three center matrix V_3(p;j,k,l), original center p sum and actual side u(l) factor. As in #342, the cut volume on each actual center tetra is the positive intrinsic flux-cubic operator, and every other actual cut tetra is a leaf with identically zero volume. The normalized physical mark on a given spine pair j,k comes from spectral insertion of that operator into the genuine trace V_3^m, keeping the actual p,l summation. Denote the resulting finite positive unnormalized measure on actual volume outcomes nu>=0 by W_(jk)(dnu), so B(j,k)=∫W_(jk). Define the matrix
\[
 B(t)_{jk}=\int e^{it\nu}W_{jk}(d\nu),
 \qquad B_r(j,k)=\int \nu^r W_{jk}(d\nu),\quad r=1,2.
\]
This is precisely the original full center trace with e^(it V_geom) spectral insertion and ordinary original side-leaf and face weights. In particular no Gaussian mark, independent auxiliary noise, or prescribed classical volume is added. The real numbers t are ordinary characteristic-function parameters of the intrinsic physical volume operator.

The previously established true marked majorants at m>=10 give B_r Hilbert–Schmidt for r=1,2, since volume squared scales at most as the cubic maximum spin and the exact original summed marked kernel has the inverse-max envelope at least 2. Pointwise \(|B(t)_{jk}|\le B(j,k)\). Dominated convergence of the squared Hilbert–Schmidt sum proves B(t) is twice continuously differentiable in this norm for real t and
\[
 B'(0)=iB_1,\qquad B''(0)=-B_2.
\]
Indeed differentiate each finite-spin spectral insertion (including its unbounded spin summation controlled by its actual mark moments); first and second entry derivatives are dominated by B_1 and B_2, respectively. Their squares are summable over the entire actual spine label basis. No unproved exponential moment or holomorphic dependence on a complex t is needed.

The moment matrices B_r are also real symmetric. The two actual spine legs j,k are interchangeable in the native degree-three high-path graph by exchanging their actual intermediate bivalent nodes. Invariant basis permutation on the center Gauss space is unitary, and the original integrated V_3 is correspondingly conjugated. Write the intrinsic volume using the actual triple of legs p,j,k (any fixed conventional positive orientation factor is unchanged); swapping j,k exactly reverses the cubic Q sign since angular momenta on distinct legs commute. Thus sqrt(|Q|) and its spectral projectors transform under this unitary permutation without sign. The original side-leaf factor and p sum are unchanged. Consequently the spectral-outcome measure W_(jk) is the same under j<->k, including its actual full quantum invariant trace, which proves symmetry. This is needed for the positive resolvent variance below; a general asymmetric mark would require a separate proof.

For the actual finite comb law, the characteristic function of total cut volume is exactly
\[
 \mathbf E_n e^{it V_{{\rm cut},n}}
 =\frac{\langle u,B(t)^n u\rangle}{\langle u,B^n u\rangle}.
\]
Every one of the n true center tetra measurements is represented by its own true spectral insertion; the n+2 leaves have zero volume. This equality follows from the full positive trace law and all original complete unmeasured inner labels. It holds at each finite n, not just at an asymptotic stationary state.

## Isolated physical eigenvalue and genuine second cumulant

Let rho be the strictly positive Perron eigenvalue of the actual symmetric compact B, psi its normalized strictly positive eigenvector and theta<1 its absolute spectral gap on psi-perp as proved in #342. Put
\[
 T(t)=B(t)/\rho,\quad T=T(0),\quad M=B_1/\rho,\quad N=B_2/\rho.
\]
By operator norm C² regularity and the isolated eigenvalue 1 of T, a small fixed circle around 1 admits a rank-one Riesz projection for T(t) at sufficiently small real t. Its enclosed eigenvalue lambda(t), projection and normalized right eigenvector v(t) are C². This follows directly from differentiating the bounded contour resolvent, since for small t the resolvent is uniformly invertible on the contour by a Neumann perturbation of the T resolvent. The eigenvector normalization is <psi,v(t)>=1, and v(0)=psi. Let
\[
 \mu=\langle\psi,M\psi\rangle,\qquad
 n_2=\langle\psi,N\psi\rangle,\qquad
 h=(M-\mu I)\psi .
\]
These are the true stationary intrinsic volume mean, second moment and centered endpoint mark vector of the original positive coefficient. In particular mu>0 and \(n_2-\mu^2>0\): the actual all-zero tuple and the fully four-half-spin center witness both have positive stationary probability at the chosen fixed positive gamma, with distinct intrinsic volume outcomes. Both moments are finite by the genuine summed marked bound.

On psi-perp put \(S=(I-T)^{-1}\), a bounded strictly positive selfadjoint inverse since the entire orthogonal spectrum is within [-theta,theta]. Then h belongs to that complement. Differentiate the genuine eigenvalue equation and normalization at zero:
\[
 \lambda'(0)=i\mu,\qquad v'(0)=iSh.
\]
The second derivative gives, using the true symmetric moment matrix M,
\[
 \begin{split}
 \lambda''(0)
 &= -\langle\psi,N\psi\rangle
    +2\langle\psi,iM\,v'(0)\rangle\\
 &= -n_2-2\langle h,Sh\rangle .
 \end{split}
\]
Here the use of h instead of M psi in the last term is exact by orthogonality of S h to psi. The centered characteristic logarithm therefore has expansion
\[
 \log\lambda(t)=i\mu t-\tfrac12\sigma^2t^2+o(t^2),\qquad
 \sigma^2=n_2-\mu^2+2\langle h,Sh\rangle .
\]
Every term is written in the actual original marked transfer, not a free phenomenological fluctuation coefficient. Since S is strictly positive, the asymptotic variance is at least the strictly positive local physical volume variance. In particular there is no cancellation of the true volume fluctuations into a deterministic coarse value. Equivalently the extra term is the convergent sum of actual spatial connected volume-mark correlations on different genuine center tetrahedra (symmetry makes the incoming and outgoing functions equal); the spectral formula computes that sum without requiring separate positivity of every odd-distance correlation.

## Exact finite-boundary central limit law

For small t the rest of the spectrum of T(t) stays inside a circle of fixed radius q<1 enclosing the original non-Perron spectrum and excluding the Perron branch. Choose theta<q<1. The circle resolvent of T(t) is uniformly bounded by continuity from the original operator on the compact contour; hence the contour functional calculus yields
\[
 T(t)^n=\lambda(t)^n P(t)+R_n(t),
 \qquad \|R_n(t)\|\le C q^n
\]
with P(t) the isolated rank-one projection, continuous at zero, and the bound uniform for sufficiently small t. This uses bounded-operator functional calculus on the actual compact perturbation, not a formal Taylor expansion to arbitrary n. At zero P(0)=|psi><psi| and <u,P(0)u>=<u,psi>²>0 because of the actual positive terminating leaf.

Fix any real z and set t=z/sqrt(n). The exact finite-comb characteristic function of the centered scaled volume is
\[
 e^{-iz\mu\sqrt n}
 \frac{\langle u,T(z/\sqrt n)^n u\rangle}
      {\langle u,T(0)^n u\rangle}.
\]
The isolated eigenvalue expansion gives
\(n\log\lambda(z/\sqrt n)-iz\mu\sqrt n\to-\sigma^2 z^2/2\).
The projection prefactors converge to their identical positive actual end-leaf value; the uniform remainder is exponentially small relative to the normalized ratio. Consequently these exact original finite-graph characteristic functions converge to \(\exp(-\sigma^2z^2/2)\) for every real z. By the characteristic-function continuity theorem,
\[
 \frac{V_{{\rm cut},n}-n\mu}{\sqrt n}
 \ \Longrightarrow\ {\cal N}(0,\sigma^2),\qquad 0<\sigma^2<\infty .
\]
This directly proves the finite-boundary result and avoids assuming that its physical endpoint states are already stationary. Both mu and sigma carry the true fixed physical volume units; the coefficient was not rescaled using n-dependent G or gamma. The actual block measurement includes all original cut tetrahedra, since every genuine leaf has exactly zero intrinsic volume.

The result identifies a nontrivial controlled extensive spatial coarse observable of the original positive boundary coefficient: positive deterministic volume density at leading scale, with demonstrably nonzero Gaussian quantum fluctuations at the square-root scale, and a variance determined by the original true physical transfer resolvent. It does not assert convergence of all other spin-geometry observables to joint Gaussian laws, smooth fixed-total-volume spacetime, Lorentzian time propagation or dominance over nontrivial boundary states. It is a genuine statistical continuum of an observable in a growing spatial system, with the underlying theory, weights and unmeasured labels unchanged.

Lean EPRLTreeDiskVolumeCLT certifies the exact cumulant signs and strict variance arithmetic, including the genuine two-volume-outcome lower bound and the actual marked second-moment inverse-power budget. The spectral perturbation and characteristic-function convergence are the explicitly stated analytic proof based on the complete original positive amplitude and its verified projected transfer estimates.
