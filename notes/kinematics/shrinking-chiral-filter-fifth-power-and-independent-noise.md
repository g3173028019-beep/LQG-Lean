[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Can a shrinking branch window repair AL chiral spin transport?

Companion to real-barbero-to-chiral-spacetime-holonomy-and-al-growth.md. It gives a **positive** smooth-data convergence for every window below and an exact probabilistic trichotomy on the true AL projective path field. This deals specifically with mesh-dependent regularization, which was excluded from the previous fixed-rule obstruction.

On a path of fixed length take $h\sim L/N$, $\delta_N\downarrow0$, $h/\delta_N\to0$. For $H=UV^{-1}=\exp(i\theta\mathbf n\cdot\sigma)$ replace the principal chiral boost by
$$B_N(H)=\exp[-y_N(\theta)\mathbf n\cdot\sigma],\qquad y_N(\theta)=\theta f(\theta/\delta_N)/\gamma,$$
where $f$ is bounded, compactly supported and equal to one on a neighborhood of zero. As before multiply by the known smooth intrinsic transport $V$ on each subedge. Every smooth fixed $A_\gamma,\Gamma$ has $\theta=O(h)$, so eventually none of its subedges are altered and the product still recovers $\Gamma+iK$. We study instead that same product $T_N$ under true AL Haar; along the selected path deterministic intrinsic rotations can be removed by using an intrinsically parallel frame.

## The phase diagram on a fixed physical segment

Let
$$v_f=\frac{2}{3\pi\gamma^2}\int_0^\infty u^4 f(u)^2du>0.$$
For any fixed unit spinor define $Y=\frac12\log(\cosh(2y_N)+t\sinh(2y_N))$, $t$ uniform on $[-1,1]$. At each subdivision the actual $\log\|T_N\xi\|$ is a sum of $N$ independent copies, because fresh independent Haar axes are isotropic even conditioned on the past spinor. Uniformly in $t$, $Y=t y_N+(1-t^2)y_N^2+O(|y_N|^3)$. The Haar radial law $(2/\pi)\sin^2\theta\,d\theta$ gives $\mathbb E y_N^2=3v_f\delta_N^5+o(\delta_N^5)$ and $\mathbb E |y_N|^3=O(\delta_N^6)$. Hence $\mathbb E Y\sim 2v_f\delta_N^5$ and $\operatorname{Var}Y\sim v_f\delta_N^5$.

* If $N\delta_N^5\to0$, the matrix itself tends to the **intrinsic** $V_{\rm path}$ in mean square under AL: in the parallel frame write $a_N=\mathbb E\cosh y_N$, $b_N=\mathbb E\cosh(2y_N)$. Independence and isotropy give $\frac12\mathbb E\|T_N-I\|_{\rm HS}^2=b_N^N-2a_N^N+1\to0$. The continuum AL result is finite but contains no extrinsic chiral signal.
* If $N\delta_N^5\to\tau\in(0,\infty)$, the Lindeberg triangular-array theorem applies since each centered increment is bounded by $O(\delta_N)$. For the **actual spinor norm** one has $\log\|T_N\xi\|\Rightarrow\mathcal N(2v_f\tau,v_f\tau)$. The noise has a nonzero drift. This is a distributional observation, not convergence to a holonomy on the same AL connection (see next).
* If $N\delta_N^5\to\infty$, the log norm divided by $N\delta_N^5$ tends to $2v_f$ in probability by its mean and variance. It still diverges. No unjustified independence between successive dyadic levels is needed, and no almost-sure rate for arbitrarily slow growth is asserted.

For $\delta_N=h^\alpha$, $0<\alpha<1$, the critical exponent is **$1/5$**, not a central-limit $1/2$: three powers come from the Haar volume of rare small holonomies and two from the variance of their small boost. E.g. for the sharp angular cutoff $f=1_{[0,1]}$, $v_f=2/(15\pi\gamma^2)$.

## The critical noise cannot be a measurable chiral holonomy of the old AL field

Work on nested dyadic levels of the same path. Fix any old dyadic subdivision and omit the boost factor of **one** new elementary link in each old segment (retain its deterministic intrinsic rotation). The resulting random matrix depends on all fine links except those withheld. For each old segment the old real holonomy is a product $A U_* B$ with $U_*$ the independent withheld Haar fine link: conditional on all retained links it is still Haar. Thus the vector of **all old-segment holonomies** is independent of the modified result, exactly at finite $N$.

At the critical scale, deleting this fixed finite number of boosts changes the product by $o_{\mathbb P}(1)$: each deleted factor is deterministically $I+O(\delta_N)$, and the matrix norms of all intervening products and their inverses are tight by the bounded second-moment estimate $b_N^N=O(1)$ (the inverse has the same bound). Telescoping proves the matrix difference bound, and tight inverse norms let us take fixed-spinor logarithms. Therefore the nondegenerate Gaussian limit of $\log\|T_N\xi\|$ is **jointly independent in the limit of every fixed cylindrical observation on that old path**. Approximating bounded functions measurable in the countable dyadic path field by cylindrical functions extends this stable factorization to the whole path sigma algebra.

If the logarithm converged in probability on the same AL field, its limit would be measurable in that dyadic path sigma algebra but independent of that same sigma algebra, hence constant, contradicting the positive limiting variance. The same reasoning passes under any fixed normal Born density, by conditioning its $L^1$ density on the path field and approximating there. Thus the critical regulator can supply a nontrivial **additional distributional noise** but not a nontrivial chiral-transport random variable obtained by convergence in probability from this fixed generalized connection. An actual joint quantum construction using correlated dynamical triads, other measure classes or additional stochastic data is a different question. No claim that the matrix limit itself has here been constructed as a full spacetime diffusion is required.

Verification split: ALChiralHaarCritical.lean checks the spinor logarithm jet and Haar fifth-power scaling, the isotropy drift/variance coefficient, and the two-sided missing-link group identity. Gaussian and concentration limits, stable factorization and the physical distinction between the smooth and AL regimes are analytic.