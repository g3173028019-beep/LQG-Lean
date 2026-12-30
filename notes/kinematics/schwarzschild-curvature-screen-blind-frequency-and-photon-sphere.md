[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Which finite-radius curvature data distinguish real Schwarzschild gravitons?

This is the general **linear radiative vacuum** Schwarzschild problem, not the one-sided Robinson–Trautman family. Work per $\ell\ge2,m$ and parity, $r>2M$, $M>0$, with signed low mass/angular momentum variations separated. The two independent radial solutions at fixed real $k>0$ represent the two scattering ports (horizon and infinity); both may be populated. Use Dotti's genuine gauge-invariant spacetime curvature scalars, not a coordinate metric component: [PRL 112 (2014) 191101](https://arxiv.org/abs/1307.3340) and [detailed formulas, Eqs. (204)–(205), Lambda=0](https://arxiv.org/pdf/1603.03749). The theorem there uses scalar fields on spacetime. Below we restrict the measurement to a single finite-radius sphere and determine its actual loss of rank.

## Actual scalar and radial mode

Write $D=d/dr_*=f\,d/dr$, $f=1-2M/r$, $\mu=(\ell-1)(\ell+2)$. In the odd sector $\delta Q_-$ is a nonzero known radial/angular factor times the odd master field (2014 Eq. 22). Thus its value and one outward normal derivative give the full two radial initial data at every $k>0$ and radius. A single value by itself has only one row.

In the polar sector strip the known nonzero factor $M(\ell+2)!/[2r^4(\ell-2)!]$ from $G_+$ of the 2016 convention. The genuine measured radial amplitude is
$$ h=(D+Z)u,\qquad
 Z=\frac{\mu r(r-3M)-6M^2}{r^2(\mu r+6M)} ,$$
where $u$ is the polar Zerilli mode, $D^2u=(V_Z-k^2)u$ and
$$V_Z=f\frac{\mu^2(\mu+2)r^3+6M\mu^2r^2+36M^2\mu r+72M^3}
                         {r^3(\mu r+6M)^2}.$$
The proper radial normal differs from $D$ by a known smooth nonzero factor on each strict exterior screen, so the order of required jets is unchanged. The radial derivatives refer to a calibrated stationary frame; angular harmonics and the full time signal are resolved.

Set $\rho=V_Z+DZ-Z^2$. The two observation rows for $(h,Dh)$ on $(u,Du)$ have determinant $k^2-\rho$, and, more usefully,
$$(D-Z)h=(\rho-k^2)u.$$
After substituting the **actual** $V_Z,Z$ one gets
$$\rho_\ell(r)=\frac{\mu r(r-2M)+4Mr-9M^2}{r^4},\qquad
\frac{d\rho_\ell}{dr}=-\frac{2(r-3M)(\mu r+6M)}{r^5}.$$
Its only exterior critical radius is the Schwarzschild photon sphere, $3M$, a strict maximum with $\rho_\ell(3M)=(\mu+1)/(27M^2)=[\ell(\ell+1)-1]/(27M^2)$. At the horizon the limit is $-1/(16M^2)$; it approaches zero from above at infinity. The unique exterior zero is
$$r_0/M=[\mu-2+\sqrt{(\mu+1)(\mu+4)}]/\mu \in (2,3).$$

## The exact hierarchy of blind frequencies

* At $2M<r\le r_0(\ell)$, $(h,Dh)$ separates both incoming amplitudes for every positive frequency. At $r>r_0(\ell)$ there is exactly one positive blind frequency for this pair, $k=\sqrt{\rho_\ell(r)}$.
* At such a frequency with $r\ne3M$, differentiating $(D-Z)h=(\rho-k^2)u$ once recovers $u$ from the **second** radial derivative, since $D\rho\ne0$. Recover $Du=h-Zu$. The necessity is real: choose locally nonzero $u$ with $Du=-Zu$ at the screen, giving $h=Dh=0$.
* At $r=3M$ and $k^2=(\mu+1)/(27M^2)$ one also has $D\rho=0$. The same nonzero mode is invisible in $h,Dh,D^2h$ there. A **third** radial derivative suffices and is necessary: $D^2\rho(3M)=-2(\mu+2)/(729M^4)\ne0$, and $D^2[(D-Z)h]=(D^2\rho)u$ at the double zero. This result ties a finite-radius gauge-invariant tidal readout to the photon sphere, not just to the master-wave potential maximum. The actual Zerilli potential need not peak exactly at $3M$.

For fixed $\ell$, at one frequency these are generalized scattering solutions, not extra square-integrable bound gravitons. For real $k>0$ the two standard flux-normalized solutions span the local ODE solution space; any chosen initial pair above is a combination of the two ports. In the finite-energy/Fock one-particle space, isolated zeros in frequency do **not** destroy exact recovery almost everywhere from all-time ideal data $(h,Dh)$. They do destroy a uniform inverse near the blind point: choose a smooth normalized compactly supported frequency packet in the null row direction of $h$ on each frequency near $k_0$. On intervals of width $\varepsilon$, $h$ remains zero and $Dh=O(\varepsilon)$ in time $L^2$ by the displayed equation, while incoming channel norm stays order one. The analogous construction also suppresses $D^2h$ on the photon sphere. On a compact band excluding zeros the inverse is bounded. This distinguishes information from conditioning; neither finite-duration observation nor a quantum detector of infinite spatial-derivative precision is assumed.

The classical spacetime scalars use $C$ and its first covariant derivative, with $C$ reconstructed from triad and $K=(A-\Gamma)/\gamma$ via the vacuum Einstein equations. Additional detector jets above accordingly require further regularity. This does not grant a pointwise curvature operator in the AL Hilbert space; it concerns the reduced linearized gravity/Fock bridge. It does not dispute Dotti's global spacetime invertibility.

Verification split: ALSchwarzschildCurvatureJet.lean checks the exact physically sourced Zerilli/Dotti rational-function identity after clearing denominators, its differentiated numerator, local Wronskian, and first through third readout identities. The sourced Dotti formula, scattering basis, normal derivative interpretation, spectral conditioning and physical conclusion are analytic.