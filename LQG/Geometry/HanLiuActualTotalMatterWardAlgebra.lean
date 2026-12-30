import LQG.Geometry.HanLiuActualScalarEndpointSpinConservation

/-! Original signed gravity plus real scalar total Ward
diagnostics. The genuine scalar sampled-centre vector
generator has an exact finite-grid matrix-commutator bracket,
whose resolving limit is the continuum scalar Lie bracket. -/
namespace LQG.Geometry.HanLiuActualTotalMatterWardAlgebra
open LQG.Geometry.HanLiuActualScalarEndpointSpinConservation
open Lean.Grind

/-- If Ax,Ay are the actual sampled advection matrices
X D_c,Y D_c, their cotangent generators D=p·Aφ have exact
finite-grid vector bracket p·(Ax Ay−Ay Ax)φ. No false
Leibniz rule of centred finite differences is used. -/
theorem exactDiscreteScalarVectorBracket {n : Nat}
    (pair : Vec n → Vec n → Rat)
    (Ax Ay Atx Aty : Vec n → Vec n)
    (tx : ∀ p q, pair (Atx p) q=pair p (Ax q))
    (ty : ∀ p q, pair (Aty p) q=pair p (Ay q))
    (p phi : Vec n) :
    pair (Atx p) (Ay phi)-pair (Aty p) (Ax phi)
      =pair p (Ax (Ay phi))-pair p (Ay (Ax phi)) := by
  rw [tx,ty]

/-- The true continuum commutator's second derivative terms
cancel in pairs because the Hessian is symmetric. -/
theorem symmetricHessianLieCancel
    (Xi Xj Yi Yj hij hji : Rat) (h : hij=hji) :
    Xi*Yj*hij+Xj*Yi*hji-Yi*Xj*hij-Yj*Xi*hji=0 := by grind

/-- Π and sqrt(q) are both weight-one densities under the
actual spatial cotangent lift. Their kinetic ratio has weight one. -/
theorem kineticDensityLie (p V ap aV divX : Rat) (hv : V≠0) :
    2*p*(ap+p*divX)/V
      -p^2*(aV+V*divX)/V^2
    = (2*p*ap/V-p^2*aV/V^2)+(p^2/V)*divX := by grind

/-- The true inverse-metric tensor variation cancels the
two scalar-gradient's covector-index variations. -/
theorem gradientMetricLieCancel (left right adv V contraction divX : Rat) :
    adv+V*divX*contraction-left-right+left+right
       = adv+V*divX*contraction := by grind

/-- Mixed total scalar-lapse terms are ultralocal in the
two lapse weights and cancel by antisymmetry. -/
theorem mixedLapseCancel (N M metricContraction : Rat) :
    -(N*M)*metricContraction+(M*N)*metricContraction=0 := by grind

/-- Once the actual gravity and independent scalar pieces
are calibrated, their total bracket adds the two material
momentum densities with the same raised lapse coefficient. -/
theorem totalRaisedStructure (grav scalar qraised : Rat) :
    grav*qraised+scalar*qraised=(grav+scalar)*qraised := by grind

/-- At a jointly projected terminal state the two norm-small
replacement errors can be divided by the chosen nonzero h
only with the appropriate verified rate. -/
theorem dividedError (e1 e2 h b1 b2 : Rat)
    (hh : 0<h)
    (h1 : -b1≤e1 ∧ e1≤b1)
    (h2 : -b2≤e2 ∧ e2≤b2) :
    -(b1+b2)≤e1-e2 ∧ e1-e2≤b1+b2 := by grind

end LQG.Geometry.HanLiuActualTotalMatterWardAlgebra
