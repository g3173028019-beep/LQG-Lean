import LQG.Canonical.ADMCurvedDensityFlux
/-! Local Palatini identity in unrestricted curved coordinates.
We differentiate the actual Ricci tensor (both derivative and quadratic
connection terms) by a variation commuting with spatial derivatives.
No Einstein equation, normal-coordinate substitution or trace restriction. -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]

def coordRicci (D:Derivs R)(g:Gamma R)(i j:Ix):R:=
  three fun k=> D.d k (g k i j) - D.d j (g k i k) +
    three (fun l=>g k k l*g l i j-g k j l*g l i k)

def linearRicci (D:Derivs R)(g c:Gamma R)(i j:Ix):R:=
  three fun k=>D.d k (c k i j)-D.d j (c k i k)+
    three (fun l=>(c k k l*g l i j+g k k l*c l i j)-
      (c k j l*g l i k+g k j l*c l i k))

/-- First variation at a spatially constant family parameter. This
commutation hypothesis is explicitly the classical regularity needed
to commute the two derivatives, not a postulated variation of Ricci. -/
structure Variation (D:Derivs R) where
  v:R→R
  add:∀a b,v (a+b)=v a+v b
  sub:∀a b,v (a-b)=v a-v b
  mul:∀a b,v (a*b)=v a*b+a*v b
  comm:∀i a,v (D.d i a)=D.d i (v a)

theorem variation_three {D:Derivs R}(V:Variation D)(f:Ix→R):
    V.v (three f)=three (fun i=>V.v (f i)):=by simp only [three,V.add]
theorem ricci_first_variation (D:Derivs R)(V:Variation D)(g:Gamma R)(i j:Ix):
    V.v (coordRicci D g i j)=linearRicci D g (fun k a b=>V.v (g k a b)) i j := by
  simp only [coordRicci,linearRicci,variation_three,V.add,V.sub,V.mul,V.comm]

/-- The differential of a contravariant 2-tensor density of weight +1
is specified by the covariant constancy of √q q⁻¹. The density trace
term is essential to the ordinary divergence on the right. -/
def densityCompatible (D:Derivs R)(g:Gamma R)(w:Mat R):Prop:=
  ∀k i j,D.d k (w i j)=three (fun l=>
    g l k l*w i j-g i k l*w l j-g j k l*w i l)

def palatiniFlux (w:Mat R)(c:Gamma R)(i:Ix):R:=
  three fun j=>three fun k=>w j k*c i j k-w i j*c k j k

/-- Derivative-product contribution when a contravariant inverse metric
density tests the principal, derivative-of-connection part of Ricci. -/
theorem principal_flux_identity (D:Derivs R)(w:Mat R)(c:Gamma R)
    (ws:∀i j,w i j=w j i):
    ordinaryDiv D (palatiniFlux w c) =
    pair w (fun i j=>three (fun k=>D.d k (c k i j)-D.d j (c k i k)))+
      three (fun i=>three (fun j=>three (fun k=>
         D.d i (w j k)*c i j k-D.d i (w i j)*c k j k))) := by
  simp only [ordinaryDiv,palatiniFlux,three_d,D.sub,D.mul,pair]
  simp only [three,ws]; grind

set_option maxHeartbeats 2200000 in
/-- Contracted quadratic connection terms, separated from the Hessian
calculation so that their density-weight and torsion dependencies are
visible. All four terms of the varied connection product enter. -/
theorem quadratic_flux_identity (D:Derivs R)(g c:Gamma R)(w:Mat R)
    (gs:∀k i j,g k i j=g k j i)(cs:∀k i j,c k i j=c k j i)
    (ws:∀i j,w i j=w j i)(dw:densityCompatible D g w) :
    three (fun i=>three (fun j=>three (fun k=>
        D.d i (w j k)*c i j k-D.d i (w i j)*c k j k))) =
    pair w (fun i j=>three (fun k=>three (fun l=>
       (c k k l*g l i j+g k k l*c l i j)-
       (c k j l*g l i k+g k j l*c l i k)))) := by
  unfold densityCompatible at dw
  simp only [dw,pair,three,gs,cs,ws]
  grind

theorem contracted_ricci_divergence (D:Derivs R)(g c:Gamma R)(w:Mat R)
    (gs:∀k i j,g k i j=g k j i)(cs:∀k i j,c k i j=c k j i)
    (ws:∀i j,w i j=w j i)(dw:densityCompatible D g w) :
    pair w (linearRicci D g c)=ordinaryDiv D (palatiniFlux w c) := by
  rw [principal_flux_identity D w c ws,quadratic_flux_identity D g c w gs cs ws dw]
  simp only [linearRicci,pair,three_add,Semiring.left_distrib]

/-- Genuine Palatini curvature derivative of the coordinate connection,
including the nonlinear ΓΓ pieces. The Christoffel-variation current
is an ordinary divergence in any metric-compatible chart. -/
theorem metric_density_palatini (D:Derivs R)(V:Variation D)(g:Gamma R)(w:Mat R)
    (gs:∀k i j,g k i j=g k j i)(ws:∀i j,w i j=w j i)
    (dw:densityCompatible D g w) :
    pair w (fun i j=>V.v (coordRicci D g i j))=
      ordinaryDiv D (palatiniFlux w (fun k i j=>V.v (g k i j))) := by
  simp only [ricci_first_variation]
  exact contracted_ricci_divergence D g _ w gs (fun k i j=>congrArg V.v (gs k i j)) ws dw

#print axioms ricci_first_variation
#print axioms metric_density_palatini
end LQG.Canonical.CurvedADM
