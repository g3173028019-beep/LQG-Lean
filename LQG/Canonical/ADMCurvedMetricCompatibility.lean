import LQG.Canonical.ADMCurvedRicciVariation
import LQG.Canonical.ADMCurvedPalatiniSource
/-! Relate the metric (twice-raised trace reversal) and connection
(Palatini) descriptions of the actual first variation. All identities
are local in arbitrary spatial coordinates, including nonflat ones. -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]

def inverseCompatible (D:Derivs R)(g:Gamma R)(u:Mat R):Prop:=
  ∀k i j,D.d k (u i j)= -three (fun l=>g i k l*u l j+g j k l*u i l)

def lowerCompatible (D:Derivs R)(g:Gamma R)(q:Mat R):Prop:=
  ∀k i j,D.d k (q i j)=three (fun l=>g l k i*q l j+g l k j*q i l)

def lowerCovariant (D:Derivs R)(g:Gamma R)(h:Mat R)(k i j:Ix):R:=
  D.d k (h i j)-three (fun l=>g l k i*h l j+g l k j*h i l)

/-- The linearized torsionfree metric compatibility equation is derived,
not assumed as a prescribed formula for the variation of Christoffel. -/
theorem metric_compatibility_variation (D:Derivs R)(g:Gamma R)(q:Mat R)
    (base:lowerCompatible D g q)(V:Variation D)(k i j:Ix):
    lowerCovariant D g (fun a b=>V.v (q a b)) k i j =
      three (fun l=>V.v (g l k i)*q l j+V.v (g l k j)*q i l) := by
  have e:=congrArg V.v (base k i j)
  simp only [V.comm,variation_three,V.add,V.mul,three] at e
  simp only [lowerCovariant,three];grind

/-- Densitized trace reverse, written with the inverse metric density
w=√q u on the first factor to make density differentiation transparent. -/
def tensorDensity (w u h:Mat R)(i j:Ix):R:=
  three fun a=>three fun b=>(w i a*u j b-w i j*u a b)*h a b

theorem raise_as_tensor (ρ:R)(u h:Mat R)(us:∀i j,u i j=u j i)(hs:∀i j,h i j=h j i):
    traceRaised ρ u h=tensorDensity (sm ρ u) u h := by
  funext i j
  simp only [traceRaised,prod,sm,sub,tr,tensorDensity,three,us,hs];grind

set_option maxHeartbeats 2400000 in
/-- Covariantly differentiating the trace reversal really differentiates
h and not the background inverse tensors. This coordinate product rule
uses the full connection and density terms; Γ is not set to zero. -/
theorem trace_density_derivative (D:Derivs R)(g:Gamma R)(w u h:Mat R)
    (gs:∀k i j,g k i j=g k j i)(dw:densityCompatible D g w)
    (du:inverseCompatible D g u)(i:Ix):
    divMomentum D g (tensorDensity w u h) i =
      three (fun j=>three (fun a=>three (fun b=>
        (w j a*u i b-w j i*u a b)*lowerCovariant D g h j a b))) := by
  unfold densityCompatible at dw
  unfold inverseCompatible at du
  simp only [momentum_density D g gs,reducedDiv,tensorDensity,three_d,D.mul,D.sub,dw,du,lowerCovariant]
  simp only [three,gs];grind

/-- A delta contraction without assumptions on the free spatial index. -/
theorem sum_mul_delta (f:Ix→R)(i:Ix):
    three (fun l=>f l*Id i l)=f i := by cases i <;>simp [Id,three] <;>grind

def metricLowerRHS (q:Mat R)(c:Gamma R)(j a b:Ix):R:=
  three (fun l=>c l j a*q l b+c l j b*q a l)

private def preContract (u m:Mat R)(c:Gamma R)(i:Ix):R:=
  three fun j=>three fun a=>three fun l=>
    (u j a*c l j a)*m i l + (u i a*c l j a)*m j l -
    ((u j i*c l j a)*m a l+(u j i*c l j a)*m a l)

/-- Both inverse-metric contractions and the trace term are evaluated
before identifying the Palatini current, including its relative minus. -/
theorem metric_contraction_current (ρ:R)(q u:Mat R)(c:Gamma R)
    (qs:∀i j,q i j=q j i)(us:∀i j,u i j=u j i)(cs:∀k i j,c k i j=c k j i)
    (uq:prod u q=Id)(i:Ix):
    three (fun j=>three (fun a=>three (fun b=>
      ((sm ρ u) j a*u i b-(sm ρ u) j i*u a b)*metricLowerRHS q c j a b))) =
    palatiniFlux (sm ρ u) c i := by
  calc
    _ = ρ*preContract u (prod u q) c i := by
      simp only [metricLowerRHS,preContract,sm,prod,three,qs,us];grind
    _ = _ := by
      rw [uq]
      unfold preContract
      simp only [three_sub,three_add,sum_mul_delta]
      simp only [palatiniFlux,sm,three,us,cs];grind

/-- Metric variation flux equals the actual connection-variation flux;
in particular this does not simply take the Palatini source as input.
The regularity/compatibility hypotheses are exactly on the original
metric, inverse and volume density. -/
theorem varied_metric_current (D:Derivs R)(g:Gamma R)(q u:Mat R)(ρ:R)(V:Variation D)
    (gs:∀k i j,g k i j=g k j i)(qs:∀i j,q i j=q j i)(us:∀i j,u i j=u j i)
    (uq:prod u q=Id)(hq:lowerCompatible D g q)
    (hw:densityCompatible D g (sm ρ u))(hu:inverseCompatible D g u):
    divMomentum D g (traceRaised ρ u (fun a b=>V.v (q a b))) =
      palatiniFlux (sm ρ u) (fun k i j=>V.v (g k i j)) := by
  rw [raise_as_tensor ρ u _ us (fun i j=>congrArg V.v (qs i j))]
  funext i
  rw [trace_density_derivative D g _ u _ gs hw hu]
  simp only [metric_compatibility_variation D g q hq V]
  exact metric_contraction_current ρ q u _ qs us (fun k j a=>congrArg V.v (gs k j a)) uq i

#print axioms varied_metric_current
end LQG.Canonical.CurvedADM
