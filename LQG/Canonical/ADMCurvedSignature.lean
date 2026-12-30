import LQG.Canonical.ADMCurvedSpatialBracket
/-! Relative DeWitt coefficient σ, and cosmological volume term Λρ.
The canonical metric velocity is σ times the usual one; the kinetic
contribution does not produce σ² in H-H because its ultralocal terms
cancel. Both Euclidean sign and Lorentzian sign are visible on the
same unrestricted nondegenerate spatial data; Λ drops out. -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]
def spatialConstant (D:Derivs R)(c:R):Prop:=∀i,D.d i c=0

def signedDensity (D:Derivs R)(m:MetricData R)(p:Mat R)(σ Λ:R):R:=
  σ*kinetic m.inv m.half m.q p-potential D m+Λ*m.ρ

def signedMetricTangent (D:Derivs R)(m:MetricData R)(p h:Mat R)(σ Λ:R):R:=
  scalarTangent D m p h+(σ-1)*kineticQResponse m.ρ m.inv m.half m.q m.u p h+
  Λ*volumeResponse m.ρ m.half m.u h

theorem signed_metric_derivative (D:Derivs R)(m:MetricData R)(p:Mat R)(V:Variation D)
    (σ Λ:R)(vs:V.v σ=0)(vl:V.v Λ=0)(pfixed:entryD (varDer V) p=zeroMat):
    V.v (signedDensity D m p σ Λ)=signedMetricTangent D m p (entryD (varDer V) m.q) σ Λ :=by
  let A:=varDer V; let h:=entryD A m.q
  have e:=tangent_is_derivative D m p V pfixed
  have k:=kinetic_response A m.q m.u p h m.qu m.ρ m.inv m.half 1 m.vol m.unit m.halves (scale_one h).symm pfixed
  have v:=volume_response A m.q m.u h m.qu m.ρ m.inv m.half 1 m.vol m.unit m.halves (scale_one h).symm
  simp only [signedDensity,V.add,V.sub,V.mul,vs,vl,signedMetricTangent]
  change V.v (kinetic m.inv m.half m.q p)=_ at k
  change V.v m.ρ=_ at v
  change V.v (kinetic m.inv m.half m.q p-potential D m)=_ at e;rw [V.sub] at e
  grind

theorem scaled_volume_response (ρ half l:R)(u h:Mat R):
    volumeResponse ρ half u (sm l h)=l*volumeResponse ρ half u h :=by
  simp only [volumeResponse,sm_right,tr_sm];grind

theorem scaled_source_flux (D:Derivs R)(σ:R)(hs:spatialConstant D σ)(g:Gamma R)(p:Mat R)(n:R):
    sourceFlux D g p (n*σ)=fun i=>σ*sourceFlux D g p n i :=by
  unfold spatialConstant at hs
  funext i;simp only [sourceFlux,D.mul,hs,three];grind

theorem scaled_divergence (D:Derivs R)(σ:R)(hs:spatialConstant D σ)(v:Vec R):
    ordinaryDiv D (fun i=>σ*v i)=σ*ordinaryDiv D v :=by
  unfold spatialConstant at hs;simp only [ordinaryDiv,D.mul,hs,three];grind

def signedCanonical (D:Derivs R)(m:MetricData R)(p:Mat R)(σ Λ n s:R):R:=
  n*signedMetricTangent D m p (sm (s*σ) (velocity m p)) σ Λ-
  s*signedMetricTangent D m p (sm (n*σ) (velocity m p)) σ Λ

theorem signed_bracket_scaling (D:Derivs R)(m:MetricData R)(p:Mat R)(ps:∀i j,p i j=p j i)
    (σ Λ n s:R)(cs:spatialConstant D σ):
    signedCanonical D m p σ Λ n s=σ*canonicalJet D m p n s :=by
  simp only [signedCanonical,signedMetricTangent,canonicalJet,tangent_lapse D m p ps,
    scale_kinetic_response,scaled_volume_response,scaled_source_flux D σ cs,scaled_divergence D σ cs]
  grind

theorem curved_signature_HH (D:Derivs R)(m:MetricData R)(p:Mat R)(ps:∀i j,p i j=p j i)
    (σ Λ n s:R)(cs:spatialConstant D σ):
    signedCanonical D m p σ Λ n s=σ*shiftDensity D m p (shiftVector m.u (beta D n s))+
       ordinaryDiv D (fun i=>σ*(-2*flux p (beta D n s) i)) :=by
  rw [signed_bracket_scaling D m p ps σ Λ n s cs,curved_HH_jet D m p ps,scaled_divergence D σ cs];grind

#print axioms signed_metric_derivative
#print axioms curved_signature_HH
end LQG.Canonical.CurvedADM
