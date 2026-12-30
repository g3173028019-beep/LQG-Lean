import LQG.Canonical.ADMCurvedDensityFlux
/-! For the actual metric direction induced by the momentum gradient,
the densitized trace-reversed twice-raised variation is precisely twice
the original unconstrained momentum. Its Palatini flux therefore
computes the momentum constraint (not just its trace/isotropic part). -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]
def metricChange (inv:R) (q P:Mat R):Mat R:=sm inv (deWitt q P)
def traceRaised (vol:R)(u h:Mat R):Mat R:=
  sm vol (sub (prod (prod u h) u) (sm (tr (prod u h)) u))
private theorem mixed_change (q u P:Mat R)(l:prod u q=Id):
    prod u (deWitt q P)=sub (sm 2 (prod P q)) (sm (tr (prod P q)) Id):=by
  rw [deWitt_as_mixed,←assoc,l,left_id]
theorem exact_momentum_source (vol inv:R)(vv:vol*inv=1)(q u P:Mat R)
    (l:prod u q=Id)(r:prod q u=Id):
    traceRaised vol u (metricChange inv q P)=sm 2 P := by
  simp only [traceRaised,metricChange,sm_right,sm_left,mixed_change q u P l,
    sub_left,sm_left,assoc P q u,r,right_id,left_id,tr_sm,tr_sub,tr_id]
  funext i j
  unfold sm sub
  have h:=congrArg (fun a:R=>a*(2*P i j)) vv
  grind

theorem weighted_source (t vol inv:R)(vv:vol*inv=1)(q u P:Mat R)
    (l:prod u q=Id)(r:prod q u=Id):
    traceRaised vol u (sm t (metricChange inv q P))=sm t (sm 2 P) := by
  have linear (h:Mat R):traceRaised vol u (sm t h)=sm t (traceRaised vol u h):=by
    simp only [traceRaised,sm_right,sm_left,tr_sm]
    funext i j;unfold sm sub;grind
  rw [linear,exact_momentum_source vol inv vv q u P l r]
theorem div_product (D:Derivs R)(Γ:Gamma R)(torsion:∀k i j,Γ k i j=Γ k j i)(t:R)(P:Mat R)(j:Ix):
    divMomentum D Γ (sm t P) j =
      t*divMomentum D Γ P j + three (fun i=>P i j*D.d i t) := by
  simp only [momentum_density D Γ torsion,reducedDiv,sm,D.mul,three];grind

def sourceFlux (D:Derivs R)(Γ:Gamma R)(P:Mat R)(m:R)(i:Ix):R:=
  2*(m*divMomentum D Γ P i+three (fun j=>P j i*D.d j m))
theorem source_is_flux (D:Derivs R)(Γ:Gamma R)(torsion:∀k i j,Γ k i j=Γ k j i)
    (P:Mat R)(m:R)(two_const:∀i,D.d i 2=0)(i:Ix):
    divMomentum D Γ (sm m (sm 2 P)) i=sourceFlux D Γ P m i:=by
  simp only [sourceFlux,div_product D Γ torsion,two_const,sm,three]
  grind

def rawBoundary (D:Derivs R)(Γ:Gamma R)(P:Mat R)(n m:R)(i:Ix):R:=
  m*sourceFlux D Γ P n i-n*sourceFlux D Γ P m i
theorem boundary_explicit (D:Derivs R)(Γ:Gamma R)(P:Mat R)(sym:∀i j,P i j=P j i)(n m:R):
    rawBoundary D Γ P n m=fun i=> -2*flux P (beta D n m) i := by
  funext i
  have a:=sym Ix.x i;have b:=sym Ix.y i;have c:=sym Ix.z i
  simp only [rawBoundary,sourceFlux,flux,beta,three];grind

/-- The actual raw (un-integrated-by-parts) curvature variation has a
different divergence from the variational-gradient formula; both give
the same momentum constraint after retaining their correct boundary
terms. No lapse-gradient cross term survives with symmetric π. -/
theorem raw_current (D:Derivs R)(Γ:Gamma R)(P:Mat R)(sym:∀i j,P i j=P j i)(n m:R):
    m*ordinaryDiv D (sourceFlux D Γ P n)-n*ordinaryDiv D (sourceFlux D Γ P m)=
      ordinaryDiv D (rawBoundary D Γ P n m)-
        2*three (fun i=>beta D n m i*divMomentum D Γ P i) := by
  have wedge:=symmetric_cross P sym (fun i=>D.d i n) (fun i=>D.d i m)
  have a:=sym Ix.x Ix.y;have b:=sym Ix.y Ix.z;have c:=sym Ix.z Ix.x
  have bd:ordinaryDiv D (rawBoundary D Γ P n m)=
      three (fun i=>D.d i m*sourceFlux D Γ P n i+m*D.d i (sourceFlux D Γ P n i)-
         (D.d i n*sourceFlux D Γ P m i+n*D.d i (sourceFlux D Γ P m i))) := by
    simp only [ordinaryDiv,rawBoundary,D.sub,D.mul]
  rw [bd];unfold ordinaryDiv
  simp only [three_add,three_sub,three_left]
  simp only [sourceFlux,beta,three] at wedge ⊢
  grind
#print axioms exact_momentum_source
#print axioms raw_current
end LQG.Canonical.CurvedADM
