import LQG.Canonical.ADMCurvedLieConnection
import LQG.Canonical.ADMCurvedTangentBracket
/-! Separate an infinitesimal spatial change into advection and
its local Jacobian. The latter gives the correct tensor-density
weights for q, π, √q and √q q⁻¹, computed from the original metric.
These formulas are needed for the mixed Hamiltonian constraint. -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]

def jacobian (D:Derivs R)(x:Vec R):Mat R:=fun i j=>D.d j (x i)
def lowerFrame (j q:Mat R):Mat R:=matPlus (prod (transpose j) q) (prod q j)
def upperDensityFrame (j p:Mat R):Mat R:=
  sub (sm (tr j) p) (matPlus (prod j p) (prod p (transpose j)))
def liePi (D:Derivs R)(x:Vec R)(p:Mat R):Mat R:=
  matPlus (entryD (advDer D x) p) (upperDensityFrame (jacobian D x) p)

theorem lie_lower_matrix (D:Derivs R)(x:Vec R)(q:Mat R):
    lieLower D x q=matPlus (entryD (advDer D x) q) (lowerFrame (jacobian D x) q) :=by
  funext i j
  simp only [lieLower,lowerFrame,matPlus,entryD,advDer,prod,transpose,jacobian,three];grind

theorem frame_volume (m:MetricData R)(j:Mat R):
    volumeResponse m.ρ m.half m.u (lowerFrame j m.q)=m.ρ*tr j :=by
  have s:tr (transpose j)=tr j:=rfl
  simp only [volumeResponse,lowerFrame,left_distrib_matrix,trace_plus]
  rw [←assoc m.u m.q,m.uq,left_id,cyclic m.u,assoc (transpose j) m.q m.u,m.qu,right_id,s]
  have h:=congrArg (fun a:R=>a*m.ρ*tr j) m.halves
  grind

theorem frame_recip (m:MetricData R)(j:Mat R):
    recipResponse m.ρ m.inv m.half m.u (lowerFrame j m.q)= -(m.inv*tr j) := by
  rw [recipResponse,frame_volume]
  have e:=congrArg (fun a:R=>a*m.inv*tr j) m.unit;grind

theorem frame_inverse (m:MetricData R)(j:Mat R):
    invResponse m.u (lowerFrame j m.q)=sm (-1) (matPlus (prod m.u (transpose j)) (prod j m.u)) :=by
  simp only [invResponse,lowerFrame,left_distrib_matrix,right_distrib_matrix]
  rw [assoc m.u (prod (transpose j) m.q),assoc (transpose j) m.q m.u,m.qu,right_id,
    ←assoc m.u m.q,m.uq,left_id]

theorem frame_density (m:MetricData R)(j:Mat R):
    densityResponse m.ρ m.half m.u (lowerFrame j m.q)=upperDensityFrame j (sm m.ρ m.u) := by
  rw [densityResponse,frame_volume,frame_inverse]
  simp only [upperDensityFrame,sm_left,sm_right]
  funext i k;unfold matPlus sm sub;grind

theorem plus_volume_response (ρ half:R)(u a b:Mat R):
    volumeResponse ρ half u (matPlus a b)=volumeResponse ρ half u a+volumeResponse ρ half u b := by
  simp only [volumeResponse,left_distrib_matrix,trace_plus];grind

theorem plus_density_response (ρ half:R)(u a b:Mat R):
    densityResponse ρ half u (matPlus a b)=matPlus (densityResponse ρ half u a) (densityResponse ρ half u b) := by
  simp only [densityResponse,plus_volume_response,invResponse,left_distrib_matrix,right_distrib_matrix]
  funext i j;unfold sm matPlus;grind

theorem advected_density (D:Derivs R)(x:Vec R)(m:MetricData R):
    densityResponse m.ρ m.half m.u (lieLower D x m.q)=
      matPlus (entryD (advDer D x) (sm m.ρ m.u)) (upperDensityFrame (jacobian D x) (sm m.ρ m.u)) :=by
  let A:=advDer D x
  have e:=density_response A m.q m.u (entryD A m.q) m.qu m.uq m.ρ m.inv m.half 1 m.vol m.unit m.halves (scale_one _).symm
  rw [scale_one] at e;rw [lie_lower_matrix,plus_density_response,←e,frame_density]

theorem pair_frame_law (j w k:Mat R):
    pair (upperDensityFrame j w) k+pair w (lowerFrame j k)=tr j*pair w k :=by
  simp only [pair,upperDensityFrame,lowerFrame,sm,sub,matPlus,prod,transpose,three];grind

theorem pair_plus_first (a b c:Mat R):pair (matPlus a b) c=pair a c+pair b c:=by
  simp only [pair,matPlus,Semiring.right_distrib,three_add]
theorem pair_plus_second (a b c:Mat R):pair c (matPlus a b)=pair c a+pair c b:=by
  simp only [pair,matPlus,Semiring.left_distrib,three_add]

/-- Potential density (√q R) actually transforms as weight +1 under
the constructed direction. The nontensorial terms of δΓ have already
been checked against the linearized Ricci, not presumed absent here. -/
theorem lie_curvature_density (D:Derivs R)(dc:commuteSpace D)(m:MetricData R)(x:Vec R):
    pair (densityResponse m.ρ m.half m.u (lieLower D x m.q)) (coordRicci D (conn D m))+
    pair (sm m.ρ m.u) (linearRicci D (conn D m) (tangentConn D m (lieLower D x m.q)))=
    transportX D x (potential D m)+tr (jacobian D x)*potential D m :=by
  let g:=conn D m;let A:=advDer D x;let w:=sm m.ρ m.u;let r:=coordRicci D g;let j:=jacobian D x
  have e:=derivative_pair A w r
  change transportX D x (potential D m)=_ at e
  have f:=pair_frame_law j w r
  rw [advected_density,metric_lie_ricci D dc,lie_lower_matrix,pair_plus_first,pair_plus_second,e]
  change (_+pair (upperDensityFrame j w) r)+(_+pair w (lowerFrame j r))=_+tr j*pair w r
  grind

#print axioms lie_curvature_density
end LQG.Canonical.CurvedADM
