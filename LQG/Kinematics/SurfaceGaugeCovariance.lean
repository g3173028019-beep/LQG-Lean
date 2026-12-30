import LQG.Kinematics.AtomicFluxDictionary
import LQG.Kinematics.InternalAxisFlip
/-! The entire surface Weyl operator transforms by the *pointwise* gauge
adjoint action at its actual punctures. Thus Gauss-invariant matrix
coefficients are class functions at each puncture separately. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Reflection
open MeasureTheory SpinAxis Spatial
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
def conjugate (g h:Fields) (p:Point):=g p*h p*(g p)⁻¹
theorem equivariant (n:Plane) (g h:Fields) (c:Segment→SU2) :
    rotate n (conjugate g h) (segments.gauge g c)=segments.gauge g (rotate n h c) := by
  funext s;rcases s with ⟨x,y⟩
  by_cases l:0<n x <;> by_cases r:0<n y <;>
    simp only [rotate,Graph.gauge,segments,l,r,ite_true,ite_false,Prod.fst,Prod.snd,insert,conjugate] <;> group
theorem covariance (n:Plane) (g h:Fields) (v:GlobalH) :
    Wilson.spatialGauge g (U n (conjugate g h) v)=U n h (Wilson.spatialGauge g v) := by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v)=Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v)
  simp only [←Lp.compMeasurePreserving_comp_apply]
  have eq:rotate n (conjugate g h) ∘ segments.gauge g=segments.gauge g ∘ rotate n h:=funext (equivariant n g h)
  have same {f k:(Segment→SU2)→Segment→SU2} (hf:MeasurePreserving f law law) (hk:MeasurePreserving k law law) (e:f=k) :
      Lp.compMeasurePreserving f hf v=Lp.compMeasurePreserving k hk v:=by subst k;rfl
  exact same _ _ eq
theorem class_coefficient (n:Plane) (g h:Fields) (u v:Wilson.fixedSpace) :
    inner ℂ u.val (U n (conjugate g h) v.val)=inner ℂ u.val (U n h v.val) := by
  have eq:=(Wilson.spatialGauge g).inner_map_map u.val (U n (conjugate g h) v.val)
  rw [u.property,covariance,v.property] at eq;exact eq.symm
def flipGauge (d:Point→Direction) (S:Set Point) (p:Point):=if p∈S then flip (d p) else 1
def signProfile (S:Set Point) (a:Point→ℝ) (p:Point):=if p∈S then -a p else a p
theorem conjugate_profile (d:Point→Direction) (a:Point→ℝ) (S:Set Point) (t:ℝ) :
    conjugate (flipGauge d S) (fun p=>curve (d p) (a p*t))=fun p=>curve (d p) (signProfile S a p*t) := by
  funext p;by_cases hp:p∈S
  · simp only [flipGauge,signProfile,conjugate,hp,ite_true,neg_mul,flip_subgroup,mul_assoc,mul_inv_cancel, mul_one]
  · simp [flipGauge,signProfile,conjugate,hp]
theorem signed_moment (n:Plane) (d:Point→Direction) (a:Point→ℝ) (S:Set Point) (u v:Wilson.fixedSpace) (t:ℝ) :
    inner ℂ u.val (weighted n d (signProfile S a) t v.val)=inner ℂ u.val (weighted n d a t v.val) := by
  have eq:=class_coefficient n (flipGauge d S) (fun p=>curve (d p) (a p*t)) u v
  rwa [conjugate_profile] at eq
#print axioms covariance
#print axioms signed_moment
end LQG.Kinematics.Graph.PL.Surface.Reflection
