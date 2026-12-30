import LQG.Kinematics.UnitarySurfaceFlux
import LQG.Kinematics.NonseparableGauss
/-! A full 2π surface rotation is not generically the identity on open
spinorial edges. For a separating affine plane it is precisely a spatial
gauge transformation, hence trivial on *every* Gauss-invariant state.
At 4π it is trivial already on the full polymer Hilbert space. Positive
germs at plane endpoints as in PolygonalSurfaceFlux. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface
open MeasureTheory SpinAxis
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

private def north : Direction := ⟨0,0,1,by norm_num⟩
def centre : SU2 := curve north (2*Real.pi)
theorem twoPi_val (d:Direction) : (curve d (2*Real.pi)).val=-(1:Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [curve,pairMat,spinA,spinB,Matrix.one_apply]
theorem twoPi (d:Direction) : curve d (2*Real.pi)=centre :=
  Subtype.ext ((twoPi_val d).trans (twoPi_val north).symm)
theorem centre_val : centre.val=-(1:Matrix (Fin 2) (Fin 2) ℂ) := twoPi_val _
theorem centre_comm (g:SU2) : centre*g=g*centre := by
  apply Subtype.ext; change centre.val*g.val=g.val*centre.val
  simp [centre_val]
theorem centre_sq : centre*centre=1 := by
  apply Subtype.ext; change centre.val*centre.val=1; simp [centre_val]
theorem centre_inv : centre⁻¹=centre := (eq_inv_of_mul_eq_one_left centre_sq).symm
theorem central_insert (n:Plane) (a:Frames) (x y:Point) :
    insert n centre (field a) x y=centre*field a (x,y) := by
  rw [insert,←centre_comm, mul_assoc,join _ _ _ _ (hit_mem n x y)]

def centreGauge (n:Plane) (x:Point) : SU2 := if 0<n x then centre else 1
theorem central_is_gauge (n:Plane) (a:Frames) :
    rotate n (fun _=>centre) (field a)=segments.gauge (centreGauge n) (field a) := by
  funext e; rcases e with ⟨x,y⟩
  by_cases hx:0<n x <;> by_cases hy:0<n y
  · simp only [rotate,Prod.fst,Prod.snd,hx,hy,ite_true,Graph.gauge,segments,centreGauge]
    rw [centre_inv,centre_comm,mul_assoc,centre_sq,mul_one]
  · simp [rotate,Graph.gauge,segments,centreGauge,hx,hy,centre_inv,central_insert]
  · simp [rotate,Graph.gauge,segments,centreGauge,hx,hy,centre_inv,central_insert,centre_comm]
  · simp [rotate,Graph.gauge,segments,centreGauge,hx,hy]

theorem twoPi_is_gauge (n:Plane) (d:Point→Direction) (v:GlobalH) :
    flow n d (2*Real.pi) v=Wilson.spatialGauge (centreGauge n) v := by
  apply quotientPull.injective
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v)=
    Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v)
  simp only [←Lp.compMeasurePreserving_comp_apply]
  have eq : rotate n (fun p=>curve (d p) (2*Real.pi)) ∘ field=segments.gauge (centreGauge n) ∘ field := by
    funext a; simpa only [Function.comp_apply,twoPi] using central_is_gauge n a
  have repl {f k:Frames→Segment→SU2} (hf:MeasurePreserving f (Infinite.edgeLaw Flag) law)
      (hk:MeasurePreserving k (Infinite.edgeLaw Flag) law) (e:f=k) :
      Lp.compMeasurePreserving f hf v=Lp.compMeasurePreserving k hk v := by subst k; rfl
  exact repl _ _ eq

theorem fixed_twoPi (n:Plane) (d:Point→Direction) (v:Wilson.fixedSpace) (t:ℝ) :
    flow n d (t+2*Real.pi) v.val=flow n d t v.val := by
  rw [flow_add,twoPi_is_gauge,v.property]
theorem full_fourPi (n:Plane) (d:Point→Direction) (v:GlobalH) (t:ℝ) :
    flow n d (t+4*Real.pi) v=flow n d t v := by
  have eq : 4*Real.pi=2*Real.pi+2*Real.pi := by ring
  have h (p:Point) : curve (d p) (4*Real.pi)=1 := by rw [eq,curve_add,twoPi,centre_sq]
  rw [flow_add]; change _=(U n _) v
  simp only [flow,h,pull_one]

#print axioms central_is_gauge
#print axioms fixed_twoPi
#print axioms full_fourPi
end LQG.Kinematics.Graph.PL.Surface
