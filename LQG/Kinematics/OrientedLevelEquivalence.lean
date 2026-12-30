import LQG.Kinematics.GeneralAnalyticSurface
import LQG.Kinematics.OrientedSurfaceGerms
/-! Surface flux depends on the physical cooriented level and not on
the analytic defining function chosen to describe it. This includes
positive spatial reweighting and higher-order odd zeros: implicitly
assuming the gradient is nonzero would miss the latter. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.GeneralSurface
open PL Set Filter
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 75000
namespace OrientedEq
variable {S T:Level} (e:OrientedEq S T)
include e
theorem pulse (p:ℝ) (h:Point→SU2) (a:Edge→SU2):Flux.pulse S p h a=Flux.pulse T p h a:=by
  funext E;rcases E with x|⟨c,s,t⟩;rfl;simp only [Flux.pulse,e.active]
theorem batch (h:Point→SU2) (ps:List ℝ) (a:Edge→SU2):Flux.batch S h ps a=Flux.batch T h ps a:=by
  induction ps with | nil=>rfl | cons p ps ih=>simp only [Flux.batch,ih,e.pulse]
theorem curves (h:Point→SU2) (a:Edge→SU2):Flux.all S h a=Flux.all T h a:=by
  funext E;rcases E with x|q;rfl;simp only [Flux.all,e.contact,e.batch]
theorem virtualEq {L:Line} (D:Param L):OrientedEq (virtualLevel D S) (virtualLevel D T):=⟨fun p=>e.zero _,fun p=>e.pos _⟩
theorem old (h:Point→SU2) (a:Segment→SU2):rotate S h a=rotate T h a:=by
  funext E;by_cases eq:E.1=E.2
  · simp [rotate,eq]
  · simp only [rotate,dif_neg eq]
    let D:=lineChart E eq
    exact congrFun ((e.virtualEq D).curves (profile D h) (virtual D a)) (.inr (request D E))
theorem mixed (h:Point→SU2):surface S h=surface T h:=by
  funext a E;rcases E with x|q
  · exact congrFun (e.old h (straightPart a)) x
  · exact congrFun (e.curves h a) (.inr q)
end OrientedEq
def rescale (S:Level) (f:Point→ℝ) (hf:AnalyticOnNhd ℝ f univ):Level where
  F p:=f p*S.F p
  analytic:=fun p hp=>(hf p hp).mul (S.analytic p hp)
theorem positive_rescaling (S:Level) (f:Point→ℝ) (hf:AnalyticOnNhd ℝ f univ) (pos:∀p,0<f p) (h:Point→SU2):
    surface (rescale S f hf) h=surface S h:=by
  apply OrientedEq.mixed;constructor
  · intro p;change f p*S.F p=0 ↔ S.F p=0;simp [(pos p).ne']
  · intro p;exact mul_pos_iff_of_pos_left (pos p)
def cubic (S:Level):Level where
  F p:=(S.F p)^3
  analytic:=fun p hp=>(S.analytic p hp).pow 3
theorem odd_flattening (S:Level) (h:Point→SU2):surface (cubic S) h=surface S h:=by
  apply OrientedEq.mixed;constructor
  · intro p;change (S.F p)^3=0 ↔ S.F p=0;simp
  · intro p;change 0<(S.F p)^3 ↔ 0<S.F p;exact (show Odd 3 from ⟨1,rfl⟩).pow_pos_iff
#print axioms OrientedEq.mixed
#print axioms positive_rescaling
#print axioms odd_flattening
end LQG.Kinematics.Graph.Curved.GeneralSurface
