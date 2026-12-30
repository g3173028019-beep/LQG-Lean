import LQG.Kinematics.CurvedSpinCharts
import LQG.Kinematics.ParallelWilsonHolonomies
/-! A genuine analytic one-parameter family of ambient diffeomorphisms
F_s(x,y,z)=(x,y,z+sx²). It bends two sides of the old triangle into
distinct curved carriers while fixing the vertical closing side; this
is not a relabelling of a fixed polygonal graph. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Shear
open PL Polynomial
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
def act (s:ℝ) (p:Point):Point:=![p 0,p 1,p 2+s*(p 0)^2]
theorem act_add (s t:ℝ) (p:Point):act s (act t p)=act (s+t) p:=by
  funext i;fin_cases i <;> simp [act] <;> ring
theorem act_zero (p:Point):act 0 p=p:=by funext i;fin_cases i <;> simp [act]
theorem analytic (s:ℝ):AnalyticOnNhd ℝ (act s) Set.univ:=by
  intro p _
  apply analyticAt_pi_iff.mpr;intro i
  have ev (i:Fin 3):AnalyticAt ℝ (fun p:Point=>p i) p:=((LinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) i).toContinuousLinearMap).analyticAt p
  fin_cases i
  · exact ev 0
  · exact ev 1
  · exact (ev 2).add (analyticAt_const.mul ((ev 0).pow 2))
def ambient (s:ℝ):Point≃ₜPoint where
  toFun:=act s
  invFun:=act (-s)
  left_inv p:=by rw [act_add,neg_add_cancel,act_zero]
  right_inv p:=by rw [act_add,add_neg_cancel,act_zero]
  continuous_toFun:=continuousOn_univ.mp (analytic s).continuousOn
  continuous_invFun:=continuousOn_univ.mp (analytic (-s)).continuousOn
abbrev Nonzero:={s:ℝ//s≠0}
def ordinate (i:Fin 2):ℝ[X]:=if i=0 then 0 else 1-X
def bent (s:Nonzero) (i:Fin 2):Curve where
  y:=ordinate i
  z:=C s.val*X^2
  nonlinear:=by
    rintro ⟨_,_,m,b,_,contra⟩
    have e:=congrArg (fun p:ℝ[X]=>p.coeff 2) contra
    simp [affine,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at e
    exact s.property e
def track (s:Nonzero) (i:Fin 2):AnalyticCurve:=(bent s i).analytic
theorem shape (s:Nonzero) (i:Fin 2) (t:ℝ):
    aSite (track s i) t=act s.val ![t,if i=0 then 0 else 1-t,0]:=by
  funext k;fin_cases k <;> fin_cases i <;> simp [aSite,track,bent,ordinate,Curve.analytic,evalFn,act]
theorem injective_tracks:Function.Injective (fun p:Nonzero×Fin 2=>track p.1 p.2):=by
  rintro ⟨s,i⟩ ⟨t,j⟩ h
  have sEq:=congrFun (congrArg AnalyticCurve.z h) 1
  have iEq:=congrFun (congrArg AnalyticCurve.y h) 0
  have e:s=t:=by apply Subtype.ext;simpa [track,bent,Curve.analytic,evalFn] using sEq
  change (ordinate i).eval 0=(ordinate j).eval 0 at iEq
  subst t;congr 1;fin_cases i <;> fin_cases j <;> first | rfl | norm_num [ordinate] at iEq
def trackEmb:Nonzero×Fin 2↪AnalyticCurve:=⟨_,injective_tracks⟩
def vertical:Segment:=(Wilson.p₂ 0,Wilson.p₀ 0)
theorem endpoints (s:Nonzero):
    aSite (track s 0) 0=Wilson.p₀ 0 ∧ aSite (track s 0) 1=act s (Wilson.p₁ 0) ∧
    aSite (track s 1) 1=act s (Wilson.p₁ 0) ∧ aSite (track s 1) 0=Wilson.p₂ 0:=by
  simp only [shape];constructor
  · funext i;fin_cases i <;> norm_num [act,Wilson.p₀]
  constructor
  · congr 1 <;> simp [Wilson.p₁]
  constructor
  · congr 1 <;> simp [Wilson.p₁]
  · funext i;fin_cases i <;> norm_num [act,Wilson.p₂]
theorem fixed_closing_side (s y:ℝ):act s ![0,y,0]=![0,y,0]:=by funext i;fin_cases i <;> simp [act]
#print axioms ambient
#print axioms shape
#print axioms injective_tracks
#print axioms endpoints
end LQG.Kinematics.Graph.Curved.Shear
