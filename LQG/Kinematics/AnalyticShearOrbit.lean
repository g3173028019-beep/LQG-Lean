import LQG.Kinematics.AnalyticShearGauss
import LQG.Kinematics.AnalyticShearDiscontinuity
/-! The previously measured discontinuous Wilson orbit is exactly the
orbit of the now-constructed global AL unitary representation under the
one-parameter quadratic spatial shear, not just a list of Wilson labels. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas
open PL MeasureTheory
set_option backward.isDefEq.respectTransparency false
def quad (s:ℝ):XGraph:=⟨fun _=>0,fun t=>s*t^2,analyticOnNhd_const,fun _ _=>analyticAt_const.mul (analyticAt_id.pow 2)⟩
theorem quad_act (s:ℝ) (p:Point):spatial (quad s) p=Shear.act s p:=by funext i;fin_cases i <;> simp [spatial,quad,Shear.act]
def base (i:Fin 2):XGraph:=XGraph.aff (if i=0 then 0 else -1) (if i=0 then 0 else 1) 0 0
abbrev closing:Track:=.Y 0 0 0
theorem face_shape (i:Fin 2) (t:ℝ):point (.X (base i)) t=![t,if i=0 then 0 else 1-t,0]:=by
  funext k;fin_cases i <;> fin_cases k <;> norm_num [base,XGraph.aff,point,affine,evalFn] <;> ring
theorem face_move (s:Shear.Nonzero) (i:Fin 2):
    move (quad s) (.X (base i))=.X (XGraph.ofCurve (Shear.track s i)):=by
  apply support_injective;apply congrArg Set.range;funext t
  change point (move (quad s) (.X (base i))) (reparam (quad s) (.X (base i)) t)=aSite (Shear.track s i) t
  rw [geometric,quad_act,face_shape,Shear.shape]
theorem face0:straight (Wilson.p₀ 0) (Wilson.p₁ 0)=.X (base 0):=by
  norm_num [straight,Wilson.p₀,Wilson.p₁,slope,intercept,base]
theorem face1:straight (Wilson.p₁ 0) (Wilson.p₂ 0)=.X (base 1):=by
  norm_num [straight,Wilson.p₁,Wilson.p₂,slope,intercept,base]
theorem face2:straight (Wilson.p₂ 0) (Wilson.p₀ 0)=closing:=by
  norm_num [straight,Wilson.p₂,Wilson.p₀,closing]
def relative (w:Inc→SU2) (j:Track) (s t:ℝ):SU2:=(w (j,s))⁻¹*w (j,t)
theorem face_bank (w:Inc→SU2):Wilson.face 0 (straightPart (observe w))=
    relative w (.X (base 0)) 0 1*relative w (.X (base 1)) 1 0*relative w closing 1 0:=by
  simp only [Wilson.face,straightPart,observe,initial,terminal,track,face0,face1,face2,start,finish];rfl
theorem bent_bank (s:Shear.Nonzero) (w:Inc→SU2):Shear.loop (observe w) s=
    relative w (.X (XGraph.ofCurve (Shear.track s 0))) 0 1*relative w (.X (XGraph.ofCurve (Shear.track s 1))) 1 0*relative w closing 1 0:=by
  simp only [Shear.loop,Shear.follow,Shear.vertical,curvedArc,arc,observe,initial,terminal,start,finish,track,face2]
  change _=(_ * (_*_) * _)
  simp [relative] <;> rfl
theorem transform_relative (η:XGraph) (w:Inc→SU2) (j:Track) (s t:ℝ):
    relative (frames η w) j s t=relative w (move η j) (reparam η j s) (reparam η j t):=rfl
theorem same_loop (s:ℝ) (w:Inc→SU2):
    Shear.atParam 0 (pull (quad s) (observe w))=Shear.atParam s (observe w):=by
  by_cases z:s=0
  · subst s;have q:quad 0=zero:=by apply XGraph.ext <;> funext t <;> simp [quad,zero]
    rw [q,pull_observe,frames_unit]
  · let a:Shear.Nonzero:=⟨s,z⟩
    rw [Shear.at0,Shear.at_ne z,pull_observe,face_bank,bent_bank,transform_relative,transform_relative,transform_relative]
    rw [show move (quad s) (.X (base 0))=_ from face_move a 0,show move (quad s) (.X (base 1))=_ from face_move a 1]
    simp [move,reparam,closing,quad,a]
theorem actual_orbit (j:ℕ) (s:ℝ):U (quad s) (Shear.state j 0)=Shear.state j s:=by
  apply test.injective
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ (groupWave j)))=
    Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ (groupWave j))
  simp only [←Lp.compMeasurePreserving_comp_apply];apply same;funext w;exact same_loop s w
where
  same {f k:(Inc→SU2)→SU2} (a:MeasurePreserving f (Infinite.edgeLaw Inc) H) (b:MeasurePreserving k (Infinite.edgeLaw Inc) H) (v:Lp ℂ 2 H) (e:f=k):
    Lp.compMeasurePreserving _ a v=Lp.compMeasurePreserving _ b v:=by subst k;rfl
theorem orbit_distance (j:ℕ) (nz:j≠0) {s t:ℝ} (st:s≠t):
    dist (U (quad s) (Shear.state j 0)) (U (quad t) (Shear.state j 0)) ^2=2:=by rw [actual_orbit,actual_orbit];exact Shear.distance_sq j nz st
theorem not_strong (j:ℕ) (nz:j≠0) (t:ℝ):¬ContinuousAt (fun s=>U (quad s) (Shear.state j 0)) t:=by
  rw [show (fun s=>U (quad s) (Shear.state j 0))=Shear.state j from funext (actual_orbit j)];exact Shear.discontinuous j nz t
theorem base_gauss (j:ℕ):Shear.state j 0∈SpinChart.fixed:=by
  intro g;apply Lp.ext
  have a:=Lp.coeFn_compMeasurePreserving (Shear.state j 0) (gauge_law g)
  have b:=(gauge_law g).quasiMeasurePreserving.ae_eq_comp (Shear.state_eq j 0)
  filter_upwards [a,b,Shear.state_eq j 0] with x e f h
  change gaugeOp g (Shear.state j 0) x=Shear.state j 0 (graph.gauge g x) at e
  change Shear.state j 0 (graph.gauge g x)=Spin.character j (Shear.atParam 0 (graph.gauge g x)) at f
  change Shear.state j 0 x=Spin.character j (Shear.atParam 0 x) at h
  rw [e,f,h,Shear.at0,Shear.at0]
  exact Wilson.character_gauge g 0 (straightPart x) j
theorem physical_not_strong (j:ℕ) (nz:j≠0) (t:ℝ):
    ¬ContinuousAt (fun s=>gaussUnitary (quad s) ⟨Shear.state j 0,base_gauss j⟩) t:=by
  intro h
  have c:=continuous_subtype_val.continuousAt.comp h
  exact not_strong j nz t c
#print axioms actual_orbit
#print axioms orbit_distance
#print axioms not_strong
#print axioms physical_not_strong
end LQG.Kinematics.Graph.Curved.Atlas
