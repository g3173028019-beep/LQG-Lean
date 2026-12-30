import LQG.SpinFoam.PhysicalGroupTriple
import LQG.SpinFoam.JointReggeRayWindow
import LQG.SpinFoam.UnwindowedReggeCoefficient

/-! Attach the group and projective chart Jacobians *simultaneously*
to the actual ten-face scaled coherent kernel. No stationary point or
asymptotic approximation is used in this complex integral identity. -/
namespace LQG.SpinFoam.GroupHessian.CriticalConfiguration
open Set Complex Matrix Finset MeasureTheory AngularTriangle.Projective.Resolved LightlikePort
open scoped Topology BigOperators
noncomputable section
def reference(S:CriticalConfiguration)(i:Fin 4):Frame:=S.D.frame i.succ
theorem reference_first(S:CriticalConfiguration)(base:S.D.frame 0=1)(a:Tet):first S.reference a=S.D.frame a:=by
  refine Fin.cases ?_ (fun j=>?_) a
  · rw [first0,base]
  · rw [firstFree];rfl
theorem reference_axes(S:CriticalConfiguration)(base:S.D.frame 0=1)(e:Face):rayAxes S.D S.reference e=(S.atlas e).P⁻¹:=by
  simp only [rayAxes,reference_first S base];rfl
def faceWeights(b:Face→ℂ→ℝ)(z:Face→ℂ):ℂ:=∏e:Face,(b e (z e):ℂ)
def vertexWeights(S:CriticalConfiguration)(p:Face→ℝ)(m:ℕ)(b:Face→ℂ→ℝ)(q:LieDomain):ℂ:=
    S.scaledKernel p m q*faceWeights b q.2*(∏e:Face,(S.faceVolume e q:ℂ))
theorem true_ten(S:CriticalConfiguration)(base:S.D.frame 0=1)(p:Face→ℝ)(m:ℕ)(b:Face→ℂ→ℝ)(g:Fin 4→Triple):
    cut4 S.D p m S.reference (moveNodes S g) b=∫z:Face→ℂ,S.vertexWeights p m b (g,z):=by
  let each(e:Face)(v:ℂ):ℂ:=(b e v:ℂ)*integrand (S.D.twoSpin e) m (p e)
    (rayAxes S.D S.reference e*first (moveNodes S g) e.1.1) (rayAxes S.D S.reference e*first (moveNodes S g) e.1.2) (S.D.front e) (S.D.back e) (chart v)
  change (∏e,∫v,each e v)=_
  rw [←integral_fintype_prod_volume_eq_prod each];apply integral_congr_ae;apply ae_of_all;intro z
  let q:LieDomain:=(g,z)
  have component(e:Face):each e (z e)=(b e (z e):ℂ)*fieldK (S.D.twoSpin e*m) (m*p e) (S.D.front e) (S.D.back e) (S.ends e q)*(S.faceVolume e q:ℂ):=by
    dsimp only [each];rw [reference_axes S base,simult_left,←S.ray_coordinate e q]
    change _*(integrand _ _ _ (first (moveNodes S q.1) _) (first (moveNodes S q.1) _) _ _ _)=_
    rw [multiply_kernel];simp only [free_frames S base,integrand,field,faceK,S.faceVolume_eq,S.true_spins,fieldK];ring
  simp_rw [component,prod_mul_distrib];unfold vertexWeights scaledKernel faceWeights;ring
def spinKernel(n m:ℕ)(p:ℝ)(ξ η:Spinor)(a:Spinor × Spinor):ℂ:=coherentKernel n p a.1 a.2 ξ η^m*(((sizeSq a.1*sizeSq a.2)⁻¹:ℝ):ℂ)
theorem exact_integrand(n m:ℕ)(p:ℝ)(X Y:Frame)(ξ η z:Spinor):integrand n m p X Y ξ η z=spinKernel n m p ξ η (transport X z,transport Y z):=rfl
theorem end_integrand_meas(n m:ℕ)(p:ℝ)(ξ η:Spinor):
   Measurable (spinKernel n m p ξ η):=by
  unfold spinKernel coherentKernel LQG.SpinFoam.angular sizeSq herm antipode;fun_prop
theorem transport_meas:Measurable (fun t:Frame × ℂ=>transport t.1 (chart t.2)):=by
  have el(i j:Fin 2):Measurable (fun t:Frame × ℂ=>t.1.val i j):=((show Continuous (fun g:Frame=>g.val) from continuous_subtypeVal).matrix_elem i j).measurable.comp measurable_fst
  have e(i j:Fin 2):Measurable (fun t:Frame × ℂ=>starRingEnd ℂ (t.1.val i j)):=Complex.continuous_conj.measurable.comp (el i j)
  exact (((e 0 0).mul measurable_const).add ((e 1 0).mul measurable_snd)).prodMk (((e 0 1).mul measurable_const).add ((e 1 1).mul measurable_snd))
attribute [local irreducible] transport first coherentKernel spinKernel integrand
set_option maxHeartbeats 550000 in
theorem weighted_with_families{T:Type*}[MeasurableSpace T](X Y:T→Frame)(xm:Measurable X)(ym:Measurable Y)(n m:ℕ)(p:ℝ)(ξ η:Spinor){w:ℂ→ℝ}(wm:Measurable w):
    Measurable (fun G:T=>subchart w n m p (X G) (Y G) ξ η):=by
  change Measurable (fun x:T=>∫u:ℂ,(w u:ℂ)*integrand n m p (X x) (Y x) ξ η (chart u))
  have ends(Z:T→Frame)(zm:Measurable Z):Measurable (fun t:T × ℂ=>transport (Z t.1) (chart t.2)):=by
    have ME:Measurable (fun t:T × ℂ=>(Z t.1,t.2)):= (zm.comp measurable_fst).prodMk measurable_snd
    exact transport_meas.comp ME
  have h:Measurable (fun t:T × ℂ=>integrand n m p (X t.1) (Y t.1) ξ η (chart t.2)):=by
    simp only [exact_integrand]
    let g:T × ℂ→Spinor × Spinor:=fun t=>(transport (X t.1) (chart t.2),transport (Y t.1) (chart t.2))
    have mg:Measurable g:=(ends X xm).prodMk (ends Y ym)
    change Measurable ((spinKernel n m p ξ η) ∘ g)
    exact (end_integrand_meas n m p ξ η).comp mg
  have castM:Measurable (fun t:T × ℂ=>(w t.2:ℂ)):=Complex.continuous_ofReal.measurable.comp (wm.comp measurable_snd)
  exact (castM.mul h).stronglyMeasurable.integral_prod_right' (ν:=(volume:Measure ℂ)) |>.measurable
theorem weighted_face_meas(P:Frame)(a b:Tet)(n m:ℕ)(p:ℝ)(ξ η:Spinor){w:ℂ→ℝ}(wm:Measurable w):
    Measurable (fun G:Fin 4→Frame=>subchart w n m p (P*first G a) (P*first G b) ξ η):=
  weighted_with_families _ _ ((first_cont a).const_mul P).measurable ((first_cont b).const_mul P).measurable n m p ξ η wm
theorem cut_frame_meas(D:VertexDatum)(p:Face→ℝ)(m:ℕ)(F:Fin 4→Frame){b:Face→ℂ→ℝ}(bm:∀e,Measurable (b e)):
    Measurable (fun G=>cut4 D p m F G b):=Finset.measurable_prod univ (fun e _=>weighted_face_meas _ _ _ _ _ _ _ _ (bm e))
theorem face_measure_factor(S:CriticalConfiguration)(g:Fin 4→Triple)(z:Face→ℂ):
    (S.measureDensity (g,z):ℂ)=(fourWeight (groupOrder g):ℝ)*(∏e:Face,(S.faceVolume e (g,z):ℂ)):=by
  have W:fourWeight (groupOrder g)=(∏i:Fin 4,nodeWeight (orderTriple (g i))):=rfl
  rw [W,measureDensity,Complex.ofReal_mul];simp only [Complex.ofReal_prod]
theorem join_scalars(x w a s v:ℂ):(x*w)*(s*a*v)=w*a*s*(x*v):=by ring
attribute [local irreducible] cut4 moveNodes groupOrder scaledKernel faceVolume
set_option maxHeartbeats 350000 in
theorem joint_pullback(S:CriticalConfiguration)(base:S.D.frame 0=1)(p:Face→ℝ)(m:ℕ)(b:Face→ℂ→ℝ)(bm:∀e,Measurable (b e))
    (W:(Fin 4→Frame)→ℂ)(wm:Measurable W):
    (∫G in univ.pi (fun i=>groupPatch (S.reference i)),W G*cut4 S.D p m S.reference G b ∂haar4)=
     ∫g in tripleStrip,∫z:Face→ℂ,W (moveNodes S g)*faceWeights b z*S.scaledKernel p m (g,z)*(S.measureDensity (g,z):ℂ):=by
  calc _ = ∫g in tripleStrip,(fourWeight (groupOrder g)) • (W (moveNodes S g)*cut4 S.D p m S.reference (moveNodes S g) b):=in_triples S (fun G=>W G*cut4 S.D p m S.reference G b) (wm.mul (cut_frame_meas S.D p m S.reference bm))
       _ = _:=by
          apply integral_congr_ae;apply ae_of_all;intro g;try dsimp only
          rw [true_ten S base,Complex.real_smul,←mul_assoc,←integral_const_mul]
          apply integral_congr_ae;apply ae_of_all;intro z
          try dsimp only
          rw [S.face_measure_factor];exact join_scalars _ _ _ _ _
#print axioms true_ten
#print axioms joint_pullback
end
end LQG.SpinFoam.GroupHessian.CriticalConfiguration
