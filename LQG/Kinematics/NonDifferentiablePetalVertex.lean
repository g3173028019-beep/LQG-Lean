import LQG.Kinematics.NonsmoothSpatialPetalEquivalence
/-! The shear identifying different compact graphs has exactly the
one-sided kink needed to evade tangent rigidity at their common vertex:
a straight transverse probe measures incompatible slopes 0 and d. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Tangents.Wild
open PL Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 35000
private theorem mapped (d a b e x:ℝ):shear d (place a b e x)=![x,a*bump x+d*lift x (b*bump x+e*(bump x)^2),b*bump x+e*(bump x)^2]:=rfl
private theorem y_value (s t:ℝ) (i:Fin 5) {e x:ℝ} (e0:0≤e) (e1:e≤1) (hx:x∈Icc 0 1):
    dirs s i 1*bump x+(t-s)*lift x (dirs s i 2*bump x+e*(bump x)^2)=dirs t i 1*bump x:=by
  have small (b:ℝ) (h:b≤1):lift x (b*bump x+e*(bump x)^2)=0:=low hx h e1
  have big:=high hx e0
  fin_cases i
  · change 0*bump x+(t-s)*lift x (0*bump x+e*(bump x)^2)=0*bump x;rw [small 0 (by norm_num)];ring
  · change 1*bump x+(t-s)*lift x (0*bump x+e*(bump x)^2)=1*bump x;rw [small 0 (by norm_num)];ring
  · change 0*bump x+(t-s)*lift x (1*bump x+e*(bump x)^2)=0*bump x;rw [small 1 (by norm_num)];ring
  · change 1*bump x+(t-s)*lift x (1*bump x+e*(bump x)^2)=1*bump x;rw [small 1 (by norm_num)];ring
  · change s*bump x+(t-s)*lift x (2*bump x+e*(bump x)^2)=t*bump x;rw [big];ring
private theorem leaf_eval (s:ℝ) (i:Fin 5) (e x:ℝ):(leaf s i e).path x=place (dirs s i 1) (dirs s i 2) e x:=rfl
set_option maxHeartbeats 260000 in
private theorem z_value (s t:ℝ) (i:Fin 5):dirs s i 2=dirs t i 2:=by
  fin_cases i <;> norm_num [dirs,vector]
private theorem vector_eq {x a b c d:ℝ} (h:a=b) (k:c=d):(![x,a,c]:Point)=![x,b,d]:=by rw [h,k]
set_option maxHeartbeats 260000 in
theorem carries (s t:ℝ) (i:Fin 5) {e x:ℝ} (e0:0≤e) (e1:e≤1) (hx:x∈Icc 0 1):
    shear (t-s) ((leaf s i e).path x)=(leaf t i e).path x:=by
  rw [leaf_eval,leaf_eval,mapped,place]
  apply vector_eq (y_value s t i e0 e1 hx)
  rw [z_value s t i]

#print axioms carries

def probe (t:ℝ):Point:=![t,0,2*t]
def signal (d t:ℝ):ℝ:=d*lift t (2*t)
theorem signal_read (d t:ℝ):(shear d (probe t)) 1=signal d t:=by change 0+d*lift t (2*t)=_;rw [zero_add];rfl
theorem before (d:ℝ) {t:ℝ} (h:t≤0):signal d t=0:=by
  have z:bump t≤0:=mul_nonpos_of_nonpos_of_nonneg h (by linarith)
  rw [signal,lift,cap,max_eq_left z,min_eq_left (le_max_left _ _),mul_zero]
theorem after (d:ℝ) {t:ℝ} (h:t∈Icc 0 1):signal d t=d*bump t:=by
  have a:=(bounds h).1
  have z:bump t≤2*(2*t)-3*bump t:=by unfold bump;nlinarith [sq_nonneg t]
  rw [signal,lift,cap,max_eq_right a,max_eq_right (a.trans z),min_eq_left z]
theorem right_slope (d:ℝ):HasDerivWithinAt (signal d) d (Icc 0 1) 0:=by
  have h:HasDerivAt (fun t:ℝ=>t*(1-t)) 1 0:=by simpa [Pi.mul_def,Pi.sub_def,id_def] using ((hasDerivAt_id (0:ℝ)).mul ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id (0:ℝ))))
  have hr:HasDerivAt (fun t=>d*bump t) d 0:=by simpa [bump] using h.const_mul d
  exact hr.hasDerivWithinAt.congr_of_mem (fun t h=>after d h) ⟨le_rfl,zero_le_one⟩
theorem not_differentiable_at_vertex {d:ℝ} (nz:d≠0):¬DifferentiableAt ℝ (shear d) 0:=by
  intro h
  have zero:probe 0=0:=by funext i;fin_cases i <;> norm_num [probe]
  have smooth:DifferentiableAt ℝ probe 0:=by
    apply differentiableAt_pi.mpr;intro i;fin_cases i
    · exact differentiableAt_id
    · exact differentiableAt_const _
    · change DifferentiableAt ℝ (fun t:ℝ=>2*t) 0;fun_prop
  have ev (p:Point):DifferentiableAt ℝ (fun v:Point=>v 1) p:=((LinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) 1).toContinuousLinearMap).differentiableAt
  have atp:DifferentiableAt ℝ (shear d) (probe 0):=zero ▸ h
  have fd:DifferentiableAt ℝ (signal d) 0:=by
    rw [show signal d=(fun v:Point=>v 1) ∘ (shear d ∘ probe) from funext (fun t=>(signal_read d t).symm)]
    exact (ev _).comp 0 (atp.comp 0 smooth)
  have r:deriv (signal d) 0=d:=(uniqueDiffOn_Icc_zero_one _ ⟨le_rfl,zero_le_one⟩).eq_deriv _ fd.hasDerivAt.hasDerivWithinAt (right_slope d)
  have l:deriv (signal d) 0=0:=(uniqueDiffWithinAt_Iic 0).eq_deriv _ fd.hasDerivAt.hasDerivWithinAt
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr_of_mem (fun t h=>before d h) self_mem_Iic)
  exact nz (r.symm.trans l)
#print axioms right_slope
#print axioms not_differentiable_at_vertex
end LQG.Kinematics.Graph.AnalyticLines.Tangents.Wild
