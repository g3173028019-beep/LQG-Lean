import LQG.Canonical.ADMShiftLie
namespace LQG.Canonical.ADMVariation.Shifts
noncomputable section
open MeasureTheory Finset
set_option backward.isDefEq.respectTransparency false
def small (f:R):Prop:=HasCompactSupport f.1
def test (X:VF):Prop:=∀i,small (X i)
theorem sm_add {f g:R}(hf:small f)(hg:small g):small (f+g):=hf.add hg
theorem sm_mul {f g:R}(hf:small f):small (f*g):=hf.mul_right
theorem sm_rmul {f g:R}(hg:small g):small (f*g):=hg.mul_left
theorem sm_D {f:R}(hf:small f)(i:Coord):small (D i f):=pd_compact hf i
theorem sm_sum {v:Coord→R}(h:∀i,small (v i)):small (∑i,v i):=by
 rw [Fin.sum_univ_three];first | exact sm_add (sm_add (h 0) (h 1)) (h 2) | exact sm_add (h 0) (sm_add (h 1) (h 2))
theorem sm_lie {X:VF}(hx:test X)(q:TF)(i j:Coord):small (lie X q i j):=
 sm_add (sm_sum (fun a=>sm_mul (hx a))) (sm_sum (fun a=>sm_add (sm_mul (sm_D (hx a) i)) (sm_mul (sm_D (hx a) j))))
def pair (p q:TF):R:=∑i,∑j,p i j*q i j
def integr (μ:Measure V3)(f:R):ℝ:=∫x,ev f x ∂μ
def momentumMap (μ:Measure V3)(X:VF)(q p:TF):ℝ:=integr μ (pair p (lie X q))
theorem sm_source {X:VF}(hx:test X)(q p:TF):small (pair p (lie X q)):=sm_sum (fun i=>sm_sum (fun j=>sm_rmul (sm_lie hx q i j)))
theorem ok (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {f:R}(hf:small f):Integrable (ev f) μ:=
 (smooth f).continuous.integrable_of_hasCompactSupport hf
theorem int_path (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {f g:R}(hf:small f)(hg:small g)(s:ℝ):
 integr μ (f+K s*g)=integr μ f+s*integr μ g:=by
 simp only [integr,ev_add,ev_mul,ev_const];rw [integral_add (ok μ hf) ((ok μ hg).const_mul s),integral_const_mul]
private theorem affine (A B:ℝ) : HasDerivAt (fun s:ℝ=>A+s*B) B 0:=by
 simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const B).const_add A)
theorem q_variation (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {X:VF}(hx:test X)(q p b:TF):
 HasDerivAt (fun s=>momentumMap μ X (path q b s) p) (momentumMap μ X b p) 0:=by
 have E(s:ℝ):pair p (lie X (path q b s))=pair p (lie X q)+K s*pair p (lie X b):=by
   simp only [pair,lie_path,Fin.sum_univ_three];ring
 unfold momentumMap;simp_rw [E,fun s=>int_path μ (sm_source hx q p) (sm_source hx b p) s];exact affine _ _
theorem p_variation (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {X:VF}(hx:test X)(q p z:TF):
 HasDerivAt (fun s=>momentumMap μ X q (path p z s)) (momentumMap μ X q z) 0:=by
 have E(s:ℝ):pair (path p z s) (lie X q)=pair p (lie X q)+K s*pair z (lie X q):=by
   simp only [pair,path,Fin.sum_univ_three];ring
 unfold momentumMap;simp_rw [E,fun s=>int_path μ (sm_source hx q p) (sm_source hx q z) s];exact affine _ _
def poisson (μ:Measure V3)(X Y:VF)(q p:TF):ℝ:=
 deriv (fun s=>momentumMap μ X (path q (lie Y q) s) p) 0-
 deriv (fun s=>momentumMap μ Y (path q (lie X q) s) p) 0
theorem shift_shift (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {X Y:VF}(hx:test X)(hy:test Y)(q p:TF):
 poisson μ X Y q p=momentumMap μ (bracket X Y) q p:=by
 rw [poisson,(q_variation μ hx q p (lie Y q)).deriv,(q_variation μ hy q p (lie X q)).deriv]
 have A: (fun i j=>lie X (lie Y q) i j-lie Y (lie X q) i j)=lie (bracket X Y) q:=funext (fun i=>funext (fun j=>lie_bracket X Y q i j))
 have B:pair p (lie X (lie Y q))-pair p (lie Y (lie X q))=pair p (lie (bracket X Y) q):=by
   rw [←A];simp only [pair,Fin.sum_univ_three];ring
 unfold momentumMap integr
 rw [←integral_sub (ok μ (sm_source hx (lie Y q) p)) (ok μ (sm_source hy (lie X q) p))]
 exact integral_congr_ae (Filter.Eventually.of_forall (fun x=>congrArg (fun f:R=>ev f x) B))
#print axioms q_variation
#print axioms p_variation
#print axioms shift_shift
end
end LQG.Canonical.ADMVariation.Shifts
