import LQG.Continuum.HanPhysicalBoostLock
import LQG.Continuum.HanSignedVacuum
/-! Deterministic realization of the original seven positive boosts plus
one shared rotation per oriented link by full Haar half-frames. The
section preserves all measured face traces, not just the total weight. -/
noncomputable section
open Finset Set MeasureTheory Complex Matrix
namespace LQG.Continuum.Pocket
open CubeStar HanPolar PolarHaar BoostRadial BoostJet LQG.Kinematics.Graph LQG.SpinFoam LQG.SpinFoam.Magnetic LQG.SpinFoam.Edge LQG.SpinFoam.LightlikePort
variable {V:Type*}[Fintype V][AddCommGroup V]
def sect (δ:Axis→V)(p:Both V):DrawField V:=fun v i=>(p.1 v i,incomingShift δ p.2 v i)
def representative (δ:Axis→V)(p:Both V):CubeStar.Field V:=toFrames (sect δ p)
theorem section_right (δ:Axis→V)(p:Both V):toPolar δ (sect δ p)=p:=by
  change (p.1,effective δ (incomingShift δ p.2))=p
  rw [shifted_unit]
theorem pos_cont:Continuous pos:=by
  have c:Continuous cartanFrame:=by
    apply Continuous.subtype_mk;apply continuous_pi;intro i;apply continuous_pi;intro j
    fin_cases i <;> fin_cases j <;> dsimp [cartanFrame] <;> fun_prop
  exact ((compact_embed_cont.comp continuous_snd).mul (c.comp continuous_fst)).mul (compact_embed_cont.comp continuous_snd.inv)
theorem rep_cont (δ:Axis→V):Continuous (representative δ):=by
  apply continuous_pi;intro v;apply continuous_pi;intro i
  apply (pos_cont.comp ((continuous_apply i).comp ((continuous_apply v).comp continuous_fst))).mul
  apply compact_embed_cont.comp
  fin_cases i <;> simp only [incomingShift,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Matrix.head_cons] <;>
    first | exact ((continuous_apply _).comp continuous_snd).inv | exact continuous_const
def polarRows (δ:Axis→V)(g:ℝ)(v:V)(d:Plane)(p:Both V)(i:ℕ):ℝ:=(readSpin δ v d (i+1) g (fieldOf p.1) p.2).re
theorem drawing_rows (δ:Axis→V)(g:ℝ)(v:V)(d:Plane)(Z:DrawField V)(i:ℕ):
 rows δ g v d (toFrames Z) i=polarRows δ g v d (toPolar δ Z) i:=by
  unfold rows polarRows readSpin;rw [full_retag,spin_face_retag];rfl
theorem section_rows (δ:Axis→V)(g:ℝ)(v:V)(d:Plane)(p:Both V)(i:ℕ):
 rows δ g v d (representative δ p) i=polarRows δ g v d p i:=by
  rw [representative,drawing_rows,section_right]
theorem polarRows_cont (δ:Axis→V)(g:ℝ)(v:V)(d:Plane)(i:ℕ):Continuous (fun p=>polarRows δ g v d p i):=by
  have C:Continuous (fun p=>rows δ g v d (representative δ p) i):=(rows_cont δ g v d i).comp (rep_cont δ)
  simpa only [section_rows] using C
def physicalCenters (δ:Axis→V):Set (Both V):={p| (∀v i,(p.1 v i).1=0) ∧
  ∀v d,squareHol δ v d p.2=1 ∨ squareHol δ v d p.2=Lightlike.SU2.negOne}
theorem zero_embed (Y:AxisData)(u:SU2)(h:Y.1=0):full (Y,u)=embed u:=by
  simp [full,pos,boost,h,cartan_zero,Edge.embed]
theorem physical_peak_locus (δ:Axis→V)(g:ℝ)(p:Both V):
 peaked δ g (representative δ p) ↔ p∈physicalCenters δ:=by
  have collapse (zero:∀v i,(p.1 v i).1=0):representative δ p=asFrame (incomingShift δ p.2):=by
    funext v i;exact zero_embed _ _ (zero v i)
  constructor
  · intro h
    have zero:∀v i,(p.1 v i).1=0:=by
      intro v i
      obtain ⟨u,eu⟩:=all_frames_compact h v i
      have z:=compact_rapidity u
      change Edge.embed u=full (sect δ p v i) at eu;rw [eu,drawn_rapidity] at z
      exact abs_eq_zero.mp z
    refine ⟨zero,?_⟩;intro v d
    have e:=h v d;rw [collapse zero,compact_row,shifted_unit] at e
    exact (fundamental_rigid _).mp e
  · rintro ⟨zero,C⟩ v d;rw [collapse zero,compact_row,shifted_unit]
    exact (fundamental_rigid _).mpr (C v d)
#print axioms section_rows
#print axioms physical_peak_locus
end LQG.Continuum.Pocket
