import LQG.Continuum.RelativeFrameContinuity
import LQG.Continuum.MicroscopicPolarIdentity
/-! The original noncompact Han integral has strictly positive absolute
normalization at every nonempty cutoff and positive fugacity, not only on
the measure-zero zero-boost slice. This makes conditioning by its absolute
weight meaningful; it is deliberately not a noncancellation statement for
the signed or complex partition function. -/
noncomputable section
open MeasureTheory Finset Matrix
open scoped ENNReal
namespace LQG.Continuum.HanPolar
open CubeStar HanFace BoostRadial LQG.SpinFoam LQG.SpinFoam.Magnetic LQG.SpinFoam.LightlikePort
variable {V:Type*}[Fintype V][AddCommGroup V]
theorem pinned_cont (v:V)(h:Half):Continuous (fun x:CubeStar.Field V=>pinned x v h):=by
  refine Fin.cases ?_ (fun j=>?_) h
  · exact continuous_const
  · exact (continuous_apply j).comp (continuous_apply v)
theorem factor_cont (δ:Axis→V)(g:ℝ)(n:ℕ)(v:V)(d:Plane)(k:Fin 4):
 Continuous (fun x:CubeStar.Field V=>spinFactor δ g n v d (pinned x) 1 k):=by
  have r:Continuous (fun x:CubeStar.Field V=>rel δ v d k (pinned x)):=
    (pinned_cont _ _).inv.mul (pinned_cont _ _)
  have c:Continuous (phi g n):=continuous_matrix (physical_entry_cont _ _)
  simp only [spinFactor,brot_unit,D_one,Matrix.mul_one]
  exact c.comp r
theorem full_cont (δ:Axis→V)(A:ℕ)(l g:ℝ):Continuous (fullModel δ A l g):=by
  unfold fullModel microModel;apply continuous_finsetProd;intro v _
  apply continuous_finsetProd;intro d _;unfold microFace observe
  apply Continuous.div_const;apply continuous_finsetSum;intro occ _
  apply Continuous.const_mul;apply continuous_finsetProd;intro i _
  apply Continuous.pow;apply Continuous.div_const;apply Continuous.matrix_trace
  exact (factor_cont δ g _ v d 0).matrix_mul ((factor_cont δ g _ v d 1).matrix_mul
    ((factor_cont δ g _ v d 2).matrix_mul (factor_cont δ g _ v d 3)))
theorem observe_unit {A:ℕ}(hA:3≤A){l:ℝ}(hl:0<l):observe A l (fun _=>1)=1:=by
  have z:(((HanFace.face l A).eval 1:ℝ):ℂ)≠0:=by exact_mod_cast (positive_partition hl hA).ne'
  unfold observe;apply (div_eq_one_iff_eq z).mpr
  rw [cutoff_partition];simp
theorem full_unit (δ:Axis→V){A:ℕ}(hA:3≤A){l:ℝ}(hl:0<l)(g:ℝ):
 fullModel δ A l g (1:CubeStar.Field V)=1:=by
  have P(v:V)(h:Half):pinned (1:CubeStar.Field V) v h=1:=by induction h using Fin.cases <;> rfl
  have S(v:V)(d:Plane)(n:ℕ)(k:Fin 4):spinFactor δ g n v d (pinned (1:CubeStar.Field V)) 1 k=1:=by
    simp [spinFactor,rel,P,brot_unit,phi_one,D_one]
  have w(v:V)(d:Plane)(n:ℕ):(ringWord (spinFactor δ g n v d (pinned (1:CubeStar.Field V)) 1)).trace/((n:ℂ)+1)=1:=by
    simp [ringWord,S,Matrix.trace_one,MagIx];exact_mod_cast (show (n:ℝ)+1≠0 by positivity)
  simp only [fullModel,microModel,microFace,w,observe_unit hA hl,Finset.prod_const_one]
theorem actual_absolute_pos (δ:Axis→V){A:ℕ}(hA:3≤A){l:ℝ}(hl:0<l)(g:ℝ):
 0<∫⁻p,‖model δ A l g p‖ₑ ∂originalMeasure V:=by
  rw [←microscopic_polar δ A l g (f:=fun z:ℂ=>‖z‖ₑ) measurable_enorm]
  letI : Measure.IsOpenPosMeasure starHaar:=by unfold starHaar;infer_instance
  letI : Measure.IsOpenPosMeasure (siteMeasure V):=by unfold siteMeasure;infer_instance
  have C:= (full_cont δ A l g).enorm
  rw [lintegral_pos_iff_support C.measurable]
  apply IsOpen.measure_pos _ C.isOpen_support;refine ⟨1,?_⟩
  change ‖fullModel δ A l g 1‖ₑ≠0;rw [full_unit δ hA hl];simp
#print axioms full_cont
#print axioms actual_absolute_pos
end LQG.Continuum.HanPolar
