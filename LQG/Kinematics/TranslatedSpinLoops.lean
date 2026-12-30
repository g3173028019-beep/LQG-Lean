import LQG.Kinematics.TranslationAveraging
/-! The actual directed triangular Wilson states, simultaneously for every
nonzero half-integral SU(2) color and every real-valued location. Same-
loop orthogonality uses Schur; distinct loops use joint Haar, not a
combinatorial postulate about embeddings. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Wilson
open MeasureTheory
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
abbrev Label := ℕ×ℝ -- n is the positive spin label (n+1)/2
def char (n:ℕ) : C(SU2,ℂ) := ⟨Spin.character (n+1),(Spin.Dc _).matrix_trace⟩
def colored (i:Label) : Hilbert :=
  Lp.compMeasurePreserving (face i.2) (faceLaw _) (ContinuousMap.toLp 2 H ℂ (char i.1))
theorem color_rep (i:Label) : colored i =ᵐ[law] fun a=>char i.1 (face i.2 a) :=
  (Lp.coeFn_compMeasurePreserving _ (faceLaw i.2)).trans
    ((faceLaw _).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) H (char _)))

theorem color_fixed (i:Label) : colored i∈fixedSpace := by
  intro g; apply Lp.ext
  have A := Lp.coeFn_compMeasurePreserving (colored i) (gauge_invariance g)
  have B := (gauge_invariance g).quasiMeasurePreserving.ae_eq_comp (color_rep i)
  filter_upwards [A,B,color_rep i] with a ha hb hc
  exact ha.trans (hb.trans ((character_gauge g i.2 a (i.1+1)).trans hc.symm))

theorem color_shift (i:Label) (t:ℝ) : trans t (colored i)=colored (i.1,t+i.2) := by
  apply Lp.ext
  have m := affine_invariance (shiftZ t)
  have A := Lp.coeFn_compMeasurePreserving (colored i) m
  have B := m.quasiMeasurePreserving.ae_eq_comp (color_rep i)
  filter_upwards [A,B,color_rep (i.1,t+i.2)] with x ha hb hc
  exact ha.trans (hb.trans ((congrArg (char i.1) (on_face t i.2 x)).trans hc.symm))

theorem colored_orthonormal : Orthonormal ℂ colored := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨m,s⟩ ⟨n,t⟩
  rw [L2.inner_def]
  have eq : (∫a,inner ℂ (colored (m,s) a) (colored (n,t) a) ∂law) =
      ∫a,char n (face t a) * star (char m (face s a)) ∂law := by
    apply integral_congr_ae
    filter_upwards [color_rep (m,s),color_rep (n,t)] with a ha hb
    exact ha ▸ hb ▸ rfl
  rw [eq]
  by_cases same:s=t
  · subst t
    have e := integral_map (faceLaw s).measurable.aemeasurable
      (((char n).continuous.mul (char m).continuous.star).aestronglyMeasurable (μ:=law.map (face s)))
    rw [(faceLaw s).map_eq] at e
    change (∫a,char n (face s a)*star (char m (face s a)) ∂law)=_
    calc _ = ∫g,char n g * star (char m g) ∂H := e.symm
         _ = _ := by
           by_cases hn:n=m
           · subst m; simpa [char] using Spin.character_orthonormal (n+1) (n+1)
           · simpa [char,hn,Ne.symm hn] using Spin.character_orthonormal (n+1) (m+1)
  · have p := pairLaw (Ne.symm same)
    have hc : Continuous (fun v:SU2×SU2=>char n v.1*star (char m v.2)) :=
      ((char n).continuous.comp continuous_fst).mul ((char m).continuous.comp continuous_snd).star
    have e := integral_map p.measurable.aemeasurable (hc.aestronglyMeasurable (μ:=law.map (fun a=>(face t a,face s a))))
    rw [p.map_eq] at e
    rw [←e,integral_prod_mul (μ:=H) (ν:=H) (fun a=>char n a) (fun b=>star (char m b))]
    have zero : ∫a,char n a ∂H=0 := by simpa [char] using Spin.single_leg_selection (n+1)
    simp [zero,same]

#print axioms color_fixed
#print axioms colored_orthonormal
end LQG.Kinematics.Graph.PL.Wilson
