import LQG.Kinematics.DigonCovariance
import LQG.Kinematics.AffineRiggingKernel
/-! Necessary *and* sufficient stabilization, tested by physical inner
products; different footprints of incident carriers and endpoints have zero
overlap, without requiring the two supporting graphs to be disjoint. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Digon
open PL MeasureTheory Set
open scoped InnerProductSpace
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
theorem color_gram (m n:ℕ):inner ℂ (groupWave (m+1)) (groupWave (n+1))=(if m=n then 1 else 0):=by
  have h:=AffineOrbit.gram m n 0 0
  let T:Lp ℂ 2 H→ₗᵢ[ℂ]Curved.Hilbert:=Lp.compMeasurePreservingₗᵢ ℂ _ (Shear.at_law 0)
  change inner ℂ (Shear.state (m+1) 0) (Shear.state (n+1) 0)=_ at h
  rw [←T.inner_map_map]
  change inner ℂ (Shear.state (m+1) 0) (Shear.state (n+1) 0)=_
  simpa only [Prod.mk.injEq,and_true] using h
theorem crossed (m n:ℕ) (L K:Lens) (ne:shape L≠shape K):inner ℂ (ket m L) (ket n K)=0:=by
  change inner ℂ (wave (m+1) L) (wave (n+1) K)=_
  rw [L2.inner_def]
  have e:(∫a,inner ℂ (wave (m+1) L a) (wave (n+1) K a) ∂Curved.law)=∫a,Wilson.char n (raw K a)*star (Wilson.char m (raw L a)) ∂Curved.law:=by
    apply integral_congr_ae;filter_upwards [representative (m+1) L,representative (n+1) K] with a h k;exact h ▸ k ▸ rfl
  have mp:=joint K L (Ne.symm ne)
  have ct:Continuous (fun z:SU2×SU2=>Wilson.char n z.1*star (Wilson.char m z.2)):=((Wilson.char n).continuous.comp continuous_fst).mul ((Wilson.char m).continuous.comp continuous_snd).star
  have f:=integral_map mp.measurable.aemeasurable (ct.aestronglyMeasurable (μ:=Curved.law.map (fun a=>(raw K a,raw L a))))
  rw [mp.map_eq] at f
  rw [e,←f,integral_prod_mul (μ:=H) (ν:=H) (fun g=>Wilson.char n g) (fun g=>star (Wilson.char m g))]
  have z:(∫g,Wilson.char n g ∂H)=0:=by simpa [Wilson.char] using Spin.single_leg_selection (n+1)
  rw [z,zero_mul]
theorem gram (m n:ℕ) (L K:Lens):inner ℂ (ket m L) (ket n K)=(if m=n ∧ shape L=shape K then 1 else 0):=by
  by_cases eq:shape L=shape K
  · simp only [eq,and_true]
    change inner ℂ (wave (m+1) L) (wave (n+1) K)=_;rw [same_wave (m+1) eq]
    exact ((Lp.compMeasurePreservingₗᵢ ℂ _ (law K)).inner_map_map (groupWave (m+1)) (groupWave (n+1))).trans (color_gram m n)
  · simp only [eq,and_false,ite_false];exact crossed m n L K eq
theorem equality (m n:ℕ) (L K:Lens):ket m L=ket n K ↔ m=n ∧ shape L=shape K:=by
  constructor
  · intro e;by_contra h
    have a:=gram m n L K;have b:=gram n n K K
    rw [ite_eq_right h,e] at a;rw [ite_eq_left (And.intro rfl rfl)] at b;exact zero_ne_one (a.symm.trans b)
  · rintro ⟨rfl,h⟩;exact Subtype.ext (same_wave _ h)
theorem stabilizer (F:Symmetry.G) (j:ℕ) (L:Lens):Symmetry.fixedUnitary F (ket j L)=ket j L ↔ Symmetry.incident F '' shape L=shape L:=by
  rw [physical_action,equality,shape_push];simp
#print axioms gram
#print axioms equality
#print axioms stabilizer
end LQG.Kinematics.Graph.Curved.Atlas.Digon

