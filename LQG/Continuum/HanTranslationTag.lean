import LQG.Continuum.HanUniformCellPocket
import LQG.Continuum.HanNormalizedConcentration
/-! Vertex translation is an exact symmetry of the actual complex
product on pinned noncompact frames and its absolute law. No cubic
permutation of the pinned direction or positivity assumption is used. -/
noncomputable section
open Finset Set MeasureTheory
open scoped ENNReal
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket
variable {V:Type*}[Fintype V][AddCommGroup V]
def translate (b:V)(X:CubeStar.Field V):CubeStar.Field V:=fun v=>X (v+b)
theorem shift_law (b:V):MeasurePreserving (translate b) (siteMeasure V) (siteMeasure V):=by
  let e:V≃V:=Equiv.addRight b
  let Q:=MeasurableEquiv.piCongrLeft (fun _:V=>CubeStar.Config) e.symm
  have P:=measurePreserving_piCongrLeft (fun _:V=>starHaar) e.symm
  have f:Q=translate b:=by funext X v;change Equiv.piCongrLeft (fun _:V=>CubeStar.Config) e.symm X v=_;rw [Equiv.piCongrLeft_apply_eq_cast];rfl
  rwa [←f]
theorem translate_read (δ:Axis→V)(g:ℝ)(a b:V)(d:Plane)(X:CubeStar.Field V)(i:ℕ):
 rows δ g a d (translate b X) i=rows δ g (a+b) d X i:=by
  rw [←cell_physical,←cell_physical];congr 1;funext k;unfold translate;rw [add_right_comm]
theorem translate_full (δ:Axis→V)(m:ℕ)(l g:ℝ)(b:V)(X:CubeStar.Field V):
 fullModel δ (3*m+1) l g (translate b X)=fullModel δ (3*m+1) l g X:=by
  unfold fullModel microModel
  simp_rw [rows_average]
  have R(a:V)(d:Plane):rows δ g a d (translate b X)=rows δ g (a+b) d X:=funext (translate_read δ g a b d X)
  simp_rw [R];exact Equiv.prod_comp (Equiv.addRight b) (fun v:V=>∏d:Plane,(HanFace.mean l (3*m+1) (realPacket (rows δ g v d X)):ℂ))
theorem tagged_equal (δ:Axis→V)(t g:ℝ)(m:ℕ)(a b:V)(d:Plane)(c:ℝ):
 absProbability δ t g m (offPeak δ g (a,d) c)=absProbability δ t g m (offPeak δ g (a+b,d) c):=by
  let E(v:V):=offPeak δ g (v,d) c
  let f:=fun X:CubeStar.Field V=>‖fullModel δ (3*m+1) (t^3/4) g X‖ₑ
  have h:= (shift_law b).lintegral_comp (((full_measurable δ (3*m+1) (t^3/4) g).enorm).indicator (off_meas δ g (a,d) c))
  have rev(X:CubeStar.Field V):translate b X∈E a ↔ X∈E (a+b):=by
    change |rows δ g a d (translate b X) 0|≤c ↔ |rows δ g (a+b) d X 0|≤c;rw [translate_read]
  have eq(X:CubeStar.Field V):(E a).indicator f (translate b X)=(E (a+b)).indicator f X:=by
    by_cases y:X∈E (a+b)
    · rw [Set.indicator_of_mem ((rev X).mpr y),Set.indicator_of_mem y];unfold f;rw [translate_full]
    · rw [Set.indicator_of_notMem (fun v=>y ((rev X).mp v)),Set.indicator_of_notMem y]
  change (∫⁻X,(E a).indicator f (translate b X) ∂siteMeasure V)= ∫⁻X,(E a).indicator f X ∂siteMeasure V at h
  simp only [eq] at h
  unfold absProbability tailMass;rw [←lintegral_indicator (off_meas δ g (a,d) c),←lintegral_indicator (off_meas δ g (a+b,d) c)]
  change (∫⁻X,(E a).indicator f X ∂siteMeasure V).toReal/_= (∫⁻X,(E (a+b)).indicator f X ∂siteMeasure V).toReal/_;rw [h]
#print axioms tagged_equal
end LQG.Continuum.HanBulk
