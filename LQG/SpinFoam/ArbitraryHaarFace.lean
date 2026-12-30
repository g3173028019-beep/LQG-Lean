import LQG.SpinFoam.FiniteWindowVertexLimit

/-! The real-critical coherent rays have measure zero on any chosen edge
of the 4-simplex, including a link whose two Lorentz frames are both free.
Independence is proved by losing a free coordinate in the Haar product,
not assumed about the ten correlated relative frames. -/
namespace LQG.SpinFoam.Laplace
open Complex MeasureTheory MeasureTheory.Measure Filter Set LightlikePort
open scoped Topology ComplexConjugate
noncomputable section

theorem mismatch_left (W X Y:Frame)(ξ η:Spinor):
    mismatch (W*X) (W*Y) ξ η=mismatch X Y ξ η :=by
  simp only [mismatch,mul_inv_rev,transport_mul_frame,transport_determinant]

theorem mismatch_relative (X Y:Frame)(ξ η:Spinor):mismatch X Y ξ η=mismatch (Y⁻¹*X) 1 ξ η :=by
  simpa using (mismatch_left Y⁻¹ X Y ξ η).symm

theorem relative_generic {ξ η:Spinor}(hx:sizeSq ξ=1)(hy:sizeSq η=1)(Y:Frame):
    ∀ᵐ X:Frame ∂SL2C.haar,mismatch X Y ξ η≠0 := by
  simpa only [mismatch_relative _ Y] using
    (measurePreserving_mul_left SL2C.haar Y⁻¹).quasiMeasurePreserving.tendsto_ae.eventually
      (p:=fun Z=>mismatch Z 1 ξ η≠0) (generic_mismatch_ae hx hy)

theorem free_pair_generic {ξ η:Spinor}(hx:sizeSq ξ=1)(hy:sizeSq η=1)(i j:Fin 4)(hij:i≠j):
    ∀ᵐ G ∂gaugeHaar,mismatch (G i) (G j) ξ η≠0:=by
  obtain ⟨k,hk⟩:=Fin.exists_succAbove_eq hij
  let P:=fun w:Frame×(Fin 3→Frame)=> mismatch (w.2 k) w.1 ξ η≠0
  let θ:=MeasurableEquiv.piFinSuccAbove (fun _:Fin 4=>Frame) j
  have ms : MeasurableSet {w | P w}:=by
    change MeasurableSet {w:Frame×(Fin 3→Frame) | mismatch (w.2 k) w.1 ξ η≠0}
    let V:=unitAxes (antipode η) ((sizeSq_antipode _).trans hy)
    let U:=unitAxes ξ hx
    have eq (A B:Frame):mismatch A B ξ η=conj ((V⁻¹*(B⁻¹*A)*U).val 0 1):=(mismatch_relative A B ξ η).trans (mismatch_entry _ hx hy)
    simp_rw [eq]
    apply (measurableSet_eq_fun _ measurable_const).compl
    apply Complex.continuous_conj.measurable.comp
    apply (continuous_entry 0 1).measurable.comp
    have Z:Measurable (fun p:Frame×(Fin 3→Frame)=>p.2 k):=(measurable_pi_apply k).comp measurable_snd
    exact (measurable_const.mul (measurable_fst.inv.mul Z)).mul measurable_const
  have HP:∀ᵐ w ∂(SL2C.haar.prod (Measure.pi (fun _:Fin 3=>SL2C.haar))),P w:=by
    apply (ae_prod_iff_ae_ae ms).mpr
    exact Eventually.of_forall (fun Y=>(Measure.quasiMeasurePreserving_eval (fun _:Fin 3=>SL2C.haar) k).tendsto_ae.eventually (p:=fun X=>mismatch X Y ξ η≠0) (relative_generic hx hy Y))
  have T:= (measurePreserving_piFinSuccAbove (fun _:Fin 4=>SL2C.haar) j).quasiMeasurePreserving.tendsto_ae.eventually (p:=P) HP
  filter_upwards [T] with G h
  change mismatch (G (j.succAbove k)) (G j) ξ η≠0 at h
  rwa [hk] at h

theorem arbitrary_face_generic {ξ η:Spinor}(hx:sizeSq ξ=1)(hy:sizeSq η=1)(e:Face):
    ∀ᵐ G ∂gaugeHaar,mismatch (fixLast G e.1.1) (fixLast G e.1.2) ξ η≠0:=by
  obtain ⟨⟨a,b⟩,hab⟩:=e
  change ∀ᵐ G ∂gaugeHaar,mismatch (fixLast G a) (fixLast G b) ξ η≠0
  induction a using Fin.lastCases with
  | last => exact False.elim ((not_lt_of_ge (Fin.le_last b)) hab)
  | cast i =>
    induction b using Fin.lastCases with
    | last =>
      have M:=(Measure.quasiMeasurePreserving_eval (fun _:Fin 4=>SL2C.haar) i).tendsto_ae.eventually (p:=fun X=>mismatch X 1 ξ η≠0) (generic_mismatch_ae hx hy)
      simp only [fixLast,Fin.lastCases_last,Fin.lastCases_castSucc];exact M
    | cast j =>
      simpa only [fixLast,Fin.lastCases_castSucc] using free_pair_generic hx hy i j (by exact (Fin.castSucc_lt_castSucc_iff.mp hab).ne)

#print axioms free_pair_generic
#print axioms arbitrary_face_generic
end
end LQG.SpinFoam.Laplace
