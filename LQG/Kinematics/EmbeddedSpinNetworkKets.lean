import LQG.Kinematics.PrivateMagneticNetwork
/-! Actual multivalent network cylinders on the AL space, pointwise
spatial covariance and global Gauss invariance for Haar-averaged
vertices situated at the physical endpoints of the geometric words. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut.Network
open PL Set Filter MeasureTheory Spin
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.decEq
variable {E F V:Type*} [Fintype E] [Fintype F] [Fintype V]
theorem bound (w:E→List Piece) (A:C(E→SU2,ℂ)) (p:ENNReal):MemLp (fun z=>A (read w z)) p Pin.NZLaw:=
  MemLp.of_bound (A.continuous.measurable.comp (measured w)).aestronglyMeasurable ‖A‖
    (Eventually.of_forall (fun z=>A.norm_coe_le_norm _))
def wave (w:E→List Piece) (A:C(E→SU2,ℂ)):Pin.Wave:=(bound w A 2).toLp _
def ket (w:E→List Piece) (A:C(E→SU2,ℂ)):Hilbert:=Pin.lift (wave w A)
theorem val_wave (w:E→List Piece) (A:C(E→SU2,ℂ)):⇑(wave w A)=ᵐ[Pin.NZLaw] fun z=>A (read w z):=(bound _ _ _).coeFn_toLp
theorem raw (w:E→List Piece) (A:C(E→SU2,ℂ)):⇑(ket w A)=ᵐ[Curved.law] (fun z=>A (read w (Pin.record z))):=
  (Lp.coeFn_compMeasurePreserving (wave w A) Pin.record_law).trans ((Pin.record_law).quasiMeasurePreserving.ae_eq_comp (val_wave w A))
theorem overlap (w:E→List Piece) (v:F→List Piece) (A:C(E→SU2,ℂ)) (B:C(F→SU2,ℂ)):
    inner ℂ (ket v B) (ket w A)=∫z,star (B (read v z))*A (read w z) ∂Pin.NZLaw:=by
  rw [ket,ket,Pin.lift.inner_map_map,L2.inner_def]
  apply integral_congr_ae;filter_upwards [val_wave v B,val_wave w A] with z l r
  rw [l,r,RCLike.inner_apply,mul_comm];rfl
theorem carried (S:GermDiff.spatial) (w:E→List Piece) (A:C(E→SU2,ℂ)):
    GermDiff.U S (ket w A)=ket (fun i=>moved S (w i)) A:=by
  apply Pin.view.injective;rw [GermDiff.natural,ket,ket,Pin.view_lift,Pin.view_lift];apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (wave w A) (GermDiff.seedLaw S),
    (GermDiff.seedLaw S).quasiMeasurePreserving.ae_eq_comp (val_wave w A),val_wave (fun i=>moved S (w i)) A] with z l p r
  exact l.trans (p.trans ((congrArg A (funext (fun i=>(moved_word S (w i) z).symm))).trans r.symm))
theorem vertex_gauss (Γ:Graph V E) (ρ:V→Point) (w:E→List Piece)
    (run:∀i,Runs (w i) (ρ (Γ.source i)) (ρ (Γ.target i))) (A:C(E→SU2,ℂ)) (inv:Γ.GaugeInvariant A):
    ket w A∈SpinChart.fixed:=by
  intro g;apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (ket w A) (gauge_law g),
    (gauge_law g).quasiMeasurePreserving.ae_eq_comp (raw w A),raw w A] with z l m r
  have e:read w (Pin.record (graph.gauge g z))=Γ.gauge (g ∘ ρ) (read w (Pin.record z)):=by
    rw [ArcDiff.gauge_record];funext i;exact (run i).gauge _ _
  exact l.trans (m.trans ((congrArg A e).trans ((inv _ _).trans r.symm)))
def projected (Γ:Graph V E) (ρ:V→Point) (w:E→List Piece)
    (run:∀i,Runs (w i) (ρ (Γ.source i)) (ρ (Γ.target i))) (n:E→ℕ) (p:Spin.Indices n):SpinChart.fixed:=
  ⟨ket w (Γ.gaussMean (Spin.net n p)),vertex_gauss Γ ρ w run _ (Γ.gaussMean_invariant _)⟩
theorem magnetic_missing (w:E→List Piece) (v:F→List Piece) (i:E) (n:E→ℕ) (p:Spin.Indices n) (B:C(F→SU2,ℂ))
    (privateArc:HasPrivate (w i) (remaining w i v)) (pos:n i≠0):
    inner ℂ (ket v B) (ket w (Spin.net n p))=0:=by
  rw [overlap];exact tensor_forgets_private w v i privateArc (Block.labels n p) pos (star B)
#print axioms carried
#print axioms vertex_gauss
#print axioms magnetic_missing
end LQG.Kinematics.Graph.Curved.Atlas.Cut.Network
