import LQG.Continuum.HanParityRows
import LQG.Continuum.HanHigherSpinLock
import LQG.Continuum.HanFullFluxSelection
import LQG.Continuum.CheckerboardFlux
/-! Lift the *actual cubical cohomological sign* through noncompact Haar
integration. All area parities share a single positive open neighborhood
on an even-sided torus; individual plaquette signs need not be positive. -/
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Topology
namespace LQG.Continuum.Pocket
open Angular Transfer HanFace CenterResidue CubeStar HanPolar
def evenPatch (l L:ℕ)(g b:ℝ):Set (CubeStar.Field (NBox l)):=
 ⋃σ:{σ:Sheet.FaceIdx l→Bool // Even (∑p,Cube.bitCount (σ p))},
 ⋂p:Sheet.FaceIdx l,⋂i:Fin (3*L+2), {X|b<Pocket.marked (σ.val p) (rows (step (l+1)) g p.1 p.2 X) i.val}
theorem evenPatch_open (l L:ℕ)(g b:ℝ):IsOpen (evenPatch l L g b):=
 isOpen_iUnion (fun _=>isOpen_iInter_of_finite (fun p=>isOpen_iInter_of_finite (fun i=>isOpen_lt continuous_const (continuous_const.mul (rows_cont _ _ p.1 p.2 i.val)))))
theorem center_measured_row (l:ℕ)(g:ℝ)(W:RField (NBox l))(C:effective (step (l+1)) W∈centeredLinks (step (l+1))) (p:Sheet.FaceIdx l):
 rows (step (l+1)) g p.1 p.2 (asFrame W) 0=orient (Cube.negative (Sheet.faceAt (effective (step (l+1)) W) p)) 1:=by
  obtain ⟨v,d⟩:=p
  rw [all_compact_rows,physical_square]
  rcases C v d with h|h
  · rw [h,show (1:LQG.Kinematics.Graph.SU2)=centerTag false from rfl,center_character]
    norm_num [parity,centerTag,Cube.negative,MatrixClass.su2HalfTr,orient]
  · rw [h,show Lightlike.SU2.negOne=centerTag true from rfl,center_character]
    norm_num [parity,centerTag,Cube.negative,MatrixClass.su2HalfTr,Lightlike.SU2.negOne_coe,orient]
theorem evenPatch_contains {l:ℕ}(he:2∣l+1)(L:ℕ)(g:ℝ){b:ℝ}(b1:b<1):compactCenters (step (l+1))⊆evenPatch l L g b:=by
  rintro X ⟨W,rfl,C⟩
  let U:=effective (step (l+1)) W
  let σ:=fun p:Sheet.FaceIdx l=>Cube.negative (Sheet.faceAt U p)
  have closed:U∉Sheet.openSheet l:=fun h=>Set.disjoint_left.mp (no_center_defect l (by norm_num:(17:ℝ)/18<1)) (Sheet.open_subset l h) C
  have even:Even (∑p,Cube.bitCount (σ p)):=Sheet.even_negative_faces he closed
  refine Set.mem_iUnion.mpr ⟨⟨σ,even⟩,Set.mem_iInter.mpr (fun p=>Set.mem_iInter.mpr ?_)⟩
  intro i
  change b<stamp (σ p) i.val*rows (step (l+1)) g p.1 p.2 (asFrame W) i.val
  have A:asFrame W∈compactCenters (step (l+1)):=⟨W,rfl,C⟩
  rw [peak_spin_row A,center_measured_row l g W C p]
  change b<stamp (σ p) i.val*stamp (σ p) i.val
  rwa [stamp_sq]
theorem even_physical_open {l:ℕ}(he:2∣l+1){t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ):
 ∃U:Set (CubeStar.Field (NBox l)),IsOpen U ∧ compactCenters (step (l+1))⊆U ∧
  ∀ᶠm:ℕ in atTop,∀X∈U,0<(fullModel (step (l+1)) (3*m+1) (t^3/4) g X).re:=by
  classical
  obtain ⟨L,b,_,b1,H⟩:=physical_parity_rows ht nt
  refine ⟨evenPatch l L g b,evenPatch_open ..,evenPatch_contains he L g b1,?_⟩
  filter_upwards [H] with m J
  obtain ⟨q,unit,sgn⟩:=J;intro X h
  obtain ⟨σ,W⟩:=Set.mem_iUnion.mp h
  let z:=fun p:Sheet.FaceIdx l=>rows (step (l+1)) g p.1 p.2 X
  let w:=fun p:Sheet.FaceIdx l=>mean (t^3/4) (3*m+1) (realPacket (z p))
  have P(p:Sheet.FaceIdx l):0<q^(Cube.bitCount (σ.val p))*w p:=by
    apply sgn (σ.val p) (z p) (fun i=>rows_bound (step (l+1)) g p.1 p.2 X i);intro i hi
    exact (show b<Pocket.marked (σ.val p) (z p) i from Set.mem_iInter.mp (Set.mem_iInter.mp W p) (⟨i,by omega⟩:Fin (3*L+2))).le
  have A:=Finset.prod_pos (s:=Finset.univ) (fun p _=>P p)
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at A
  have one:q^(∑p,Cube.bitCount (σ.val p))=1:=by rcases unit with rfl|rfl;exact one_pow _;exact σ.property.neg_one_pow
  rw [one,one_mul,Fintype.prod_prod_type] at A
  unfold fullModel microModel;simp_rw [rows_average];simp only [←Complex.ofReal_prod,Complex.ofReal_re];exact A
#print axioms center_measured_row
#print axioms even_physical_open
end LQG.Continuum.Pocket
