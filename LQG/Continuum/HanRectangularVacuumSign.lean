import LQG.Continuum.HanRectangularFluxParity
import LQG.Continuum.HanSignedVacuumSelection
/-! All cap parities for a rectangular torus. A transverse spatial
checker in every plane is used only at compact centers; orientation,
radial integrations, occupations, and signed weights remain physical. -/
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Topology
namespace LQG.Continuum.RectFlux
open Angular Transfer HanFace CenterResidue CubeStar HanPolar Pocket
variable {V:Type*}[Fintype V][AddCommGroup V]
def positivePatch (δ:Axis→V)(L:ℕ)(g b:ℝ):Set (CubeStar.Field V):=
 ⋃σ:{σ:V×Plane→Bool // Even (∑p,Cube.bitCount (σ p))},
 ⋂p:V×Plane,⋂i:Fin (3*L+2), {X|b<Pocket.marked (σ.val p) (rows δ g p.1 p.2 X) i.val}
private theorem contains {δ:Axis→V}(ck:Checks δ)(L:ℕ)(g:ℝ){b:ℝ}(b1:b<1):
 compactCenters δ⊆positivePatch δ L g b:=by
  rintro X ⟨W,rfl,C⟩
  let U:=effective δ W;let σ:=flag δ U
  have cen:U∈Pocket.centeredLinks δ:=C
  refine Set.mem_iUnion.mpr ⟨⟨σ,even_total ck cen⟩,Set.mem_iInter.mpr (fun p=>Set.mem_iInter.mpr ?_)⟩
  intro i
  have A:asFrame W∈compactCenters δ:=⟨W,rfl,C⟩
  have e:rows δ g p.1 p.2 (asFrame W) 0=orient (σ p) 1:=by
    rw [all_compact_rows];dsimp only [σ,flag,U]
    rcases C p.1 p.2 with h|h
    · rw [h,show (1:LQG.Kinematics.Graph.SU2)=centerTag false from rfl,center_character]
      norm_num [parity,centerTag,Cube.negative,MatrixClass.su2HalfTr,orient]
    · rw [h,show Lightlike.SU2.negOne=centerTag true from rfl,center_character]
      norm_num [parity,centerTag,Cube.negative,MatrixClass.su2HalfTr,Lightlike.SU2.negOne_coe,orient]
  change b<stamp (σ p) i.val*rows δ g p.1 p.2 (asFrame W) i.val
  rw [peak_spin_row A,e];change b<stamp (σ p) i.val*stamp (σ p) i.val;rwa [stamp_sq]
private theorem positive_on_patch {δ:Axis→V}{L:ℕ}{g b q t:ℝ}{m:ℕ}(sgn:LocalSign t m L b q)(unit:q=1 ∨ q= -1)
 {X:CubeStar.Field V}(h:X∈positivePatch δ L g b):0<(fullModel δ (3*m+1) (t^3/4) g X).re:=by
  obtain ⟨σ,W⟩:=Set.mem_iUnion.mp h
  let z:=fun p:V×Plane=>rows δ g p.1 p.2 X
  let w:=fun p:V×Plane=>mean (t^3/4) (3*m+1) (realPacket (z p))
  have P(p:V×Plane):0<q^(Cube.bitCount (σ.val p))*w p:=by
    apply sgn (σ.val p) (z p) (fun i=>rows_bound δ g p.1 p.2 X i);intro i hi
    exact (show b<Pocket.marked (σ.val p) (z p) i from Set.mem_iInter.mp (Set.mem_iInter.mp W p) (⟨i,by omega⟩:Fin (3*L+2))).le
  have A:=Finset.prod_pos (s:=Finset.univ) (fun p _=>P p)
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at A
  have one:q^(∑p,Cube.bitCount (σ.val p))=1:=by rcases unit with rfl|rfl;exact one_pow _;exact σ.property.neg_one_pow
  rw [one,one_mul,Fintype.prod_prod_type] at A
  unfold fullModel microModel;simp_rw [rows_average];simp only [←Complex.ofReal_prod,Complex.ofReal_re];exact A
theorem rectangular_sign {δ:Axis→V}(ck:Checks δ){t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ):
 ∃B r:ℝ,0≤B ∧ 0<r ∧ r<1 ∧ ∀ᶠm:ℕ in atTop,0≤1-meanSign δ t g m ∧ 1-meanSign δ t g m≤B*r^m:=by
  classical
  obtain ⟨L,b,_,b1,T⟩:=physical_parity_rows ht nt
  let U:=positivePatch δ L g b
  have op:IsOpen U:=isOpen_iUnion (fun _=>isOpen_iInter_of_finite (fun p=>isOpen_iInter_of_finite (fun i=>isOpen_lt continuous_const (continuous_const.mul (rows_cont δ g p.1 p.2 i.val)))))
  have dis:Disjoint Uᶜ (compactCenters δ):=Set.disjoint_left.mpr (fun _ h c=>h (contains ck L g b1 c))
  obtain ⟨B,r,bp,rp,r1,H⟩:=outside_centers ht δ g op.isClosed_compl dis
  refine ⟨2*B,r,by positivity,rp,r1,?_⟩
  filter_upwards [T,eventually_ge_atTop (1:ℕ)] with m t0 hm;obtain ⟨q,unit,sgn⟩:=t0
  rw [signed_deficit ht δ g hm]
  have miss:minusRegion δ t g m⊆Uᶜ:=fun x hx hu=>hx.not_ge (positive_on_patch sgn unit hu).le
  have lo:0≤absProbability δ t g m (minusRegion δ t g m):=div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hi:=(subset_probability ht δ g hm miss).trans (H m hm)
  constructor <;>linarith
#print axioms rectangular_sign
end LQG.Continuum.RectFlux
