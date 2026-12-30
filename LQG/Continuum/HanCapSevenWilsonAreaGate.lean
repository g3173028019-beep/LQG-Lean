import LQG.Continuum.HanCapSevenAreaCoefficients
import LQG.Continuum.HanWilsonColumnMeasurements
/-! Pull the column tests back to the **same compact link variables**
that the Lorentzian 7H³/vertex density integrates. The rectangular
Wilson path is a literal list including both reverse sides. Select
the two projected axes; the two transverse periods can be arbitrary.
No independence of distinct faces or absolutely positive amplitudes. -/
noncomputable section
open Finset MeasureTheory
open scoped NNReal
namespace LQG.Continuum.HanCapSeven
open CubeStar HanPolar HanBulk

def direction (i:Axis):WilsonSurface.Dir:=![.x,.y,.z,.t] i
def axis:WilsonSurface.Dir→Axis | .x=>0 | .y=>1 | .z=>2 | .t=>3
theorem dir_axis (d:WilsonSurface.Dir):direction (axis d)=d:=by cases d <;> rfl
variable {V:Type*}[Fintype V][AddCommGroup V]
structure PlaneMap {W H:ℕ}(δ:Axis→V) where
 project : V→WilsonSurface.Site W H
 advance : ∀v i,project (v+δ i)=WilsonSurface.step (project v) (direction i)
 section_ : WilsonSurface.Site W H→V
 rightInv : ∀s,project (section_ s)=s
def pulse {W H δ}(C:PlaneMap (W:=W) (H:=H) (V:=V) δ)(s:WilsonSurface.Site W H)(d:WilsonSurface.Dir)(e:V×Axis):Bool:=
 WilsonSurface.oneEdge s d (C.project e.1) (direction e.2)
def prFace {W H δ}(C:PlaneMap (W:=W) (H:=H) (V:=V) δ)(p:FaceIx V):WilsonSurface.Face W H:=
 ⟨C.project p.1,direction (firstAxis p.2),direction (secondAxis p.2)⟩
def liftLink {W H δ}(C:PlaneMap (W:=W) (H:=H) (V:=V) δ)(e:WilsonSurface.Link W H):SourceEdge V:=
 ((C.section_ e.1.1,axis e.1.2),e.2)
def wilsonPath {W H δ}(C:PlaneMap (W:=W) (H:=H) (V:=V) δ)(r c:ℕ):List (SourceEdge V):=
 (WilsonSurface.path W H r c).map (liftLink C)
private theorem bit_nat (a:Bool):bitN a=a.toNat:=by cases a <;> rfl
theorem face_count {W H δ}(C:PlaneMap (W:=W) (H:=H) (V:=V) δ)
 (p:FaceIx V)(s:WilsonSurface.Site W H)(d:WilsonSurface.Dir):
 HanStaggered.par (hits δ (pulse C s d) p.1 p.2)=WilsonSurface.boundary (prFace C p) s d:=by
 simp [hits,edgeOf,pulse,prFace,C.advance,bit_nat,WilsonSurface.boundary,WilsonSurface.four_incidence]
theorem sum_pulses {W H δ}(C:PlaneMap (W:=W) (H:=H) (V:=V) δ)
 (S:Finset (FaceIx V))(s:WilsonSurface.Site W H)(d:WilsonSurface.Dir):
 HanStaggered.par (insertions δ (pulse C s d) S)=WilsonSurface.test (S.toList.map (prFace C)) s d:=by
 have E(L:List (FaceIx V)):
   HanStaggered.par ((L.map (fun p=>hits δ (pulse C s d) p.1 p.2)).sum)=WilsonSurface.test (L.map (prFace C)) s d:=by
   induction L with
   | nil=>rfl
   | cons p l ih=>simp only [List.map_cons,List.sum_cons,WilsonSurface.par_add,face_count,WilsonSurface.test,ih]
 simpa only [insertions,Finset.sum_map_toList] using E S.toList
theorem path_count {W H δ}(C:PlaneMap (W:=W) (H:=H) (V:=V) δ)
 (L:List (WilsonSurface.Link W H))(s:WilsonSurface.Site W H)(d:WilsonSurface.Dir):
 crossings (L.map (liftLink C)) (pulse C s d)=WilsonSurface.walks L s d:=by
 induction L with
 | nil=>rfl
 | cons e l ih=>
  change bitN (pulse C s d (liftLink C e).1)+crossings (l.map (liftLink C)) (pulse C s d)=_
  rw [ih];unfold WilsonSurface.walks;rw [List.countP_cons]
  simp only [liftLink,pulse,C.rightInv,dir_axis,bitN];omega
/-- Actual signed (unnormalized) coefficient from a specific set S of
doubled faces. Only its vanishing is claimed. The defect count is
added to one fundamental strand on each of the 6V faces. -/
theorem forbidden_coefficient {W H r h δ}(C:PlaneMap (W:=W) (H:=H) (V:=V) δ)
 (hr:r ≤ W+1)(hc:h ≤ H+1)(j:ℕ)(odd:Odd j)(S:Finset (FaceIx V))
 (short:S.card<min (r*h) ((W+1)*(H+1)-r*h))(g:ℝ)(c:ℝ≥0):
 coeff δ (wilsonPath C r h) j S g c=0:=by
 let F:=S.toList.map (prFace C)
 have budget:F.length<min (r*h) ((W+1)*(H+1)-r*h):=by simpa [F] using short
 have jj:HanStaggered.par j=true:=decide_eq_true (Nat.odd_iff.mp odd)
 rcases WilsonSurface.rejecting_link hr hc F budget with ⟨s,no⟩|⟨s,no⟩
 · apply coeff_ward _ _ _ _ _ _ (pulse C s .x)
   apply Nat.odd_iff.mpr;apply of_decide_eq_true
   apply WilsonSurface.detects_odd _ _ _ jj
   rw [sum_pulses,wilsonPath,path_count,WilsonSurface.path_x hr];exact Ne.symm no
 · apply coeff_ward _ _ _ _ _ _ (pulse C s .y)
   apply Nat.odd_iff.mpr;apply of_decide_eq_true
   apply WilsonSurface.detects_odd _ _ _ jj
   rw [sum_pulses,wilsonPath,path_count,WilsonSurface.path_y hc];exact Ne.symm no

/-- Explicit product torus. The splitting automatically agrees with
the physical in-plane directions in the original four-link path. -/
abbrev XYZT (W H:ℕ)(Z T:Type*):=(ZMod (W+1)×ZMod (H+1))×(Z×T)
def actualDirs (W H:ℕ){Z T:Type*}[AddCommGroup Z][AddCommGroup T](z:Z)(t:T):Axis→XYZT W H Z T:=
 ![((1,0),(0,0)),((0,1),(0,0)),((0,0),(z,0)),((0,0),(0,t))]
def actualPlane (W H:ℕ){Z T:Type*}[AddCommGroup Z][AddCommGroup T][Fintype Z][Fintype T](z:Z)(t:T):
 PlaneMap (W:=W) (H:=H) (actualDirs W H z t) where
 project := fun p=>p.1
 advance := by
  intro v i;fin_cases i <;> simp [actualDirs,direction,WilsonSurface.step,WilsonSurface.right,WilsonSurface.up,WilsonSurface.bump,Fin.ext_iff,Fin.val_add,Prod.mk.injEq]
 section_ := fun s=>(s,(0,0))
 rightInv := fun _=>rfl
#print axioms forbidden_coefficient
#print axioms actualPlane
end LQG.Continuum.HanCapSeven
