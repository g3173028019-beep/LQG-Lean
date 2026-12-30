import LQG.Continuum.HanPhysicalOccupationRows
import LQG.Continuum.HanCapSevenWilsonAreaGate
import LQG.Continuum.HanOriginalCasimirShell
/-! All-cutoff Wilson area obstruction on the **signed Han integral**.
Unlike the cap-seven binomial expansion this uses the actual finite
occupation array at arbitrary cutoff A, including higher spins. The normalized physical interpretation assumes a nonzero face normalizer (in particular positive physical fugacity). The
compact Ward argument runs at each fixed H³-valued background and
therefore survives the outer integration. Only exact zeros are
asserted; allowed shells can still cancel. -/
noncomputable section
open Finset MeasureTheory
namespace LQG.Continuum.HanActualArea
open CubeStar HanPolar HanFace HanCapSeven
open HanCasimirArea (Rows Cell moment unpack phase population cost charged)
open HanStaggered (par)
def rows {A:ℕ}(N:Occupation A):Rows:=
 (univ:Finset (Fin A)).toList.map (fun i=>(i.val,(N i).val))
private theorem read_rows {I:Type*}(indices:List I)(k m:I→ℕ)(f:ℕ→ℕ):
 moment f (indices.map (fun i=>(k i,m i)))=(indices.map (fun i=>m i*f (k i))).sum:=by
 induction indices with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,moment,List.sum_cons,ih]
theorem row_sum {A:ℕ}(N:Occupation A)(f:ℕ→ℕ):
 moment f (rows N)=∑i,(N i).val*f i.val:=by
 rw [rows,read_rows,Finset.sum_map_toList]
theorem measured_energy {A:ℕ}(N:Occupation A):moment HanCasimirArea.cas (rows N)=HanFace.energy N:=by
 rw [row_sum];rfl
variable {V:Type*}[Fintype V][AddCommGroup V]
theorem measured_charge (δ:Axis→V)(q:V×Axis→Bool)(p:FaceIx V){A:ℕ}(N:Occupation A):
 moment (fun k=>k+1) (rows N)*hits δ q p.1 p.2=faceFlow δ q p N:=by
 rw [row_sum,Finset.sum_mul];unfold faceFlow
 apply sum_congr rfl;intro i _;ring
private theorem occupied_rows {A:ℕ}{N:Occupied V A}(ad:N∈assignments V A)(p:FaceIx V):
 0<moment HanCasimirArea.cas (rows (N p)):=by
 rw [measured_energy]
 have live:∀p,N p∈states A:=Fintype.mem_piFinset.mp ad
 exact ((mem_filter.mp (live p)).2).1
def packed {W H δ}(C:PlaneMap (W:=W) (H:=H) (V:=V) δ){A:ℕ}(N:Occupied V A):List (Cell W H):=
 (univ:Finset (FaceIx V)).toList.map (fun p=>⟨prFace C p,unpack (rows (N p))⟩)
def excessEnergy {A:ℕ}(N:Occupied V A):ℕ:=∑p,HanFace.energy (N p)-3
def extraCount {A:ℕ}(N:Occupied V A):ℕ:=∑p,(∑i,(N p i).val)-1
private theorem book_list {I:Type*}{W H:ℕ}(T:List I)(P:I→Cell W H):
 cost (T.map P)=(T.map (fun i=>HanCasimirArea.excess (P i).stack)).sum ∧
 population (T.map P)=(T.map (fun i=>HanCasimirArea.extra (P i).stack)).sum:=by
 induction T with
 | nil=>exact ⟨rfl,rfl⟩
 | cons i l ih=>simp [cost,population,ih.1,ih.2]
theorem original_sums {W H δ}(C:PlaneMap (W:=W) (H:=H) (V:=V) δ)
 {A:ℕ}{N:Occupied V A}(ad:N∈assignments V A):
 cost (packed C N)=excessEnergy N ∧ population (packed C N)=extraCount N:=by
 have L:=book_list (univ:Finset (FaceIx V)).toList (fun p=>(⟨prFace C p,unpack (rows (N p))⟩:Cell W H))
 simp only [Finset.sum_map_toList] at L
 constructor
 · refine L.1.trans ?_;apply sum_congr rfl;intro p _
   have E:=(HanCasimirArea.actual_rows _ (occupied_rows ad p)).1
   change HanCasimirArea.energy (unpack (rows (N p)))-3=_
   rw [E,measured_energy]
 · refine L.2.trans ?_;apply sum_congr rfl;intro p _
   have E:=(HanCasimirArea.actual_rows _ (occupied_rows ad p)).2.1
   simp only [row_sum,Nat.mul_one] at E;omega
theorem real_column {W H δ}(C:PlaneMap (W:=W) (H:=H) (V:=V) δ)
 {A:ℕ}{N:Occupied V A}(ad:N∈assignments V A)(s:WilsonSurface.Site W H)(d:WilsonSurface.Dir):
 par (fullFlow δ (pulse C s d) N)=WilsonSurface.test (charged (packed C N)) s d:=by
 let q:=pulse C s d
 have A:=HanCasimirArea.actual_flux_list (univ:Finset (FaceIx V)).toList (prFace C) (fun p=>rows (N p))
    s d (fun p=>hits δ q p.1 p.2) (fun p=>face_count C p s d) (occupied_rows ad)
 simp only [Finset.sum_map_toList,measured_charge] at A
 have background:WilsonSurface.test ((univ:Finset (FaceIx V)).toList.map (prFace C)) s d=false:=by
   rw [←sum_pulses];unfold insertions
   rw [Fintype.sum_prod_type,six_valences,HanStaggered.product_parity]
   rfl
 rw [background,Bool.false_xor] at A;exact A
def coeff (δ:Axis→V){A:ℕ}(N:Occupied V A)(P:List (SourceEdge V))(j:ℕ)(g l:ℝ)(X:Fld V):ℂ:=
 ∫U,sourceChar P j U*monoLattice δ g l N X U ∂linkRotations V
/-- Exact eligibility constraint at *every* seven-frame boost
background and every cutoff, for the defined normalized coefficient.
For a genuine odd spin Wilson rectangle use actualPlane on the product torus. -/
theorem nonzero_needs_area {W H r c δ}(C:PlaneMap (W:=W) (H:=H) (V:=V) δ)
 (hr:r≤W+1)(hc:c≤H+1)(j:ℕ)(odd:Odd j){A:ℕ}{N:Occupied V A}(ad:N∈assignments V A)
 (g l:ℝ)(X:Fld V)(survives:coeff δ N (wilsonPath C r c) j g l X≠0):
 let m:=min (r*c) ((W+1)*(H+1)-r*c)
 3*extraCount N+5*(m-extraCount N)≤excessEnergy N ∧ 3*m≤excessEnergy N:=by
 let F:=charged (packed C N)
 have J:par j=true:=decide_eq_true (Nat.odd_iff.mp odd)
 have ward(s)(d):par (crossings (wilsonPath C r c) (pulse C s d))=WilsonSurface.test F s d:=by
   by_contra different;apply survives
   apply source_odd δ g l N X _ j (pulse C s d)
   apply Nat.odd_iff.mpr;apply of_decide_eq_true
   apply WilsonSurface.detects_odd _ _ _ J
   rw [real_column C ad];exact different
 have W(s):WilsonSurface.test F s .x=WilsonSurface.horizontal r c s:=by
   have v:=ward s .x;rw [wilsonPath,path_count,WilsonSurface.path_x hr] at v;exact v.symm
 have Y(s):WilsonSurface.test F s .y=WilsonSurface.vertical r c s:=by
   have v:=ward s .y;rw [wilsonPath,path_count,WilsonSurface.path_y hc] at v;exact v.symm
 have G:=HanCasimirArea.sharp_casimir_gate hr hc (packed C N) W Y
 dsimp only at G;rw [(original_sums C ad).1,(original_sums C ad).2] at G;exact G
/-- A complete fixed two-parameter shell of the original signed
finite state sum vanishes before integration over the boosts. -/
def shellSum (δ:Axis→V)(A E p:ℕ)(P:List (SourceEdge V))(j:ℕ)(g l:ℝ)(X:Fld V):ℂ:=
 ∑N∈(assignments V A).filter (fun N=>excessEnergy N=E ∧ extraCount N=p),coeff δ N P j g l X
theorem forbidden_shell {W H r c δ}(C:PlaneMap (W:=W) (H:=H) (V:=V) δ)
 (hr:r≤W+1)(hc:c≤H+1)(j:ℕ)(odd:Odd j)(A E p:ℕ)(g l:ℝ)(X:Fld V)
 (short:E<3*p+5*(min (r*c) ((W+1)*(H+1)-r*c)-p)):
 shellSum δ A E p (wilsonPath C r c) j g l X=0:=by
 apply sum_eq_zero;intro N hN
 obtain ⟨ad,e,n⟩:=mem_filter.mp hN
 by_contra nonzero
 have b:=(nonzero_needs_area C hr hc j odd ad g l X nonzero).1
 rw [e,n] at b;omega
#print axioms original_sums
#print axioms real_column
#print axioms nonzero_needs_area
#print axioms forbidden_shell
end LQG.Continuum.HanActualArea
