import LQG.Continuum.HanSignPockets
import LQG.Continuum.HanHigherSpinLock
/-! Away from a balanced fugacity, on the aligned parity of the area
cap all plaquettes have strictly positive microscopic weight on a
*single fixed open neighbourhood of the entire true center saddle*.
No global sign assumption and no independent-plaquette integration. -/
noncomputable section
open MeasureTheory Filter Set Finset Real
open scoped Topology
namespace LQG.Continuum.Pocket
open Angular Transfer HanFace CenterResidue CubeStar HanPolar
def margin (t:ℝ):ℝ:=min 1 |eta t|/8
def aligned (t:ℝ)(m:ℕ):Prop:=0<(-1:ℝ)^m*eta t
theorem margin_pos {t:ℝ}(nt:eta t≠0):0< margin t:=by unfold margin;exact div_pos (lt_min (by norm_num) (abs_pos.mpr nt)) (by norm_num)
theorem central_margin {t:ℝ}(ht:t∈band)(nt:eta t≠0):
 ∀ᶠ m:ℕ in atTop,aligned t m→∀sg:Bool,4*margin t≤ mean (t^3/4) (3*m+1) (realPacket (stamp sg)):=by
  let e:=margin t
  have ep:0< e:=margin_pos nt
  have h:∀ᶠm:ℕ in atTop,|demod (t^3/4) m-eta t|< e:=by simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (physical_center_limit ht) e ep)
  have e1:8*e≤1:=by dsimp [e,margin];linarith [min_le_left (1:ℝ) |eta t|]
  have e2:8*e≤|eta t|:=by dsimp [e,margin];linarith [min_le_right (1:ℝ) |eta t|]
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with m hm mm
  intro al sg;rw [center_mean]
  cases sg with
  | false=>
    change 4*e≤(face (t^3/4) (3*m+1)).eval 1/(face (t^3/4) (3*m+1)).eval 1
    rw [div_self (positive_partition (band_switch ht).1 (show 3≤3*m+1 by omega)).ne'];linarith
  | true=>
    let q:=(-1:ℝ)^m
    have qa:|q|=1:=by simp [q,abs_pow]
    have qq:q*q=1:=by rw [←sq,←sq_abs,qa];norm_num
    have side:q*eta t=|eta t|:=by rw [←abs_of_pos al,abs_mul,qa,one_mul]
    have E:abs (q*demod (t^3/4) m-|eta t|)< e:=by rw [←side,←mul_sub,abs_mul,qa,one_mul];exact hm
    have A:q*demod (t^3/4) m=(face (t^3/4) (3*m+1)).eval (-1)/(face (t^3/4) (3*m+1)).eval 1:=by
      unfold demod;change q*(q*_/ _)=_;rw [←mul_div_assoc,←mul_assoc,qq,one_mul]
    rw [A] at E
    change 4*e≤(face (t^3/4) (3*m+1)).eval (-1)/(face (t^3/4) (3*m+1)).eval 1;linarith only [(abs_lt.mp E).1,e2,ep]
variable {V:Type*}[Fintype V][AddCommGroup V]
def positivePatch (δ:Axis→V)(g:ℝ)(L:ℕ)(b:ℝ):Set (CubeStar.Field V):=
 ⋂p:V×Plane,⋃sg:Bool,⋂i:Fin (3*L+2),{X|b< marked sg (rows δ g p.1 p.2 X) i.val}
theorem patch_open (δ:Axis→V)(g:ℝ)(L:ℕ)(b:ℝ):IsOpen (positivePatch δ g L b):=
 isOpen_iInter_of_finite (fun p=>isOpen_iUnion (fun sg=>isOpen_iInter_of_finite (fun i=>isOpen_lt continuous_const (continuous_const.mul (rows_cont δ g p.1 p.2 i.val)))))
theorem contains_centers (δ:Axis→V)(g:ℝ)(L:ℕ){b:ℝ}(b1:b<1):compactCenters δ⊆positivePatch δ g L b:=by
  intro X h;have P:peaked δ g X:=(exact_peak_locus δ g X).mpr h
  apply Set.mem_iInter.mpr;intro p
  obtain ⟨sg,S⟩:∃sg:Bool,rows δ g p.1 p.2 X 0=orient sg 1:=by
    rcases abs_eq_abs.mp (show |rows δ g p.1 p.2 X 0|=|(1:ℝ)| by simpa using P p.1 p.2) with a|a
    · exact ⟨false,a⟩
    · exact ⟨true,a⟩
  apply Set.mem_iUnion.mpr;refine ⟨sg,Set.mem_iInter.mpr ?_⟩;intro i
  change b< stamp sg i.val*rows δ g p.1 p.2 X i.val
  rw [peak_spin_row h,S,←stamp,stamp_sq];exact b1
private theorem recover_positive {a c x ε T:ℝ} {m:ℕ} (h:abs (a/x^m-c)≤ε+T) (hc:4*ε≤c) (ht:T≤ε) (ep:0<ε) (xp:100/101≤x):0<a:=by
  have y:0<a/x^m:=by linarith only [(abs_le.mp h).1,hc,ht,ep]
  have xpos:0<x:=lt_of_lt_of_le (by norm_num:(0:ℝ)<100/101) xp
  exact (div_pos_iff_of_pos_right (pow_pos xpos m)).mp y
theorem positive_center_neighbourhood {t:ℝ}(ht:t∈band)(nt:eta t≠0)(δ:Axis→V)(g:ℝ):
 ∃U:Set (CubeStar.Field V),IsOpen U ∧ compactCenters δ⊆U ∧ ∀ᶠm:ℕ in atTop,aligned t m→∀X∈U,0<(fullModel δ (3*m+1) (t^3/4) g X).re:=by
  have ep:=margin_pos nt;obtain ⟨L,b,b0,b1,near,tail⟩:=near_parameters ep
  refine ⟨positivePatch δ g L b,patch_open ..,contains_centers δ g L b1,?_⟩
  filter_upwards [central_margin ht nt,eventually_ge_atTop (1:ℕ)] with m C hm
  intro al X hX
  have F(v:V)(d:Plane):0< mean (t^3/4) (3*m+1) (realPacket (rows δ g v d X)):=by
    obtain ⟨sg,J⟩:=Set.mem_iUnion.mp (Set.mem_iInter.mp hX (v,d))
    let z:=rows δ g v d X
    have lo(i:ℕ)(hi:i≤3*L+1):b≤ marked sg z i:=(show b< marked sg z i from Set.mem_iInter.mp J (⟨i,by omega⟩:Fin (3*L+2))).le
    have f0:100/101≤ marked sg z 0:=b0.le.trans (lo 0 (by omega))
    have E:=full_near_ratio ht hm sg z (rows_bound δ g v d X) (by linarith:b>0) b1.le ep f0 lo near
    exact recover_positive E (C al sg) tail ep f0
  unfold fullModel microModel;simp_rw [rows_average];simp only [←Complex.ofReal_prod,Complex.ofReal_re]
  exact prod_pos (fun v _=>prod_pos (fun d _=>F v d))
#print axioms positive_center_neighbourhood
end LQG.Continuum.Pocket
