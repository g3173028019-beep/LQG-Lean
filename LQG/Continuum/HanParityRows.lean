import LQG.Continuum.HanSignPockets
import LQG.Continuum.ParitySign
/-! The sign at either center propagates uniformly to a fixed open set of
low projected Lorentz-spin rows, at both parities of the area cutoff. -/
noncomputable section
open Filter Real Finset
open scoped Topology
namespace LQG.Continuum.Pocket
open Angular Transfer HanFace CenterResidue
private theorem recover_sign {a c x ε T q:ℝ}{m:ℕ} (h:abs (a/x^m-c)≤ε+T)
 (hc:2*ε<q*c) (ht:T≤ε) (qu:|q|=1) (xp:100/101≤x):0<q*a:=by
  have d:abs (q*(a/x^m)-q*c)≤ε+T:=by rwa [←mul_sub,abs_mul,qu,one_mul]
  have y:0<q*(a/x^m):=by linarith only [(abs_le.mp d).1,hc,ht]
  rw [←mul_div_assoc] at y
  exact (div_pos_iff_of_pos_right (pow_pos (lt_of_lt_of_le (by norm_num:(0:ℝ)<100/101) xp) m)).mp y
def LocalSign (t:ℝ)(m L:ℕ)(b q:ℝ):Prop:=
 ∀(sg:Bool)(z:ℕ→ℝ),(∀i,|z i|≤1)→(∀i:ℕ,i≤3*L+1→b≤ marked sg z i)→
 0<q^Cube.bitCount sg*mean (t^3/4) (3*m+1) (realPacket z)
theorem physical_parity_rows {t:ℝ}(ht:t∈band)(nt:eta t≠0):
 ∃L:ℕ,∃b:ℝ,100/101<b ∧ b<1 ∧ ∀ᶠm:ℕ in atTop,∃q:ℝ,(q=1 ∨ q= -1) ∧ LocalSign t m L b q:=by
  let ε:=Sheet.margin t
  have ep:0<ε:=Sheet.margin_pos nt
  obtain ⟨L,b,b0,b1,near,tail⟩:=near_parameters ep
  refine ⟨L,b,b0,b1,?_⟩
  have S(p:ℕ):∀ᶠn:ℕ in atTop,LocalSign t (MatrixClass.parityCut p n) L b (Sheet.polarity (MatrixClass.fluxSign p*eta t)):=by
    filter_upwards [Sheet.protected_corners ht nt p,(MatrixClass.cut_cofinal p).eventually_ge_atTop 1] with n hc hm
    intro sg z bound lo
    let m:=MatrixClass.parityCut p n
    let c:=Sheet.polarity (Sheet.cornerValue p t sg)
    have r:100/101≤ marked sg z 0:=b0.le.trans (lo 0 (by omega))
    have h:=full_near_ratio ht hm sg z bound (lt_trans (by norm_num) b0) b1.le ep r lo near
    have C:2*ε<c*mean (t^3/4) (3*m+1) (realPacket (stamp sg)):=by
      rw [center_mean];exact hc sg
    have pos:=recover_sign h C tail (Sheet.polarity_abs _) r
    have eq:c=(Sheet.polarity (MatrixClass.fluxSign p*eta t))^Cube.bitCount sg:=by
      cases sg <;>simp [c,Sheet.polarity,Sheet.cornerValue,Cube.bitCount]
    rwa [eq] at pos
  obtain ⟨N,hN⟩:=eventually_atTop.1 (S 0)
  obtain ⟨M,hM⟩:=eventually_atTop.1 (S 1)
  apply eventually_atTop.2;refine ⟨2*max N M+2,?_⟩;intro m hm
  have eq:m=MatrixClass.parityCut 0 (m/2) ∨ m=MatrixClass.parityCut 1 (m/2):=by unfold MatrixClass.parityCut;omega
  have unit(p:ℕ):Sheet.polarity (MatrixClass.fluxSign p*eta t)=1 ∨ Sheet.polarity (MatrixClass.fluxSign p*eta t)= -1:=by unfold Sheet.polarity;split <;>simp
  rcases eq with e|e
  · exact ⟨_,unit 0,by rw [e];exact hN _ (by omega)⟩
  · exact ⟨_,unit 1,by rw [e];exact hM _ (by omega)⟩
#print axioms physical_parity_rows
end LQG.Continuum.Pocket
