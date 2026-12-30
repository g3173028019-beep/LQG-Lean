import LQG.Continuum.RelativeWindow
import LQG.Continuum.ClosedEnsemble
/-! The parity-resolved **sign** of the actual bare all-spin stack in an
entire fixed neighborhood of its two centers, not only on the centers
or in a shrinking Gaussian chart. Off balance these signs are separated
from zero after dividing by the macroscopic half-spin carrier. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace LQG.Continuum.Sheet
open LQG.Kinematics.Graph LQG.Continuum.Cube MatrixClass Angular CenterResidue
def cornerValue (p:ℕ) (t:ℝ) (b:Bool):ℝ:=if b then fluxSign p*eta t else 1
def polarity (c:ℝ):ℝ:=if c<0 then -1 else 1
def margin (t:ℝ):ℝ:=min 1 |eta t|/4

theorem polarity_mul (c:ℝ):polarity c*c=|c|:=by
  by_cases h:c<0
  · simp [polarity,h,abs_of_neg h]
  · simp [polarity,h,abs_of_nonneg (not_lt.mp h)]
theorem polarity_abs (c:ℝ):|polarity c|=1:=by unfold polarity;split <;> norm_num
theorem corner_convergence {t:ℝ} (ht:t∈band) (p:ℕ) (b:Bool):
    Tendsto (fun n:ℕ=>height (t^3/4) (parityCut p n) (orient b 1)) atTop (𝓝 (cornerValue p t b)):=by
  have h:=(center_height_limit ht b).comp (cut_cofinal p)
  cases b
  · simpa [Function.comp_def,demodSign,centerLimit,cornerValue,orient] using h
  · have h':Tendsto (fun n:ℕ=>fluxSign p*height (t^3/4) (parityCut p n) (-1)) atTop (𝓝 (eta t)):=by
      simpa [Function.comp_def,demodSign,centerLimit,orient,cut_sign] using h
    have he:fluxSign p*fluxSign p=1:=by simp only [fluxSign,←mul_pow];norm_num
    simpa [cornerValue,orient,←mul_assoc,he] using h'.const_mul (fluxSign p)

theorem margin_pos {t:ℝ} (h:eta t≠0):0 < margin t:=by unfold margin;positivity
theorem protected_corners {t:ℝ} (ht:t∈band) (hne:eta t≠0) (p:ℕ) :
    ∀ᶠ n:ℕ in atTop,∀ b:Bool,2*margin t <
       polarity (cornerValue p t b)*height (t^3/4) (parityCut p n) (orient b 1):=by
  apply (Filter.eventually_all).2;intro b
  have h:= (corner_convergence ht p b).const_mul (polarity (cornerValue p t b))
  rw [polarity_mul] at h
  apply h.eventually_const_lt
  have hx:min 1 |eta t| ≤ |cornerValue p t b|:=by
    cases b <;> simp [cornerValue,fluxSign,abs_mul,abs_pow]
  have hh:=margin_pos hne;unfold margin at hh ⊢;linarith

def goodCut (t:ℝ):ℝ:=max (101/102) (1-margin t/(100*(momentBound+1)*Real.pi^2))
theorem good_lt_one {t:ℝ} (h:eta t≠0):goodCut t<1:=by
  apply max_lt (by norm_num)
  have hm:=momentBound_nonneg;have hx:=margin_pos h
  have hp:0 < margin t/(100*(momentBound+1)*Real.pi^2):=by positivity
  linarith

theorem uniform_sign {t:ℝ} (ht:t∈band) (hne:eta t≠0) (p:ℕ):
    ∀ᶠ n:ℕ in atTop,∀ g:SU2,goodCut t < |su2HalfTr g| →
      0 < polarity (cornerValue p t (negative g))*physical t (parityCut p n) g:=by
  have hm:=momentBound_nonneg
  have hp2:0 < Real.pi^2:=sq_pos_of_pos pi_pos
  have hd:0<100*(momentBound+1)*Real.pi^2:=by positivity
  filter_upwards [protected_corners ht hne p,(cut_cofinal p).eventually_ge_atTop 1] with n hc hn
  intro g hg
  let x:=|su2HalfTr g|
  let u:=arccos x
  let k:=parityCut p n
  let b:=negative g
  let s:=polarity (cornerValue p t b)
  have hx:x ≤ 1:=abs_le.mpr (su2HalfTr_mem_Icc g)
  have hcos:cos u=x:=cos_arccos (by change -1 ≤ |su2HalfTr g|;linarith [abs_nonneg (su2HalfTr g)]) hx
  have hx':(101:ℝ)/102 ≤ cos u:=by rw [hcos];exact (le_max_left _ _).trans hg.le
  have ho:orient b x=su2HalfTr g:=by
    by_cases hh:su2HalfTr g<0
    · simp [b,x,negative,orient,hh,abs_of_neg hh]
    · simp [b,x,negative,orient,hh,abs_of_nonneg (not_lt.mp hh)]
  have h1:1-x < margin t/(100*(momentBound+1)*Real.pi^2):=by
    have hlow:1-margin t/(100*(momentBound+1)*Real.pi^2) < x:=(le_max_right _ _).trans_lt hg
    linarith
  have hu0:0 ≤ u:=arccos_nonneg _
  have hcoss:=cos_le_one_sub_mul_cos_sq (x:=u) (by rw [abs_of_nonneg hu0];exact arccos_le_pi _)
  rw [hcos] at hcoss
  have hu:(100*u^2)*momentBound ≤ margin t:=by
    have hA:(2/Real.pi^2)*u^2 ≤ 1-x:=by linarith
    have hb:((2/Real.pi^2)*u^2)*(100*(momentBound+1)*Real.pi^2) < margin t:=(lt_div_iff₀ hd).mp (hA.trans_lt h1)
    have hs:((2/Real.pi^2)*u^2)*(100*(momentBound+1)*Real.pi^2)=200*(momentBound+1)*u^2:=by field_simp;ring
    rw [hs] at hb
    nlinarith only [hb,mul_nonneg hm (sq_nonneg u),sq_nonneg u]
  have hf:|height (t^3/4) k (orient b x)/x^k-height (t^3/4) k (orient b 1)| ≤ margin t:=by
    have h':=relative_face hn ht b hx';rw [hcos] at h';exact h'.trans hu
  have hs:|s|=1:=polarity_abs _
  have ha:|s*(height (t^3/4) k (orient b x)/x^k)-s*height (t^3/4) k (orient b 1)| ≤ margin t:=by
    simpa only [←mul_sub,abs_mul,hs,one_mul] using hf
  have hmarg:=margin_pos hne
  have hcen:2*margin t < s*height (t^3/4) k (orient b 1):=hc b
  have ht0:0 < s*(height (t^3/4) k (orient b x)/x^k):=by linarith [(abs_le.mp ha).1]
  have xp:0 < x:=by rw [←hcos];linarith
  rw [←mul_div_assoc,div_pos_iff_of_pos_right (pow_pos xp k)] at ht0
  simpa [physical,ho] using ht0
#print axioms corner_convergence
#print axioms uniform_sign
end LQG.Continuum.Sheet
