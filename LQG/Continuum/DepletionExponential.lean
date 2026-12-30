import LQG.Continuum.GaussianWindow
/-! A uniform exponential moment of the *actual* number of missing condensate
strands. This is stronger than bounding the mean depletion, and is needed
to control any compact part of the group away from its center. -/
noncomputable section
open Filter Real
open scoped BigOperators
namespace LQG.Continuum.Angular
open HanFace Transfer CenterResidue

def loss {m:ℕ} (n:Occupation (3*m+1)) := m-(n 0).val
def spec {m:ℕ} (n:Occupation (3*m+1)) (i:Fin (3*m)) := (n i.succ).val
def key {m:ℕ} (n:Occupation (3*m+1)) : ℕ × (Fin (3*m)→ℕ) := (loss n,spec n)
def rho : ℝ := (tilt^2)⁻¹
def tilted (t:ℝ) (D:ℕ) (v:Fin D→ℕ) := productWeight (fug t D) v*tilt^(totalEnergy (grades D) v)
def whole (t:ℝ) (D:ℕ) (p:ℕ×(Fin D→ℕ)) := rho^p.1*tilted t D p.2
def momentBound : ℝ := 2*(1-rho)⁻¹*exp 8

theorem split_cost {m:ℕ} (n:Occupation (3*m+1)) :
    energy n=3*(n 0).val+totalEnergy (grades (3*m)) (spec n) := by
  unfold energy totalEnergy grades spec;rw [Fin.sum_univ_succ];simp [cas,mul_comm]

theorem half_cap {m:ℕ} {n:Occupation (3*m+1)} (hn:n∈states (3*m+1)) :
    (n 0).val≤m := by
  have he := (Finset.mem_filter.mp hn).2.2
  rw [split_cost] at he;omega

theorem key_inj (m:ℕ) : Set.InjOn (key (m:=m)) (states (3*m+1)) := by
  intro n hn n' hn' he
  have h1:=congrArg Prod.fst he
  have h2:=congrArg Prod.snd he
  change m-(n 0).val=m-(n' 0).val at h1
  have h:=half_cap hn;have h':=half_cap hn'
  funext i;refine Fin.cases ?_ (fun j=>?_) i
  · apply Fin.ext;omega
  · apply Fin.ext;exact congrFun h2 j

private theorem split_weight {m:ℕ} {t:ℝ} (ht:0<t) (n:Occupation (3*m+1)) :
    weight (t^3/4) n=(t^3)^(n 0).val*t^(totalEnergy (grades (3*m)) (spec n))*productWeight (fug t (3*m)) (spec n) := by
  have h := uncons_weight (t^3/4) (n 0) (fun i:Fin (3*m)=>n i.succ)
  have hr := micro_relative_packet ht (spec n)
  have hE : t^(totalEnergy (grades (3*m)) (spec n))≠0 := pow_ne_zero _ ht.ne'
  rw [div_eq_iff hE] at hr
  change productWeight (micro t (3*m)) (spec n)=_ at hr
  rw [show Fin.cons (n 0) (fun i:Fin (3*m)=>n i.succ)=n by ext i;refine Fin.cases ?_ (fun j=>?_) i <;> rfl] at h
  rw [h,show 4*(t^3/4)=t^3 by ring]
  change _^_*productWeight (micro t (3*m)) (spec n)=_
  rw [hr];ring

/-- Remove the condensate, record its deficit h. Since E_high≤3h+1 and
t/tilt≥1, tilting costs only (t/tilt) times a geometric factor in h. -/
theorem tilt_point {m:ℕ} {t:ℝ} (ht:t∈band) {n:Occupation (3*m+1)} (hn:n∈states (3*m+1)) :
    tilt^(loss n)*weight (t^3/4) n / (t^3)^m ≤ 2*whole t (3*m) (key n) := by
  let h:=loss n
  let E:=totalEnergy (grades (3*m)) (spec n)
  let W:=productWeight (fug t (3*m)) (spec n)
  have ht0 : 0<t := by have hh:=ht.1;unfold lowerT at hh;linarith
  have hc : 1≤t/tilt := by apply (one_le_div (by norm_num [tilt])).2;have hh:=ht.1;unfold lowerT tilt at *;linarith
  have hc2 : t/tilt≤2 := by apply (div_le_iff₀ (by norm_num [tilt])).2;have hh:=ht.2;unfold upperT tilt at *;linarith
  have hh : (n 0).val+h=m := Nat.add_sub_of_le (half_cap hn)
  have hcost:= (Finset.mem_filter.mp hn).2.2
  rw [split_cost] at hcost
  have he : E≤3*h+1 := by dsimp [E];omega
  have hP : 0≤W := Finset.prod_nonneg (fun i _=>pow_nonneg (rel_lt_one ht _ (by omega)).1 _)
  have hpe := pow_le_pow_right₀ hc he
  have hpow : (t^3)^m=(t^3)^(n 0).val*(t^3)^h := by rw [←pow_add,hh]
  have hro : (tilt/t^3)*(t/tilt)^3=rho := by unfold rho tilt;field_simp
  have id : tilt^h*t^E/(t^3)^h=((tilt/t^3)^h*(t/tilt)^E)*tilt^E := by
    rw [div_pow,div_pow];field_simp [ht0.ne',show tilt≠0 by norm_num [tilt]]
  have hcomp : (tilt/t^3)^h*(t/tilt)^E ≤2*rho^h := by
    apply (mul_le_mul_of_nonneg_left hpe (pow_nonneg (div_nonneg (by norm_num [tilt]) (pow_nonneg ht0.le _)) _)).trans
    rw [pow_succ (t/tilt) (3*h),pow_mul (t/tilt) 3 h,←mul_assoc,←mul_pow,hro]
    exact (mul_le_mul_of_nonneg_left hc2 (show 0≤rho^h by unfold rho tilt;positivity)).trans_eq (by ring)
  have hmajor := mul_le_mul_of_nonneg_right hcomp (mul_nonneg hP (pow_nonneg (by norm_num [tilt]:0≤tilt) E))
  rw [split_weight ht0,hpow]
  change tilt^h*((t^3)^_*t^E*W)/((t^3)^_*(t^3)^h) ≤2*(rho^h*(W*tilt^E))
  calc _ = (tilt^h*t^E/(t^3)^h)*W := by field_simp [ht0.ne']
       _ = ((tilt/t^3)^h*(t/tilt)^E)*(W*tilt^E) := by rw [id];ring
       _ ≤ _ := by linarith only [hmajor]

theorem pure_lower {m:ℕ} (hm:1≤m) {t:ℝ} (ht:t∈band) :
    (t^3)^m≤(face (t^3/4) (3*m+1)).eval 1 := by
  let a:Fin (3*m+2):=⟨m,by omega⟩
  let v:Higher (3*m):=fun _=>0
  let n:Occupation (3*m+1):=Fin.cons a v
  have he : energy n=3*m := by simp [n,uncons_energy,highE,v,a]
  have hw : weight (t^3/4) n=(t^3)^m := by simp [n,uncons_weight,highW,v,a];ring
  have hm' : n∈states (3*m+1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [he];exact ⟨by omega,by omega⟩⟩
  rw [←hw,cutoff_partition]
  exact Finset.single_le_sum (fun k _=>(positive_weight (band_switch ht).1 k).le) hm'

theorem loss_moment {m:ℕ} (hm:1≤m) {t:ℝ} (ht:t∈band) :
    mean (t^3/4) (3*m+1) (fun n=>tilt^loss n)≤momentBound := by
  classical
  let D:=3*m
  let S:=states (3*m+1)
  have hr0 : 0≤rho := by norm_num [rho,tilt]
  have hr1 : rho<1 := by norm_num [rho,tilt]
  have hw0 (v:Fin D→ℕ) : 0≤tilted t D v := mul_nonneg
    (Finset.prod_nonneg (fun i _=>pow_nonneg (rel_lt_one ht _ (by omega)).1 _)) (pow_nonneg (by norm_num [tilt]) _)
  have hh:=finite_exponential_moment ht D
  have hg:=hasSum_geometric_of_lt_one hr0 hr1
  have hs:Summable (whole t D) := hg.summable.mul_of_nonneg hh.1 (pow_nonneg hr0) hw0
  have htotal : (∑' p,whole t D p)≤(1-rho)⁻¹*exp 8 := by
    rw [hs.tsum_prod]
    simp only [whole,tsum_mul_left,tsum_mul_right,hg.tsum_eq]
    exact mul_le_mul_of_nonneg_left hh.2 (inv_nonneg.mpr (sub_nonneg.mpr hr1.le))
  have hS : (∑ n∈S,whole t D (key n))≤(1-rho)⁻¹*exp 8 := by
    rw [←Finset.sum_image (key_inj m)]
    exact (hs.sum_le_tsum _ (fun p _=>mul_nonneg (pow_nonneg hr0 _) (hw0 p.2))).trans htotal
  have ht0 : 0<t := by have hh:=ht.1;unfold lowerT at hh;linarith
  have hW : 0≤moment (t^3/4) (3*m+1) (fun n=>tilt^loss n) :=
    Finset.sum_nonneg (fun n _=>mul_nonneg (pow_nonneg (by norm_num [tilt]) _) (positive_weight (band_switch ht).1 n).le)
  unfold mean
  apply (div_le_div_of_nonneg_left hW (pow_pos (pow_pos ht0 _) _) (pure_lower hm ht)).trans
  unfold moment;rw [Finset.sum_div]
  have hpoint : (∑ n∈S,tilt^loss n*weight (t^3/4) n/(t^3)^m)≤∑ n∈S,2*whole t D (key n) :=
    Finset.sum_le_sum (fun n hn=>tilt_point ht hn)
  rw [←Finset.mul_sum] at hpoint
  unfold momentBound
  exact hpoint.trans ((mul_le_mul_of_nonneg_left hS (by norm_num)).trans_eq (by ring))
#print axioms tilt_point
#print axioms loss_moment
end LQG.Continuum.Angular
