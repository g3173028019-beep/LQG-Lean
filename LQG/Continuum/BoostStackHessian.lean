import LQG.Continuum.BoostRealHessian
import LQG.Continuum.BoostPacketProduct
import LQG.Continuum.BoostSoftGap
/-! Exact lifting from true SL₂(C) corner words to Han's all-spin,
nonempty, Casimir-capped face. The true microscopic Hessian now has
the two distinct observed occupation means, not fitted couplings. -/
noncomputable section
open Finset Complex
open scoped BigOperators
namespace LQG.Continuum.BoostJet
open HanFace BoostStability
def bend (g:ℝ) (xs:List Insertion):ℝ:= -(∑i:Fin 3,(xyz (sumAxis g xs) i)^2)/12
def loss (g:ℝ) (xs:List Insertion):ℝ:= -(1+g^2)*(sumDamping xs)/6
def strandShape (n:ℕ) (g:ℝ)(xs:List Insertion)(r:ℝ):ℂ:=(wordTrace (n:=n+1) (by omega) g xs).val r
theorem strand_unit (k:ℕ) (g:ℝ) (xs:List Insertion):UnitJet (strandShape k g xs)
    ((bend g xs*(cas (k+1):ℝ)+loss g xs*((k:ℝ)+3)):ℝ):=by
  have h:0<k+1:=by omega
  obtain ⟨v,d⟩:=strand_at_zero h g xs
  refine ⟨wordTrace h g xs,rfl,v,d,?_⟩
  rw [euclidean_hessian];unfold bend loss cas;push_cast;ring
def packet {A:ℕ} (N:Occupation A) (g:ℝ) (xs:List Insertion) (r:ℝ):ℂ:=
  ∏i:Fin A,(strandShape i.val g xs r)^(N i).val
def curv {A:ℕ} (N:Occupation A) (g:ℝ) (xs:List Insertion):ℝ:=
  bend g xs*(energy N:ℝ)+loss g xs*siteObservable N
theorem packet_unit {A:ℕ} (N:Occupation A)(g:ℝ)(xs:List Insertion):
    UnitJet (packet N g xs) (curv N g xs:ℂ):=by
  let b:=bend g xs;let d:=loss g xs
  have h:=unit_prod (univ:Finset (Fin A)) (fun i r=>(strandShape i.val g xs r)^(N i).val)
     (fun i=>((N i).val:ℂ)*((b*(cas (i.val+1):ℝ)+d*((i.val:ℝ)+3)):ℝ))
     (fun i _=>unit_pow (strand_unit i.val g xs) (N i).val)
  convert h using 1 <;> try rfl
  unfold curv energy siteObservable;push_cast
  dsimp [b,d];rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply sum_congr rfl;intro i hi;ring
def stackPath {A:ℕ} (N:Occupation A) (g:ℝ)(xs:List Insertion):Path:=(packet_unit N g xs).choose
theorem stack_spec {A:ℕ}(N:Occupation A) (g:ℝ)(xs:List Insertion):
    (stackPath N g xs).val=packet N g xs ∧ (stackPath N g xs).val 0=1 ∧
    (stackPath N g xs).v 0=0 ∧ (stackPath N g xs).a 0=(curv N g xs:ℂ):=(packet_unit N g xs).choose_spec
def normalized (A:ℕ)(l g:ℝ)(xs:List Insertion):Path:=
  weightedMix (states A) (fun N=>(weight l N:ℂ)/(((HanFace.face l A).eval (1:ℝ):ℝ):ℂ)) (fun N=>stackPath N g xs)
theorem actual_normalized (A:ℕ)(l g r:ℝ)(xs:List Insertion):
    (normalized A l g xs).val r=(∑N∈states A,(weight l N:ℂ)*packet N g xs r)/(((HanFace.face l A).eval (1:ℝ):ℝ):ℂ):=by
  unfold normalized weightedMix;simp_rw [(stack_spec _ g xs).1]
  rw [Finset.sum_div];apply sum_congr rfl;intro i hi;ring
theorem exact_stack_hessian {A:ℕ} {l:ℝ} (hA:3≤A)(hl:0<l)(g:ℝ)(xs:List Insertion):
    (normalized A l g xs).val 0=1 ∧ (normalized A l g xs).v 0=0 ∧
    (normalized A l g xs).a 0=(bend g xs*HanFace.mean l A (fun N=>(energy N:ℝ))+
      loss g xs*HanFace.mean l A siteObservable:ℝ):=by
  let z:ℝ:=(HanFace.face l A).eval 1
  have hz:0<z:=HanFace.positive_partition hl hA
  have hzC:(z:ℂ)≠0:=by exact_mod_cast hz.ne'
  constructor
  · change (∑N∈states A,((weight l N:ℂ)/(z:ℂ))*(stackPath N g xs).val 0)=1
    simp_rw [(stack_spec _ g xs).2.1,mul_one];rw [←Finset.sum_div]
    have h:(∑N∈states A,(weight l N:ℂ))=(z:ℂ):=by exact_mod_cast (cutoff_partition l A).symm
    rw [h,div_self hzC]
  constructor
  · change (∑N∈states A,((weight l N:ℂ)/(z:ℂ))*(stackPath N g xs).v 0)=0
    simp [(stack_spec _ g xs).2.2.1]
  · change (∑N∈states A,((weight l N:ℂ)/(z:ℂ))*(stackPath N g xs).a 0)=_
    simp_rw [(stack_spec _ g xs).2.2.2];unfold curv HanFace.mean HanFace.moment
    push_cast;change _= (bend g xs:ℂ)*((∑N∈states A,(energy N:ℂ)*(weight l N:ℂ))/(z:ℂ))+
      (loss g xs:ℂ)*((∑N∈states A,(siteObservable N:ℂ)*(weight l N:ℂ))/(z:ℂ))
    rw [←mul_div_assoc,←mul_div_assoc,Finset.mul_sum,Finset.mul_sum,Finset.sum_div,Finset.sum_div,←Finset.sum_add_distrib]
    apply sum_congr rfl;intro i hi;ring
#print axioms actual_normalized
#print axioms exact_stack_hessian
end LQG.Continuum.BoostJet
