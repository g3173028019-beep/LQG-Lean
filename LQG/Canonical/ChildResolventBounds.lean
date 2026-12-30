import LQG.Canonical.ChildSecular
/-! Resolvent of the physically populated four-channel block. Establish
strict signs at both ends and at each of the three child curvature poles,
without using a floating point eigensolver. -/
namespace LQG.Canonical.ChildOpen.InputData
noncomputable section
open Finset
def quartic(p:InputData)(x:ℝ):ℝ:=
  (x-p.old)*(x-p.pole 0)*(x-p.pole 1)*(x-p.pole 2)-
  p.weight 0*(x-p.pole 1)*(x-p.pole 2)-p.weight 1*(x-p.pole 0)*(x-p.pole 2)-
  p.weight 2*(x-p.pole 0)*(x-p.pole 1)
theorem continuous_quartic(p:InputData):Continuous p.quartic:=by unfold quartic;fun_prop
theorem remove_poles(p:InputData)(x:ℝ)(h:∀k,x≠p.pole k):
    p.quartic x=(x-p.pole 0)*(x-p.pole 1)*(x-p.pole 2)*p.secular x:=by
  have h0:=sub_ne_zero.mpr (h 0);have h1:=sub_ne_zero.mpr (h 1);have h2:=sub_ne_zero.mpr (h 2)
  simp only [quartic,secular,Fin.sum_univ_three];field_simp;ring
theorem weight_pos(p:InputData)(hg:p.κ₁≠0)(k:Fin 3):0<p.weight k:=by
  have m:0 < mass k:=by fin_cases k <;>norm_num [mass]
  exact mul_pos m (sq_pos_of_ne_zero hg)
theorem anchors(p:InputData)(hg:p.κ₁≠0)(a:p.pole 2<p.pole 1)(b:p.pole 1<p.pole 0):
    p.quartic (p.pole 2)<0 ∧ 0<p.quartic (p.pole 1) ∧ p.quartic (p.pole 0)<0:=by
  have c:=lt_trans a b;have z:=weight_pos p hg
  simp only [quartic,sub_self,zero_mul,mul_zero,zero_sub,sub_zero]
  constructor
  · nlinarith only [mul_pos (z 2) (mul_pos_of_neg_of_neg (sub_neg.mpr c) (sub_neg.mpr a))]
  constructor
  · nlinarith only [mul_pos (z 1) (mul_pos_of_neg_of_neg (sub_neg.mpr b) (sub_neg.mpr a))]
  · nlinarith only [mul_pos (z 0) (mul_pos (sub_pos.mpr b) (sub_pos.mpr c))]
def radius(p:InputData):ℝ:=2+|p.old|+(∑k:Fin 3,|p.pole k|)+∑k:Fin 3,p.weight k
theorem far(p:InputData)(hg:p.κ₁≠0):
    (∀k,-p.radius<p.pole k ∧ p.pole k<p.radius) ∧ 0<p.quartic (-p.radius) ∧ 0<p.quartic p.radius:=by
  let r:=p.radius
  have z:=weight_pos p hg
  have ng:0≤∑k:Fin 3,p.weight k:=sum_nonneg fun i _=>(z i).le
  have nd:0≤∑k:Fin 3,|p.pole k|:=sum_nonneg fun i _=>abs_nonneg _
  have e(k:Fin 3):|p.pole k|≤∑i:Fin 3,|p.pole i|:=single_le_sum (f:=fun i:Fin 3=>|p.pole i|) (fun i _=>abs_nonneg (p.pole i)) (mem_univ k)
  have bd(k:Fin 3):1≤r-p.pole k ∧ 1≤r+p.pole k:=by
    dsimp [r,radius];constructor <;>linarith only [e k,le_abs_self (p.pole k),neg_abs_le (p.pole k),abs_nonneg p.old,ng]
  have extm:∀k,-r<p.pole k ∧ p.pole k<r:=fun k=>by obtain ⟨u,v⟩:=bd k;constructor <;>linarith
  have divbd(k:Fin 3)(t:ℝ)(ht:1≤t):p.weight k/t≤p.weight k:=by
    apply (div_le_iff₀ (by linarith:0<t)).mpr
    nlinarith only [mul_nonneg (z k).le (sub_nonneg.mpr ht)]
  have up:(∑k:Fin 3,p.weight k/(r-p.pole k))≤∑k:Fin 3,p.weight k:=sum_le_sum (fun k _=>divbd k _ (bd k).1)
  have dn:-(∑k:Fin 3,p.weight k)≤∑k:Fin 3,p.weight k/(-r-p.pole k):=by
    rw [←sum_neg_distrib];apply sum_le_sum;intro k _
    rw [show -r-p.pole k= -(r+p.pole k) by ring,div_neg]
    exact neg_le_neg (divbd k _ (bd k).2)
  have sl:p.secular (-r)<0:=by
    unfold secular;dsimp [r,radius] at dn ⊢
    linarith only [dn,neg_abs_le p.old,nd]
  have sr:0<p.secular r:=by
    unfold secular;dsimp [r,radius] at up ⊢
    linarith only [up,le_abs_self p.old,nd]
  refine ⟨extm,?_,?_⟩
  · rw [remove_poles _ _ (fun k=>(extm k).1.ne)]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr (extm 0).1)
      (sub_neg.mpr (extm 1).1)) (sub_neg.mpr (extm 2).1)) sl
  · rw [remove_poles _ _ (fun k=>(extm k).2.ne')]
    exact mul_pos (mul_pos (mul_pos (sub_pos.mpr (extm 0).2) (sub_pos.mpr (extm 1).2)) (sub_pos.mpr (extm 2).2)) sr
#print axioms remove_poles
#print axioms anchors
#print axioms far
end
end LQG.Canonical.ChildOpen.InputData
