import LQG.Kinematics.IntrinsicDiffCosetKernel
/-! Fourier synthesis of the actual analytic-Diff count kernel.
Finite-superposition interference is retained, including cancellation of
amplitudes from distinct marked placements in the same spatial orbit. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Orbits
open PL Set MeasureTheory Finset
open scoped Pointwise InnerProductSpace
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
abbrev Packet:=Mode→₀ℂ
abbrev Physical:=lp (fun _:Class=>ℂ) 2
def amp (m:Mode):ℂ:=(Real.sqrt (mult m:ℝ):ℂ)⁻¹
theorem amp_ne (m:Mode):amp m≠0:=by
  apply inv_ne_zero;exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (mult_pos m))).ne'
theorem amp_sq (m:Mode):amp m*((starRingEnd ℂ) (amp m))=weight m:=by
  have h:(Real.sqrt (mult m:ℝ):ℂ)*(Real.sqrt (mult m:ℝ):ℂ)=↑(mult m):=by exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (mult m):0≤(mult m:ℝ))
  simp only [amp,map_inv₀,Complex.conj_ofReal,weight,←mul_inv,h]
def delta (o:Class):Physical:=lp.single 2 o 1
def coin (m:Mode):Physical:=amp m • delta (cls m)
theorem delta_gram (s t:Class):inner ℂ (delta s) (delta t)=(if t=s then 1 else 0):=by
  rw [delta,delta,lp.inner_single_left,lp.coeFn_single,RCLike.inner_apply]
  by_cases e:t=s
  · simp [e]
  · simp [e,Pi.single_eq_of_ne]
theorem coin_gram (m n:Mode):inner ℂ (coin m) (coin n)=(if cls n=cls m then weight m else 0):=by
  rw [coin,coin,inner_smul_left,inner_smul_right,delta_gram]
  by_cases e:cls n=cls m
  · have v:amp n=amp m:=congrArg (fun j:ℕ=>(Real.sqrt (j:ℝ):ℂ)⁻¹) (same_mult e)
    rw [ite_eq_left e,mul_one,v,mul_comm,amp_sq,ite_eq_left e]
  · simp [e]
def reduce:Packet→ₗ[ℂ]Physical:=Finsupp.linearCombination ℂ coin
def countForm (u v:Packet):ℂ:=∑i∈u.support,∑j∈v.support,star (u i)*v j*(∑'q:Pos i,inner ℂ (bankU q.out (residual i)) (IndexFourier.basis j))
theorem physical (u v:Packet):countForm u v=inner ℂ (reduce u) (reduce v):=by
  unfold countForm;simp_rw [(counted ..).tsum_eq,←coin_gram];symm
  simp only [reduce,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,inner_smul_left,inner_smul_right,Finset.mul_sum,mul_assoc,Complex.star_def]
  rw [Finset.sum_comm];simp_rw [mul_left_comm (v _) ((starRingEnd ℂ) (u _))]
theorem read_class (u:Packet) (o:Class):reduce u o=∑m∈u.support,(if cls m=o then u m*amp m else 0):=by
  simp only [reduce,Finsupp.linearCombination_apply,Finsupp.sum,lp.coeFn_sum,lp.coeFn_smul,Finset.sum_apply,Pi.smul_apply,coin,delta,lp.coeFn_single,smul_eq_mul]
  apply Finset.sum_congr rfl;intro m _;by_cases e:cls m=o
  · simp [e]
  · simp [e,Pi.single_eq_of_ne (Ne.symm e)]
theorem null (u:Packet):countForm u u=0 ↔ ∀o:Class,∑m∈u.support,(if cls m=o then u m*amp m else 0)=0:=by
  rw [physical,inner_self_eq_zero];constructor
  · intro h o;rw [←read_class,h];rfl
  · intro h;ext o;change reduce u o=0;rw [read_class];exact h o
def act (F:Diff):Packet→ₗ[ℂ]Packet:=Finsupp.linearCombination ℂ (fun m=>Finsupp.single (F•m) 1)
theorem reduced_move (F:Diff) (u:Packet):reduce (act F u)=reduce u:=by
  have e:reduce.comp (act F)=reduce:=by
    apply Finsupp.lhom_ext;intro m z
    have c:coin (F•m)=coin m:=by
      have a:amp (F•m)=amp m:=congrArg (fun j:ℕ=>(Real.sqrt (j:ℝ):ℂ)⁻¹) (same_mult (cls_move F m))
      rw [coin,coin,a,cls_move]
    simp [LinearMap.comp_apply,act,reduce,c]
  exact LinearMap.congr_fun e u
#print axioms physical
#print axioms null
#print axioms reduced_move
end LQG.Kinematics.Graph.AnalyticLines.Orbits
