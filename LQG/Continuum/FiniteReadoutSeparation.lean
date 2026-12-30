import LQG.Continuum.TwistGap
/-! A finite collection of bounded continuous real readouts. Compact sets
that do not simultaneously saturate all readouts miss at least one by a
uniform amount. -/
noncomputable section
open Set Finset
namespace LQG.Continuum.Pocket.FiniteRead
variable {X ι:Type*}[TopologicalSpace X][Fintype ι]
def loss (f:ι→X→ℝ)(x:X):ℝ:=∑i,(1-f i x)
theorem continuous_loss {f:ι→X→ℝ}(h:∀i,Continuous (f i)):Continuous (loss f):=
 by
  unfold loss;apply continuous_finsetSum;intro i _;exact continuous_const.sub (h i)
theorem positive_loss {f:ι→X→ℝ}{x:X}(B:∀i,f i x ≤ 1)(h:¬∀i,f i x=1):0<loss f x:=by
  have q(i:ι):0 ≤ 1-f i x:=sub_nonneg.mpr (B i)
  unfold loss;apply lt_of_le_of_ne (Finset.sum_nonneg (fun i _=>q i))
  intro z;apply h;intro i
  exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _=>q i)).mp z.symm i (mem_univ _))).symm
theorem compact_separates {f:ι→X→ℝ}(ct:∀i,Continuous (f i))(B:∀i x,f i x ≤ 1){K:Set X}(hc:IsCompact K)
 (away:∀x∈K,¬∀i,f i x=1):∃c:ℝ,c<1 ∧ ∀x∈K,∃i,f i x ≤ c:=by
  classical
  by_cases non:K.Nonempty
  · obtain ⟨y,hy,mn⟩:=hc.exists_isMinOn non (continuous_loss ct).continuousOn
    let D:ℝ:=Fintype.card ι
    let a:=loss f y
    let e:ℝ:=a/(D+1)
    have dp:0<D+1:=by dsimp [D];positivity
    have ap:0<a:=positive_loss (fun i=>B i y) (away y hy)
    have ep:0<e:=div_pos ap dp
    have w:e*(D+1)=a:=div_mul_cancel₀ _ dp.ne'
    refine ⟨1-e,by linarith,?_⟩
    intro x hx;by_contra! bad
    have b:loss f x ≤ D*e:=calc
      _ ≤ ∑i:ι,e:=by unfold loss;apply Finset.sum_le_sum;intro i _;linarith only [bad i]
      _=_:=by simp [D]
    have bottom:a ≤ loss f x:=mn hx
    nlinarith only [ep,w,b,bottom]
  · exact ⟨0,by norm_num,fun x hx=>False.elim (non ⟨x,hx⟩)⟩
#print axioms compact_separates
end LQG.Continuum.Pocket.FiniteRead
