import LQG.Canonical.ChangingSpinEssentialSA
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open Filter Finset InnerProductSpace
open scoped InnerProductSpace Topology
def wordCut(s:Finset Word):H→L[ℂ] H:=∑p∈s,rankOne ℂ (ket p) (ket p)
def precut(g:ℝ)(s:Finset Word):H→L[ℂ] H:=∑p∈s,rankOne ℂ (column g p) (ket p)
def sectionH(g:ℝ)(s:Finset Word):H→L[ℂ] H:=(wordCut s).comp (precut g s)
def picked(s:Finset Word)(x:H):Word→₀ℂ:=∑p∈s,Finsupp.single p (x p)
theorem cut_synth(s:Finset Word)(x:H):wordCut s x=synth (picked s x):=by simp [wordCut,picked,synth,_root_.sum_apply,ket_eval]
theorem cut_vertex(g:ℝ)(s:Finset Word)(x:H):precut g s x=vertex g (picked s x):=by simp [precut,picked,vertex,_root_.sum_apply,ket_eval]
theorem cut_sa(s:Finset Word):IsSelfAdjoint (wordCut s):=by
  apply isSelfAdjoint_sum;intro p _;rw [ContinuousLinearMap.isSelfAdjoint_iff',adjoint_rankOne]
theorem section_sa(g:ℝ)(s:Finset Word):IsSelfAdjoint (sectionH g s):=by
  have h:=(ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (cut_sa s))
  have sh (v w:H):inner ℂ (wordCut s v) w=inner ℂ v (wordCut s w):=h v w
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr;intro x y
  change inner ℂ (wordCut s (precut g s x)) y=inner ℂ x (wordCut s (precut g s y))
  rw [sh (precut g s x) y,←sh x (precut g s y),cut_synth,cut_synth,cut_vertex,cut_vertex,core_sym]
theorem cut_kept (s:Finset Word)(p:Word)(hp:p∈s):wordCut s (ket p)=ket p:=by
  simp [wordCut,_root_.sum_apply,ket_inner,ite_smul,hp]
theorem precut_kept(g:ℝ)(s:Finset Word)(p:Word)(hp:p∈s):precut g s (ket p)=column g p:=by
  simp [precut,_root_.sum_apply,ket_inner,ite_smul,hp]
theorem section_ket(g:ℝ)(p:Word):∀ᶠ s:Finset Word in atTop,sectionH g s (ket p)=column g p:=by
  filter_upwards [eventually_ge_atTop ({p,true::p,false::p,p.tail}:Finset Word)] with s hs
  have keep (q:Word)(hq:q∈({p,true::p,false::p,p.tail}:Finset Word)):=cut_kept s q (hs hq)
  have pt:wordCut s (parent p)=parent p:=by
    cases p with
    | nil=>simp [parent]
    | cons b q=>change wordCut s ((hop q b:ℂ) •ket q)=(hop q b:ℂ) •ket q;rw [map_smul,keep q (by simp)]
  change wordCut s (precut g s (ket p))=_
  rw [precut_kept g s p (hs (by simp)),column]
  simp only [map_add,map_smul,keep p (by simp),keep (true::p) (by simp),keep (false::p) (by simp),pt]
theorem section_core(g:ℝ)(f:Word→₀ℂ):∀ᶠ s:Finset Word in atTop,sectionH g s (synth f)=vertex g f:=by
  have e:= (Filter.eventually_all_finset f.support).mpr (fun p _=>section_ket g p)
  filter_upwards [e] with s hs
  simp only [synth,vertex,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
  exact Finset.sum_congr rfl fun p hp=>by rw [hs p hp]
#print axioms section_sa
#print axioms section_core
end
end LQG.Canonical.ChangingSpinTree
