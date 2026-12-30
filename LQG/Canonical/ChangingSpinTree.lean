import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-! Zhang–Lewandowski–Ma, arXiv:1805.08644, (36),(39)–(53). Distinct
spin/graph histories belong to distinct normalized basis vectors, even
if the last spin is identical. Work in the invariant sector j₁=1/2;
the most recent edge creation sign is at the head of the word (true=+).
Set κ₁=2 as after (53); retain all λ=(1+β²)π/α. -/
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open Filter Topology
abbrev Word:=List Bool
abbrev H:=lp (fun _:Word=>ℂ) 2
def twice : Word→ℕ
  | []=>1
  | true::p=>max 2 (twice p)+1
  | false::p=>max 2 (twice p)-1
def spin(p:Word):ℝ:=(twice p:ℝ)/2
def eta(p:Word):ℝ:=max 1 (spin p)
def omega(p:Word):ℝ:=if spin p<1 then -1/2 else -2
def zeta(p:Word):ℝ:=Real.sqrt (eta p*(eta p+1))/(2*Real.sqrt (2*eta p+1))
def hop(p:Word)(b:Bool):ℝ:=zeta p*(if b then omega p*Real.sqrt (eta p) else -omega p*Real.sqrt (eta p+1))
def diag(g:ℝ)(p:Word):ℝ:=g*Real.sqrt (spin p*(spin p+1))
def ket(p:Word):H:=lp.single (E:=fun _:Word=>ℂ) 2 p 1
def parent : Word→H
  | []=>0
  | b::p=>(hop p b:ℂ) •ket p
def column(g:ℝ)(p:Word):H:=(diag g p:ℂ) •ket p+((hop p true:ℂ) •ket (true::p)+
     (hop p false:ℂ) •ket (false::p))+parent p
def synth:(Word→₀ℂ)→ₗ[ℂ]H:=Finsupp.linearCombination ℂ ket
def vertex(g:ℝ):(Word→₀ℂ)→ₗ[ℂ]H:=Finsupp.linearCombination ℂ (column g)
@[simp] theorem finite_ket(p:Word):synth (Finsupp.single p 1)=ket p:=by simp [synth]
@[simp] theorem finite_vertex(g:ℝ)(p:Word):vertex g (Finsupp.single p 1)=column g p:=by simp [vertex]
theorem ket_norm(p:Word):‖ket p‖=1:=by rw [ket,lp.norm_single (by norm_num : 0<(2:ENNReal)),norm_one]
theorem ket_dist{p q:Word}(h:p≠q):1≤dist (ket p) (ket q):=by
  have e:=lp.norm_apply_le_norm (p:=2) (by norm_num) (ket p-ket q) p
  rw [dist_eq_norm];change ‖lp.single (E:=fun _:Word=>ℂ) 2 p 1 p-lp.single (E:=fun _:Word=>ℂ) 2 q 1 p‖≤_ at e
  rwa [lp.single_apply_self,lp.single_apply_ne _ _ _ h,sub_zero,norm_one] at e
def spine(n:ℕ):Word:=List.replicate n false
@[simp] theorem spine_zero:spine 0=[]:=rfl
@[simp] theorem spine_succ(n:ℕ):spine (n+1)=false::spine n:=rfl
@[simp] theorem spin_spine(n:ℕ):twice (spine n)=1:=by induction n <;> simp_all [twice]
theorem spine_injective:Function.Injective spine:=by
  intro i j e;have q:=congrArg List.length e;simpa [spine] using q
def up:ℝ:=-(Real.sqrt 2)/(4*Real.sqrt 3)
def dn:ℝ:=1/(2*Real.sqrt 3)
def d(g:ℝ):ℝ:=g*Real.sqrt (3/4)
theorem spine_rates(n:ℕ)(g:ℝ):
    diag g (spine n)=d g ∧ hop (spine n) true=up ∧ hop (spine n) false=dn:=by
  have sp:spin (spine n)=1/2:=by simp [spin]
  constructor
  · rw [diag,d,sp];norm_num
  · constructor
    · norm_num [hop,zeta,eta,omega,sp,up] <;> ring
    · norm_num [hop,zeta,eta,omega,sp,dn] <;>field_simp <;>nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
theorem spine_column(n:ℕ)(g:ℝ):column g (spine (n+1))=
    (d g:ℂ) •ket (spine (n+1))+((up:ℂ) •ket (true::spine (n+1))+
    (dn:ℂ) •ket (spine (n+2)))+(dn:ℂ) •ket (spine n):=by
  obtain ⟨hd,hu,hm⟩:=spine_rates (n+1) g
  rw [column,hd,hu,hm];change _+((hop (spine n) false:ℂ) •ket (spine n))=_
  rw [(spine_rates n g).2.2];rfl
#print axioms finite_vertex
#print axioms spine_column
end
end LQG.Canonical.ChangingSpinTree
