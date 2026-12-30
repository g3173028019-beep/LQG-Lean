import LQG.Canonical.LoopInsertionHaar
import Mathlib.MeasureTheory.Integral.Pi
/-! Six independent special-loop holonomies on a chosen graph refinement.
The vacuum and all 18 first-layer magnetic labels form a genuinely
orthonormal family for its product AL Haar law, not formal orthogonal
direct-sum tags. The same calculation applies to any finite list of fresh
loop variables. No vertex-diffeomorphism averaging is built into this leaf. -/
namespace LQG.Canonical.SpecialLoop
noncomputable section
open Matrix Finset MeasureTheory LQG.Kinematics.Graph
abbrev Ω:=Fin 6→SU2
abbrev Label:=Fin 6×Fin 3
abbrev μ : Measure Ω:=Measure.pi fun _=>H
def letter (p:Label) (g:Ω):ℂ:=hloop p.2 (g p.1)
theorem letter_cont (p:Label):Continuous (letter p):=(loop_cont _).comp (continuous_apply _)
theorem letter_mean (p:Label):(∫g,letter p g ∂μ)=0:=by
  exact (integral_comp_eval (μ:=fun _:Fin 6=>H) (i:=p.1) (f:=hloop p.2) (loop_cont p.2).aestronglyMeasurable).trans (loop_mean _)
theorem center_odd (k:Fin 3) (g:SU2):hloop k (Lightlike.SU2.negOne*g)= -hloop k g:=by
  rw [trace_normalization,trace_normalization]
  change -2*(((Lightlike.SU2.negOne.val*g.val)*_).trace)=_
  rw [Lightlike.SU2.negOne_coe];simp
theorem letter_gram (u v:Label):(∫g,star (letter u g)*letter v g ∂μ)=
    if u=v then (1:ℂ) else 0:=by
  rcases u with ⟨a,i⟩;rcases v with ⟨b,j⟩
  by_cases hab:a=b
  · subst b
    have hh:=integral_comp_eval (μ:=fun _:Fin 6=>H) (i:=a) (f:=fun h=>star (hloop i h)*hloop j h)
      ((loop_cont i).star.mul (loop_cont j)).aestronglyMeasurable
    simp only [Prod.mk.injEq,true_and]
    exact hh.trans (loop_gram i j)
  · let c:Ω:=Function.update (fun _=>1) a Lightlike.SU2.negOne
    have hc (g:Ω):star (letter (a,i) (c*g))*letter (b,j) (c*g)=
        -(star (letter (a,i) g)*letter (b,j) g):=by
      simp [letter,c,Function.update_of_ne (Ne.symm hab),Pi.mul_apply,center_odd]
    have hh:=integral_mul_left_eq_self (μ:=μ) (fun g:Ω=>star (letter (a,i) g)*letter (b,j) g) c
    simp_rw [hc] at hh;rw [integral_neg] at hh
    rw [if_neg (fun e=>hab (congrArg Prod.fst e))];linear_combination (-1/2:ℂ)*hh
def basis : Option Label→Ω→ℂ
| none=>fun _=>1
| some p=>letter p
theorem basis_cont (u:Option Label):Continuous (basis u):=by cases u with
 | none=>exact continuous_const
 | some u=>exact letter_cont u
theorem basis_gram (u v:Option Label):(∫g,star (basis u g)*basis v g ∂μ)=
    if u=v then (1:ℂ) else 0:=by
  rcases u with _|u <;> rcases v with _|v
  · simp [basis]
  · simp [basis,letter_mean]
  · change (∫g,star (letter u g)*1 ∂μ)=0
    simp only [mul_one]; rw [show (∫g,star (letter u g) ∂μ)=star (∫g,letter u g ∂μ) from integral_conj,letter_mean,star_zero]
  · simpa [basis] using letter_gram u v
def combination (a:Option Label→ℂ) (g:Ω):ℂ:=∑i,a i*basis i g
theorem first_layer_plancherel (a b:Option Label→ℂ):
    (∫g,star (combination a g)*combination b g ∂μ)=∑i,star (a i)*b i:=by
  let f (i j:Option Label) (g:Ω):ℂ:=(star (a i)*b j)*(star (basis i g)*basis j g)
  have hc(i j):Continuous (f i j):=continuous_const.mul ((basis_cont i).star.mul (basis_cont j))
  have int {F:Ω→ℂ} (h:Continuous F):Integrable F μ:=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eq(g:Ω):star (combination a g)*combination b g=∑i,∑j,f i j g:=by
    simp only [combination,star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
    rw [sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;unfold f;ring
  simp_rw [eq]
  rw [integral_finsetSum univ (fun i _=>int (continuous_finsetSum _ (fun j _=>hc i j)))]
  apply sum_congr rfl;intro i _
  rw [integral_finsetSum univ (fun j _=>int (hc i j))]
  dsimp only [f];simp only [integral_const_mul,basis_gram,mul_ite,mul_one,mul_zero];rw [Finset.sum_ite_eq];simp
#print axioms letter_gram
#print axioms first_layer_plancherel
end
end LQG.Canonical.SpecialLoop
