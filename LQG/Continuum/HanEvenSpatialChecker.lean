import LQG.Continuum.HanArbitraryTimeCycle
import LQG.Continuum.CheckerboardFlux
/-! Three even **spatial** periods already furnish a transverse character
for every spacetime plaquette, including a one-cell time circle.
The temporal period and even its generator may otherwise be arbitrary. -/
noncomputable section
open Finset
namespace LQG.Continuum.RectFlux
open CubeStar HanReflect
variable {V:Type*}[AddCommGroup V]
def Checks (δ:Axis→V):Prop:=∀i j:Axis,∃k:Axis,∃c:V→+ZMod 2,c (δ i)=0 ∧ c (δ j)=0 ∧ c (δ k)=1
theorem missing_spatial (i j:Axis):∃k:Fin 3,i≠k.castSucc ∧ j≠k.castSucc:=by decide +revert
abbrev Space (l:ℕ):=Fin 3→ZMod (l+1)
def spatialGenerator {l:ℕ}(i:Fin 3):Space l:=Pi.single i 1
def spatialCounter {l:ℕ}(he:2∣l+1)(k:Fin 3):Space l→+ZMod 2 where
 toFun x:=ZMod.castHom he (ZMod 2) (x k)
 map_zero':=map_zero _
 map_add' _ _:=map_add _ _ _
theorem counter_generator {l:ℕ}(he:2∣l+1)(k j:Fin 3):
 spatialCounter he k (spatialGenerator j)=if j=k then 1 else 0:=by
  change (ZMod.castHom he (ZMod 2)) ((Pi.single j (1:ZMod (l+1)):Space l) k)=_
  by_cases e:j=k
  · subst j;simp only [Pi.single_eq_same,map_one,↓reduceIte]
  · simp only [Pi.single_eq_of_ne (Ne.symm e),map_zero,if_neg e]
private theorem from_spatial (δ:Axis→V)(h:∀k:Fin 3,∃c:V→+ZMod 2,∀i:Axis,c (δ i)=if i=k.castSucc then 1 else 0):Checks δ:=by
  intro i j;obtain ⟨k,ki,kj⟩:=missing_spatial i j;obtain ⟨c,e⟩:=h k
  exact ⟨k.castSucc,c,by simp [e,ki],by simp [e,kj],by simp [e]⟩
theorem one_period_checks {l:ℕ}(he:2∣l+1):Checks (base (@spatialGenerator l)):=by
  apply from_spatial;intro k;refine ⟨spatialCounter he k,?_⟩;intro i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · change (spatialCounter he k) 0=if Fin.last 3=k.castSucc then 1 else 0
    rw [map_zero,if_neg (by intro e;have w:=congrArg Fin.val e; simp at w;omega)]
  · simp [base,counter_generator]
theorem rectangular_checks {l:ℕ}(he:2∣l+1){T:Type*}[AddCommGroup T](e:T):
 Checks (directions (@spatialGenerator l) e):=by
  apply from_spatial;intro k
  let c:Space l×T→+ZMod 2:=(spatialCounter he k).comp (AddMonoidHom.fst _ _)
  refine ⟨c,?_⟩;intro i;refine Fin.lastCases ?_ (fun j=>?_) i
  · change (spatialCounter he k) 0=if Fin.last 3=k.castSucc then 1 else 0
    rw [map_zero,if_neg (by intro h;have w:=congrArg Fin.val h;simp at w;omega)]
  · simp [directions,c,counter_generator]
theorem weighted_difference [Fintype V](h:V→+ZMod 2)(d:V)(f:V→ZMod 2):
 ∑x:V,h x*(f (x+d)+f x)=h d*∑x:V,f x:=by
  have E(x:V):h (x+d)+h d=h x:=by rw [map_add,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have H:(∑x:V,(h (x+d)+h d)*f (x+d))=∑x:V,(h x+h d)*f x:=
    Equiv.sum_comp (Equiv.addRight d) (fun x:V=>(h x+h d)*f x)
  simp_rw [E] at H
  simp_rw [mul_add,Finset.sum_add_distrib,H,add_mul,Finset.sum_add_distrib,←Finset.mul_sum]
  let A:=∑x:V,h x*f x;let B:=h d*∑x:V,f x
  change A+B+A=B;rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]
#print axioms one_period_checks
#print axioms rectangular_checks
#print axioms weighted_difference
end LQG.Continuum.RectFlux
