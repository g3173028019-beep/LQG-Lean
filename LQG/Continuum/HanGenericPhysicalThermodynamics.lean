import LQG.Continuum.HanFiniteExceptionalFugacities
/-! For each γ and fixed positive Haar normalization, all positive
fugacities outside a single countable set have a real thermodynamic
pressure at every sufficiently large cap in Han's A=3m+1 sequence.
This is a thermodynamic theorem, not continuum universality or a
uniform-in-coupling lower bound. -/
noncomputable section
open Finset Set Polynomial Filter Real
open scoped Topology NNReal
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect
def OriginalThermo (m:ℕ)(l g:ℝ)(h:ℝ≥0):Prop:=∃p:ℝ,
 let Z:=fun a b c d=>rawBox (generators a b c d) (3*m+1) l g h
 (∀a b c d,1 ≤ compensated p (vbox a b c d) (Z a b c d)) ∧
 ∀(a b c d:ℕ→ℕ),Tendsto a atTop atTop→Tendsto b atTop atTop→Tendsto c atTop atTop→Tendsto d atTop atTop→
 Tendsto (fun n=>log (Z (a n) (b n) (c n) (d n))/(vbox (a n) (b n) (c n) (d n):ℝ)) atTop (𝓝 p)
theorem pull_pressure {m:ℕ}(hm : 1 ≤ m){t:ℝ}(tp:0<t)(g:ℝ){h:ℝ≥0}(hp:0<h)(P:HasPressure m t g)
 (pos:∀a b c d,0<rawBox (generators a b c d) (3*m+1) (t^3/4) g h):OriginalThermo m (t^3/4) g h:=by
  let K:=siteFactor h (t^3/4) (3*m+1)
  have lp:0<t^3/4:=by positivity
  have kp:0<K:=mul_pos (pow_pos (show 0<(h:ℝ) from hp) _) (pow_pos (HanFace.positive_partition lp (by omega:3 ≤ 3*m+1)) _)
  let Z:=fun a b c d=>rawBox (generators a b c d) (3*m+1) (t^3/4) g h
  have dens(a b c d:ℕ):log (Z a b c d)/(vbox a b c d:ℝ)=logDensity a b c d m t g+log K:=by
    have zz:=pos a b c d;rw [raw_normalized_box a b c d hm tp] at zz
    have wp:0<rectangle a b c d m t g:=(mul_pos_iff_of_pos_left (pow_pos kp _)).mp zz
    rw [show Z a b c d=_ from raw_normalized_box a b c d hm tp g h,shift_pressure_density _ (box_cells_pos ..) kp wp];exact add_comm ..
  refine ⟨physicalPressure m t g h,?_⟩
  constructor
  · intro a b c d
    let V:=vbox a b c d
    have vp:0<(V:ℝ):=by exact_mod_cast box_cells_pos a b c d
    have d:physicalPressure m t g h ≤ log (Z a b c d)/(V:ℝ):=by
      rw [show log (Z a b c d)/(V:ℝ)=_ from dens a b c d];exact add_le_add (P.1 ..) le_rfl
    have e:=(le_div_iff₀ vp).mp d
    change 1 ≤ exp (-physicalPressure m t g h*(V:ℝ))*Z a b c d
    conv_rhs=>arg 2;rw [←exp_log (pos a b c d)]
    rw [←exp_add];apply one_le_exp_iff.mpr;linarith only [e]
  · intro a b c d A B C D;apply ((P.2 a b c d A B C D).add_const (log K)).congr
    exact fun n=>(dens ..).symm
private theorem parametrize {l:ℝ}(lp:0<l):∃t:ℝ,0<t ∧ t^3/4=l:=by
  have pos:0<4*l:=by positivity
  let t:ℝ:=(4*l)^((3:ℝ)⁻¹)
  have p:t^3=4*l:=by
    rw [←rpow_natCast t 3];dsimp [t];rw [←rpow_mul pos.le];norm_num
  exact ⟨t,rpow_pos_of_pos pos _,by linarith⟩
theorem generic_physical_pressure (g:ℝ){h:ℝ≥0}(hp:0<h):∃E:Set ℝ,E.Countable ∧ ∀l:ℝ,0<l→l∉E→∀ᶠm:ℕ in atTop,OriginalThermo m l g h:=by
  classical
  obtain ⟨M,H⟩:=eventually_atTop.1 (finite_exceptional (g:=g) hp)
  have family(n:ℕ):∃E:Finset ℝ,∀t:ℝ,0<t→t^3/4∉E→HasPressure (M+n) t g ∧ ∀a b c d,0<rawBox (generators a b c d) (3*(M+n)+1) (t^3/4) g h:=by
    obtain ⟨E,_,J⟩:=H (M+n) (by omega)
    exact ⟨E,fun t p e=>(J t p).2 e⟩
  choose E Q using family
  refine ⟨⋃n:ℕ,(↑(E n):Set ℝ),Set.countable_iUnion fun n=>(E n).finite_toSet.countable,?_⟩
  intro l lp outside
  obtain ⟨t,tp,tl⟩:=parametrize lp
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (1:ℕ)] with m hm m1
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hm
  have ne:t^3/4∉E k:=by intro z;exact outside (Set.mem_iUnion.mpr ⟨k,tl ▸ z⟩)
  obtain ⟨p,z⟩:=Q k t tp ne
  rw [←tl];exact pull_pressure m1 tp g hp p z
#print axioms generic_physical_pressure
end LQG.Continuum.HanBulk
