import LQG.Kinematics.AffineWilsonCosets
import LQG.Kinematics.WilsonOrbitRigging
/-! Stabilizer-normalized distributional averaging for a genuinely
non-free analytic spatial group. Every term is an inner product in the
Gauss Hilbert space. Raw, unquotiented group counting fails to sum. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.AffineOrbit
open PL MeasureTheory
open scoped InnerProductSpace
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
theorem gram (m n:ℕ) (s t:ℝ):inner ℂ (ket m s) (ket n t)=(if (m,s)=(n,t) then 1 else 0):=by
  change inner ℂ (Shear.state (m+1) s) (Shear.state (n+1) t)=_
  rw [L2.inner_def]
  have eq:(∫a,inner ℂ (Shear.state (m+1) s a) (Shear.state (n+1) t a) ∂Curved.law)=∫a,Wilson.char n (Shear.atParam t a)*star (Wilson.char m (Shear.atParam s a)) ∂Curved.law:=by
    apply integral_congr_ae;filter_upwards [Shear.state_eq (m+1) s,Shear.state_eq (n+1) t] with a hs ht
    exact hs ▸ ht ▸ rfl
  rw [eq];by_cases h:s=t
  · subst t
    have mp:=Shear.at_law s
    have e:=integral_map mp.measurable.aemeasurable (((Wilson.char n).continuous.mul (Wilson.char m).continuous.star).aestronglyMeasurable (μ:=Curved.law.map (Shear.atParam s)))
    rw [mp.map_eq] at e
    calc _=∫g,Wilson.char n g *star (Wilson.char m g) ∂H:=e.symm
         _=_:=by
           by_cases ne:n=m
           · subst m;simpa [Wilson.char] using Spin.character_orthonormal (n+1) (n+1)
           · simpa [Wilson.char,ne,Ne.symm ne] using Spin.character_orthonormal (n+1) (m+1)
  · have mp:=Shear.paired (Ne.symm h)
    have ct:Continuous (fun z:SU2×SU2=>Wilson.char n z.1*star (Wilson.char m z.2)):=((Wilson.char n).continuous.comp continuous_fst).mul ((Wilson.char m).continuous.comp continuous_snd).star
    have e:=integral_map mp.measurable.aemeasurable (ct.aestronglyMeasurable (μ:=Curved.law.map (fun a=>(Shear.atParam t a,Shear.atParam s a))))
    rw [mp.map_eq] at e
    rw [←e,integral_prod_mul (μ:=H) (ν:=H) (fun g=>Wilson.char n g) (fun g=>star (Wilson.char m g))]
    have z:(∫g,Wilson.char n g ∂H)=0:=by simpa [Wilson.char] using Spin.single_leg_selection (n+1)
    simp [z,h]
def moved (j:ℕ) (s:ℝ) (q:Q s):SpinChart.fixed:=ket j (position s q)
theorem representative (g:Param) (j:ℕ) (s:ℝ):moved j s (QuotientGroup.mk g)=Symmetry.fixedUnitary (rho g) (ket j s):=(U_action ..).symm
theorem normalized (m n:ℕ) (s t:ℝ):HasSum (fun q:Q s=>inner ℂ (moved m s q) (ket n t)) (if m=n then (1:ℂ) else 0):=by
  let x:Q s:=(position s).symm t
  have pos:position s x=t:=(position s).apply_symm_apply t
  have diag:inner ℂ (moved m s x) (ket n t)=(if m=n then 1 else 0):=by rw [moved,gram,pos];simp
  rw [←diag];apply hasSum_single x;intro q neq;rw [moved,gram,ite_eq_right];intro eq
  exact neq ((position s).injective ((congrArg Prod.snd eq).trans pos.symm))
theorem raw_not_summable (j:ℕ) (s:ℝ):¬Summable (fun g:Param=>inner ℂ (Symmetry.fixedUnitary (rho g) (ket j s)) (ket j s)):=by
  intro h
  let copy:ℕ→Param:=fun n=>(parametrizedStabilizer s (n:ℝ)).val
  have inj:Function.Injective copy:=by intro m n eq;have r:(m:ℝ)=n:=congrArg Param.b eq;exact_mod_cast r
  have each (n:ℕ):inner ℂ (Symmetry.fixedUnitary (rho (copy n)) (ket j s)) (ket j s)=1:=by
    rw [(stab_criterion _ j s).mp (parametrizedStabilizer s (n:ℝ)).property,gram];simp
  have v:=h.comp_injective inj
  change Summable (fun n:ℕ=>inner ℂ (Symmetry.fixedUnitary (rho (copy n)) (ket j s)) (ket j s)) at v
  simp_rw [each] at v;exact one_ne_zero ((summable_const_iff (1:ℂ)).mp v)
#print axioms gram
#print axioms normalized
#print axioms raw_not_summable
end LQG.Kinematics.Graph.Curved.Atlas.AffineOrbit

