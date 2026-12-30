import LQG.Kinematics.FourCarrierGraphSymmetry
/-! A real ambient graph symmetry exchanges two nonorthogonal intertwiners.
Its odd channel is nonzero in the Gauss Hilbert space, but every
invariant distribution on any stable cylindrical domain kills it. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.HalfTurn
open PL MeasureTheory
open Coupled (K ket wave chan sample rep Four)
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
theorem both_inv (j:ℕ) (x y:SU2):K j x⁻¹ y⁻¹=K j x y:=by
  change Spin.character j (x⁻¹*(y⁻¹)⁻¹)=_;rw [inv_inv,Digon.cyclic j x⁻¹ y];exact Coupled.symmK j y x
theorem flip_chan (j:ℕ) (u:Bool) (z:Four):chan j u (flip z)=chan j (!u) z:=by
  cases u <;> simp only [chan,ContinuousMap.coe_mk,Coupled.a,Coupled.b,flip,Bool.not_false,Bool.not_true,both_inv]
theorem swaps (j:ℕ) (u:Bool):Symmetry.fixedUnitary F (ket edgeNet j u)=ket edgeNet j (!u):=by
  apply Subtype.ext
  change Symmetry.U F (Coupled.wave edgeNet j u)=Coupled.wave edgeNet j (!u)
  apply test.injective;apply Lp.ext
  let o:=observe_law;let m:=Symmetry.law F
  have a:=Lp.coeFn_compMeasurePreserving (Symmetry.U F (Coupled.wave edgeNet j u)) o
  have b:=o.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving (Coupled.wave edgeNet j u) m)
  have c:=(m.comp o).quasiMeasurePreserving.ae_eq_comp (rep edgeNet j u)
  have d:=Lp.coeFn_compMeasurePreserving (Coupled.wave edgeNet j (!u)) o
  have e:=o.quasiMeasurePreserving.ae_eq_comp (rep edgeNet j (!u))
  filter_upwards [a,b,c,d,e] with w ha hb hc hd he
  calc test (Symmetry.U F (Coupled.wave edgeNet j u)) w=(Symmetry.U F (Coupled.wave edgeNet j u)) (observe w):=ha
       _=Coupled.wave edgeNet j u (Symmetry.pull F (observe w)):=hb
       _=chan j u (sample edgeNet (Symmetry.pull F (observe w))):=hc
       _=chan j (!u) (sample edgeNet (observe w)):=by rw [on_sample,flip_chan]
       _=Coupled.wave edgeNet j (!u) (observe w):=he.symm
       _=test (Coupled.wave edgeNet j (!u)) w:=hd.symm
abbrev A (j:ℕ):=ket edgeNet j false
abbrev B (j:ℕ):=ket edgeNet j true
def odd (j:ℕ):SpinChart.fixed:=A j-B j
def even (j:ℕ):SpinChart.fixed:=A j+B j
theorem odd_eig (j:ℕ):Symmetry.fixedUnitary F (odd j) = -odd j:=by
  simp only [odd,A,B,map_sub,swaps,Bool.not_false,Bool.not_true,neg_sub]
theorem even_eig (j:ℕ):Symmetry.fixedUnitary F (even j)=even j:=by
  simp only [even,A,B,map_add,swaps,Bool.not_false,Bool.not_true,add_comm]
theorem odd_sq (j:ℕ):inner ℂ (odd j) (odd j)=2*(1-1/(j+1:ℂ)^2):=by
  simp only [odd,A,B,inner_sub_left,inner_sub_right,Coupled.channel_gram,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false];ring
theorem odd_nonzero (j:ℕ) (hj:0<j):odd j≠0:=by
  intro h;have eq:A j=B j:=sub_eq_zero.mp h
  have d:=Coupled.channel_gram edgeNet j true true
  have o:=Coupled.channel_gram edgeNet j false true
  change inner ℂ (A j) (B j)=1/(j+1:ℂ)^2 at o
  change inner ℂ (B j) (B j)=1 at d
  rw [eq,d] at o
  have den:(j+1:ℂ)≠0:=by exact_mod_cast Nat.succ_ne_zero j
  have p:(j+1:ℂ)^2=1:=by field_simp [den] at o;exact o
  have re:((j:ℝ)+1)^2=1:=by exact_mod_cast p
  have pos:(0:ℝ)<j:=Nat.cast_pos.mpr hj;nlinarith
def avg (v:SpinChart.fixed):SpinChart.fixed:=(2:ℂ)⁻¹ • (v+Symmetry.fixedUnitary F v)
theorem avg_odd (j:ℕ):avg (odd j)=0:=by simp [avg,odd_eig]
theorem avg_even (j:ℕ):avg (even j)=even j:=by
  rw [avg,even_eig,←two_smul ℂ _,smul_smul,inv_mul_cancel₀ (by norm_num : (2:ℂ)≠0),one_smul]
theorem distribution_null (j:ℕ) {V:Submodule ℂ SpinChart.fixed}
    (stable:∀v∈V,Symmetry.fixedUnitary F v∈V) (ha:A j∈V) (hb:B j∈V) (T:V→ₗ[ℂ]ℂ)
    (inv:∀v:V,T ⟨Symmetry.fixedUnitary F v,stable _ v.property⟩=T v):
    T ⟨odd j,V.sub_mem ha hb⟩=0:=by
  let p:V:=⟨A j,ha⟩;let q:V:=⟨B j,hb⟩
  have perm:(⟨Symmetry.fixedUnitary F p,stable _ p.property⟩:V)=q:=Subtype.ext (swaps j false)
  have e:=inv p;rw [perm] at e
  change T (p-q)=0;exact (map_sub T p q).trans (sub_eq_zero.mpr e.symm)
#print axioms swaps
#print axioms odd_nonzero
#print axioms avg_even
#print axioms distribution_null
end LQG.Kinematics.Graph.Curved.Atlas.HalfTurn

