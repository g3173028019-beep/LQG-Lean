import LQG.Kinematics.CountingVsHaar

/-! Concrete vertex-smooth algebraic covectors on the vertical orbits of
every nonzero-color embedded SU(2) Wilson triangle. Finite packet tests
embed faithfully into the physical PL AL kinematic space after Gauss.
The only continuously height-weighted covector represented in that Hilbert
space is zero. This is a restricted habitat in the sense motivated by
Lewandowski–Marolf, gr-qc/9710016, not their full Hamiltonian proposal. -/
namespace LQG.Canonical.WilsonHabitat
open LQG.Kinematics.Graph.PL.Wilson
open Filter Topology Set TopologicalSpace
open scoped InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

def ket (n:ℕ) (z:ℝ) : Packet := Finsupp.single (n,z) 1
def dist (f:ℕ→ℝ→ℂ) : Packet →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ (fun i:Label=>f i.1 i.2)
def reg (e:ℝ) (N:ℝ→ℝ) : Packet →ₗ[ℂ] Packet := Finsupp.linearCombination ℂ (fun i:Label=>
  ((N i.2/e:ℝ):ℂ) • (ket i.1 (i.2+e)-ket i.1 i.2))

theorem faithful : Function.Injective kin := colored_orthonormal.linearIndependent.finsuppLinearCombination_injective
theorem ket_in_AL (n:ℕ) (z:ℝ) : kin (ket n z)=colored (n,z) := by simp [kin,ket]
theorem distribution (f:ℕ→ℝ→ℂ) (n:ℕ) (z:ℝ) : dist f (ket n z)=f n z:=by simp [dist,ket]
theorem regulated (n:ℕ) (z e:ℝ) (N:ℝ→ℝ) :
    reg e N (ket n z)=((N z/e:ℝ):ℂ) • (ket n (z+e)-ket n z) :=by simp [reg,ket]
theorem actual_move (n:ℕ) (z e:ℝ) (N:ℝ→ℝ) :
    kin (reg e N (ket n z))=((N z/e:ℝ):ℂ) • (trans e (colored (n,z))-colored (n,z)) :=by
  rw [regulated,map_smul,map_sub,ket_in_AL,ket_in_AL,color_shift];simp [add_comm]

theorem all_continuous_distributions_external (f:ℕ→ℝ→ℂ) (hf:∀n,Continuous (f n))
    (v:Hilbert) (repr:∀n z,inner ℂ (colored (n,z)) v=f n z) : ∀n z,f n z=0 :=by
  intro n z; obtain ⟨B,cb,e⟩:=coefficient_off_countable (colored (n,0)) v
  have off : Set.EqOn (f n) (fun _=>0) Bᶜ :=by
    intro t ht;have u:=e t ht
    rw [color_shift,add_zero,colored_mean,star_zero,mul_zero,repr] at u;exact u
  exact (off.closure (hf n) continuous_const) (cb.dense_compl ℝ z)

theorem difference_norm (n:ℕ) (z e:ℝ) (N:ℝ→ℝ) (he:e≠0) :
    ‖kin (reg e N (ket n z))‖^2=2*(N z/e)^2 :=by
  have ne: (n,z+e)≠(n,z) :=by intro h;have eq:=congrArg Prod.snd h;exact he (by dsimp at eq;linarith)
  rw [regulated,map_smul,map_sub,ket_in_AL,ket_in_AL,norm_smul,mul_pow,norm_sub_sq (𝕜:=ℂ)]
  rw [colored_orthonormal.norm_eq_one,colored_orthonormal.norm_eq_one,orthonormal_iff_ite.mp colored_orthonormal,ite_eq_right ne]
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs];simp;ring

#print axioms actual_move
#print axioms all_continuous_distributions_external
#print axioms difference_norm
end
end LQG.Canonical.WilsonHabitat
