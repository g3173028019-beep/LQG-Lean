import LQG.Phenomenology.RotatingHorizonProjectedMeasurement

/-! # An explicit unwrapped area–spin–level sequence
Dimensionless X=A/(8πℓp²) and Jbar=J/ℓp². Pick X=4n, Jbar=n,
giving a★=1/4 (strictly subextremal), k=X−Jbar=3n and integrable
doubled colour 2n<k. Both pole residues are unwrapped and the q-Casimir
is nondegenerate. Use the same true closed area measurement [X−δ,X+δ]
for the rotating and nonrotating systems, at their *different* levels.
This checks a specific interpretation of the real-γ state count, not
all quantum isolated-horizon boundary Hamiltonian/gauge constraints. -/
namespace LQG.Phenomenology.Horizon.AllSpin
open Filter Real
open scoped Topology
noncomputable section

def rayArea(n:ℕ):ℝ:=4*(n:ℝ)
def rayK(n:ℕ):ℕ:=3*n
def rayVacK(n:ℕ):ℕ:=4*n
def rayColour(n:ℕ):ℕ:=2*n

theorem quarter_level_relation(n:ℕ)(hn:0<n):
    (rayK n:ℝ)=rayArea n-(n:ℝ) ∧ (rayVacK n:ℝ)=rayArea n ∧
    (n:ℝ)/rayArea n=1/4 ∧ rayColour n<rayK n ∧ n%(rayK n)=n:=by
  have hh:0<(n:ℝ):=Nat.cast_pos.mpr hn
  unfold rayK rayVacK rayArea rayColour;push_cast
  exact ⟨by ring,rfl,by field_simp [hh.ne'],by omega,Nat.mod_eq_of_lt (by omega)⟩

theorem quarter_count_deficit {γ δ:ℝ}(hγ:0<γ)(hδ:0<δ):
    ∃d C:ℝ,0<d ∧ 0<C ∧ ∀ᶠ n:ℕ in atTop,
      projectedClosed (rayK n) (γ/2) (by positivity) (rayArea n) δ (rayColour n)/
      projectedClosed (rayVacK n) (γ/2) (by positivity) (rayArea n) δ 0 ≤ C*exp (-d*rayArea n):=by
  have hu:0<γ/2:=by positivity
  obtain ⟨β,⟨hb,hr⟩,_⟩:=classical_root_exists_unique hu
  have hA:Tendsto rayArea atTop atTop:=(tendsto_const_mul_atTop_of_pos (by norm_num:(0:ℝ)<4)).mpr tendsto_natCast_atTop_atTop
  have hK:Tendsto rayVacK atTop atTop:=tendsto_atTop_mono (fun n=>by unfold rayVacK;omega : ∀n:ℕ,n≤rayVacK n) tendsto_id
  have hc:∀ᶠ n:ℕ in atTop,rayColour n<rayK n:=by filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn;exact (quarter_level_relation _ hn).2.2.2.1
  have hm:∀ᶠ n:ℕ in atTop,(1/2:ℝ)*rayArea n≤(rayColour n:ℝ):=by
    apply Eventually.of_forall;intro n;unfold rayArea rayColour;push_cast;linarith
  exact unwrapped_macroscopic_deficit hu hb hr (by norm_num) hδ hA hK hc hm

/-- Not a comparison to zero: for 0<γ<4 and any fixed δ>0, the rotating
numerator has a strictly positive leading lower entropy slope. -/
theorem quarter_nonempty {γ δ:ℝ}(hγ:0<γ)(hγ':γ<4)(hδ:0<δ):
    ∀ᶠ n:ℕ in atTop,0<projectedClosed (rayK n) (γ/2) (by positivity) (rayArea n) δ (rayColour n):=by
  have hu:0<γ/2:=by positivity
  obtain ⟨β,⟨hb,hr⟩,_⟩:=classical_root_exists_unique hu
  have hA:Tendsto rayArea atTop atTop:=(tendsto_const_mul_atTop_of_pos (by norm_num:(0:ℝ)<4)).mpr tendsto_natCast_atTop_atTop
  have hK:Tendsto rayK atTop atTop:=tendsto_atTop_mono (fun n=>by unfold rayK;omega : ∀n:ℕ,n≤rayK n) tendsto_id
  have hc:∀ᶠ n:ℕ in atTop,rayColour n<rayK n:=by filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn;exact (quarter_level_relation _ hn).2.2.2.1
  have hrat:Tendsto (fun n:ℕ=>(rayColour n:ℝ)/rayArea n) atTop (𝓝 (1/2)):=by
    apply tendsto_const_nhds.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have p:0<(n:ℝ):=Nat.cast_pos.mpr hn;unfold rayColour rayArea;push_cast;field_simp [p.ne'];ring
  have ⟨H,_⟩:=resolved_marked_lower hu hb hr hδ hA hK (hc.mono fun _ h=>h.le) hrat (by linarith)
  filter_upwards [H,hc] with n h c
  rw [interior_projected c];exact h.trans_le (half_inside_closed _ hu hδ.le _ _)

end
end LQG.Phenomenology.Horizon.AllSpin
#print axioms LQG.Phenomenology.Horizon.AllSpin.quarter_count_deficit
#print axioms LQG.Phenomenology.Horizon.AllSpin.quarter_nonempty
