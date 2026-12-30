import LQG.Continuum.HanFullPeakConcentration
/-! Predictions for the *observed* microscopic CP¹ higher-spin plaquettes,
not assigned continuum-order parameters. Away from the center relation
z_n=z_1^n there is exponential suppression at fixed n. In particular
an adjoint plaquette away from one is exponentially suppressed. -/
noncomputable section
open Finset Set Complex Matrix
namespace LQG.Continuum.Pocket
open CubeStar HanPolar BoostJet CenterResidue LQG.Kinematics.Graph LQG.SpinFoam LQG.SpinFoam.Magnetic
variable {V:Type*}[Fintype V][AddCommGroup V]
theorem all_compact_rows (δ:Axis→V)(g:ℝ)(v:V)(d:Plane)(W:RField V)(i:ℕ):
 rows δ g v d (asFrame W) i=(Spin.character (i+1) (squareHol δ v d (effective δ W))/(((i+1:ℕ):ℂ)+1)).re:=by
  have h:pinned (asFrame W)=retag (1:Fld V) (pad W):=by
    funext v j;induction j using Fin.cases with
    | zero=>simp [pinned,pin,retag,pad]
    | succ j=>simp [pinned,pin,retag,pad,asFrame]
  have e:readSpin δ v d (i+1) g (retag 1 (pad W)) 1=readSpin δ v d (i+1) g 1 (effective δ W):=by unfold readSpin;rw [spin_face_retag];rfl
  unfold rows;rw [h,e,pure_compact_read]
theorem center_character (n:ℕ)(b:Bool):Spin.character n (centerTag b)/((n:ℂ)+1)=parity n b:=by
  unfold Spin.character;rw [D_tag,trace_smul,smul_eq_mul,trace_one];simp only [MagIx,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  have nz:(n:ℂ)+1≠0:=by exact_mod_cast (show n+1≠0 by omega)
  exact mul_div_cancel_right₀ _ nz
theorem peak_spin_row {δ:Axis→V}{g:ℝ}{X:CubeStar.Field V}(P:X∈compactCenters δ)(v:V)(d:Plane)(i:ℕ):
 rows δ g v d X i=(rows δ g v d X 0)^(i+1):=by
  obtain ⟨W,rfl,C⟩:=P
  obtain ⟨b,hb⟩:∃b:Bool,squareHol δ v d (effective δ W)=centerTag b:=by
    rcases C v d with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  rw [all_compact_rows,all_compact_rows,hb,center_character,center_character]
  cases b
  · simp [parity]
  · simp only [parity,↓reduceIte,zero_add,pow_one,neg_re,one_re]
    exact congrArg Complex.re (Complex.ofReal_pow (-1:ℝ) (i+1)).symm
def spinGap (δ:Axis→V)(g:ℝ)(v:V)(d:Plane)(i:ℕ)(X:CubeStar.Field V):ℝ:=
 |rows δ g v d X i-(rows δ g v d X 0)^(i+1)|
theorem measured_spin_lock {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ)(v:V)(d:Plane)(i:ℕ){ε:ℝ}(hp:0<ε):
 ∃B r:ℝ,0 ≤ B ∧ 0<r ∧ r<1 ∧ ∀m:ℕ,1 ≤ m→absProbability δ t g m {X|ε ≤ spinGap δ g v d i X} ≤ B*r^m:=by
  apply outside_centers ht δ g
  · apply isClosed_le continuous_const;exact ((rows_cont δ g v d i).sub ((rows_cont δ g v d 0).pow _)).abs
  · apply Set.disjoint_left.mpr;intro X h P
    change ε ≤ |rows δ g v d X i-(rows δ g v d X 0)^(i+1)| at h
    rw [peak_spin_row P,sub_self,abs_zero] at h;exact hp.not_ge h
#print axioms peak_spin_row
#print axioms measured_spin_lock
end LQG.Continuum.Pocket
