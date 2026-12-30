import LQG.Continuum.HanPeakCompactFrames
import LQG.Continuum.HanWilsonPulses
import LQG.Continuum.MatrixCenter
/-! The simultaneous maximizing locus of the *measured* microscopic spin-½
plaquettes is precisely the embedded compact half-frames whose derived link
field is flat modulo the SU(2) center. Both ±1 are retained; no independent
plaquette interpretation or trivial global holonomy is asserted. -/
noncomputable section
open Complex Matrix Set
namespace LQG.Continuum.Pocket
open CubeStar HanPolar MatrixClass BoostRadial LQG.Kinematics.Graph LQG.SpinFoam LQG.SpinFoam.Edge
theorem fundamental_rigid (U:SU2):
 |(Spin.character 1 U/((1:ℂ)+1)).re|=1 ↔ U=1 ∨ U=Lightlike.SU2.negOne:=by
  obtain ⟨h,θ,p,q,E⟩:=exists_conj_torusExp_Icc U
  rw [E,Spin.character_conjugate,half_angle,Complex.ofReal_re]
  constructor
  · intro a
    have z:Real.cos θ=1 ∨ Real.cos θ= -1:=by
      by_cases H:0 ≤ Real.cos θ
      · rw [abs_of_nonneg H] at a;exact Or.inl a
      · rw [abs_of_neg (lt_of_not_ge H)] at a;exact Or.inr (by linarith)
    have k:=Real.arccos_cos p q
    rcases z with z|z
    · rw [z,Real.arccos_one] at k;rw [←k,torus_zero];simp
    · rw [z,Real.arccos_neg_one] at k;rw [←k,torus_pi,neg_central];exact Or.inr rfl
  · intro b
    have t:(Spin.character 1 (h*torusExp θ*h⁻¹)/((1:ℂ)+1)).re=Real.cos θ:=by rw [Spin.character_conjugate,half_angle,Complex.ofReal_re]
    rcases b with b|b
    · rw [b,←torus_zero,half_angle,Complex.ofReal_re,Real.cos_zero] at t;rw [←t,abs_one]
    · rw [b,←torus_pi,half_angle,Complex.ofReal_re,Real.cos_pi] at t;rw [←t,abs_neg,abs_one]
variable {V:Type*}[Fintype V][AddCommGroup V]
def asFrame (W:RField V):CubeStar.Field V:=fun v i=>embed (W v i)
theorem compact_row (δ:Axis→V)(g:ℝ)(W:RField V)(v:V)(d:Plane):
 rows δ g v d (asFrame W) 0=(Spin.character 1 (squareHol δ v d (effective δ W))/((1:ℂ)+1)).re:=by
  have h:pinned (asFrame W)=retag (1:Fld V) (pad W):=by
    funext v i;induction i using Fin.cases with
    | zero=>simp [pinned,pin,retag,pad]
    | succ i=>simp [pinned,pin,retag,pad,asFrame]
  change (readSpin δ v d 1 g (pinned (asFrame W)) 1).re=_
  rw [h];have e:readSpin δ v d 1 g (retag 1 (pad W)) 1=readSpin δ v d 1 g 1 (effective δ W):=by unfold readSpin;rw [spin_face_retag];rfl
  rw [e,pure_compact_read];rfl
theorem exact_peak_locus (δ:Axis→V)(g:ℝ)(X:CubeStar.Field V):
 peaked δ g X ↔ ∃ W:RField V,X=asFrame W ∧ ∀v d,squareHol δ v d (effective δ W)=1 ∨ squareHol δ v d (effective δ W)=Lightlike.SU2.negOne:=by
  constructor
  · intro P
    have compact(v:V)(i:Fin 7):∃h:SU2,embed h=X v i:=all_frames_compact P v i
    choose W hw using compact
    have E:X=asFrame W:=by funext v i;exact (hw v i).symm
    refine ⟨W,E,?_⟩;intro v d
    apply (fundamental_rigid _).mp
    rw [←compact_row δ g];rw [←E];exact P v d
  · rintro ⟨W,rfl,h⟩ v d
    rw [compact_row];exact (fundamental_rigid _).mpr (h v d)
#print axioms fundamental_rigid
#print axioms exact_peak_locus
end LQG.Continuum.Pocket
