import LQG.Kinematics.PunctureHaarMean
import LQG.Kinematics.PolygonalSpinNetworks
import LQG.Kinematics.TranslationVacuum
/-! Ergodicity of the family of local flux Weyl transformations on the
full, nonseparable polygonal AL Hilbert space. The only simultaneous
fixed vectors are scalar multiples of the vacuum. Only an elementary
plane and rotations localized at one spatial point are needed for each
test chart; finite-chart completeness extends the result to all vectors. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface
open MeasureTheory Spin Spin.PW Wilson
open scoped InnerProductSpace
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
def FluxFixed (v:GlobalH) := ∀ (n:Plane) (p:Point) (u:SU2),U n (spike p u) v=v

theorem preserves_vacuum (n:Plane) (h:Point→SU2) (c:ℂ) : U n h (vacuum c)=vacuum c := by
  apply Lp.ext
  let m:=flux_haar n h
  have l:=Lp.coeFn_compMeasurePreserving (vacuum c) m
  have f:=m.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_const 2 law c)
  filter_upwards [l,f,Lp.coeFn_const 2 law c] with a x y z; exact x.trans (y.trans z.symm)

theorem test_positive {v:GlobalH} (hv:FluxFixed v) {J:Finset Segment} (s:Atoms J→Spin.Label)
    (i:Atoms J) (hn:(s i).twiceJ≠0) : inner ℂ v (finitePull J (embed (graphCoefficient _ s)))=0 := by
  obtain ⟨n,p,pick⟩:=exists_isolating_plane J i
  let w:=finitePull J (embed (graphCoefficient _ s))
  let K (g:SU2) := U n (spike p g)
  have obs (g:SU2) : inner ℂ v (K g w)=inner ℂ v w := by
    have h:=(K g).inner_map_map v w; rw [show K g v=v from hv _ _ _] at h; exact h
  have cont : Continuous (fun g=> K g w) := by
    have eq : (fun g=>K g w)=fun g=>fromJoint n J (currOne i (graphCoefficient _ s) g) :=
      funext (orbitOne pick _)
    rw [eq]; exact (fromJoint n J).continuous.comp (currOne i _).continuous
  let T:=innerSL ℂ v
  have h:=T.integral_comp_comm (μ:=H) (cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  change (∫g,inner ℂ v (K g w) ∂H)=inner ℂ v (∫g,K g w ∂H) at h
  rw [show (∫g,K g w ∂H)=0 from avg_cylinder pick s hn,inner_zero_right] at h
  simpa [obs,w] using h

theorem trivial_chart (J:Finset Segment) (s:Atoms J→Spin.Label) (h:∀i,(s i).twiceJ=0) :
    finitePull J (embed (graphCoefficient _ s))=vacuum 1 := by
  have cf (a:Atoms J→SU2) : (graphCoefficient _ s) a=1 := by
    change (∏e,coefficient (s e) (a e))=1; simp [scalar_spin_zero _ (h _)]
  apply Lp.ext
  have cp:=Lp.coeFn_compMeasurePreserving (embed (graphCoefficient _ s)) (finiteMP J)
  have r:=(finiteMP J).quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (graphHaar _) (graphCoefficient _ s))
  filter_upwards [cp,r,Lp.coeFn_const 2 law (1:ℂ)] with a x y z
  exact x.trans (y.trans ((cf _).trans z.symm))

theorem vacuum_only {v:GlobalH} : FluxFixed v ↔ v=vacuum (Wilson.mean v) := by
  constructor
  · intro hv; let w:=v-vacuum (Wilson.mean v)
    have hw:FluxFixed w := by
      intro n p u; change U _ _ (v-vacuum _) = _; rw [map_sub,hv _ _ _,preserves_vacuum]
    have zeroMean : inner ℂ (vacuum 1) w=0 := by
      change inner ℂ (vacuum 1) (v-vacuum (Wilson.mean v))=_
      simp only [inner_sub_right,vacuum_inner,star_one,mul_one]
      have mv (c:ℂ) : Wilson.mean (vacuum c)=c := by
        change (∫a,(Lp.const 2 law c) a ∂law)=c
        rw [integral_congr_ae (Lp.coeFn_const 2 law c)]; simp
      rw [mv,sub_self]
    apply sub_eq_zero.mp; apply eq_zero_of_waves; rintro ⟨J,s⟩
    change inner ℂ (finitePull J (scale _ s • embed _)) w=0
    rw [map_smul,inner_smul_left]
    by_cases all:∀i,(s i).twiceJ=0
    · rw [trivial_chart _ _ all,zeroMean,mul_zero]
    · push_neg at all; obtain ⟨i,ne⟩:=all
      rw [inner_eq_zero_symm.mp (test_positive hw s i ne),mul_zero]
  · intro hv n p u; exact (congrArg (U n (spike p u)) hv).trans ((preserves_vacuum _ _ _).trans hv.symm)

#print axioms test_positive
#print axioms vacuum_only
end LQG.Kinematics.Graph.PL.Surface
