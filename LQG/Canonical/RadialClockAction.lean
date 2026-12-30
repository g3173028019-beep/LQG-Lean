import LQG.Canonical.ClockTestDomain
/-! Unrestricted smooth canonical variations (also varying a″, b′, k′)
of the actual smeared scalar-clock action. The sign branch need remain
regular only locally in parameter. The proved Euler gradients are the
ones used in the independently obtained strong radial clock bracket. -/
namespace LQG.Canonical.Sphere.Clock
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
@[local fun_prop] theorem smooth_line (f g:Fld):ContDiff ℝ 1 (fun t:ℝ×ℝ=>fieldLine f g t.1 t.2):=by
  have f1:ContDiff ℝ 1 f.val:=f.sm.of_le (by norm_num)
  have g1:ContDiff ℝ 1 g.val:=g.sm.of_le (by norm_num)
  exact (f1.comp contDiff_snd).add (contDiff_fst.mul (g1.comp contDiff_snd))
def integrand (d:Radial)(z:Var)(N:Fld)(s x:ℝ):ℝ:=N x*density (line d z s x)
def action (d:Radial)(z:Var)(N:Fld)(lo hi s:ℝ):ℝ:=∫x in lo..hi,integrand d z N s x
theorem jointly (d:Radial)(h:Patch d)(z:Var)(N:Fld)(x:ℝ):
    ContDiffAt ℝ 1 (integrand d z N).uncurry (0,x):=by
  let L:ℝ×ℝ→Point:=fun t=>line d z t.1 t.2
  have c:L (0,x)=point d x:=center _ _ _
  have ha:0<fieldLine d.A z.a 0 x:=by simpa [fieldLine] using d.aPos x
  have hb:0<fieldLine d.B z.b 0 x:=by simpa [fieldLine] using d.bPos x
  have gH:ContDiffAt ℝ 1 (fun t=>H (L t)) (0,x):=by
    unfold H C;dsimp only [L,line];fun_prop (disch:=positivity)
  have gF:ContDiffAt ℝ 1 (fun t=>F (L t)) (0,x):=by
    unfold F D;dsimp only [L,line];fun_prop (disch:=positivity)
  have he:ScalarClock.regular (H (L (0,x))) (F (L (0,x))):=c ▸ h x
  have r:ContDiffAt ℝ 1 (fun t=>ScalarClock.rad (H (L t)) (F (L t))) (0,x):=
    ((gH.pow 2).sub gF).sqrt (sub_ne_zero.mpr he.2.ne')
  have w:ContDiffAt ℝ 1 (fun t=>ScalarClock.value (H (L t)) (F (L t))) (0,x):=
    (gH.neg.add r).sqrt (ne_of_gt (add_pos (neg_pos.2 he.1) (ScalarClock.rad_pos he)))
  have n1:ContDiff ℝ 1 N.val:=N.sm.of_le (by norm_num)
  exact (n1.comp contDiff_snd).contDiffAt.mul (((smooth_line d.A z.a).contDiffAt.mul (smooth_line d.B z.b).contDiffAt).mul w)
theorem physical_first (d:Radial)(h:Patch d)(z:Var)(N:Fld)(x:ℝ):
    HasDerivAt (fun s=>integrand d z N s x) (first (clockJet d h) N z x) 0:=by
  have ha:(line d z 0 x).a≠0:=by rw [center];exact (d.aPos x).ne'
  have hb:(line d z 0 x).b≠0:=by rw [center];exact (d.bPos x).ne'
  have reg:ScalarClock.regular (H (line d z 0 x)) (F (line d z 0 x)):=by rw [center];exact h x
  have ht:=(material (true_tangent d z x) ha hb reg).const_mul (N x)
  rw [center] at ht;exact ht
theorem actual_variation (d:Radial)(h:Patch d)(z:Var)(N:Fld)(lo hi:ℝ):HasDerivAt (action d z N lo hi)
    ((∫x in lo..hi,weak (clockJet d h) N z x)+surface (clockJet d h) N z hi-surface (clockJet d h) N z lo) 0:=by
  rw [←weak_form];apply local_jet _ _ _ _ (jointly d h z N) (physical_first d h z N)
  unfold first;fun_prop
#print axioms physical_first
#print axioms actual_variation
end
end LQG.Canonical.Sphere.Clock
