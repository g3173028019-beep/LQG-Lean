import Std

namespace LQG.Canonical.CubicDustSingleGravitonDensity

/-- Stokes components of the real standing cosine/sine basis of one
transverse polarization. x=Re(c*s), y=Im(c*s) for normalized amplitudes. -/
theorem blochSphere (pc ps x y : Rat) (hn : pc+ps=1)
    (hc : x^2+y^2=pc*ps) :
    (pc-ps)^2+(2*x)^2+(2*y)^2=1 := by
  calc
    _=(pc-ps)^2+4*(x^2+y^2) := by grind
    _=(pc-ps)^2+4*pc*ps := by rw [hc]; grind
    _=(pc+ps)^2 := by grind
    _=1 := by rw [hn]; decide

/-- At double the wave number, the physical cosine and sine matter
gratings read out the diagonal imbalance and real coherence separately. -/
theorem quadraticIntensity (pc ps re c s : Rat) (circle : c^2+s^2=1) :
    2*(pc*c^2+ps*s^2+2*re*c*s) =
      pc+ps+(pc-ps)*(c^2-s^2)+(2*re)*(2*c*s) := by grind

/-- One excess tangent oscillator quantum above the common vacuum adds
moments 1/(mω),ω/m to q²,vdot²; no arbitrary particle-energy factor. -/
theorem excessQuadrature (m w u v : Rat) (hm : m≠0) (hw : w≠0) :
    u^2/(m*w)+v^2*(w/m)=(u^2/w+w*v^2)/m := by grind

/-- Once C is calibrated, the two matter signals and exact signed
material translation recover the entire normalized two-mode density. -/
theorem reconstruct (pc ps x y C : Rat) (hn : pc+ps=1) (hC : C≠0) :
    (1+C*(pc-ps)/C)/2=pc ∧ (1-C*(pc-ps)/C)/2=ps ∧
    C*(2*x)/(2*C)=x ∧ (2*y)/2=y := by grind

end LQG.Canonical.CubicDustSingleGravitonDensity
