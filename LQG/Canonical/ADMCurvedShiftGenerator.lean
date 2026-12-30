import LQG.Canonical.ADMCurvedLieKinetic
/-! Identify the independently constructed ADM momentum constraint with
the canonical moment map π:L_X q, including its exact current, and
prove that its Hamiltonian action on BOTH q and the weight-one π is
their Lie derivative. This fixes the signs of the mixed constraint. -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]

def shiftCharge (D:Derivs R)(x:Vec R)(q p:Mat R):R:=pair p (lieLower D x q)
def shiftCurrent (x:Vec R)(q p:Mat R)(k:Ix):R:=
  2*three (fun a=>three (fun j=>x a*q a j*p k j))

set_option maxHeartbeats 2200000 in
theorem true_shift_charge (D:Derivs R)(m:MetricData R)(p:Mat R)(ps:∀i j,p i j=p j i)(x:Vec R):
    shiftCharge D x m.q p = shiftDensity D m p x+ordinaryDiv D (shiftCurrent x m.q p) :=by
  let g:=conn D m
  have gs:∀k i j,g k i j=g k j i:=levi_torsion D m.q m.u m.half m.qs
  have hq:lowerCompatible D g m.q:=levi_lower_compatible D m.q m.u m.qu m.qs m.half m.halves
  have ct i:D.d i 2=0:=d_two (spatialDer D i)
  unfold lowerCompatible at hq
  change shiftCharge D x m.q p=
    three (fun i=>x i*momentumCovector D g m.q p i)+ordinaryDiv D (shiftCurrent x m.q p)
  simp only [shiftCharge,pair,lieLower,transportX,momentumCovector,momentum_density D g gs,
    reducedDiv,ordinaryDiv,shiftCurrent,three_d,D.mul,hq,ct]
  simp only [three,ps,gs,m.qs];grind

theorem transport_density_flux (D:Derivs R)(x:Vec R)(f:R):
    ordinaryDiv D (fun i=>x i*f)=tr (jacobian D x)*f+transportX D x f :=by
  simp only [ordinaryDiv,jacobian,tr,transportX,D.mul,three];grind

/-- The direction generated for the contravariant momentum by the
metric derivative of D[X] (-δD/δq) is precisely its density Lie
derivative, not the weight-zero tensor Lie derivative. -/
theorem shift_adjoint (D:Derivs R)(x:Vec R)(p h:Mat R):
    pair p (lieLower D x h)=
      ordinaryDiv D (fun i=>x i*pair p h)-pair (liePi D x p) h :=by
  let j:=jacobian D x
  have e:=derivative_pair (advDer D x) p h
  change transportX D x (pair p h)=_ at e
  have f:=pair_frame_law j p h
  rw [transport_density_flux,e,lie_lower_matrix,liePi,pair_plus_first,pair_plus_second]
  change _+pair p (lowerFrame j h)=_ -(_+pair (upperDensityFrame j p) h)
  grind

theorem shift_charge_leg (D:Derivs R)(x:Vec R)(q p h z:Mat R):
    pair z (lieLower D x q)+pair p (lieLower D x h)=
      pair z (lieLower D x q)-pair (liePi D x p) h+
      ordinaryDiv D (fun i=>x i*pair p h) :=by
  rw [shift_adjoint D x p h];grind

/-- Directly differentiating the prescribed moment map along a
commuting field family agrees with both canonical legs (X fixed). -/
theorem shift_charge_variation (D:Derivs R)(V:Variation D)(x:Vec R)
    (fixed:∀i,V.v (x i)=0)(q p:Mat R):
    V.v (shiftCharge D x q p)=
      pair (entryD (varDer V) p) (lieLower D x q)+
      pair p (lieLower D x (entryD (varDer V) q)) :=by
  have h:entryD (varDer V) (lieLower D x q)=lieLower D x (entryD (varDer V) q) :=by
    have zd i:D.d i 0=0:=d_zero (spatialDer D i)
    funext i j
    simp only [lieLower,entryD,varDer,transportX,V.add,variation_three,V.mul,V.comm,fixed,zd,three]
    grind
  exact (derivative_pair (varDer V) p (lieLower D x q)).trans (by rw [h])

#print axioms true_shift_charge
#print axioms shift_charge_variation
#print axioms shift_adjoint
end LQG.Canonical.CurvedADM
