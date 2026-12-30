import LQG.Geometry.DipoleSpectralMoments
import LQG.Geometry.NewtonSpectralInversion
/-! Complete exact total-spin distribution of a subsystem taking a+d
half-spins from one coherent bundle and a from the other. A generic
polarized matrix overlap factors out; after Hermitian normalization the
channel probabilities are positive ordinary rationals, independent of
the two original spinors. -/
namespace LQG.Geometry.DipolePhysicalSpectralLaw
open Lean.Grind
open LQG.Geometry.HermitianSpinorCriterion LQG.Geometry.NewtonSpectralInversion
open LQG.Geometry.DipoleSpinSurvival LQG.Geometry.DipoleSpectralMoments
open LQG.Geometry.CutSingletPolynomial LQG.Geometry.FluxWeightRecovery
open LQG.Geometry.TwoBundleMatchingCounts LQG.Geometry.TwoBundleFluxMoments
open LQG.Geometry.TwoBundleFluxNoise LQG.Geometry.CoherentMatchingTensor
open LQG.Geometry.LabeledMagneticFunctional LQG.Geometry.MarkedMagneticRead
open LQG.Geometry.FluxSpectralComponents LQG.Geometry.SubsetFluxCasimir
variable {R A:Type} [Field R] [DecidableEq A]
attribute [local instance] Semiring.natCast Ring.intCast

theorem inc_nat (e:Inclusion Rat R) (n:Nat) : e.f (n:Rat)=(n:R) := by
  induction n with
  | zero=>simpa only [Semiring.natCast_zero] using e.zero
  | succ n ih=>simp only [Semiring.natCast_succ,e.add,e.one,ih]

theorem inc_fall (e:Inclusion Rat R) (n k:Nat) : e.f (fall n k:Rat)=(fall n k:R) := by
  induction k generalizing n with
  | zero=>simp only [fall,Ring.intCast_one,e.one]
  | succ k ih=>simp only [fall,Ring.intCast_mul,Ring.intCast_natCast,e.mul,inc_nat,ih]

theorem inc_level (e:Inclusion Rat R) (q m:Nat) : e.f (level q m:Rat)=(level q m:R) := by
  simp only [level,e.mul,e.add,inc_sub,inc_nat,e.one]

theorem inc_poly (e:Inclusion Rat R) (m q k:Nat) :
    e.f (spectralPoly m (level q m:Rat) k)=spectralPoly m (level q m:R) k := by
  induction k with
  | zero=>exact e.one
  | succ k ih=>simp only [spectralPoly,e.mul,inc_sub,inc_level,ih]

theorem transported (e:Inclusion Rat R) (a b d k:Nat) :
    (((a+b+d+1:Nat):R)-(k:R))*((List.range (min a b+1)).map
      (fun t=>e.f (mass a b d t)*spectralPoly (a+a+d) (level (a-t) (a+a+d):R) k)).sum=
    ((a+b+d+1:Nat):R)*(fall a k:R)*(fall (a+d) k:R) := by
  have hh:=congrArg e.f (finite_moments a b d k)
  simpa only [e.mul,inc_sub,inc_nat,inc_fall,inc_sum,List.map_map,Function.comp_def,inc_poly] using hh

/-- Equality of the complete list of actual magnetic eigencomponent
readings, not just a formula for the Newton moments. Its support is
q=a-t with t=0,...,min(a,b), i.e. j=d/2+t. Reads vanish identically
outside this interval. Applies to a subset of distinct half-spin sites. -/
theorem exact_readings (e:Inclusion Rat R) (inj:Function.Injective (fun (n:Nat)=>(n:R)))
    (a b d:Nat) (tag:A→Bool) (v out:List A) (hd:(v++out).Nodup)
    (hl:(v++out).length=(a+b+d)+(a+b+d)) (hc:cnt tag (v++out) true=a+b+d)
    (hr:cnt tag v true=a+d) (hs:cnt tag v false=a) (u z:Bool→Spinor R) :
    (components v (v.length/2+1) (waveOn (v++out) (z∘tag))).map
      (fun c=>(c.1,fullRead (a+b+d) (v++out) (u∘tag) c.2))=
    ranked (v.length/2+1) (density (List.range (min a b+1)) (fun t=>a-t)
      (fun t=>e.f (mass a b d t)*normNum (a+b+d) tag v out u z)) := by
  let N:=a+b+d
  let H:=normNum N tag v out u z
  have hm:=total_cnt tag v;rw [hr,hs] at hm
  have hv:v.length=a+a+d:=by omega
  rw [actual_spectrum inj _ _ _ hd hl]
  apply atomic_inverse inj _ _ (by omega) _ _ _ _ (by intro t ht;omega)
  intro k hk
  have hkn:k≤N:=by dsimp [N];omega
  have sub:N-k+k=N:=Nat.sub_add_cancel hkn
  have hN:((N-k+1:Nat):R)=(N+1:Nat)-(k:R):=by
    have h:=congrArg (fun (x:Nat)=>(x:R)) (show (N-k+1)+k=N+1 by omega)
    simp only [Semiring.natCast_add] at h ⊢;grind
  have hn:((N-k+1:Nat):R)≠0:=by
    intro ez;have h0:((N-k+1:Nat):R)=((0:Nat):R):=by rw [Semiring.natCast_zero];exact ez
    have h:=inj h0;omega
  have hact:=cut_hypergeom (N-k) k tag v out hd (by simpa [sub,N] using hl)
    (by simpa [sub,N] using hc) u z
  rw [sub,hr,hs] at hact
  have hfull:=all_inputs_genuine N v out hd hl (u∘tag) (z∘tag) k
  rw [hfull] at hact
  change _= _*_*H at hact
  have ht:=transported e a b d k
  let vals:=fun t=>e.f (mass a b d t)*spectralPoly (a+a+d) (level (a-t) (a+a+d):R) k
  let T:=((List.range (min a b+1)).map vals).sum
  change (((N+1:Nat):R)-(k:R))*T=((N+1:Nat):R)*(fall a k:R)*(fall (a+d) k:R) at ht
  have hmom:((N-k+1:Nat):R)*matchingMom N v out (u∘tag) (z∘tag) k=
      ((N+1:Nat):R)*(fall a k:R)*(fall (a+d) k:R)*H := by
    simp only [Ring.intCast_mul,Ring.intCast_add,Ring.intCast_one,Ring.intCast_natCast,
      Semiring.natCast_succ] at hact ⊢;grind
  have hw:matchingMom N v out (u∘tag) (z∘tag) k=H*T := by
    have h0:((N-k+1:Nat):R)*matchingMom N v out (u∘tag) (z∘tag) k=((N-k+1:Nat):R)*(H*T) := by
      rw [hmom,←ht,←hN];grind
    have h1:=congrArg (fun z=>((N-k+1:Nat):R)⁻¹*z) h0
    have h2:=Field.mul_inv_cancel hn;grind
  rw [show a+b+d=N by rfl,hw,hv]
  change H*T=_
  rw [show (fun t=>spectralPoly (a+a+d) (level (a-t) (a+a+d):R) k*
    (e.f (mass a b d t)*normNum N tag v out u z))=fun t=>H*vals t by
      funext t;dsimp [H,vals];grind,TwoRayCoherentIntertwiner.sum_out_factor]

#print axioms exact_readings
end LQG.Geometry.DipolePhysicalSpectralLaw
