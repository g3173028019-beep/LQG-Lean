import LQG.Phenomenology.ThiemannVolumeSpectrumMoments
/-! Quantifiable POVM noise: comparing the measured variance on the
true ψ+ state to the spectral variance of its single-clock first-moment
operator. One actual discarded state Π⁻e₁ has nonzero overlap with the
kinematic volume times the projected packet. Positive projection therefore
removes a strict amount of squared norm (Pythagoras). No assumption about
a sequential-measurement instrument. -/
namespace LQG.Phenomenology.TRIntrinsicVolumeNoise
open LQG.Phenomenology.TRVolumeMoment

def shiftedU : List Rat:=[0,0,-1,0,1]
def shiftedV : List Rat:=[0,0,1,0,0,-1]

def invRoot : Nat→Rat
| 0=>1
| m+1=>invRoot m * (-(2*(m:Rat)+1))/(2*((m:Rat)+1))

def invCross (a b:List Rat):Rat:=
  ((List.range a.length).map (fun n=>a[n]!*
    (((List.range b.length).map (fun i=>if i≤n then
      if (n-i)%2==1 then (0:Rat) else b[i]!*invRoot ((n-i)/2)
      else 0)).sum))).sum

/-- pi times Fourier coefficients of sgn(cos θ) on the circle. -/
def signRow (i j:Nat):Rat:=
  let n:=if i≤j then j-i else i-j
  if n%2==0 then (0:Rat) else
    (if (n/2)%2==0 then (2:Rat) else (-2:Rat))/(n:Rat)

def mixed (u b:List Rat):Rat:=
  (u.zipIdx.map (fun p=>(b.zipIdx.map (fun q=>
    p.1*q.1*signRow p.2 (q.2+1))).sum)).sum

theorem true_witness_terms :
    dot shiftedU a0=0 ∧ cross shiftedU b0=20 ∧
    invCross a0 shiftedV= -12 ∧ mixed shiftedV b0= -160/3 :=by decide +kernel

theorem normalize_witness :
    ((20:Rat)-12)/32=1/4 ∧ ((-160:Rat)/3)/32= -5/3 ∧
    (4:Rat)^2/((21/8)*(1/4))=512/21 :=by decide +kernel

end LQG.Phenomenology.TRIntrinsicVolumeNoise
#print axioms LQG.Phenomenology.TRIntrinsicVolumeNoise.true_witness_terms
#print axioms LQG.Phenomenology.TRIntrinsicVolumeNoise.normalize_witness
