import LQG.Canonical.ChangingSpinDualThreshold
import LQG.Canonical.ChangingSpinPositiveEnvelope
/-! Finite rational certificates for a narrow enclosure of the signed
positivity transition. Eighteen positive charges bound all finite-depth
physical cones, and eighteen dual occupations eliminate all couplings at
or below the lower endpoint. Search heuristics are not proof inputs. -/
namespace LQG.Canonical.ConeCriterion.EdgeCertificate
open Lean.Grind Std SpinForm Dual
def lo:Rat:=2040831/1000000
def hi:Rat:=2040833/1000000
def pData:List Nat:=[1697803424,1772421178,2029898817,2344481006,2724083549,3210258645,3831765678,4569894235,5363636936,6151129054,6900558455,7607991245,8281230335,8927189300,9543095900,10102596455,10521886212,10595986237]
def wData:List Nat:=[354552913,744349220,997698488,1000000000,802007057,517912292,272422831,120265175,46607628,16610762,5649427,1879357,620760,205593,68928,23730,8497,2886]
def bData:List Nat:=[60196115018,131930032178,202522698038,234448100557,218473422986,166263241335,104386045285,54959913107,24998639363,10217494157,3898420217,1429812948,514065831,183536543,65778873,23973194,8940588,3057915]
def dData:List Nat:=[86602540379,141421356238,193649167311,244948974279,295803989155,346410161514,396862696660,447213595500,497493718554,547722557506,597913037156,648074069841,698212002189,748331477355,798435971134,848528137424,898610037781,948683298051]
def atScale(l:List Nat)(k:Nat)(s:Nat):Rat:=((l[s]?.getD 0:Nat):Rat)/(k:Rat)
def w:=atScale wData 1000000000
def B:=atScale bData 100000000000
def D:=atScale dData 100000000000
def charge(s:Nat):Rat:=if 19≤s then ((s:Rat)+1)/2 else atScale pData 1000000000 (s-1)
def budget(s:Nat):Rat:=charge s+ShellRates.rate s true*(charge (ShellRates.next s true))⁻¹+
  ShellRates.rate s false*(charge (ShellRates.next s false))⁻¹
def rateTo(i j:Nat):Rat:=(if j=nextT i true then ShellRates.rate (i+1) true else 0)+
    (if j=nextT i false then ShellRates.rate (i+1) false else 0)
def incoming(j:Nat):Rat:=sum (fun i=>w i*rateTo i j) 18
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
theorem dual_rows:∀i:Fin 18,0<w i ∧ 0≤B i ∧ (B i)^2≤w i*incoming i ∧ 0<D i ∧ cas (i.val+1)≤(D i)^2:=by
  decide +kernel
theorem dual_margin:lo*sum (fun i=>w i*D i) 18<2*sum B 18:=by decide +kernel
theorem low_rows:∀i:Fin 19,0<charge (i.val+1) ∧ (budget (i.val+1))^2≤hi^2*cas (i.val+1):=by decide +kernel
theorem charge_pos(s:Nat)(p:1≤s):0<charge s:=by
  by_cases low:s≤19
  · have a:0<charge ((s-1)+1):=(low_rows ⟨s-1,by omega⟩).1
    rwa [show (s-1)+1=s by omega] at a
  · have h:0≤(s:Rat):=Rat.natCast_nonneg
    rw [charge,ite_eq_left (show 19≤s by omega)];grind
private theorem same(s:Nat)(ok:19≤s):charge s=PositiveEnvelope.charge s:=by
  rw [charge,PositiveEnvelope.charge,ite_eq_left ok,ite_eq_left (show 13≤s by omega)]
theorem upper(s:Nat)(pos:1≤s):budget s^2≤hi^2*cas s:=by
  by_cases low:s≤19
  · have a:budget (s-1+1)^2≤hi^2*cas (s-1+1):=(low_rows ⟨s-1,by omega⟩).2
    rwa [show (s-1)+1=s by omega] at a
  · have hs:20≤s:=by omega
    have str(b:Bool):19≤ShellRates.next s b:=by unfold ShellRates.next;cases b <;>simp <;>omega
    have eq:budget s=PositiveEnvelope.budget s:=by unfold budget PositiveEnvelope.budget;rw [same s (by omega),same _ (str true),same _ (str false)]
    let q:=(s:Rat)+1
    have ge:20≤(s:Rat):=by simpa only [Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr hs
    have id:2*q*budget s=2*q^2+1:=by rw [eq];exact PositiveEnvelope.tail_identity s (by omega)
    have di:4*cas s=q^2-1:=by dsimp only [cas,q];grind
    have u:=congrArg (fun x:Rat=>x^2) id
    have v:=congrArg (fun x:Rat=>x*q^2) di
    have xl:0≤(q-10)*(q+10):=Rat.mul_nonneg (by dsimp only [q];grind) (by dsimp only [q];grind)
    have a:100≤q^2:=by grind
    have big:=Rat.mul_le_mul_of_nonneg_right a (show 0≤q^2 by grind)
    have mid:budget s^2≤(51/25:Rat)^2*cas s:=by
      apply Classical.byContradiction;intro no
      have neg:=Rat.mul_lt_mul_of_pos_right (show (51/25:Rat)^2*cas s<budget s^2 by grind) (show 0<q^2 by grind)
      have c0:625*(51/25:Rat)^2=2601:=by decide +kernel
      have c1:=congrArg (fun x:Rat=>x*cas s*q^2) c0
      have algebra:2500*((51/25:Rat)^2*cas s*q^2-budget s^2*q^2)=101*q^4-5101*q^2-625:=by grind
      have nn:0≤101*q^4-5101*q^2-625:=by grind
      grind
    have c:=Rat.mul_le_mul_of_nonneg_right (show (51/25:Rat)^2≤hi^2 by decide +kernel) (cas_nneg s)
    exact Rat.le_trans mid c
#print axioms dual_rows
#print axioms dual_margin
#print axioms upper
end LQG.Canonical.ConeCriterion.EdgeCertificate
