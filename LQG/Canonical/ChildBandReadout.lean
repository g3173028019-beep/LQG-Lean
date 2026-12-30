import LQG.Canonical.ChildOpenInsertion
/-! Magnetic branch probabilities of each of the three pairs of
spectral levels of the six-valent child reached by creating one
fundamental special loop.  The two disjoint singlet projectors
are the old first flag with new first flag, and the old second
flag with new second flag. A projector is half the antisymmetrizer. -/
namespace LQG.Canonical.ChildOpen
noncomputable section
open Matrix Finset MeasureTheory LQG.Kinematics.Graph LQG.Canonical.SpecialLoop
def leftX (p:Four):Four:=((p.2.1,p.1.2),(p.1.1,p.2.2))
def rightX (p:Four):Four:=((p.1.1,p.2.2),(p.2.1,p.1.2))
def oldX (p:Pair):Pair:=(p.2,p.1)
def band (k:Fin 3) (f:Four→ℂ) (z:Four):ℂ:=
  match k with
  | 0=>(f z+f (leftX z)+f (rightX z)+f (leftX (rightX z)))/4
  | 1=>(f z-f (leftX (rightX z)))/2
  | 2=>(f z-f (leftX z)-f (rightX z)+f (leftX (rightX z)))/4
def coeff (f:Four→ℂ) (p:Pair) (s:IX):ℂ:=∑b:Fin 2,f (p,(s.2,b))*eps s.1 b
theorem expand (g:SU2) (f:Four→ℂ) (p:Pair):closed g f p=synth (coeff f p) ent g:=by
  simp [closed,coeff,ent,synth,Fintype.sum_prod_type,Fin.sum_univ_two];ring
theorem haar_open (f h:Four→ℂ) (p:Pair):
    (∫g,star (closed g f p)*closed g h p ∂H)=(∑a:Fin 2,∑b:Fin 2,star (f (p,(a,b)))*h (p,(a,b)))/2:=by
  simp_rw [expand];rw [gram_delta _ _ _ cnt _ second]
  norm_num [coeff,eps,Fintype.sum_prod_type,Fin.sum_univ_two,map_ofNat];ring
def oldSing (f:Pair→ℂ) (p:Pair):ℂ:=(f p-f (oldX p))/2
def oldTrip (f:Pair→ℂ) (p:Pair):ℂ:=(f p+f (oldX p))/2
def sw:Fin 3→ℂ:=![3/16,0,9/16]
def tw:Fin 3→ℂ:=![1/8,1/8,0]
def transfer (k:Fin 3) (x y:Pair→ℂ):ℂ:=
  (∑z:Four,star (R x z)*band k (R y) z)/2
theorem branching (k:Fin 3) (x y:Pair→ℂ):
    transfer k x y=∑p:Pair,star (x p)*(sw k*oldSing y p+tw k*oldTrip y p):=by
  fin_cases k <;>
    norm_num [transfer,oldSing,oldTrip,sw,tw,oldX,R,band,leftX,rightX,eps,
      Fintype.sum_prod_type,Fin.sum_univ_two,map_ofNat,star_div₀,star_sub,star_add] <;>ring
theorem haar_branch (k:Fin 3) (x y:Pair→ℂ):
    (∑p:Pair,∫g,star (closed g (R x) p)*closed g (band k (R y)) p ∂H)=
    ∑p:Pair,star (x p)*(sw k*oldSing y p+tw k*oldTrip y p):=by
  rw [←branching];simp only [haar_open,transfer,Fintype.sum_prod_type,Fin.sum_univ_two];ring
#print axioms haar_open
#print axioms branching
#print axioms haar_branch
end
end LQG.Canonical.ChildOpen
