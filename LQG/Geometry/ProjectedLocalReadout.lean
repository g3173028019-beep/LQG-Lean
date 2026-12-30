import LQG.Geometry.GeneralSpinorGaussNorm
import LQG.Geometry.PhysicalPauliPermutations
/-! A local magnetic wavefunction can be fully entangled. Contract it with
the actual global singlet kernel and arbitrary external site tensors.
When the wavefunction is decomposable the readout reduces EXACTLY to the
product-spinor hafnian matrix element, with all spectator slots retained. -/
namespace LQG.Geometry.ProjectedLocalReadout
open Lean.Grind
open LQG.Geometry.AllHalfMagneticProjector
open LQG.Geometry.CoherentMatchingTensor
open LQG.Geometry.GeneralSpinorGaussNorm
open LQG.Geometry.PhysicalPauliPermutations
variable {R:Type} [CommRing R]
def prodWave : List (Spinor R)→List Bool→R
  | [],[] => 1
  | [],_::_ => 0
  | _::_,[] => 0
  | s::t,b::l => s b*prodWave t l

/-- Direct finite magnetic bra, ket and spectator contraction. -/
def read (n:Nat) (ds:List (Site R)) : Word→List (Spinor R)→(List Bool→R)→R
  | pre,[],f => f []*magneticElement n pre ds
  | pre,d::t,f =>
    d false*read n ds (pre++[(false,false)]) t (fun l=>f (false::l))+
    d false*read n ds (pre++[(false,true)]) t (fun l=>f (true::l))+
    (d true*read n ds (pre++[(true,false)]) t (fun l=>f (false::l))+
    d true*read n ds (pre++[(true,true)]) t (fun l=>f (true::l)))

theorem read_linear (n:Nat) (ds:List (Site R)) (pre:Word) (b:List (Spinor R)) (a c:R)
    (f g:List Bool→R) :
    read n ds pre b (fun l=>a*f l+c*g l)=a*read n ds pre b f+c*read n ds pre b g := by
  induction b generalizing pre f g with
  | nil => simp [read];grind
  | cons h t ih =>
    simp only [read]
    have h1:=ih (pre++[(false,false)]) (fun l=>f (false::l)) (fun l=>g (false::l))
    have h2:=ih (pre++[(false,true)]) (fun l=>f (true::l)) (fun l=>g (true::l))
    have h3:=ih (pre++[(true,false)]) (fun l=>f (false::l)) (fun l=>g (false::l))
    have h4:=ih (pre++[(true,true)]) (fun l=>f (true::l)) (fun l=>g (true::l))
    grind

theorem read_scale (n:Nat) (ds:List (Site R)) (pre:Word) (b:List (Spinor R)) (a:R) (f:List Bool→R) :
    read n ds pre b (fun l=>a*f l)=a*read n ds pre b f := by
  have he:(fun l=>a*f l+0*f l)=(fun l=>a*f l) := by funext l;grind
  have h:=read_linear n ds pre b a 0 f f
  rw [he] at h;grind

theorem read_product (n:Nat) (ds:List (Site R)) (pre:Word) (z:List (Spinor R×Spinor R)) :
    read n ds pre (z.map Prod.fst) (prodWave (z.map Prod.snd))=
    magneticElement n pre (z.map (fun p=>tensor p.1 p.2)++ds) := by
  induction z generalizing pre with
  | nil => simp [read,prodWave];grind
  | cons p t ih =>
    simp only [List.map_cons,List.cons_append,read,prodWave,read_scale,ih,magneticElement,tensor]
    grind

def lift3 (f:State R) : List Bool→R
  | [a,b,c] => f (a,b,c)
  | _ => 0

theorem lift3_wave (a b c:Spinor R) : lift3 (wave a b c)=prodWave [a,b,c] := by
  funext l
  match l with
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_ => simp [lift3,prodWave,wave] <;> grind

def read3 (n:Nat) (ds:List (Site R)) (u v w:Spinor R) (f:State R) :=
  read n ds [] [u,v,w] (lift3 f)
def combine (a b:R) (f g:State R) : State R := fun p=>a*f p+b*g p
theorem read3_lin (n:Nat) (ds:List (Site R)) (u v w:Spinor R) (a b:R) (f g:State R) :
    read3 n ds u v w (combine a b f g)=a*read3 n ds u v w f+b*read3 n ds u v w g := by
  have h:lift3 (combine a b f g)=fun l=>a*lift3 f l+b*lift3 g l := by
    funext l
    match l with
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_ => simp [lift3,combine] <;> grind
  unfold read3;rw [h,read_linear]

def amp (n:Nat) (ds:List (Site R)) (u v w a b c:Spinor R) :=
  magneticElement n [] (tensor u a::tensor v b::tensor w c::ds)
theorem read3_wave (n:Nat) (ds:List (Site R)) (u v w a b c:Spinor R) :
    read3 n ds u v w (wave a b c)=amp n ds u v w a b c := by
  unfold read3 amp;rw [lift3_wave]
  exact read_product n ds [] [(u,a),(v,b),(w,c)]

#print axioms read_product
#print axioms read3_lin
#print axioms read3_wave
end LQG.Geometry.ProjectedLocalReadout
