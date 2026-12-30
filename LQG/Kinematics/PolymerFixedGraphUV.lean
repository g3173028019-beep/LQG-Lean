import LQG.Kinematics.PolymerGraphSmearingCrossover
import LQG.Kinematics.PolymerRegularCoherenceVariance
/-! Removing Gaussian smearing on a *fixed finite gravitational graph*
has a different result from first bringing two vertices together. The
off-diagonal Fourier covariance is uniformly bounded by 4H/s² whereas
the true variance is H/r². Thus each nontrivial fixed cylindrical
configuration character is exponentially suppressed. -/
namespace LQG.Kinematics.Polymer.Spatial.Heat
open Lean.Grind Matter.Detours.Rig Polymer.Window
variable {R T:Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {E:R→R}(A:Angular E)
def profile (ρ:R):Test R:=.negExp (.scale ρ v)
def linearProfile (ρ:R):Test R:=.negExp (.scale ρ (.add (.c 1) (.scale (-1) .u)))
theorem tail (ρ:R)(hρ:0≤ρ)(positive:∀x:R,0≤E x)
 (decr:∀x y:R,x≤y→E y≤E x) (linear:ρ*A.avg (linearProfile ρ)=1-E ρ):
 0≤A.avg (profile ρ) ∧ ρ*A.avg (profile ρ)≤1:=by
 have p:=A.order (.c 0) (profile ρ) (by intro x hx ux;exact positive _)
 rw [A.const] at p
 have b:=A.order (profile ρ) (linearProfile ρ) (by
   intro x hx ux
   apply decr
   have q:=OrderedRing.mul_nonneg hx (show 0≤1-x by grind)
   have w:=OrderedRing.mul_nonneg hρ (show 0≤x-x*x by grind)
   dsimp [value,u2,v];grind)
 have d:=OrderedRing.mul_nonneg hρ (show 0≤A.avg (linearProfile ρ)-A.avg (profile ρ) by grind)
 have z:=positive ρ;exact ⟨p,by grind⟩
theorem offdiag (s η H ρ C:R)(hη:0<η)(hH:0≤H)(shape:s*s=4*η*ρ)
 (fourier:η*C=H*A.avg (profile ρ))(h:A.avg (profile ρ)≥0 ∧ ρ*A.avg (profile ρ)≤1):
 0≤C ∧ s*s*C≤4*H:=by
 have g:=OrderedRing.mul_nonneg hH h.1
 have D:=cancel_pos hη (show 0≤η*C by rw [fourier];exact g)
 have L:=OrderedRing.mul_nonneg hH (show 0≤1-ρ*A.avg (profile ρ) by grind)
 have e:s*s*C=4*H*(ρ*A.avg (profile ρ)):=by
   calc s*s*C=(4*η*ρ)*C:=by rw [shape]
        _=4*ρ*(η*C):=by grind
        _=4*H*(ρ*A.avg (profile ρ)):=by rw [fourier];grind
 exact ⟨D,by rw [e];grind⟩
def upperPairs (l:List T)(f:T→T→R):R:=
 match l with
 | []=>0 | a::xs=>fold xs (f a)+upperPairs xs f
def covForm (l:List T)(f:T→T→R):R:=fold l (fun a=>fold l (f a))
theorem triangle_split (l:List T)(f:T→T→R)(sy:∀a b,f a b=f b a):
 covForm l f=fold l (fun a=>f a a)+2*upperPairs l f:=by
 induction l with
 | nil=>dsimp [covForm,upperPairs,fold];grind
 | cons a l ih=>
   have e:fold l (fun j=>f j a)=fold l (f a):=congr_fold _ _ _ (fun j _=>sy j a)
   dsimp [covForm,upperPairs,fold];rw [fold_add,e]
   change f a a+fold l (f a)+(fold l (f a)+covForm l f)=_
   rw [ih];grind
theorem upper_mono (l:List T)(f g:T→T→R)(h:∀a∈l,∀b∈l,a≠b→f a b≤g a b)
 (unique:l.Nodup):upperPairs l f≤upperPairs l g:=by
 induction l with
 | nil=>dsimp [upperPairs];grind
 | cons a l ih=>
   obtain ⟨n,u⟩:=List.nodup_cons.mp unique
   have d:=Detector.term_le l (f a) (g a) (fun b hb=>h a (by simp) b (by simp [hb]) (fun e=>n (e.symm ▸ hb)))
   have t:=ih (fun x hx y hy=>h x (by simp [hx]) y (by simp [hy])) u
   dsimp [upperPairs];grind
theorem neg_pairs (l:List T)(f:T→T→R):upperPairs l (fun x y=> -f x y)= -upperPairs l f:=by
 induction l with
 | nil=>dsimp [upperPairs];grind
 | cons a l ih=>
   have e:fold l (fun y=> -f a y)= -fold l (f a):=by
     rw [congr_fold _ _ (fun y=>(-1)*f a y) (fun _ _=>by grind),fold_mul];grind
   dsimp [upperPairs];rw [ih,e];grind
/-- K is the real covariance and ℓ_i the *net charges* at the distinct
sites after combining repeated vertices. W bounds the off-diagonal
terms |ℓ_iℓ_j|4H/s_ij² independently of the smearing radius. -/
theorem finite_graph (l:List T)(unique:l.Nodup)(q:T→R)(K W:T→T→R)(L:R)
 (sym:∀x y,K x y=K y x)(diag:∀x∈l,K x x=L)
 (off:∀x∈l,∀y∈l,x≠y→ -W x y≤q x*q y*K x y):
 L*fold l (fun x=>q x*q x)-2*upperPairs l W ≤covForm l (fun x y=>q x*q y*K x y):=by
 have symf (x y:T):q x*q y*K x y=q y*q x*K y x:=by rw [sym x y];grind
 have d:fold l (fun x=>q x*q x*K x x)=L*fold l (fun x=>q x*q x):=by
   rw [←fold_mul];apply congr_fold;intro x hx;rw [diag x hx];grind
 rw [triangle_split _ _ symf,d]
 have bound:=upper_mono l (fun x y=> -W x y) (fun x y=>q x*q y*K x y) off unique
 rw [neg_pairs] at bound;grind
#print axioms offdiag
#print axioms finite_graph
end LQG.Kinematics.Polymer.Spatial.Heat
