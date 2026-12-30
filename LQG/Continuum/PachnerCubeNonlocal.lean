import LQG.Continuum.PachnerCubeIntegerCertificate
/-! A product of local factors on proper subcomplexes has matching
checkerboard products: pair each factor across a change of a vertex
absent from that factor. The exact nonzero Lorentzian D192 certificate
violates this identity. Factors need not be smooth or permutation
invariant. The target can e.g. be Q, R or C under an injective unital
multiplicative map of the integer data. No transfer or continuum limit. -/
namespace LQG.Continuum.ReggeCube
def masks (b:Bool):List (Fin 64):=(List.finRange 64).filter (fun k=>odd k.val==b)
theorem flips_half (i:Fin 6):((masks false).map (flip i)).Perm (masks true):=by
  revert i;decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem measured_halves_differ:
 ((masks false).map (fun k=>D192 k.val)).prod≠((masks true).map (fun k=>D192 k.val)).prod:=by
  decide +kernel
section
variable {α:Type u}[One α][Mul α][Std.Associative (α:=α) (·*·)]
 [Std.Commutative (α:=α) (·*·)][Std.LawfulLeftIdentity (α:=α) (·*·) 1]

private theorem prod_perm {l k:List α}(h:l.Perm k):l.prod=k.prod:=by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.prod_cons,ih]
  | swap => simp only [List.prod_cons];ac_rfl
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem pair_products {X:Type v}(l:List X)(f g:X→α):
 (l.map fun x=>f x*g x).prod=(l.map f).prod*(l.map g).prod:=by
  induction l with
  | nil => simp [Std.LawfulLeftIdentity.left_id]
  | cons x l ih => simp only [List.map_cons,List.prod_cons,ih];ac_rfl

private theorem const_unit {X:Type v}(l:List X):
 (l.map fun _=>(1:α)).prod=1:=by
  induction l <;>simp_all [Std.LawfulLeftIdentity.left_id]

private theorem rectangular_product {X:Type v}{Y:Type w}(xs:List X)(ys:List Y)(f:X→Y→α):
 (xs.map fun x=>(ys.map fun y=>f x y).prod).prod=
 (ys.map fun y=>(xs.map fun x=>f x y).prod).prod:=by
  induction ys with
  | nil=>simp [const_unit]
  | cons y ys ih=>simp only [List.map_cons,List.prod_cons,pair_products,ih]

private theorem same_factor (i:Fin 6)(f:Fin 64→α)(loc:∀k,f (flip i k)=f k):
 ((masks false).map f).prod=((masks true).map f).prod:=by
  have h:=prod_perm ((flips_half i).map f)
  simpa only [List.map_map,Function.comp_def,loc] using h

theorem checkerboard_factors (f:Fin 6→Fin 64→α)(loc:∀i k,f i (flip i k)=f i k):
 ((masks false).map (fun k=>((List.finRange 6).map (fun i=>f i k)).prod)).prod=
 ((masks true).map (fun k=>((List.finRange 6).map (fun i=>f i k)).prod)).prod:=by
  calc
   _ = ((List.finRange 6).map (fun i=>((masks false).map (f i)).prod)).prod:=
       rectangular_product (masks false) (List.finRange 6) (fun k i=>f i k)
   _ = ((List.finRange 6).map (fun i=>((masks true).map (f i)).prod)).prod:=by
       congr 1
       apply List.map_congr_left
       intro i _
       exact same_factor i (f i) (loc i)
   _ = _ := (rectangular_product (masks true) (List.finRange 6) (fun k i=>f i k)).symm

private theorem transport_product {X:Type v}(l:List X)(v:X→Int)(embed:Int→α)
 (one:embed 1=1)(mul:∀a b,embed (a*b)=embed a*embed b):
 (l.map (fun i=>embed (v i))).prod=embed ((l.map v).prod):=by
  induction l with
  | nil=>simp [one]
  | cons _ _ ih=>simp only [List.map_cons,List.prod_cons,ih,mul]

/-- No factorization at nonzero Hessian exists even on this 64-point
family. Each factor is allowed the full data of the five visible points. -/
theorem no_local_factor (embed:Int→α)(inj:∀a b,embed a=embed b→a=b)
 (one:embed 1=1)(mul:∀a b,embed (a*b)=embed a*embed b):
 ¬∃f:Fin 6→Fin 64→α,(∀i k,f i (flip i k)=f i k) ∧
 ∀k,embed (D192 k.val)=((List.finRange 6).map (fun i=>f i k)).prod:=by
  rintro ⟨f,loc,model⟩
  have H:=checkerboard_factors f loc
  simp only [←model,transport_product _ _ embed one mul] at H
  exact measured_halves_differ (inj _ _ H)
/-- Each factor explicitly reads all and only vertices of its proper simplex. -/
def visible (i:Fin 6)(k:Fin 64)(j:Fin 5):Vec:=vertex k.val (skip i.val j.val)

theorem visible_flip (i:Fin 6)(k:Fin 64):visible i (flip i k)=visible i k:=by
  funext j
  let u:=skip i.val j.val
  have a:u<6:=by dsimp [u,skip];split <;>omega
  have b:u≠i.val:=by dsimp [u,skip];split <;>omega
  exact unchanged_other i ⟨u,a⟩ k (fun e=>b (congrArg Fin.val e))

theorem simplex_factor_impossible (embed:Int→α)(inj:∀a b,embed a=embed b→a=b)
 (one:embed 1=1)(mul:∀a b,embed (a*b)=embed a*embed b):
 ¬∃f:Fin 6→(Fin 5→Vec)→α,∀k:Fin 64,
 embed (D192 k.val)=((List.finRange 6).map (fun i=>f i (visible i k))).prod:=by
  rintro ⟨f,H⟩
  apply no_local_factor embed inj one mul
  exact ⟨fun i k=>f i (visible i k),fun i k=>congrArg (f i) (visible_flip i k),H⟩
end
#print axioms simplex_factor_impossible
#print axioms no_local_factor
end LQG.Continuum.ReggeCube
