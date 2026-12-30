import LQG.Canonical.ChangingSpinNegativeIndex
/-! An independent upper certificate for the NORM of the negative
test packet. The earlier energy certificate alone was unnormalized.
Together they bound the normalized negative Rayleigh shift AWAY from
zero by an explicit constant on every member of the negative frame.
This second (nonnegative, triangular) table is verified independently
by exact rational inequalities, not a floating-point mass estimate. -/
namespace LQG.Canonical.RiccatiTrial
open Lean.Grind Std ConeHP ConePencil SpinForm
def massTable:List (List Nat):=[
  [1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024],
  [1055,1510,1374,1331,1311,1300,1294,1289,1286,1284,1282,1280,1279,1279,1278,1277,1277,1276,1276,1276,1276,1275,1275,1275,1275,1275,1275,1274,1274,1274],
  [1062,1625,2101,1799,1704,1659,1633,1617,1606,1598,1592,1587,1584,1581,1579,1577,1575,1574,1573,1572,1571,1571,1570,1569,1569,1569,1568,1568,1567],
  [1071,1772,2387,2669,2222,2079,2009,1967,1940,1922,1908,1898,1890,1884,1879,1875,1872,1869,1867,1865,1863,1862,1860,1859,1858,1857,1857,1855],
  [1076,1845,2776,3174,3139,2606,2428,2338,2283,2246,2221,2202,2187,2176,2167,2160,2154,2149,2145,2141,2138,2135,2133,2131,2129,2128,2126],
  [1081,1933,3000,3891,3829,3481,2932,2738,2633,2569,2524,2493,2469,2451,2437,2425,2416,2408,2401,2395,2390,2386,2383,2380,2377,2374],
  [1084,1984,3299,4371,4861,4259,3704,3195,2999,2889,2819,2769,2733,2706,2685,2668,2654,2642,2633,2624,2617,2612,2607,2602,2598],
  [1088,2048,3494,5043,5645,5462,4462,3837,3398,3212,3103,3030,2978,2940,2910,2886,2867,2852,2838,2827,2818,2810,2803,2798],
  [1091,2090,3757,5530,6795,6483,5639,4499,3910,3549,3380,3276,3204,3152,3112,3081,3056,3035,3019,3004,2992,2982,2974],
  [1094,2144,3947,6221,7703,8037,6729,5504,4446,3946,3657,3508,3411,3343,3292,3252,3220,3195,3174,3157,3142,3130],
  [1097,2184,4208,6762,9049,9367,8429,6491,5222,4358,3960,3731,3601,3514,3450,3401,3363,3332,3307,3286,3270],
  [1100,2236,4414,7541,10176,11416,9988,8037,6007,4919,4267,3960,3778,3667,3589,3530,3485,3449,3420,3396],
  [1103,2278,4700,8198,11870,13241,12467,9533,7225,5490,4655,4184,3950,3805,3710,3641,3589,3547,3514],
  [1106,2333,4946,9160,13378,16095,14807,11965,8439,6351,5048,4447,4112,3933,3817,3737,3676,3630],
  [1109,2382,5295,10032,15698,18781,18620,14366,10431,7222,5613,4708,4289,4050,3913,3818,3751],
  [1114,2449,5618,11357,17917,23123,22397,18424,12458,8639,6186,5063,4460,4170,3997,3890],
  [1118,2513,6102,12649,21486,27497,28838,22631,15966,10103,7098,5420,4678,4282,4079],
  [1123,2606,6579,14729,25167,34949,35690,30182,19726,12665,8044,5968,4894,4415],
  [1129,2699,7350,16935,31555,43144,48193,38652,26754,15462,9691,6535,5210],
  [1138,2847,8180,20835,38866,58552,63008,55324,34995,20809,11504,7506],
  [1149,3011,9660,25496,53261,77865,93818,76785,52326,27272,14992],
  [1167,3298,11481,35155,72783,121278,137453,127482,76509,41500],
  [1189,3659,15380,49438,122718,191204,256859,212840,141809],
  [1238,4437,21517,92137,223469,436784,514679,538292],
  [1317,5697,42092,209520,884585,1356946,2381358]]

def Bmass(n t:Nat):Rat:=(((massTable[n]?.getD [])[t]?.getD 0:Nat):Rat)/1024
def massStep(n t:Nat):Rat:=1+ShellRates.rate (t+1) true*(coeff U n t true)^2*Bmass n (nextT t true)+
  ShellRates.rate (t+1) false*(coeff U n t false)^2*Bmass n (nextT t false)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
private theorem mstart:∀t:Fin 31,1≤Bmass 0 t:=by decide +kernel
private theorem msteps:∀n:Fin 24,∀t:Fin 31,valid (n.val+1) t.val→massStep n t≤Bmass (n.val+1) t:=by decide +kernel
theorem mass_above:(Bmass 24 6)<2330:=by decide +kernel
variable {R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
attribute [local instance] Semiring.natCast
private theorem Jsq(J:RatLift R)(q:Rat):J.f (q^2)=(J.f q)^2:=by rw [show q^2=q*q by grind,J.times];grind
private theorem hop2{J:RatLift R}(Q:Roots J)(t:Nat)(b:Bool):(signed Q t b)^2=J.f (ShellRates.rate (t+1) b):=by
  have e:=Q.square _ (Rat.le_of_lt (ShellRates.all_positive (t+1) b))
  cases b <;>simp only [signed,ite_true,ite_false,Bool.false_eq_true] <;>grind
theorem mass_certificate{J:RatLift R}(Q:Roots J)(n t:Nat)(ok:valid n t):
    mass nextT n t (test Q U n t)≤J.f (Bmass n t):=by
  induction n generalizing t with
  | zero=>
    have b:=J_mono J _ _ (mstart ⟨t,by have a:=ok.2;omega⟩)
    rw [J.one] at b;simp only [mass,weighted,test];grind
  | succ n ih=>
    let m:=fun b=>mass nextT n (nextT t b) (test Q U n (nextT t b))
    let k:=fun b=>signed Q t b*J.f (coeff U n t b)
    have step(b:Bool): (k b)^2*m b≤(k b)^2*J.f (Bmass n (nextT t b)):=
      OrderedRing.mul_le_mul_of_nonneg_left (ih _ (down_valid n t b ok)) OrderedRing.sq_nonneg
    have a:=step true;have b:=step false
    have c:=J_mono J _ _ (msteps ⟨n,by have r:=ok.1;omega⟩ ⟨t,by have r:=ok.2;omega⟩ ok)
    dsimp only [massStep] at c
    simp only [J.plus,J.one,J.times,Jsq,←hop2 Q] at c
    change 1+(signed Q t true)^2*(J.f (coeff U n t true))^2*J.f (Bmass n (nextT t true))+
      (signed Q t false)^2*(J.f (coeff U n t false))^2*J.f (Bmass n (nextT t false))≤J.f (Bmass (n+1) t) at c
    dsimp only [mass,weighted,test];rw [w_scale,w_scale]
    dsimp only [k,m,mass] at a b;grind

theorem measured_loss_bound{J:RatLift R}(Q:Roots J)(g:R)(hi:g≤J.f gRat)(N:Nat)(c:Fin N→R):
    10000*eng Q g (28+N) 0 (negFrame Q N c)≤ -3*mass nextT (28+N) 0 (negFrame Q N c):=by
  have m:=mass_certificate Q 24 6 (by decide)
  have eb:=certificate_energy Q g hi
  have rat:10000*((-717:Rat)/1024)+3*Bmass 24 6≤0:=by decide +kernel
  have bound:=J_mono J _ _ rat
  rw [J.plus,J.times,J.times,J_zero] at bound
  have Jnum(n:Nat):J.f (n:Rat)=(n:R):=J_nat J n
  rw [show J.f (10000:Rat)=(10000:R) from by simpa only [Rat.natCast_ofNat,← Semiring.ofNat_eq_natCast] using Jnum 10000,
      show J.f (3:Rat)=(3:R) from by simpa only [Rat.natCast_ofNat,← Semiring.ofNat_eq_natCast] using Jnum 3] at bound
  have base:10000*eng Q g 29 0 (bareBlock Q)≤ -3*mass nextT 29 0 (bareBlock Q):=by
    dsimp only [mass,bareBlock] at ⊢
    rw [place_weight nextT (fun _=>1) 24 5 0]
    change 10000*eng Q g 29 0 (bareBlock Q)≤ -3*mass nextT 24 6 (test Q U 24 6)
    grind
  have w:=OrderedRing.mul_le_mul_of_nonneg_left base ((touched (tape N c) N).1)
  dsimp only [negFrame];rw [copy_energy,mass_copy];grind
#print axioms mass_certificate
#print axioms measured_loss_bound
end LQG.Canonical.RiccatiTrial
