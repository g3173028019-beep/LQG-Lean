import Init.Grind
/-! Exact finite calibration of the two tilted, Lorentzian, spacelike-
tetrahedral Regge stars. P / 10368 is the measured ten-row curvature
response; B / 8153726976 inverts P, both sides. Tables arise from the
original 24-simplex unfolding with the interior length put on shell, not a
fit of ten arbitrary observables. -/
namespace LQG.Continuum.ReggeTwoStarWeylCalibration
abbrev Mat := Array (Array Int)
def P : Mat := #[#[0,0,12288,12288,12288,0,0,0,0,0],#[-8192,-2048,-231667,71518,47023,-4608,10656,288,-576,288],#[-8192,-2048,-10483,-75938,47023,5760,10656,288,-576,288],#[172032,0,-122880,-73728,50124,6912,13824,-10368,17280,0],#[-8192,-2048,-10483,71518,-26705,-4608,288,288,-576,288],#[0,49152,-245760,197580,-49152,-27648,-13824,3456,0,-17280],#[6144,8192,47023,-231667,71518,15264,4608,288,288,-576],#[6144,8192,47023,-10483,-75938,4896,-5760,288,288,-576],#[-172032,-172032,50124,-122880,-73728,6912,-6912,0,-10368,17280],#[6144,8192,-26705,-10483,71518,4896,4608,288,288,-576]]
def B : Mat := #[#[-22845996,-2766726,1228383,-119808,-3217113,-18432,-3679839,-1565991,82944,5909382],#[19123668,2445624,-806634,18432,1236402,-73728,2612970,1362510,-165888,-5302584],#[-221184,-73728,36864,0,36864,0,-36864,-36864,0,73728],#[442368,36864,36864,0,-73728,0,-36864,73728,0,-36864],#[442368,36864,-73728,0,36864,0,73728,-36864,0,-36864],#[11010048,1310720,524288,0,-1835008,0,262144,1835008,0,-2097152],#[-7864320,-1048576,1310720,0,-262144,0,-1310720,-524288,0,1835008],#[-300425856,-36627584,-4477184,393216,31667584,786432,-19508992,-24589696,2359296,86566016],#[48107904,5408384,-15540544,1900544,51813056,655360,25239872,681280,589824,-7046784],#[-10068096,-262144,-4970368,131072,11523968,-524288,4052864,-2086784,0,2752512]]
def element (a : Mat) (i j : Nat) := (a[i]!).getD j 0
def mul (a b : Mat) (i j : Nat) : Int :=
  (List.range 10).foldl (fun v k=>v+element a i k*element b k j) 0
def inverseTest (a b : Mat) : Bool :=
  (List.range 10).all fun i=>(List.range 10).all fun j=>
    mul a b i j == (if i==j then (8153726976:Int) else 0)
def extra : Array Int := #[-73728,-73728,1330020,-663552,-221184,62208,-62208,0,-10368,31104]
def coeff : Array Int := #[-6,-3,-4,-1,-5,-2]
def extraTest : Bool :=
  (List.range 10).all fun j=> extra[j]! ==
    (List.range 6).foldl (fun v k=>v+coeff[k]!*element P k j) 0
set_option maxRecDepth 8192 in
theorem calibrated_two_sided_inverse :
    inverseTest P B=true ∧ inverseTest B P=true := by decide +kernel
theorem single_star_seventh :
    extraTest=true := by decide +kernel
/-- A finite factor only: this does not assert that the full EPRL
spin sum is stationary or gives the same spacetime curvature readout. -/
theorem split_row_factor (x E r : Rat) (h : 4*E=x*r) :
    8*E=2*x*r := by grind
#print axioms calibrated_two_sided_inverse
#print axioms single_star_seventh
end LQG.Continuum.ReggeTwoStarWeylCalibration
