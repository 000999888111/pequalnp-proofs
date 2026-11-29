import PEqualNP.Defs
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Fourier.ZMod

namespace PEqualNP.Outside.L_lib_2646_aux.Single

open Finset

lemma gap_for_powers (A B : ℝ) (m : ℕ) (nonnegative : 0 ≤ B) (ordered : B ≤ A) :
    (m:ℝ)*B^(m-1)*(A-B) ≤ A^m-B^m := by
  have summand (i : ℕ) (hi : i ∈ range m) : B^(m-1) ≤ A^i * B^(m-1-i) := by
    have enough : i ≤ m-1 := by have := mem_range.mp hi; omega
    calc
      B^(m-1) = B^i * B^(m-1-i) := by rw [←pow_add,show i+(m-1-i) = m-1 by omega]
      _ ≤ A^i * B^(m-1-i) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ nonnegative ordered _)
        (pow_nonneg nonnegative _)
  have sumBound : ∑ i ∈ range m, B^(m-1) ≤ ∑ i ∈ range m, A^i*B^(m-1-i) :=
    sum_le_sum summand
  simp only [sum_const,card_range,nsmul_eq_mul] at sumBound
  calc
    (m:ℝ)*B^(m-1)*(A-B) ≤ (∑ i ∈ range m, A^i*B^(m-1-i))*(A-B) :=
      mul_le_mul_of_nonneg_right sumBound (sub_nonneg.mpr ordered)
    _ = A^m-B^m := geom_sum₂_mul _ _ _

lemma discrete_even_growth (n : ℕ) (positive : 0<n) {A B : ℝ}
    (lower : 2 ≤ B) (gap : 1/(n:ℝ) ≤ A-B) :
    (3:ℝ) * 2^(3*n-1) ≤ A^(3*n)-B^(3*n) := by
  have nPos : (0:ℝ) < (n:ℝ) := by exact_mod_cast positive
  have difference : 0 ≤ A-B := le_trans (by positivity : 0 ≤ 1/(n:ℝ)) gap
  have base : (2:ℝ)^(3*n-1) ≤ B^(3*n-1) := pow_le_pow_left₀ (by norm_num) lower _
  have id : (3*(n:ℝ))* (1/(n:ℝ)) = 3 := by field_simp
  calc
    (3:ℝ) * 2^(3*n-1) = (3*(n:ℝ))* (2:ℝ)^(3*n-1) * (1/(n:ℝ)) := by
      linear_combination -(2:ℝ)^(3*n-1) * id
    _ ≤ (3*(n:ℝ))* B^(3*n-1) * (A-B) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left base (by positivity)
      · exact gap
      · positivity
      · positivity
    _ ≤ A^(3*n)-B^(3*n) := by
      simpa using gap_for_powers A B (3*n) (by linarith) (sub_nonneg.mp difference)

lemma sign_filter_even (n : ℕ) (positive : 0<n) (even : Even (3*n)) {A B C D E F : ℝ}
    (bLarge : 2 ≤ B) (gap : 1/(n:ℝ) ≤ A-B) (cBound : 0 ≤ C ∧ C ≤ 2) (eBound : |E| ≤ 1) :
    0 < A^(3*n)-B^(3*n)-C^(3*n)+D^(3*n)-E^(3*n)+F^(3*n) := by
  have left := discrete_even_growth n positive bLarge gap
  have Cpow := pow_le_pow_left₀ cBound.1 cBound.2 (3*n)
  have Epow : E^(3*n) ≤ 1 := by
    have absEven : |E|^(3*n) = E^(3*n) := by
      rw [←abs_pow,abs_of_nonneg (even.pow_nonneg E)]
    rw [←absEven]
    simpa using pow_le_pow_left₀ (abs_nonneg E) eBound (3*n)
  have nonD := even.pow_nonneg D
  have nonF := even.pow_nonneg F
  have twoPowers : (2:ℝ)^(3*n) = 2 * (2:ℝ)^(3*n-1) := by
    rw [←pow_succ',show 3*n-1+1=3*n by omega]
  have large : 1 < (2:ℝ)^(3*n-1) := by
    exact one_lt_pow₀ (by norm_num) (by omega : 3*n-1 ≠ 0)
  linarith

open Real

lemma sine_sixth_lower {x : ℝ} (low : 0 ≤ x) (high : x ≤ π/6) :
    (3/π)*x ≤ sin x := by
  let b : ℝ := 6*x/π
  have bLo : 0 ≤ b := by dsimp [b]; positivity
  have bHi : b ≤ 1 := by
    dsimp [b]
    exact (div_le_iff₀ pi_pos).2 (by linarith)
  have left : (0:ℝ) ∈ Set.Icc 0 π := ⟨le_rfl,pi_pos.le⟩
  have right : π/6 ∈ Set.Icc (0:ℝ) π := ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  have concave := strictConcaveOn_sin_Icc.concaveOn.2 left right
    (sub_nonneg.mpr bHi) bLo (show (1-b)+b=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,sin_zero,mul_zero,sin_pi_div_six] at concave
  have arg : b*(π/6) = x := by dsimp [b]; field_simp <;> ring
  have coeff : b*(1/2) = (3/π)*x := by dsimp [b]; ring
  rw [arg,coeff] at concave
  exact concave

noncomputable def central (x : ℝ) := 1 + 2*cos x
noncomputable def near (x : ℝ) := 1 + 2*cos (π/3-x)
noncomputable def outsideNear (x : ℝ) := 1 + 2*cos (π/3+x)
noncomputable def outer (x : ℝ) := 1 + 2*cos (2*π/3+x)
noncomputable def opposite (x : ℝ) := 1 - 2*cos x
noncomputable def inner (x : ℝ) := 1 + 2*cos (2*π/3-x)

lemma six_angle_gap (x : ℝ) : central x-near x = 2*sin (π/6-x) := by
  unfold central near
  have identity := Real.cos_sub_cos (x:=x) (y:=π/3-x)
  rw [show (x+(π/3-x))/2 = π/6 by ring,
      show (x-(π/3-x))/2 = -(π/6-x) by ring,sin_pi_div_six,sin_neg] at identity
  linarith

noncomputable def sampleAngle (n j : ℕ) : ℝ := π*(j:ℝ)/(6*(n:ℝ))

lemma sampleAngle_range {n j : ℕ} (positive : 0<n) (hi : j≤n) :
    0 ≤ sampleAngle n j ∧ sampleAngle n j ≤ π/6 := by
  have np : (0:ℝ)<(n:ℝ) := by exact_mod_cast positive
  have jn : (j:ℝ)≤(n:ℝ) := by exact_mod_cast hi
  unfold sampleAngle
  refine ⟨by positivity,?_⟩
  apply (div_le_iff₀ (by positivity : (0:ℝ)<6*(n:ℝ))).2
  calc
    π*(j:ℝ) ≤ π*(n:ℝ) := mul_le_mul_of_nonneg_left jn pi_pos.le
    _ = π/6*(6*(n:ℝ)) := by ring

lemma discrete_angle_gap {n j : ℕ} (positive : 0<n) (below : j<n) :
    1/(n:ℝ) ≤ central (sampleAngle n j)-near (sampleAngle n j) := by
  have np : (0:ℝ)<(n:ℝ) := by exact_mod_cast positive
  have jn : (j:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast (show j+1≤n by omega)
  have range := sampleAngle_range positive (le_of_lt below)
  rw [six_angle_gap]
  have small := sine_sixth_lower (x:=π/6-sampleAngle n j)
    (by linarith [range.2]) (by linarith [range.1])
  have coeff : 2 * ((3/π)*(π/6-sampleAngle n j)) = ((n:ℝ)-(j:ℝ))/(n:ℝ) := by
    unfold sampleAngle
    field_simp
    ring
  have half := mul_le_mul_of_nonneg_left small (by norm_num : (0:ℝ)≤2)
  rw [coeff] at half
  exact le_trans (div_le_div_of_nonneg_right (by linarith : (1:ℝ)≤(n:ℝ)-(j:ℝ)) np.le) half

noncomputable def evenFilter (m : ℕ) (x : ℝ) : ℝ :=
  (central x)^m - (near x)^m - (outsideNear x)^m + (outer x)^m - (opposite x)^m + (inner x)^m

noncomputable def oddFilter (m : ℕ) (x : ℝ) : ℝ :=
  (central x)^m + (near x)^m + (outsideNear x)^m + (outer x)^m + (opposite x)^m + (inner x)^m

lemma even_at_boundary (m : ℕ) : evenFilter m (π/6) = 0 := by
  have first : near (π/6) = central (π/6) := by unfold near central; rw [show π/3-π/6=π/6 by ring]
  have second : outsideNear (π/6) = inner (π/6) := by
    unfold outsideNear inner
    rw [show π/3+π/6=π/2 by ring,show 2*π/3-π/6=π/2 by ring]
  have third : outer (π/6) = opposite (π/6) := by
    unfold outer opposite
    rw [show 2*π/3+π/6=π-(π/6) by ring,cos_pi_sub]
    ring
  unfold evenFilter
  rw [first,second,third]
  ring

lemma even_inside {n j : ℕ} (positive : 0<n) (below : j<n) (even : Even (3*n)) :
    0 < evenFilter (3*n) (sampleAngle n j) := by
  have range := sampleAngle_range positive (le_of_lt below)
  have nearBound : 2 ≤ near (sampleAngle n j) := by
    unfold near
    have c := cos_le_cos_of_nonneg_of_le_pi (x:=π/3-sampleAngle n j) (y:=π/3)
      (by linarith [range.2,pi_pos]) (by linarith [pi_pos]) (by linarith [range.1])
    rw [cos_pi_div_three] at c
    linarith
  have thirdBound : 0 ≤ outsideNear (sampleAngle n j) ∧ outsideNear (sampleAngle n j) ≤ 2 := by
    unfold outsideNear
    have c1 := cos_le_cos_of_nonneg_of_le_pi (x:=π/3+sampleAngle n j) (y:=π/2)
      (by linarith [range.1,pi_pos]) (by linarith [pi_pos]) (by linarith [range.2])
    have c2 := cos_le_cos_of_nonneg_of_le_pi (x:=π/3) (y:=π/3+sampleAngle n j)
      (by linarith [pi_pos]) (by linarith [range.2,pi_pos]) (by linarith [range.1])
    rw [cos_pi_div_two] at c1
    rw [cos_pi_div_three] at c2
    constructor <;> linarith
  have oppositeBound : |opposite (sampleAngle n j)| ≤ 1 := by
    unfold opposite
    have upper := cos_le_one (sampleAngle n j)
    have lower := cos_le_cos_of_nonneg_of_le_pi (x:=sampleAngle n j) (y:=π/2)
      range.1 (by linarith [pi_pos]) (by linarith [range.2,pi_pos])
    rw [cos_pi_div_two] at lower
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact sign_filter_even n positive even nearBound (discrete_angle_gap positive below) thirdBound oppositeBound

lemma odd_everywhere {n j : ℕ} (positive : 0<n) (inside : j≤n) (odd : Odd (3*n)) :
    0 < oddFilter (3*n) (sampleAngle n j) := by
  let x := sampleAngle n j
  have range := sampleAngle_range positive inside
  have c := cos_le_cos_of_nonneg_of_le_pi (x:=x) (y:=π/3)
    range.1 (by linarith [pi_pos]) (by linarith [range.2,pi_pos])
  rw [cos_pi_div_three] at c
  have cBound : 2 ≤ central x := by unfold central; linarith
  have center : (8:ℝ) ≤ (central x)^(3*n) :=
    calc
      (8:ℝ) = (2:ℝ)^3 := by norm_num
      _ ≤ (2:ℝ)^(3*n) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (central x)^(3*n) := pow_le_pow_left₀ (by norm_num) cBound _
  have other (b : ℝ) (bound : -1 ≤ b) : -1 ≤ b^(3*n) := by
    simpa only [odd.neg_one_pow] using odd.pow_le_pow.mpr bound
  have nearB := other (near x) (by unfold near; linarith [neg_one_le_cos (π/3-x)])
  have nearC := other (outsideNear x) (by unfold outsideNear; linarith [neg_one_le_cos (π/3+x)])
  have farD := other (outer x) (by unfold outer; linarith [neg_one_le_cos (2*π/3+x)])
  have farE := other (opposite x) (by unfold opposite; linarith [cos_le_one x])
  have farF := other (inner x) (by unfold inner; linarith [neg_one_le_cos (2*π/3-x)])
  change 0 < oddFilter (3*n) x
  unfold oddFilter
  linarith


open Finset Real Complex

def direction (move : Fin 3) : ℤ :=
  if move = 0 then 0 else if move = 1 then 1 else -1

def score (h : ℕ) (moves : Fin h → Fin 3) : ℤ :=
  ∑ i : Fin h, direction (moves i)

noncomputable def phase (angle : ℝ) (s : ℤ) : ℂ :=
  Complex.exp ((angle:ℂ)*Complex.I*(s:ℂ))

lemma phase_add (θ : ℝ) (a b : ℤ) : phase θ (a+b) = phase θ a * phase θ b := by
  unfold phase
  rw [Int.cast_add,mul_add,Complex.exp_add]

lemma phase_join (θ δ : ℝ) (s : ℤ) : phase (θ+δ) s = phase θ s * phase δ s := by
  unfold phase
  rw [Complex.ofReal_add,add_mul,add_mul,Complex.exp_add]

lemma phase_sum {ι : Type} [Fintype ι] (θ : ℝ) (s : ι → ℤ) :
    phase θ (∑ i, s i) = ∏ i, phase θ (s i) := by
  unfold phase
  push_cast
  rw [mul_sum,Complex.exp_sum]

lemma three_moves (θ : ℝ) :
    (∑ m : Fin 3, phase θ (direction m)) = ((1+2*Real.cos θ:ℝ):ℂ) := by
  rw [Fin.sum_univ_three]
  have zero : direction 0 = 0 := by decide
  have plus : direction 1 = 1 := by decide
  have minus : direction 2 = -1 := by decide
  rw [zero,plus,minus]
  simp only [phase,Int.cast_zero,Int.cast_one,Int.cast_neg,mul_zero,mul_one,mul_neg,
    Complex.exp_zero, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  rw [Complex.exp_ofReal_mul_I]
  have neg : -((θ:ℂ)*Complex.I) = ((-θ:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [neg,Complex.exp_ofReal_mul_I]
  rw [Real.cos_neg,Real.sin_neg]
  push_cast
  ring

lemma all_word_phases (h : ℕ) (θ : ℝ) :
    (∑ w : Fin h → Fin 3, phase θ (score h w)) = ((1+2*Real.cos θ:ℝ):ℂ)^h := by
  simp only [score,phase_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin h) (m : Fin 3) => phase θ (direction m))]
  simp only [three_moves,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

lemma sixthRootFilter (s r : ℤ) :
    (∑ t : Fin 6, phase (π*(t.val:ℝ)/3) (s-r)) =
      if s%6=r%6 then (6:ℂ) else 0 := by
  let x : ZMod 6 := ((s-r:ℤ):ZMod 6)
  have conversion : (∑ t : Fin 6, phase (π*(t.val:ℝ)/3) (s-r)) =
      ∑ t : ZMod 6, ZMod.stdAddChar (x*t) := by
    apply Fintype.sum_equiv (ZMod.finEquiv 6).toEquiv
    intro t
    change phase (π*(t.val:ℝ)/3) (s-r) = ZMod.stdAddChar (x*(ZMod.finEquiv 6) t)
    have coerced : (ZMod.finEquiv 6) t = (t.val:ZMod 6) := by
      apply ZMod.val_injective 6
      rw [ZMod.val_natCast_of_lt t.isLt]
      rfl
    rw [coerced]
    unfold phase
    have cast : x*(t.val:ZMod 6) = (((s-r)*(t.val:ℤ):ℤ):ZMod 6) := by simp [x]
    rw [cast,ZMod.stdAddChar_coe]
    push_cast
    congr 1
    ring
  rw [conversion]
  have test : x=0 ↔ s%6=r%6 := by
    dsimp [x]
    rw [Int.cast_sub, sub_eq_zero, ZMod.intCast_eq_intCast_iff']
    norm_num
  by_cases keep : x=0
  · simp [keep,test.mp keep]
  · have canceled := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 6 keep)
    simp only [AddChar.mulShift_apply] at canceled
    rw [if_neg (fun h => keep (test.mpr h))]
    simpa [mul_comm] using canceled

lemma filtered_eval (h : ℕ) (θ : ℝ) (r : ℤ) :
    (6:ℂ) * (∑ w : Fin h → Fin 3, if score h w % 6 = r%6 then phase θ (score h w) else 0) =
      ∑ t : Fin 6,
        phase (π*(t.val:ℝ)/3) (-r) * ((1+2*Real.cos (θ+π*(t.val:ℝ)/3):ℝ):ℂ)^h := by
  classical
  calc
    _ = ∑ w : Fin h → Fin 3,
        (∑ t : Fin 6, phase (π*(t.val:ℝ)/3) (score h w-r)) * phase θ (score h w) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro w _
      rw [sixthRootFilter]
      split_ifs <;> simp
    _ = ∑ t : Fin 6, ∑ w : Fin h → Fin 3,
        phase (π*(t.val:ℝ)/3) (-r) * phase (θ+π*(t.val:ℝ)/3) (score h w) := by
      simp only [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro w _
      rw [sub_eq_add_neg,phase_add,phase_join]
      ring
    _ = _ := by
      apply sum_congr rfl
      intro t _
      rw [←mul_sum,all_word_phases]


open Finset
open scoped ZMod

noncomputable def cyclicConv {p : ℕ} [NeZero p] (a b : ZMod p → ℂ) (j : ZMod p) : ℂ :=
  ∑ t : ZMod p, a (j-t)*b t

lemma transform_conv {p : ℕ} [NeZero p] (a b : ZMod p → ℂ) (k : ZMod p) :
    ZMod.dft (cyclicConv a b) k = ZMod.dft a k * ZMod.dft b k := by
  classical
  calc
    ZMod.dft (cyclicConv a b) k =
        ∑ t : ZMod p, ∑ j : ZMod p, ZMod.stdAddChar (-(j*k)) * (a (j-t)*b t) := by
      simp only [ZMod.dft_apply,smul_eq_mul,cyclicConv,mul_sum]
      rw [sum_comm]
    _ = ∑ t : ZMod p, ∑ i : ZMod p, ZMod.stdAddChar (-((i+t)*k)) * (a i*b t) := by
      apply sum_congr rfl
      intro t _
      symm
      apply Fintype.sum_equiv (Equiv.addRight t)
      intro i
      simp
    _ = ZMod.dft a k * ZMod.dft b k := by
      simp only [ZMod.dft_apply,smul_eq_mul,mul_sum]
      apply sum_congr rfl
      intro t _
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      rw [add_mul,neg_add,AddChar.map_add_eq_mul]
      ring

open Finset Real Complex

def boundaryResidue (n : ℕ) : ℤ := 3*(n:ℤ)-3

def acceptedWord (n : ℕ) (w : Fin (3*n) → Fin 3) : Prop :=
  score (3*n) w % 6 = boundaryResidue n % 6

instance (n : ℕ) (w : Fin (3*n) → Fin 3) : Decidable (acceptedWord n w) :=
  inferInstanceAs (Decidable (score (3*n) w % 6 = boundaryResidue n % 6))

def sideIndex (n : ℕ) (w : Fin (3*n) → Fin 3) : ℤ :=
  (score (3*n) w - boundaryResidue n) / 6

noncomputable def sideBank (n : ℕ) (v : ZMod (2*n)) : ℂ := by
  classical
  exact ((univ.filter (fun w : Fin (3*n) → Fin 3 => acceptedWord n w ∧
    (sideIndex n w : ZMod (2*n)) = v)).card : ℂ)

lemma side_sum (n : ℕ) [NeZero (2*n)] (f : ZMod (2*n) → ℂ) :
    (∑ v, sideBank n v * f v) =
      ∑ w : Fin (3*n) → Fin 3, if acceptedWord n w then f (sideIndex n w) else 0 := by
  classical
  calc
    _ = ∑ v : ZMod (2*n), ∑ w : Fin (3*n) → Fin 3,
        if acceptedWord n w ∧ (sideIndex n w : ZMod (2*n)) = v then f v else 0 := by
      apply sum_congr rfl
      intro v _
      rw [←sum_filter]
      simp [sideBank,sum_const,nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro w _
      by_cases chosen : acceptedWord n w
      · simp [chosen]
      · simp [chosen]

lemma side_argument (n j : ℕ) (positive : 0<n) [NeZero (2*n)] {w : Fin (3*n) → Fin 3}
    (valid : acceptedWord n w) :
    ZMod.stdAddChar ((sideIndex n w : ZMod (2*n)) * (j:ZMod (2*n))) =
      phase (sampleAngle n j) (score (3*n) w - boundaryResidue n) := by
  have index : 6 * sideIndex n w = score (3*n) w - boundaryResidue n := by
    unfold acceptedWord at valid
    unfold sideIndex
    omega
  have indexC : 6 * (sideIndex n w : ℂ) = (score (3*n) w:ℂ) - (boundaryResidue n:ℂ) := by exact_mod_cast index
  have nC : (n:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt positive)
  have mapped : (sideIndex n w : ZMod (2*n)) * (j:ZMod (2*n)) =
      (((sideIndex n w)*(j:ℤ):ℤ):ZMod (2*n)) := by simp
  rw [mapped,ZMod.stdAddChar_coe]
  unfold sampleAngle phase
  push_cast
  congr 1
  rw [←indexC]
  field_simp <;> ring

lemma side_transform (n j : ℕ) (positive : 0<n) [NeZero (2*n)] :
    ZMod.dft (sideBank n) (-(j:ZMod (2*n))) =
      phase (sampleAngle n j) (-boundaryResidue n) *
        (∑ w : Fin (3*n) → Fin 3,
          if acceptedWord n w then phase (sampleAngle n j) (score (3*n) w) else 0) := by
  classical
  simp only [ZMod.dft_apply,smul_eq_mul,mul_neg,neg_neg]
  calc
    _ = ∑ v : ZMod (2*n), sideBank n v * ZMod.stdAddChar (v*(j:ZMod (2*n))) := by
      apply sum_congr rfl
      intro v _
      ring
    _ = _ := by
      rw [side_sum,mul_sum]
      apply sum_congr rfl
      intro w _
      by_cases valid : acceptedWord n w
      · simp only [valid,ite_true]
        rw [side_argument n j positive valid,sub_eq_add_neg,phase_add,mul_comm]
      · simp [valid]

lemma filter_phase_parity (n : ℕ) (positive : 0<n) (j : ℕ) :
    phase (π*(j:ℝ)/3) (-boundaryResidue n) =
      if n % 2 = 0 then (-1:ℂ)^j else 1 := by
  have nonzero : 1 ≤ n := by omega
  have arg : ((π*(j:ℝ)/3:ℝ):ℂ) * Complex.I * ((-boundaryResidue n:ℤ):ℂ) =
      (((n-1)*j:ℕ):ℂ)*(-((π:ℂ)*Complex.I)) := by
    unfold boundaryResidue
    push_cast [Nat.cast_sub nonzero]
    ring
  unfold phase
  rw [arg,Complex.exp_nat_mul,Complex.exp_neg,Complex.exp_pi_mul_I,inv_neg,inv_one,pow_mul]
  by_cases parity : n % 2 = 0
  · have po : Odd (n-1) := Nat.odd_iff.mpr (by omega)
    simp [parity,po.neg_one_pow]
  · have pe : Even (n-1) := Nat.even_iff.mpr (by omega)
    simp [parity,pe.neg_one_pow]

lemma cosine_turn_four (x : ℝ) : Real.cos (x+4*π/3) = Real.cos (2*π/3-x) := by
  rw [show x+4*π/3 = (x-2*π/3)+2*π by ring,Real.cos_add_two_pi,←Real.cos_neg]
  congr 1
  ring

lemma cosine_turn_five (x : ℝ) : Real.cos (x+5*π/3) = Real.cos (π/3-x) := by
  rw [show x+5*π/3 = (x-π/3)+2*π by ring,Real.cos_add_two_pi,←Real.cos_neg]
  congr 1
  ring

lemma expand_filter (n : ℕ) (positive : 0<n) (x : ℝ) :
    (∑ t : Fin 6, phase (π*(t.val:ℝ)/3) (-boundaryResidue n) *
        ((1+2*Real.cos (x+π*(t.val:ℝ)/3):ℝ):ℂ)^(3*n)) =
      (if n%2=0 then (evenFilter (3*n) x:ℂ) else (oddFilter (3*n) x:ℂ)) := by
  have cos0 : Real.cos (x+π*(0:ℝ)/3) = Real.cos x := by ring_nf
  have cos1 : Real.cos (x+π*(1:ℝ)/3) = Real.cos (π/3+x) := by congr 1; ring
  have cos2 : Real.cos (x+π*(2:ℝ)/3) = Real.cos (2*π/3+x) := by congr 1; ring
  have cos3 : Real.cos (x+π*(3:ℝ)/3) = -Real.cos x := by
    rw [show x+π*(3:ℝ)/3=x+π by ring,Real.cos_add_pi]
  have cos4 : Real.cos (x+π*(4:ℝ)/3) = Real.cos (2*π/3-x) := by
    rw [show x+π*(4:ℝ)/3=x+4*π/3 by ring,cosine_turn_four]
  have cos5 : Real.cos (x+π*(5:ℝ)/3) = Real.cos (π/3-x) := by
    rw [show x+π*(5:ℝ)/3=x+5*π/3 by ring,cosine_turn_five]
  simp_rw [filter_phase_parity n positive]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ]
  norm_num only [Nat.reduceAdd,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  rw [cos0,cos1,cos2,cos3,cos4,cos5]
  by_cases par : n%2=0
  · simp [evenFilter,central,near,outsideNear,outer,opposite,inner,par]
    ring
  · simp [oddFilter,central,near,outsideNear,outer,opposite,inner,par]
    ring

lemma side_nonzero_half (n j : ℕ) (positive : 0<n) (hi : j ≤ n) [NeZero (2*n)] :
    ZMod.dft (sideBank n) (-(j:ZMod (2*n))) = 0 ↔ n%2=0 ∧ j=n := by
  classical
  have filtering := filtered_eval (3*n) (sampleAngle n j) (boundaryResidue n)
  change (6:ℂ) * (∑ w : Fin (3*n) → Fin 3,
      if acceptedWord n w then phase (sampleAngle n j) (score (3*n) w) else 0) = _ at filtering
  rw [expand_filter n positive] at filtering
  have angle (eq : j=n) : sampleAngle n j = π/6 := by
    have nPos : (0:ℝ)<(n:ℝ) := by exact_mod_cast positive
    unfold sampleAngle
    rw [eq]
    field_simp
  rw [side_transform n j positive, mul_eq_zero]
  have nz : phase (sampleAngle n j) (-boundaryResidue n) ≠ 0 := Complex.exp_ne_zero _
  simp only [nz,false_or]
  constructor
  · intro vanishes
    rw [vanishes,mul_zero] at filtering
    by_cases even : n%2=0
    · refine ⟨even,?_⟩
      by_contra! neq
      have below : j<n := by omega
      have big := even_inside positive below (Nat.even_iff.mpr (by omega) : Even (3*n))
      rw [if_pos even] at filtering
      have z : evenFilter (3*n) (sampleAngle n j) = 0 := by exact_mod_cast filtering.symm
      linarith
    · have big := odd_everywhere positive hi (Nat.odd_iff.mpr (by omega) : Odd (3*n))
      rw [if_neg even] at filtering
      have z : oddFilter (3*n) (sampleAngle n j) = 0 := by exact_mod_cast filtering.symm
      linarith
  · rintro ⟨even,eq⟩
    rw [if_pos even,angle eq,even_at_boundary,Complex.ofReal_zero] at filtering
    rw [angle eq]
    exact (mul_eq_zero.mp filtering).resolve_left (by norm_num : (6:ℂ) ≠ 0)

lemma character_conjugate {p : ℕ} [NeZero p] (x : ZMod p) :
    ZMod.stdAddChar (-x) = starRingEnd ℂ (ZMod.stdAddChar x) := by
  rw [AddChar.map_neg_eq_inv,ZMod.stdAddChar_apply,←Circle.coe_inv,Circle.coe_inv_eq_conj]

lemma sideBank_real (n : ℕ) (k : ZMod (2*n)) :
    starRingEnd ℂ (sideBank n k) = sideBank n k := by
  unfold sideBank
  exact map_natCast _ _

lemma side_reversal (n : ℕ) [NeZero (2*n)] (z : ZMod (2*n)) :
    ZMod.dft (sideBank n) (-z) = starRingEnd ℂ (ZMod.dft (sideBank n) z) := by
  simp only [ZMod.dft_apply,smul_eq_mul,mul_neg,neg_neg,map_sum,map_mul,sideBank_real]
  apply sum_congr rfl
  intro j _
  rw [←character_conjugate,neg_neg]

lemma side_full_spectrum (n : ℕ) (positive : 0<n) [NeZero (2*n)] (k : ZMod (2*n)) :
    ZMod.dft (sideBank n) k = 0 ↔ n%2=0 ∧ k = (n:ZMod (2*n)) := by
  let j := k.val
  have range : j < 2*n := ZMod.val_lt k
  have jCast : (j:ZMod (2*n)) = k := by simpa [j,ZMod.cast_id] using (ZMod.natCast_val (R:=ZMod (2*n)) k)
  have eqHalf : k=(n:ZMod (2*n)) ↔ j=n := by
    constructor
    · intro h
      have v := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (show n<2*n by omega)] at v
      exact v
    · intro h
      exact jCast.symm.trans (congrArg (fun x : ℕ => (x:ZMod (2*n))) h)
  rw [eqHalf]
  by_cases upper : j ≤ n
  · have exact := side_nonzero_half n j positive upper
    rw [jCast,side_reversal] at exact
    simpa using exact
  · let r := 2*n-j
    have rSmall : r < n := by dsimp [r]; omega
    have sum : k+(r:ZMod (2*n))=0 := by
      rw [←jCast,←Nat.cast_add,show j+r = 2*n by dsimp [r]; omega,ZMod.natCast_self]
    have rEq : k = -(r:ZMod (2*n)) := eq_neg_of_add_eq_zero_left sum
    rw [rEq,side_nonzero_half n r positive (by omega)]
    simp [show r ≠ n by omega,show j ≠ n by omega]

noncomputable def correlation (n : ℕ) [NeZero (2*n)] : ZMod (2*n) → ℂ :=
  cyclicConv (sideBank n) (fun j => sideBank n (-j))

noncomputable def windingKernel (n : ℕ) [NeZero (2*n)] (d : ZMod (2*n)) : ℂ :=
  9 * correlation n ((n:ZMod (2*n))-d)

abbrev Color := Fin 3
abbrev Rung := Color × Color

def step (a b : Color) : ℤ :=
  if (a.val + 1) % 3 = b.val then 1 else -1

def rungProper (r : Rung) : Prop := r.1 ≠ r.2

def consecutive (r s : Rung) : Prop := r.1 ≠ s.1 ∧ r.2 ≠ s.2

def potential (r : Rung) : ℤ := if step r.1 r.2 = 1 then 0 else -1

def rotation (r s : Rung) : ℤ :=
  if potential r = potential s then step r.2 s.2 else 0

def pathProper (h : ℕ) (shaft : ℕ → Rung) : Prop :=
  (∀ j ≤ h, rungProper (shaft j)) ∧ (∀ j < h, consecutive (shaft j) (shaft (j+1)))

def innerSum (h : ℕ) (shaft : ℕ → Rung) : ℤ :=
  ∑ j ∈ range h, step (shaft j).2 (shaft (j+1)).2

lemma step_bounds (a b : Color) : -1 ≤ step a b ∧ step a b ≤ 1 := by
  unfold step
  split <;> omega

lemma step_parity (a b : Color) : step a b % 2 = 1 := by
  unfold step
  split <;> decide

lemma step_color : ∀ a b : Color, a ≠ b → step a b % 3 = ((b.val : ℤ) - a.val) % 3 := by
  decide +kernel

lemma rung_transition : ∀ r s : Rung, rungProper r → rungProper s → consecutive r s →
    (potential r = potential s ∨ s = r.swap) ∧
    (step r.2 s.2 = rotation r s + (potential s - potential r)) := by
  unfold rungProper consecutive
  decide +kernel

lemma rotation_bounds (r s : Rung) : -1 ≤ rotation r s ∧ rotation r s ≤ 1 := by
  unfold rotation
  split
  · exact step_bounds _ _
  · omega

lemma rotation_change {r s : Rung} (h : potential r ≠ potential s) : rotation r s = 0 := by
  simp [rotation,h]

lemma potential_eq (r : Rung) : potential r = 0 ∨ potential r = -1 := by
  unfold potential
  split <;> simp

lemma difference_bound {n : ℕ} (f : ℕ → ℤ)
    (bounded : ∀ j < n, -1 ≤ f j ∧ f j ≤ 1) :
    -(n:ℤ) ≤ ∑ j ∈ range n, f j ∧ ∑ j ∈ range n, f j ≤ (n:ℤ) := by
  have lower : ∑ _j ∈ range n, (-1:ℤ) ≤ ∑ j ∈ range n, f j :=
    sum_le_sum (fun j hj => (bounded j (mem_range.mp hj)).1)
  have upper : ∑ j ∈ range n, f j ≤ ∑ _j ∈ range n, (1:ℤ) :=
    sum_le_sum (fun j hj => (bounded j (mem_range.mp hj)).2)
  exact ⟨by simpa using lower, by simpa using upper⟩

lemma difference_bound_with_zero {n k : ℕ} (f : ℕ → ℤ)
    (inside : k < n) (zero : f k = 0)
    (bounded : ∀ j < n, -1 ≤ f j ∧ f j ≤ 1) :
    -(n:ℤ)+1 ≤ ∑ j ∈ range n, f j ∧ ∑ j ∈ range n, f j ≤ (n:ℤ)-1 := by
  have atK : k ∈ range n := mem_range.mpr inside
  have eq := sum_erase_add (range n) f atK
  rw [zero, add_zero] at eq
  have lower : ∑ _j ∈ (range n).erase k, (-1:ℤ) ≤ ∑ j ∈ (range n).erase k, f j :=
    sum_le_sum (fun j hj => (bounded j (mem_range.mp (mem_of_mem_erase hj))).1)
  have upper : ∑ j ∈ (range n).erase k, f j ≤ ∑ _j ∈ (range n).erase k, (1:ℤ) :=
    sum_le_sum (fun j hj => (bounded j (mem_range.mp (mem_of_mem_erase hj))).2)
  rw [eq, sum_const, card_erase_of_mem atK, card_range] at lower
  rw [eq, sum_const, card_erase_of_mem atK, card_range] at upper
  simp only [nsmul_eq_mul, Int.mul_neg, mul_one] at lower upper
  omega

lemma changed_on_path {p : ℕ → ℤ} (h : ℕ) (diff : p 0 ≠ p h) :
    ∃ j < h, p j ≠ p (j+1) := by
  contrapose! diff
  induction h with
  | zero => rfl
  | succ h ih =>
    have early : p 0 = p h := ih (fun j hj => diff j (by omega))
    exact early.trans (diff h (by omega))

lemma telescope (p : ℕ → ℤ) (h : ℕ) :
    ∑ j ∈ range h, (p (j+1) - p j) = p h - p 0 := by
  induction h with
  | zero => simp
  | succ h ih => rw [sum_range_succ,ih]; abel

lemma innerSum_normal {h : ℕ} {shaft : ℕ → Rung} (proper : pathProper h shaft) :
    innerSum h shaft =
      (∑ j ∈ range h, rotation (shaft j) (shaft (j+1))) + (potential (shaft h) - potential (shaft 0)) := by
  unfold innerSum
  rw [← telescope (fun j => potential (shaft j)) h, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  obtain hj := mem_range.mp hj
  exact (rung_transition _ _ (proper.1 j (by omega)) (proper.1 (j+1) (by omega)) (proper.2 j hj)).2

lemma innerSum_bounds {h : ℕ} {shaft : ℕ → Rung} (proper : pathProper h shaft) :
    let loss : ℤ := if potential (shaft 0) = potential (shaft h) then 0 else 1
    let adjusted := innerSum h shaft - (potential (shaft h) - potential (shaft 0))
    (-(h:ℤ) + loss ≤ adjusted ∧ adjusted ≤ (h:ℤ) - loss) := by
  dsimp
  rw [innerSum_normal proper]
  rw [Int.add_sub_cancel]
  split_ifs with same
  · simpa using difference_bound (n:=h) _ (fun j _ => rotation_bounds (shaft j) (shaft (j+1)))
  · obtain ⟨j,hj,gap⟩ := changed_on_path (p := fun i => potential (shaft i)) h same
    exact difference_bound_with_zero _ hj (rotation_change gap) (fun i _ => rotation_bounds (shaft i) (shaft (i+1)))

lemma innerSum_parity (h : ℕ) (shaft : ℕ → Rung) :
    innerSum h shaft % 2 = (h:ℤ) % 2 := by
  induction h with
  | zero => simp [innerSum]
  | succ h ih =>
    unfold innerSum at *
    rw [sum_range_succ]
    have oneStep := step_parity (shaft h).2 (shaft (h+1)).2
    omega

lemma innerSum_color {h : ℕ} {shaft : ℕ → Rung}
    (proper : ∀ j < h, consecutive (shaft j) (shaft (j+1))) :
    innerSum h shaft % 3 = (((shaft h).2.val:ℤ) - (shaft 0).2.val) % 3 := by
  induction h with
  | zero => simp [innerSum]
  | succ h ih =>
    have before := ih (fun j hj => proper j (by omega))
    unfold innerSum at before ⊢
    rw [sum_range_succ]
    have next := step_color _ _ (proper h (by omega)).2
    omega

def shiftColor (z : ℤ) (a : Color) : Color :=
  ⟨(((a.val:ℤ) + z) % 3).toNat, by omega⟩

def shiftRung (z : ℤ) (r : Rung) : Rung :=
  (shiftColor z r.1, shiftColor z r.2)

lemma shiftColor_val (z : ℤ) (a : Color) :
    ((shiftColor z a).val:ℤ) = ((a.val:ℤ) + z) % 3 := by
  unfold shiftColor
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]

lemma shiftColor_zero (a : Color) : shiftColor 0 a = a := by
  apply Fin.ext
  have v := shiftColor_val 0 a
  rw [Int.add_zero, Int.emod_eq_of_lt (by omega) (by exact_mod_cast a.isLt)] at v
  exact_mod_cast v

lemma shiftColor_injective (z : ℤ) : Function.Injective (shiftColor z) := by
  intro a b eq
  have aRange := a.isLt
  have bRange := b.isLt
  have A := shiftColor_val z a
  have B := shiftColor_val z b
  rw [eq] at A
  apply Fin.ext
  omega

lemma shiftRung_proper (z : ℤ) {r : Rung} (good : rungProper r) :
    rungProper (shiftRung z r) := by
  intro eq
  exact good (shiftColor_injective z eq)

lemma shiftRung_zero (r : Rung) : shiftRung 0 r = r := by
  simp [shiftRung,shiftColor_zero]

lemma shift_step (a : Color) (z d : ℤ) (delta : d = 1 ∨ d = -1) :
    shiftColor z a ≠ shiftColor (z+d) a ∧
      step (shiftColor z a) (shiftColor (z+d) a) = d := by
  have valOld := shiftColor_val z a
  have valNew := shiftColor_val (z+d) a
  have distinct : shiftColor z a ≠ shiftColor (z+d) a := by
    intro eq
    rw [eq] at valOld
    omega
  refine ⟨distinct,?_⟩
  have residue := step_color _ _ distinct
  obtain ⟨lo,hi⟩ := step_bounds (shiftColor z a) (shiftColor (z+d) a)
  omega

lemma shiftRung_potential (z : ℤ) {r : Rung} (good : rungProper r) :
    potential (shiftRung z r) = potential r := by
  have lo := step_bounds r.1 r.2
  have hi := step_bounds (shiftColor z r.1) (shiftColor z r.2)
  have R := step_color _ _ good
  have S := step_color _ _ (shiftRung_proper z good)
  change step (shiftColor z r.1) (shiftColor z r.2) % 3 =
    (((shiftColor z r.2).val:ℤ) - (shiftColor z r.1).val) % 3 at S
  have A := shiftColor_val z r.1
  have B := shiftColor_val z r.2
  have same : step (shiftColor z r.1) (shiftColor z r.2) = step r.1 r.2 := by omega
  unfold potential shiftRung
  rw [same]

lemma translatedWalk (r : Rung) (good : rungProper r) (h : ℕ) (total : ℤ)
    (lower : -(h:ℤ) ≤ total) (upper : total ≤ (h:ℤ)) (parity : total % 2 = (h:ℤ) % 2) :
    ∃ shaft : ℕ → Rung, pathProper h shaft ∧ shaft 0 = r ∧
      shaft h = shiftRung total r ∧ innerSum h shaft = total := by
  let rises : ℤ := ((h:ℤ) + total) / 2
  have risesBounds : 0 ≤ rises ∧ rises ≤ (h:ℤ) := by dsimp [rises]; omega
  have endOffset : 2 * rises - (h:ℤ) = total := by dsimp [rises]; omega
  let offset : ℕ → ℤ := fun j => if (j:ℤ) ≤ rises then (j:ℤ) else 2*rises - (j:ℤ)
  have start : offset 0 = 0 := by simp [offset,risesBounds.1]
  have last : offset h = total := by
    unfold offset
    split <;> omega
  have compare (j : ℕ) : offset (j+1) - offset j = 1 ∨ offset (j+1) - offset j = -1 := by
    dsimp [offset]
    split_ifs <;> omega
  let shaft := fun j => shiftRung (offset j) r
  have moves (j : ℕ) (v : Color) :
      shiftColor (offset j) v ≠ shiftColor (offset (j+1)) v ∧
        step (shiftColor (offset j) v) (shiftColor (offset (j+1)) v) = offset (j+1)-offset j := by
    have t := shift_step v (offset j) (offset (j+1)-offset j) (compare j)
    rwa [show offset j + (offset (j+1) - offset j) = offset (j+1) by omega] at t
  refine ⟨shaft, ⟨fun j _ => shiftRung_proper _ good, fun j _ => ⟨(moves j r.1).1,(moves j r.2).1⟩⟩,
    by simp [shaft,start,shiftRung_zero], by simp [shaft,last], ?_⟩
  unfold innerSum
  trans ∑ j ∈ range h, (offset (j+1) - offset j)
  · exact sum_congr rfl (fun j _ => (moves j r.2).2)
  · rw [telescope, last, start, sub_zero]


lemma sameColor_sameRung : ∀ r s : Rung, rungProper r → rungProper s →
    potential r = potential s → r.2 = s.2 → r = s := by
  unfold rungProper
  decide +kernel

lemma shiftRung_to {a b : Rung} {z : ℤ} (aGood : rungProper a) (bGood : rungProper b)
    (orient : potential a = potential b) (color : z % 3 = ((b.2.val:ℤ) - a.2.val) % 3) :
    shiftRung z a = b := by
  apply sameColor_sameRung _ _ (shiftRung_proper z aGood) bGood
    ((shiftRung_potential z aGood).trans orient)
  change shiftColor z a.2 = b.2
  apply Fin.ext
  have value := shiftColor_val z a.2
  have bound := b.2.isLt
  omega

lemma swapped_orientation : ∀ a b : Rung, rungProper a → potential a ≠ potential b →
    potential a.swap = potential b ∧ step a.2 a.1 = potential b - potential a := by
  unfold rungProper
  decide +kernel

lemma innerSum_cons (r : Rung) (shaft : ℕ → Rung) (h : ℕ) :
    innerSum (h+1) (fun j => match j with | 0 => r | k+1 => shaft k) =
      step r.2 (shaft 0).2 + innerSum h shaft := by
  unfold innerSum
  rw [sum_range_succ']
  exact add_comm _ _

lemma ladder_exists (a b : Rung) (aGood : rungProper a) (bGood : rungProper b)
    (h : ℕ) (positive : 0 < h) (score : ℤ)
    (parity : score % 2 = (h:ℤ) % 2)
    (color : score % 3 = ((b.2.val:ℤ) - a.2.val) % 3)
    (fits : let loss : ℤ := if potential a = potential b then 0 else 1
            let adjusted := score - (potential b - potential a)
            (-(h:ℤ) + loss ≤ adjusted ∧ adjusted ≤ (h:ℤ) - loss)) :
    ∃ shaft : ℕ → Rung, pathProper h shaft ∧ shaft 0 = a ∧
      shaft h = b ∧ innerSum h shaft = score := by
  by_cases same : potential a = potential b
  · have fits' : -(h:ℤ) ≤ score ∧ score ≤ (h:ℤ) := by simpa [same] using fits
    obtain ⟨shaft,proper,start,finish,value⟩ := translatedWalk a aGood h score fits'.1 fits'.2 parity
    exact ⟨shaft,proper,start,finish.trans (shiftRung_to aGood bGood same color),value⟩
  · have aSwapGood : rungProper a.swap := fun eq => aGood eq.symm
    have aSwapSteps : consecutive a a.swap := ⟨aGood,Ne.symm aGood⟩
    obtain ⟨newOrient,flipCost⟩ := swapped_orientation a b aGood same
    let d := h-1
    have len : d+1=h := by dsimp [d]; omega
    have lenInt : (d:ℤ)+1 = (h:ℤ) := by exact_mod_cast len
    let rest := score - step a.2 a.1
    have restFits : -(d:ℤ) ≤ rest ∧ rest ≤ (d:ℤ) := by
      have inequality : -(h:ℤ)+1 ≤ rest ∧ rest ≤ (h:ℤ)-1 := by
        simpa [same,rest,flipCost] using fits
      omega
    have restParity : rest % 2 = (d:ℤ) % 2 := by
      have e := step_parity a.2 a.1
      dsimp [rest]; omega
    have restColor : rest % 3 = ((b.2.val:ℤ) - a.swap.2.val) % 3 := by
      have e := step_color a.2 a.1 (Ne.symm aGood)
      change (score - step a.2 a.1) % 3 = ((b.2.val:ℤ) - a.1.val) % 3
      omega
    obtain ⟨tail,tailGood,tailStart,tailFinish,tailValue⟩ :=
      translatedWalk a.swap aSwapGood d rest restFits.1 restFits.2 restParity
    have last : tail d = b :=
      tailFinish.trans (shiftRung_to aSwapGood bGood newOrient restColor)
    let shaft : ℕ → Rung := fun j => match j with | 0 => a | k+1 => tail k
    have good : pathProper (d+1) shaft := by
      refine ⟨?_,?_⟩
      · intro j hj
        cases j with
        | zero => exact aGood
        | succ k => exact tailGood.1 k (by omega)
      · intro j hj
        cases j with
        | zero =>
          change consecutive a (tail 0)
          rw [tailStart]
          exact aSwapSteps
        | succ k => exact tailGood.2 k (by omega)
    refine ⟨shaft,len ▸ good,rfl,?_ ,?_⟩
    · rw [← len]
      exact last
    · rw [← len]
      change innerSum (d+1) (fun j => match j with | 0 => a | k+1 => tail k) = score
      rw [innerSum_cons,tailStart,tailValue]
      dsimp [rest]
      omega

def increment (move : Fin 3) : ℤ :=
  if move = 0 then 0 else if move = 1 then 1 else -1

def advance (r : Rung) (move : Fin 3) : Rung :=
  if move = 0 then r.swap else shiftRung (increment move) r

lemma advance_valid : ∀ (r : Rung) (m : Fin 3), rungProper r →
    rungProper (advance r m) ∧ consecutive r (advance r m) := by
  unfold rungProper consecutive
  decide +kernel

lemma advance_unique : ∀ r s : Rung, rungProper r → rungProper s → consecutive r s →
    ∃! m : Fin 3, advance r m = s := by
  unfold rungProper consecutive ExistsUnique
  decide +kernel

lemma advance_equations : ∀ (r : Rung) (m : Fin 3), rungProper r →
    step r.2 (advance r m).2 = increment m + (potential (advance r m) - potential r) ∧
    (potential (advance r m) - potential r) % 2 = (1 - increment m) % 2 := by
  unfold rungProper
  decide +kernel

def follow (moves : ℕ → Fin 3) (start : Rung) : ℕ → Rung
  | 0 => start
  | i+1 => advance (follow moves start i) (moves i)

lemma follow_rungs {moves : ℕ → Fin 3} {start : Rung} (good : rungProper start) (i : ℕ) :
    rungProper (follow moves start i) := by
  induction i with
  | zero => exact good
  | succ i ih => exact (advance_valid _ _ ih).1

lemma follow_proper (moves : ℕ → Fin 3) {start : Rung} (good : rungProper start) (h : ℕ) :
    pathProper h (follow moves start) :=
  ⟨fun i _ => follow_rungs good i,
    fun i _ => (advance_valid _ _ (follow_rungs good i)).2⟩

def wordScore (moves : ℕ → Fin 3) (h : ℕ) : ℤ :=
  ∑ i ∈ range h, increment (moves i)

lemma follow_score (moves : ℕ → Fin 3) {start : Rung} (good : rungProper start) (h : ℕ) :
    innerSum h (follow moves start) = wordScore moves h +
      (potential (follow moves start h) - potential start) := by
  induction h with
  | zero => simp [innerSum,wordScore,follow]
  | succ i ih =>
    have once := (advance_equations (follow moves start i) (moves i) (follow_rungs good i)).1
    change step (follow moves start i).2 (follow moves start (i+1)).2 =
      increment (moves i) + (potential (follow moves start (i+1)) - potential (follow moves start i)) at once
    unfold innerSum wordScore at *
    rw [sum_range_succ,sum_range_succ,ih,once]
    abel

lemma follow_orientation (moves : ℕ → Fin 3) {start : Rung} (good : rungProper start) (h : ℕ) :
    (potential (follow moves start h) - potential start) % 2 = ((h:ℤ)-wordScore moves h) % 2 := by
  induction h with
  | zero => simp [follow,wordScore]
  | succ i ih =>
    have once := (advance_equations (follow moves start i) (moves i) (follow_rungs good i)).2
    change (potential (follow moves start (i+1)) - potential (follow moves start i)) % 2 =
      (1 - increment (moves i)) % 2 at once
    unfold wordScore at *
    rw [sum_range_succ]
    omega

def markedLow : Rung := (1,0)
def markedHigh : Rung := (0,1)

lemma markedLow_proper : rungProper markedLow := by unfold rungProper markedLow; decide
lemma markedHigh_proper : rungProper markedHigh := by unfold rungProper markedHigh; decide
lemma low_potential : potential markedLow = -1 := by decide
lemma high_potential : potential markedHigh = 0 := by decide

lemma over_three (n : ℕ) (moves : ℕ → Fin 3) :
    follow moves markedLow (3*n) = markedHigh ↔ wordScore moves (3*n) % 6 = (3*(n:ℤ)-3) % 6 := by
  have ori := follow_orientation moves markedLow_proper (3*n)
  have dis := follow_score moves markedLow_proper (3*n)
  have color := innerSum_color (follow_proper moves markedLow_proper (3*n)).2
  have good := follow_rungs (moves:=moves) markedLow_proper (3*n)
  have possible := potential_eq (follow moves markedLow (3*n))
  rw [low_potential] at ori dis
  change innerSum (3*n) (follow moves markedLow) % 3 =
    (((follow moves markedLow (3*n)).2.val:ℤ) - markedLow.2.val) % 3 at color
  rw [dis] at color
  have lowColor : markedLow.2.val = 0 := rfl
  have highColor : markedHigh.2.val = 1 := rfl
  rw [lowColor] at color
  constructor
  · intro same
    rw [same,high_potential] at ori color
    rw [highColor] at color
    omega
  · intro modSix
    have endPot : potential (follow moves markedLow (3*n)) = potential markedHigh := by
      rw [high_potential]
      omega
    have endColor : (follow moves markedLow (3*n)).2 = markedHigh.2 := by
      apply Fin.ext
      have small := (follow moves markedLow (3*n)).2.isLt
      rw [highColor]
      have endpoint := endPot.trans high_potential
      omega
    exact sameColor_sameRung _ _ good markedHigh_proper endPot endColor

def extendWord {h : ℕ} (moves : Fin h → Fin 3) (i : ℕ) : Fin 3 :=
  if hi : i<h then moves ⟨i,hi⟩ else 0

def readScore {h : ℕ} (moves : Fin h → Fin 3) : ℤ :=
  ∑ i : Fin h, increment (moves i)

lemma readScore_eq {h : ℕ} (moves : Fin h → Fin 3) :
    wordScore (extendWord moves) h = readScore moves := by
  unfold wordScore readScore
  rw [← Fin.sum_univ_eq_sum_range (fun j => increment (extendWord moves j))]
  apply sum_congr rfl
  intro i _
  simp [extendWord,i.isLt]

abbrev rungPath (h : ℕ) := Fin (h+1) → Rung

def track {h : ℕ} (moves : Fin h → Fin 3) : rungPath h :=
  fun j => follow (extendWord moves) markedLow j.val

structure fixedEnds (h : ℕ) (v : rungPath h) : Prop where
  good : ∀ i, rungProper (v i)
  steps : ∀ i : Fin h, consecutive (v i.castSucc) (v i.succ)
  beginAt : v 0 = markedLow
  endAt : v (Fin.last h) = markedHigh

def filteredWord (n : ℕ) (moves : Fin (3*n) → Fin 3) : Prop :=
  readScore moves % 6 = (3*(n:ℤ)-3) % 6

lemma track_good {n : ℕ} {moves : Fin (3*n) → Fin 3} (ok : filteredWord n moves) :
    fixedEnds (3*n) (track moves) := by
  constructor
  · intro i
    exact follow_rungs markedLow_proper i.val
  · intro i
    exact (advance_valid _ _ (follow_rungs markedLow_proper i.val)).2
  · rfl
  · apply (over_three n (extendWord moves)).mpr
    rw [readScore_eq]
    exact ok

lemma matching_move {h : ℕ} {v : rungPath h} (valid : fixedEnds h v) (i : Fin h) :
    ∃! m : Fin 3, advance (v i.castSucc) m = v i.succ :=
  advance_unique _ _ (valid.good _) (valid.good _) (valid.steps i)

noncomputable def decodeTrack {h : ℕ} (v : rungPath h) (valid : fixedEnds h v) (i : Fin h) : Fin 3 :=
  Classical.choose (matching_move valid i)

lemma decodeTrack_step {h : ℕ} (v : rungPath h) (valid : fixedEnds h v) (i : Fin h) :
    advance (v i.castSucc) (decodeTrack v valid i) = v i.succ :=
  (Classical.choose_spec (matching_move valid i)).1

lemma track_decode {h : ℕ} (v : rungPath h) (valid : fixedEnds h v) :
    track (decodeTrack v valid) = v := by
  have align (j : ℕ) (inside : j ≤ h) :
      follow (extendWord (decodeTrack v valid)) markedLow j = v ⟨j, by omega⟩ := by
    induction j with
    | zero => exact valid.beginAt.symm
    | succ j ih =>
      let i : Fin h := ⟨j,by omega⟩
      change advance (follow (extendWord (decodeTrack v valid)) markedLow j)
        (extendWord (decodeTrack v valid) j) = v i.succ
      rw [ih (by omega)]
      change advance (v i.castSucc) (extendWord (decodeTrack v valid) j) = v i.succ
      have moves : extendWord (decodeTrack v valid) j = decodeTrack v valid i := by
        have ji : j < h := i.isLt
        simp [extendWord,ji,i]
      rw [moves]
      exact decodeTrack_step v valid i
  funext j
  exact align j.val (by have := j.isLt; omega)

lemma decode_filtered {n : ℕ} (v : rungPath (3*n)) (valid : fixedEnds (3*n) v) :
    filteredWord n (decodeTrack v valid) := by
  have right := congrFun (track_decode v valid) (Fin.last (3*n))
  rw [valid.endAt] at right
  have shape := (over_three n (extendWord (decodeTrack v valid))).mp right
  rw [readScore_eq] at shape
  exact shape

noncomputable def ladderWordsEquiv (n : ℕ) :
    {moves : Fin (3*n) → Fin 3 // filteredWord n moves} ≃
    {path : rungPath (3*n) // fixedEnds (3*n) path} where
  toFun w := ⟨track w.val,track_good w.property⟩
  invFun v := ⟨decodeTrack v.val v.property,decode_filtered v.val v.property⟩
  left_inv := by
    intro w
    apply Subtype.ext
    funext i
    have identifies : advance (track w.val i.castSucc) (w.val i) = track w.val i.succ := by
      change advance (follow (extendWord w.val) markedLow i.val) (w.val i) =
        advance (follow (extendWord w.val) markedLow i.val) (extendWord w.val i.val)
      simp [extendWord,i.isLt]
    exact ((Classical.choose_spec (matching_move (track_good w.property) i)).2 _ identifies).symm
  right_inv := by
    intro p
    apply Subtype.ext
    exact track_decode p.val p.property

abbrev ColorGrid (h : ℕ) := Fin 5 → Fin (h+3) → Color

def gridAt {h : ℕ} (f : ColorGrid h) (x y : ℕ) : Color :=
  f (Fin.ofNat 5 x) (Fin.ofNat (h+3) y)

def gridLive (h x y : ℕ) : Prop := ¬ (x=2 ∧ 1<y ∧ y<1+h)

def gridRule {h : ℕ} (f : ColorGrid h) : Prop :=
  ∀ x≤4, ∀ y≤h+2,
    (¬ gridLive h x y → gridAt f x y = 0) ∧
    (gridLive h x y →
      (x<4 → gridLive h (x+1) y → gridAt f x y ≠ gridAt f (x+1) y) ∧
      (y<h+2 → gridLive h x (y+1) → gridAt f x y ≠ gridAt f x (y+1)))

def bottomMark (x : ℕ) : Color := if x=0 ∨ x=4 then 1 else 0
def topMark (x : ℕ) : Color := if x=0 ∨ x=4 then 0 else 1

def gridMarks {h : ℕ} (f : ColorGrid h) : Prop :=
  ∀ x≤4, x≠2 →
    gridAt f x 0 = topMark x ∧ gridAt f x (h+2) = bottomMark x ∧
      gridAt f x 1 = bottomMark x ∧ gridAt f x (1+h) = topMark x

def gridRise {h : ℕ} (f : ColorGrid h) : ℤ :=
  (∑ x ∈ range 2, (step (gridAt f (1+x) 1) (gridAt f (2+x) 1) -
    step (gridAt f (1+x) (1+h)) (gridAt f (2+x) (1+h)))) +
  (∑ j ∈ range h, (step (gridAt f 3 (1+j)) (gridAt f 3 (1+j+1)) -
    step (gridAt f 1 (1+j)) (gridAt f 1 (1+j+1))))

def leftTrack {h : ℕ} (f : ColorGrid h) : rungPath h :=
  fun j => (gridAt f 0 (1+j.val), gridAt f 1 (1+j.val))

def rightTrack {h : ℕ} (f : ColorGrid h) : rungPath h :=
  fun j => (gridAt f 4 (1+j.val), gridAt f 3 (1+j.val))

lemma grid_live_side {h x y : ℕ} (hx : x ≠ 2) : gridLive h x y :=
  fun h => hx h.1

lemma grid_edge_horizontal {h : ℕ} {f : ColorGrid h} (good : gridRule f)
    {x y : ℕ} (xh : x<4) (yh : y≤h+2) (alive : gridLive h x y)
    (next : gridLive h (x+1) y) : gridAt f x y ≠ gridAt f (x+1) y :=
  ((good x (by omega) y yh).2 alive).1 xh next

lemma grid_edge_vertical {h : ℕ} {f : ColorGrid h} (good : gridRule f)
    {x y : ℕ} (xh : x≤4) (yh : y<h+2) (alive : gridLive h x y)
    (next : gridLive h x (y+1)) : gridAt f x y ≠ gridAt f x (y+1) :=
  ((good x xh y (le_of_lt yh)).2 alive).2 yh next

lemma left_fixed {h : ℕ} {f : ColorGrid h} (legal : gridRule f) (marks : gridMarks f) :
    fixedEnds h (leftTrack f) := by
  constructor
  · intro j
    have inside := j.isLt
    exact grid_edge_horizontal legal (x:=0) (y:=1+j.val)
      (by decide) (by omega) (grid_live_side (by decide)) (grid_live_side (by decide))
  · intro j
    have inside := j.isLt
    refine ⟨?_,?_⟩
    · exact grid_edge_vertical legal (x:=0) (y:=1+j.val)
        (by decide) (by omega) (grid_live_side (by decide)) (grid_live_side (by decide))
    · exact grid_edge_vertical legal (x:=1) (y:=1+j.val)
        (by decide) (by omega) (grid_live_side (by decide)) (grid_live_side (by decide))
  · exact Prod.ext (marks 0 (by decide) (by decide)).2.2.1 (marks 1 (by decide) (by decide)).2.2.1
  · exact Prod.ext (marks 0 (by decide) (by decide)).2.2.2 (marks 1 (by decide) (by decide)).2.2.2

lemma right_fixed {h : ℕ} {f : ColorGrid h} (legal : gridRule f) (marks : gridMarks f) :
    fixedEnds h (rightTrack f) := by
  constructor
  · intro j
    have inside := j.isLt
    exact (grid_edge_horizontal legal (x:=3) (y:=1+j.val)
      (by decide) (by omega) (grid_live_side (by decide)) (grid_live_side (by decide))).symm
  · intro j
    have inside := j.isLt
    refine ⟨?_,?_⟩
    · exact grid_edge_vertical legal (x:=4) (y:=1+j.val)
        (by decide) (by omega) (grid_live_side (by decide)) (grid_live_side (by decide))
    · exact grid_edge_vertical legal (x:=3) (y:=1+j.val)
        (by decide) (by omega) (grid_live_side (by decide)) (grid_live_side (by decide))
  · exact Prod.ext (marks 4 (by decide) (by decide)).2.2.1 (marks 3 (by decide) (by decide)).2.2.1
  · exact Prod.ext (marks 4 (by decide) (by decide)).2.2.2 (marks 3 (by decide) (by decide)).2.2.2

def midGood (m : Color × Color) : Prop := m.1 ≠ 1 ∧ m.2 ≠ 0 ∧ m.1 ≠ m.2

instance (m : Color × Color) : Decidable (midGood m) :=
  inferInstanceAs (Decidable (m.1 ≠ 1 ∧ m.2 ≠ 0 ∧ m.1 ≠ m.2))

abbrev MidPair := {m : Color × Color // midGood m}

lemma midPair_card : Fintype.card MidPair = 3 := by decide +kernel

lemma mid_low {h : ℕ} {f : ColorGrid h} (legal : gridRule f) (marks : gridMarks f) :
    midGood (gridAt f 2 0,gridAt f 2 1) := by
  have low := (marks 1 (by decide) (by decide)).1
  have high := (marks 1 (by decide) (by decide)).2.2.1
  have live0 : gridLive h 2 0 := fun a => by omega
  have live1 : gridLive h 2 1 := fun a => by omega
  have e0 := grid_edge_horizontal legal (x:=1) (y:=0) (by decide) (by omega)
    (grid_live_side (by decide)) live0
  have e1 := grid_edge_horizontal legal (x:=1) (y:=1) (by decide) (by omega)
    (grid_live_side (by decide)) live1
  rw [low] at e0
  rw [high] at e1
  exact ⟨e0.symm,e1.symm,grid_edge_vertical legal (x:=2) (y:=0)
    (by decide) (by omega) live0 live1⟩

lemma mid_high {h : ℕ} {f : ColorGrid h} (legal : gridRule f) (marks : gridMarks f) :
    midGood (gridAt f 2 (1+h),gridAt f 2 (h+2)) := by
  have low := (marks 1 (by decide) (by decide)).2.2.2
  have high := (marks 1 (by decide) (by decide)).2.1
  have live0 : gridLive h 2 (1+h) := fun a => by omega
  have live1 : gridLive h 2 (h+2) := fun a => by omega
  have e0 := grid_edge_horizontal legal (x:=1) (y:=1+h) (by decide) (by omega)
    (grid_live_side (by decide)) live0
  have e1 := grid_edge_horizontal legal (x:=1) (y:=h+2) (by decide) le_rfl
    (grid_live_side (by decide)) live1
  rw [low] at e0
  rw [high] at e1
  have next : gridLive h 2 (1+h+1) := by
    rwa [show 1+h+1=h+2 by omega]
  have e2 := grid_edge_vertical legal (x:=2) (y:=1+h) (by decide) (by omega) live0 next
  rw [show 1+h+1=h+2 by omega] at e2
  exact ⟨e0.symm,e1.symm,e2⟩


namespace Grid
open Finset
abbrev Color := Fin 3
abbrev Rung := Color × Color

def rungProper (r : Rung) : Prop := r.1 ≠ r.2

def consecutive (r s : Rung) : Prop := r.1 ≠ s.1 ∧ r.2 ≠ s.2

def pathProper (h : ℕ) (shaft : ℕ → Rung) : Prop :=
  (∀ j ≤ h, rungProper (shaft j)) ∧ (∀ j < h, consecutive (shaft j) (shaft (j+1)))

structure Ends where
  leftBottom : Rung
  leftTop : Rung
  rightBottom : Rung
  rightTop : Rung

def bottom (H : ℕ → ℕ) (i : ℕ) : ℕ := 1 + ∑ j ∈ range i, (H j+1)
def top (H : ℕ → ℕ) (i : ℕ) : ℕ := bottom H i+H i

def X (i : Fin 4) : ℕ := if i.val < 2 then i.val else i.val+1

def Y (n : ℕ) (H : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j = 0 then 0 else if j = 2*n+1 then bottom H n else
    bottom H ((j-1)/2) + (if j % 2 = 0 then H ((j-1)/2) else 0)

def live (n : ℕ) (H : ℕ → ℕ) (x y : ℕ) : Prop :=
  ∀ i < n, ¬ (x = 2 ∧ bottom H i < y ∧ y < top H i)

def band (H : ℕ → ℕ) (i y : ℕ) : Prop :=
  bottom H i ≤ y ∧ y ≤ top H i

lemma bottom_zero (H : ℕ → ℕ) : bottom H 0 = 1 := by simp [bottom]
lemma bottom_succ (H : ℕ → ℕ) (i : ℕ) : bottom H (i+1) = top H i+1 := by
  simp only [bottom,top,sum_range_succ]
  omega

lemma bottom_pos (H : ℕ → ℕ) (i : ℕ) : 0 < bottom H i := by unfold bottom; omega

lemma bottom_mono (H : ℕ → ℕ) : Monotone (bottom H) :=
  monotone_nat_of_le_succ (fun i => by rw [bottom_succ]; unfold top; omega)

lemma band_short {H : ℕ → ℕ} {n i y : ℕ} (hi : i < n) (inBand : band H i y) :
    0 < y ∧ y < bottom H n := by
  have ceil := bottom_mono H (show i+1 ≤ n by omega)
  rw [bottom_succ] at ceil
  have pos := bottom_pos H i
  exact ⟨by have := inBand.1; omega, by have := inBand.2; omega⟩

lemma band_unique_of_order {H : ℕ → ℕ} {i j y : ℕ} (lt : i < j)
    (a : band H i y) (b : band H j y) : False := by
  have m := bottom_mono H (show i+1 ≤ j by omega)
  rw [bottom_succ] at m
  obtain ⟨_,a⟩ := a
  obtain ⟨b,_⟩ := b
  omega

lemma band_unique {H : ℕ → ℕ} {i j y : ℕ} (a : band H i y) (b : band H j y) : i = j := by
  rcases lt_trichotomy i j with lt | same | gt
  · exact (band_unique_of_order lt a b).elim
  · exact same
  · exact (band_unique_of_order gt b a).elim

lemma band_exists (H : ℕ → ℕ) {n y : ℕ} (lo : 0 < y) (hi : y < bottom H n) :
    ∃ i < n, band H i y := by
  induction n with
  | zero => rw [bottom_zero] at hi; omega
  | succ n ih =>
    by_cases lower : y < bottom H n
    · obtain ⟨i,hi,band⟩ := ih lower
      exact ⟨i,by omega,band⟩
    · rw [bottom_succ] at hi
      exact ⟨n,by omega,by unfold band; omega⟩

lemma bottom_band (H : ℕ → ℕ) (i : ℕ) : band H i (bottom H i) := by
  unfold band top; omega

lemma top_band (H : ℕ → ℕ) (i : ℕ) : band H i (top H i) := by
  unfold band top; omega

lemma Y_odd (n : ℕ) (H : ℕ → ℕ) {i : ℕ} (hi : i ≤ n) :
    Y n H (2*i+1) = bottom H i := by
  unfold Y
  rw [if_neg (by omega)]
  split_ifs with last even
  · congr 1; omega
  · omega
  · rw [show (2*i+1-1)/2 = i by omega,Nat.add_zero]

lemma Y_even (n : ℕ) (H : ℕ → ℕ) {i : ℕ} (hi : i+1 ≤ n) :
    Y n H (2*i+2) = top H i := by
  unfold Y top
  rw [if_neg (by omega),if_neg (by omega),if_pos (by omega),show (2*i+2-1)/2 = i by omega]

lemma Y_zero (n : ℕ) (H : ℕ → ℕ) : Y n H 0 = 0 := by simp [Y]

lemma marked_in_grid (n : ℕ) (H : ℕ → ℕ) {j : ℕ} (hj : j ≤ 2*n+1) :
    Y n H j ≤ bottom H n ∧ ∀ x, live n H x (Y n H j) := by
  have options : j=0 ∨ (∃ i ≤ n, j=2*i+1) ∨ ∃ i < n, j=2*i+2 := by
    let i := (j-1)/2
    have residue := Nat.mod_lt (j-1) (show 0<2 by decide)
    by_cases z : j=0
    · exact Or.inl z
    · have cases : j=2*i+1 ∨ j=2*i+2 := by dsimp [i]; omega
      rcases cases with h | h
      · exact Or.inr (Or.inl ⟨i,by omega,h⟩)
      · exact Or.inr (Or.inr ⟨i,by omega,h⟩)
  rcases options with rfl | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · rw [Y_zero]; refine ⟨by omega,?_⟩
    intro x k hk bad
    have positive := bottom_pos H k
    have below := bad.2.1
    omega
  · rw [Y_odd n H hi]
    refine ⟨bottom_mono H hi,?_⟩
    intro x k hk bad
    have eq := band_unique (bottom_band H i) ⟨le_of_lt bad.2.1,le_of_lt bad.2.2⟩
    subst k
    exact (lt_irrefl _) bad.2.1
  · rw [Y_even n H (by omega)]
    have reach := band_short hi (top_band H i)
    refine ⟨by omega,?_⟩
    intro x k hk bad
    have eq := band_unique (top_band H i) ⟨le_of_lt bad.2.1,le_of_lt bad.2.2⟩
    subst k
    exact (lt_irrefl _) bad.2.2

lemma strip_adjacent (n : ℕ) (H : ℕ → ℕ) {i : ℕ} (hi : i ≤ n) :
    Y n H (2*i) + 1 = Y n H (2*i+1) := by
  rw [Y_odd n H hi]
  cases i with
  | zero => simp [Y_zero,bottom_zero]
  | succ k =>
    rw [show 2*(k+1) = 2*k+2 by omega,Y_even n H hi,bottom_succ]

lemma live_in_band_iff {n : ℕ} {H : ℕ → ℕ} {i x y : ℕ} (hi : i < n)
    (inBand : band H i y) :
    live n H x y ↔ x ≠ 2 ∨ y = bottom H i ∨ y = top H i := by
  constructor
  · intro alive
    have never := alive i hi
    obtain ⟨low,high⟩ := inBand
    by_cases notTwo : x ≠ 2
    · exact Or.inl notTwo
    · right
      push_neg at notTwo
      by_contra! neither
      exact never ⟨notTwo,by omega,by omega⟩
  · intro added k hk bad
    have eq := band_unique inBand ⟨le_of_lt bad.2.1,le_of_lt bad.2.2⟩
    subst k
    rcases added with notTwo | rfl | rfl
    · exact notTwo bad.1
    · exact (lt_irrefl _) bad.2.1
    · exact (lt_irrefl _) bad.2.2

abbrev Marked := Fin 4 → ℕ → Color
abbrev Coloring := ℕ → ℕ → Color

def leftMark (C : Marked) (j : ℕ) : Rung := (C 0 j,C 1 j)
def rightMark (C : Marked) (j : ℕ) : Rung := (C 3 j,C 2 j)

def holeEnds (C : Marked) (i : ℕ) : Ends :=
  ⟨leftMark C (2*i+1), leftMark C (2*i+2), rightMark C (2*i+1), rightMark C (2*i+2)⟩

def markRow (C : Marked) (mid : ℕ → Color) (x j : ℕ) : Color :=
  match x with
  | 0 => C 0 j
  | 1 => C 1 j
  | 2 => mid j
  | 3 => C 2 j
  | _ => C 3 j

structure RowsGood (n : ℕ) (C : Marked) (mid : ℕ → Color) : Prop where
  rows : ∀ j ≤ 2*n+1, ∀ x < 4, markRow C mid x j ≠ markRow C mid (x+1) j
  joins : ∀ i ≤ n, ∀ x ≤ 4, markRow C mid x (2*i) ≠ markRow C mid x (2*i+1)

def stackProper (n : ℕ) (H : ℕ → ℕ) (f : Coloring) : Prop :=
  ∀ x ≤ 4, ∀ y ≤ bottom H n, live n H x y →
    (x < 4 → live n H (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < bottom H n → live n H x (y+1) → f x y ≠ f x (y+1))

structure Pieces (n : ℕ) (H : ℕ → ℕ) (C : Marked) where
  left : ℕ → ℕ → Rung
  right : ℕ → ℕ → Rung
  leftProper : ∀ i < n, pathProper (H i) (left i)
  rightProper : ∀ i < n, pathProper (H i) (right i)
  leftBottom : ∀ i < n, left i 0 = (holeEnds C i).leftBottom
  leftTop : ∀ i < n, left i (H i) = (holeEnds C i).leftTop
  rightBottom : ∀ i < n, right i 0 = (holeEnds C i).rightBottom
  rightTop : ∀ i < n, right i (H i) = (holeEnds C i).rightTop

noncomputable def holeAt (n : ℕ) (H : ℕ → ℕ) (y : ℕ) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if found : ∃ i < n, band H i y then Classical.choose found else 0

lemma holeAt_eq {n : ℕ} {H : ℕ → ℕ} {i y : ℕ} (hi : i < n) (hb : band H i y) :
    holeAt n H y = i := by
  classical
  have found : ∃ j < n, band H j y := ⟨i,hi,hb⟩
  unfold holeAt
  simp only [dif_pos found]
  exact band_unique (Classical.choose_spec found).2 hb

def paintRow (l r : Rung) (mid : Color) (x : ℕ) : Color :=
  match x with
  | 0 => l.1
  | 1 => l.2
  | 2 => mid
  | 3 => r.2
  | _ => r.1

def piecesMid (H : ℕ → ℕ) (mid : ℕ → Color) (i j : ℕ) : Color :=
  if j=0 then mid (2*i+1) else if j=H i then mid (2*i+2) else 0

noncomputable def filled {n : ℕ} {H : ℕ → ℕ} {C : Marked} (P : Pieces n H C)
    (mid : ℕ → Color) (x y : ℕ) : Color :=
  if y=0 then markRow C mid x 0
  else if y=bottom H n then markRow C mid x (2*n+1)
  else
    let i := holeAt n H y
    let j := y-bottom H i
    paintRow (P.left i j) (P.right i j) (piecesMid H mid i j) x

lemma filled_band {n : ℕ} {H : ℕ → ℕ} {C : Marked} (P : Pieces n H C)
    (mid : ℕ → Color) {i y : ℕ} (hi : i < n) (hb : band H i y) (x : ℕ) :
    filled P mid x y = paintRow (P.left i (y-bottom H i)) (P.right i (y-bottom H i))
      (piecesMid H mid i (y-bottom H i)) x := by
  have inside := band_short hi hb
  unfold filled
  rw [if_neg (by omega), if_neg (by omega), holeAt_eq hi hb]

lemma paint_marks (C : Marked) (mid : ℕ → Color) (j x : ℕ) :
    paintRow (leftMark C j) (rightMark C j) (mid j) x = markRow C mid x j := by
  rcases x with _ | _ | _ | _ | x <;> rfl

lemma filled_bottom {n : ℕ} {H : ℕ → ℕ} {C : Marked} (P : Pieces n H C)
    (mid : ℕ → Color) {i : ℕ} (hi : i < n) (x : ℕ) :
    filled P mid x (bottom H i) = markRow C mid x (2*i+1) := by
  rw [filled_band P mid hi (bottom_band H i), Nat.sub_self, P.leftBottom i hi, P.rightBottom i hi]
  simp only [piecesMid,ite_true,holeEnds]
  exact paint_marks C mid _ x

lemma filled_top {n : ℕ} {H : ℕ → ℕ} {C : Marked} (P : Pieces n H C)
    (mid : ℕ → Color) {i : ℕ} (hi : i < n) (height : 0 < H i) (x : ℕ) :
    filled P mid x (top H i) = markRow C mid x (2*i+2) := by
  rw [filled_band P mid hi (top_band H i),show top H i-bottom H i = H i by unfold top; omega,
    P.leftTop i hi,P.rightTop i hi]
  simp only [piecesMid,show H i ≠ 0 by omega,ite_false,ite_true,holeEnds]
  exact paint_marks C mid _ x

lemma filled_marks {n : ℕ} {H : ℕ → ℕ} {C : Marked} (P : Pieces n H C) (mid : ℕ → Color)
    (height : ∀ i < n, 2 ≤ H i) {j : ℕ} (hj : j ≤ 2*n+1) (x : ℕ) :
    filled P mid x (Y n H j) = markRow C mid x j := by
  have options : j=0 ∨ (∃ i ≤ n, j=2*i+1) ∨ ∃ i < n, j=2*i+2 := by
    let i := (j-1)/2
    have residue := Nat.mod_lt (j-1) (show 0<2 by decide)
    by_cases z : j=0
    · exact Or.inl z
    · have cases : j=2*i+1 ∨ j=2*i+2 := by dsimp [i]; omega
      rcases cases with h | h
      · exact Or.inr (Or.inl ⟨i,by omega,h⟩)
      · exact Or.inr (Or.inr ⟨i,by omega,h⟩)
  rcases options with rfl | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · simp [Y_zero,filled]
  · rw [Y_odd n H hi]
    rcases lt_or_eq_of_le hi with lt | rfl
    · exact filled_bottom P mid lt x
    · simp [filled,(bottom_pos H i).ne']
  · rw [Y_even n H (by omega)]
    have wide := height i hi
    exact filled_top P mid hi (by omega) x

lemma local_marks_proper {n : ℕ} {H : ℕ → ℕ} {C : Marked}
    {P : Pieces n H C} {mid : ℕ → Color} (rows : RowsGood n C mid)
    (size : ∀ i < n, 2 ≤ H i) {j x : ℕ} (hj : j ≤ 2*n+1) (hx : x < 4) :
    filled P mid x (Y n H j) ≠ filled P mid (x+1) (Y n H j) := by
  rw [filled_marks P mid size hj x, filled_marks P mid size hj (x+1)]
  exact rows.rows j hj x hx

lemma strip_proper_step {n : ℕ} {H : ℕ → ℕ} {C : Marked}
    {P : Pieces n H C} {mid : ℕ → Color} (rows : RowsGood n C mid)
    (size : ∀ i < n, 2 ≤ H i) {i x : ℕ} (hi : i ≤ n) (hx : x ≤ 4) :
    filled P mid x (Y n H (2*i)) ≠ filled P mid x (Y n H (2*i)+1) := by
  rw [strip_adjacent n H hi, filled_marks P mid size (by omega), filled_marks P mid size (by omega)]
  exact rows.joins i hi x hx

lemma filled_proper {n : ℕ} {H : ℕ → ℕ} {C : Marked} {P : Pieces n H C}
    {mid : ℕ → Color} (rows : RowsGood n C mid) (size : ∀ i < n, 2 ≤ H i) :
    stackProper n H (filled P mid) := by
  intro x hx y hy alive
  constructor
  · intro hx' neighbor
    by_cases y0 : y = 0
    · rw [y0,←Y_zero n H]
      exact local_marks_proper rows size (by omega) hx'
    by_cases yc : y = bottom H n
    · rw [yc,←Y_odd n H (i:=n) le_rfl]
      exact local_marks_proper rows size (by omega) hx'
    obtain ⟨i,hi,inBand⟩ := band_exists H (by omega) (show y < bottom H n by omega)
    by_cases yb : y = bottom H i
    · rw [yb,←Y_odd n H (show i ≤ n by omega)]
      exact local_marks_proper rows size (by omega) hx'
    by_cases yt : y = top H i
    · rw [yt,←Y_even n H (show i+1 ≤ n by omega)]
      exact local_marks_proper rows size (by omega) hx'
    have noCenter : x ≠ 2 := by
      rcases (live_in_band_iff hi inBand).mp alive with yes | b | t
      · exact yes
      · exact (yb b).elim
      · exact (yt t).elim
    have nextNoCenter : x+1 ≠ 2 := by
      rcases (live_in_band_iff hi inBand).mp neighbor with yes | b | t
      · exact yes
      · exact (yb b).elim
      · exact (yt t).elim
    have depth : y-bottom H i ≤ H i := by have high := inBand.2; unfold top at high; omega
    rw [filled_band P mid hi inBand, filled_band P mid hi inBand]
    have sides : x=0 ∨ x=3 := by omega
    rcases sides with rfl | rfl
    · exact (P.leftProper i hi).1 _ depth
    · exact ((P.rightProper i hi).1 _ depth).symm
  · intro hy' neighbor
    by_cases y0 : y=0
    · rw [y0,←Y_zero n H]
      exact strip_proper_step rows size (i:=0) (by omega) hx
    obtain ⟨i,hi,inBand⟩ := band_exists H (by omega) hy'
    by_cases yt : y = top H i
    · have even := Y_even n H (show i+1 ≤ n by omega)
      have geom : y = Y n H (2*(i+1)) := by
        rw [show 2*(i+1)=2*i+2 by omega,even,yt]
      rw [geom]
      exact strip_proper_step rows size (i:=i+1) (by omega) hx
    have head := inBand.1
    have tail := inBand.2
    have nextInBand : band H i (y+1) := ⟨by omega,by omega⟩
    have depth : y-bottom H i < H i := by unfold top at tail yt; omega
    have noCenter : x ≠ 2 := by
      intro equal
      have cur : y=bottom H i ∨ y=top H i :=
        ((live_in_band_iff hi inBand).mp alive).resolve_left (fun nope => nope equal)
      have succ : y+1=bottom H i ∨ y+1=top H i :=
        ((live_in_band_iff hi nextInBand).mp neighbor).resolve_left (fun nope => nope equal)
      have width := size i hi
      unfold top at cur succ
      omega
    rw [filled_band P mid hi inBand, filled_band P mid hi nextInBand,
      show y+1-bottom H i = y-bottom H i+1 by omega]
    have L := (P.leftProper i hi).2 _ depth
    have R := (P.rightProper i hi).2 _ depth
    interval_cases x
    · exact L.1
    · exact L.2
    · exact (noCenter rfl).elim
    · exact R.2
    · exact R.1

lemma read_piece {n : ℕ} {H : ℕ → ℕ} {C : Marked} (P : Pieces n H C)
    (mid : ℕ → Color) {i : ℕ} (hi : i < n) {j : ℕ} (hj : j ≤ H i) :
    (filled P mid 0 (bottom H i+j), filled P mid 1 (bottom H i+j)) = P.left i j ∧
    (filled P mid 4 (bottom H i+j), filled P mid 3 (bottom H i+j)) = P.right i j := by
  have inside : band H i (bottom H i+j) := by unfold band top; omega
  simp [filled_band P mid hi inside,paintRow]


end Grid
def constantHeight (h : ℕ) : ℕ → ℕ := fun _ => h

def prescribed : Grid.Marked :=
  fun i j => if j%2=0 then topMark (Grid.X i) else bottomMark (Grid.X i)

def centers (before after : MidPair) : ℕ → Color
  | 0 => before.val.1
  | 1 => before.val.2
  | 2 => after.val.1
  | _ => after.val.2

lemma prescribed_rows_good (before after : MidPair) :
    Grid.RowsGood 1 prescribed (centers before after) := by
  obtain ⟨lowAway,firstAway,lowPair⟩ := before.property
  obtain ⟨highAway,lastAway,highPair⟩ := after.property
  constructor
  · intro j hj x hx
    interval_cases j <;> interval_cases x <;>
      simp [Grid.markRow,prescribed,Grid.X,topMark,bottomMark,centers] <;>
      first | exact lowAway | exact lowAway.symm | exact firstAway | exact firstAway.symm |
        exact highAway | exact highAway.symm | exact lastAway | exact lastAway.symm
  · intro i hi x hx
    interval_cases i <;> interval_cases x <;>
      simp [Grid.markRow,prescribed,Grid.X,topMark,bottomMark,centers] <;>
      first | exact lowPair | exact highPair

lemma ofNat_fin_val {n : ℕ} [NeZero n] (i : Fin n) : Fin.ofNat n i.val = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

lemma pathOfNat {h : ℕ} {l : rungPath h} (good : fixedEnds h l) :
    Grid.pathProper h (fun j => l (Fin.ofNat (h+1) j)) := by
  constructor
  · intro j hj
    exact good.good _
  · intro j hj
    let i : Fin h := ⟨j,hj⟩
    have a : Fin.ofNat (h+1) j = i.castSucc := ofNat_fin_val i.castSucc
    have b : Fin.ofNat (h+1) (j+1) = i.succ := ofNat_fin_val i.succ
    change Grid.consecutive (l (Fin.ofNat (h+1) j)) (l (Fin.ofNat (h+1) (j+1)))
    rw [a,b]
    exact good.steps i

def piecesOf {h : ℕ} (l r : rungPath h) (vL : fixedEnds h l) (vR : fixedEnds h r) :
    Grid.Pieces 1 (constantHeight h) prescribed where
  left := fun _ j => l (Fin.ofNat (h+1) j)
  right := fun _ j => r (Fin.ofNat (h+1) j)
  leftProper := fun _ _ => pathOfNat vL
  rightProper := fun _ _ => pathOfNat vR
  leftBottom := by
    intro i hi
    have eq : i=0 := by omega
    subst i
    exact vL.beginAt
  leftTop := by
    intro i hi
    have eq : i=0 := by omega
    subst i
    change l (Fin.ofNat (h+1) h) = _
    have lastEq : Fin.ofNat (h+1) h = Fin.last h := ofNat_fin_val (Fin.last h)
    rw [lastEq]
    exact vL.endAt
  rightBottom := by
    intro i hi
    have eq : i=0 := by omega
    subst i
    exact vR.beginAt
  rightTop := by
    intro i hi
    have eq : i=0 := by omega
    subst i
    change r (Fin.ofNat (h+1) h) = _
    have lastEq : Fin.ofNat (h+1) h = Fin.last h := ofNat_fin_val (Fin.last h)
    rw [lastEq]
    exact vR.endAt

noncomputable def writeGrid {h : ℕ} (l r : rungPath h) (vL : fixedEnds h l) (vR : fixedEnds h r)
    (before after : MidPair) : ColorGrid h :=
  fun x y => Grid.filled (piecesOf l r vL vR) (centers before after) x.val y.val

lemma at_write {h : ℕ} {l r : rungPath h} {vL : fixedEnds h l} {vR : fixedEnds h r} {before after : MidPair}
    {x y : ℕ} (xh : x≤4) (yh : y≤h+2) :
    gridAt (writeGrid l r vL vR before after) x y =
      Grid.filled (piecesOf l r vL vR) (centers before after) x y := by
  unfold gridAt writeGrid
  have xl : x<5 := by omega
  have yl : y<h+3 := by omega
  simp only [Fin.val_ofNat,Nat.mod_eq_of_lt xl,Nat.mod_eq_of_lt yl]

lemma one_bottom {h : ℕ} : Grid.bottom (constantHeight h) 0 = 1 := Grid.bottom_zero _
lemma one_top {h : ℕ} : Grid.top (constantHeight h) 0 = 1+h := by simp [Grid.top,one_bottom,constantHeight]
lemma one_ceiling {h : ℕ} : Grid.bottom (constantHeight h) 1 = h+2 := by
  rw [show (1:ℕ)=0+1 by decide,Grid.bottom_succ,one_top]
  omega

lemma one_live {h x y : ℕ} : Grid.live 1 (constantHeight h) x y ↔ gridLive h x y := by
  constructor
  · intro good
    simpa only [one_bottom,one_top,gridLive] using good 0 (by decide)
  · intro good i hi
    have eq : i=0 := by omega
    subst i
    simpa only [one_bottom,one_top,gridLive] using good

lemma write_rules {h : ℕ} (height : 2≤h) {l r : rungPath h} {vL : fixedEnds h l} {vR : fixedEnds h r}
    (before after : MidPair) : gridRule (writeGrid l r vL vR before after) := by
  let P := piecesOf l r vL vR
  let mid := centers before after
  have proper : Grid.stackProper 1 (constantHeight h) (Grid.filled P mid) :=
    Grid.filled_proper (prescribed_rows_good before after) (fun _ _ => height)
  intro x hx y hy
  constructor
  · intro missing
    have excluded : x=2 ∧ 1<y ∧ y<1+h := by simpa only [gridLive,not_not] using missing
    obtain ⟨rfl,low,high⟩ := excluded
    have band : Grid.band (constantHeight h) 0 y := by
      unfold Grid.band
      rw [one_bottom,one_top]
      omega
    rw [at_write (by decide) hy,Grid.filled_band _ _ (i:=0) (by decide) band,one_bottom]
    have not0 : y-1≠0 := by omega
    have notH : y-1≠h := by omega
    simp [Grid.paintRow,Grid.piecesMid,not0,notH,constantHeight]
  · intro alive
    have point := proper x hx y (by rw [one_ceiling]; exact hy) (one_live.mpr alive)
    constructor
    · intro side next
      rw [at_write hx hy,at_write (by omega) hy]
      exact point.1 side (one_live.mpr next)
    · intro below next
      rw [at_write hx hy,at_write hx (by omega)]
      exact point.2 (by rw [one_ceiling]; exact below) (one_live.mpr next)

lemma write_marks {h : ℕ} (height : 2≤h) {l r : rungPath h} {vL : fixedEnds h l} {vR : fixedEnds h r}
    (before after : MidPair) : gridMarks (writeGrid l r vL vR before after) := by
  let P := piecesOf l r vL vR
  let mid := centers before after
  have rule (j x : ℕ) (hj : j≤3) (hx : x≤4) :
      gridAt (writeGrid l r vL vR before after) x (Grid.Y 1 (constantHeight h) j) =
        Grid.markRow prescribed mid x j := by
    have inside := (Grid.marked_in_grid 1 (constantHeight h) (j:=j) (by omega)).1
    rw [one_ceiling] at inside
    rw [at_write hx inside]
    exact Grid.filled_marks P mid (fun _ _ => height) (by omega) x
  have z0 := Grid.Y_zero 1 (constantHeight h)
  have z1 : Grid.Y 1 (constantHeight h) 1 = 1 := by
    rw [Grid.Y_odd 1 (constantHeight h) (i:=0) (by decide),one_bottom]
  have z2 : Grid.Y 1 (constantHeight h) 2 = 1+h := by
    rw [Grid.Y_even 1 (constantHeight h) (i:=0) (by decide),one_top]
  have z3 : Grid.Y 1 (constantHeight h) 3 = h+2 := by
    rw [Grid.Y_odd 1 (constantHeight h) (i:=1) (by decide),one_ceiling]
  intro x hx different
  have r0 := rule 0 x (by decide) hx
  have r1 := rule 1 x (by decide) hx
  have r2 := rule 2 x (by decide) hx
  have r3 := rule 3 x (by decide) hx
  rw [z0] at r0
  rw [z1] at r1
  rw [z2] at r2
  rw [z3] at r3
  interval_cases x <;> first
    | exact ⟨r0,r3,r1,r2⟩
    | exact (different rfl).elim

abbrev GoodGrid (h : ℕ) := {f : ColorGrid h // gridRule f ∧ gridMarks f}
abbrev EndTrack (h : ℕ) := {l : rungPath h // fixedEnds h l}
abbrev GridPayload (h : ℕ) := (EndTrack h × EndTrack h) × (MidPair × MidPair)

def readGrid {h : ℕ} (f : GoodGrid h) : GridPayload h :=
  (⟨⟨leftTrack f.val,left_fixed f.property.1 f.property.2⟩,
    ⟨rightTrack f.val,right_fixed f.property.1 f.property.2⟩⟩,
    ⟨⟨(gridAt f.val 2 0,gridAt f.val 2 1),mid_low f.property.1 f.property.2⟩,
    ⟨(gridAt f.val 2 (1+h),gridAt f.val 2 (h+2)),mid_high f.property.1 f.property.2⟩⟩)

noncomputable def writePayload {h : ℕ} (height : 2≤h) (data : GridPayload h) : GoodGrid h :=
  ⟨writeGrid data.1.1.val data.1.2.val data.1.1.property data.1.2.property data.2.1 data.2.2,
    write_rules height _ _,write_marks height _ _⟩

lemma written_tracks {h : ℕ} (l r : rungPath h) (vL : fixedEnds h l) (vR : fixedEnds h r)
    (before after : MidPair) :
    leftTrack (writeGrid l r vL vR before after) = l ∧
    rightTrack (writeGrid l r vL vR before after) = r := by
  have cells (j : Fin (h+1)) :=
    Grid.read_piece (piecesOf l r vL vR) (centers before after) (i:=0) (by decide)
      (j:=j.val) (by have := j.isLt; change j.val ≤ h; omega)
  rw [one_bottom] at cells
  have went (j : Fin (h+1)) (x : ℕ) (hx : x≤4) := at_write
    (l:=l) (r:=r) (vL:=vL) (vR:=vR) (before:=before) (after:=after)
    (x:=x) (y:=1+j.val) hx (by have := j.isLt; omega)
  constructor
  · funext j
    unfold leftTrack
    rw [went j 0 (by decide),went j 1 (by decide)]
    exact (cells j).1.trans (by change l (Fin.ofNat (h+1) j.val) = l j; rw [ofNat_fin_val])
  · funext j
    unfold rightTrack
    rw [went j 4 (by decide),went j 3 (by decide)]
    exact (cells j).2.trans (by change r (Fin.ofNat (h+1) j.val) = r j; rw [ofNat_fin_val])

lemma written_mids {h : ℕ} (height : 2≤h) (l r : rungPath h) (vL : fixedEnds h l)
    (vR : fixedEnds h r) (before after : MidPair) :
    let f := writeGrid l r vL vR before after
    (gridAt f 2 0,gridAt f 2 1) = before.val ∧
      (gridAt f 2 (1+h),gridAt f 2 (h+2)) = after.val := by
  dsimp
  have written (y : ℕ) (bound : y≤h+2) := at_write
    (l:=l) (r:=r) (vL:=vL) (vR:=vR) (before:=before) (after:=after)
    (x:=2) (y:=y) (by decide) bound
  rw [written 0 (by omega),written 1 (by omega),written (1+h) (by omega),written (h+2) le_rfl]
  have lo := Grid.filled_bottom (piecesOf l r vL vR) (centers before after) (i:=0) (by decide) 2
  have hi := Grid.filled_top (piecesOf l r vL vR) (centers before after) (i:=0)
    (by decide) (by change 0<h; omega) 2
  rw [one_bottom] at lo
  rw [one_top] at hi
  rw [lo,hi]
  simp [Grid.filled,Grid.markRow,one_ceiling,centers]

lemma read_written {h : ℕ} (height : 2≤h) (data : GridPayload h) :
    readGrid (writePayload height data) = data := by
  obtain ⟨⟨l,r⟩,before,after⟩ := data
  have ladders := written_tracks l.val r.val l.property r.property before after
  have middle := written_mids height l.val r.val l.property r.property before after
  exact Prod.ext (Prod.ext (Subtype.ext ladders.1) (Subtype.ext ladders.2))
    (Prod.ext (Subtype.ext middle.1) (Subtype.ext middle.2))

lemma write_read {h : ℕ} (height : 2≤h) (g : GoodGrid h) :
    writePayload height (readGrid g) = g := by
  apply Subtype.ext
  funext col row
  let f := g.val
  let x := col.val
  let y := row.val
  have xh : x≤4 := by dsimp [x]; have := col.isLt; omega
  have yh : y≤h+2 := by dsimp [y]; have := row.isLt; omega
  have value : gridAt f x y = f col row := by
    unfold gridAt
    rw [ofNat_fin_val col, ofNat_fin_val row]
  let data := readGrid g
  let P := piecesOf data.1.1.val data.1.2.val data.1.1.property data.1.2.property
  let mid := centers data.2.1 data.2.2
  change Grid.filled P mid x y = f col row
  rw [←value]
  by_cases zero : y=0
  · rw [zero]
    simp only [Grid.filled,ite_true]
    have m := g.property.2
    interval_cases x
    · exact (m 0 (by decide) (by decide)).1.symm
    · exact (m 1 (by decide) (by decide)).1.symm
    · rfl
    · exact (m 3 (by decide) (by decide)).1.symm
    · exact (m 4 (by decide) (by decide)).1.symm
  by_cases last : y=h+2
  · rw [last]
    simp only [Grid.filled,one_ceiling,show h+2 ≠ 0 by omega,ite_false,ite_true]
    have m := g.property.2
    interval_cases x
    · exact (m 0 (by decide) (by decide)).2.1.symm
    · exact (m 1 (by decide) (by decide)).2.1.symm
    · rfl
    · exact (m 3 (by decide) (by decide)).2.1.symm
    · exact (m 4 (by decide) (by decide)).2.1.symm
  have band : Grid.band (constantHeight h) 0 y := by unfold Grid.band; rw [one_bottom,one_top]; omega
  rw [Grid.filled_band P mid (i:=0) (by decide) band x,one_bottom]
  have depth : y-1<h+1 := by omega
  have lifted : (Fin.ofNat (h+1) (y-1)).val = y-1 := Nat.mod_eq_of_lt depth
  have place : 1+(y-1)=y := by omega
  have L : P.left 0 (y-1) = (gridAt f 0 y,gridAt f 1 y) := by
    change leftTrack f (Fin.ofNat (h+1) (y-1)) = _
    rw [leftTrack,lifted,place]
  have R : P.right 0 (y-1) = (gridAt f 4 y,gridAt f 3 y) := by
    change rightTrack f (Fin.ofNat (h+1) (y-1)) = _
    rw [rightTrack,lifted,place]
  rw [L,R]
  interval_cases x
  · rfl
  · rfl
  · by_cases lower : y=1
    · rw [lower]
      rfl
    · by_cases upper : y=1+h
      · rw [upper]
        have offset : 1+h-1=h := by omega
        rcases h with _ | h
        · omega
        · simp [Grid.paintRow,Grid.piecesMid,constantHeight,offset]
          rfl
      · have absent : ¬gridLive h 2 y := by
          intro yes
          exact yes ⟨rfl,by omega,by omega⟩
        have no0 : y-1≠0 := by omega
        have noH : y-1≠h := by omega
        have noEnd : y - 1 ≠ constantHeight h 0 := noH
        simp only [Grid.paintRow,Grid.piecesMid,if_neg no0,if_neg noEnd]
        exact ((g.property.1 2 (by decide) y yh).1 absent).symm
  · rfl
  · rfl

noncomputable def gridPiecesEquiv (h : ℕ) (height : 2≤h) : GoodGrid h ≃ GridPayload h where
  toFun := readGrid
  invFun := writePayload height
  left_inv := write_read height
  right_inv := read_written height


lemma step_opposite (a b : Color) (different : a≠b) : step a b + step b a = 0 := by
  fin_cases a <;> fin_cases b <;> first | contradiction | decide

lemma winding_cross_zero {h : ℕ} (f : GoodGrid h) {y : ℕ} (bound : y≤h+2)
    (alive : gridLive h 2 y) (sides : gridAt f.val 3 y = gridAt f.val 1 y) :
    ∑ x ∈ range 2, step (gridAt f.val (1+x) y) (gridAt f.val (2+x) y) = 0 := by
  have edge := grid_edge_horizontal f.property.1 (x:=1) (y:=y)
    (by decide) bound (grid_live_side (by decide)) alive
  rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add]
  change step (gridAt f.val 1 y) (gridAt f.val 2 y) +
    step (gridAt f.val 2 y) (gridAt f.val 3 y) = 0
  rw [sides]
  exact step_opposite _ _ edge

lemma track_inner_score {h : ℕ} (l : rungPath h) (valid : fixedEnds h l) :
    (∑ j : Fin h, step (l j.castSucc).2 (l j.succ).2) = readScore (decodeTrack l valid) + 1 := by
  have compare := follow_score (extendWord (decodeTrack l valid)) markedLow_proper h
  rw [readScore_eq,low_potential] at compare
  have lastRung : follow (extendWord (decodeTrack l valid)) markedLow h = markedHigh :=
    (congrFun (track_decode l valid) (Fin.last h)).trans valid.endAt
  rw [lastRung,high_potential,show (0:ℤ)-(-1)=1 by decide] at compare
  rw [←compare]
  unfold innerSum
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  have fits := track_decode l valid
  rw [←congrFun fits j.castSucc,←congrFun fits j.succ]
  rfl

lemma winding_by_words {n : ℕ} (f : GoodGrid (3*n)) :
    gridRise f.val = score (3*n) (decodeTrack (readGrid f).1.2.val (readGrid f).1.2.property) -
      score (3*n) (decodeTrack (readGrid f).1.1.val (readGrid f).1.1.property) := by
  have marks (x : ℕ) (bound : x≤4) (side : x≠2) := f.property.2 x bound side
  have lower : gridAt f.val 3 1 = gridAt f.val 1 1 :=
    (marks 3 (by decide) (by decide)).2.2.1.trans (marks 1 (by decide) (by decide)).2.2.1.symm
  have upper : gridAt f.val 3 (1+3*n) = gridAt f.val 1 (1+3*n) :=
    (marks 3 (by decide) (by decide)).2.2.2.trans (marks 1 (by decide) (by decide)).2.2.2.symm
  have lo := winding_cross_zero f (y:=1) (by omega) (fun dead => (Nat.lt_irrefl 1) dead.2.1) lower
  have hi := winding_cross_zero f (y:=1+3*n) (by omega)
    (fun dead => (Nat.lt_irrefl (1+3*n)) dead.2.2) upper
  unfold gridRise
  rw [sum_sub_distrib,lo,hi,sub_self,zero_add,sum_sub_distrib]
  rw [←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range]
  change (∑ j : Fin (3*n), step ((rightTrack f.val) j.castSucc).2 ((rightTrack f.val) j.succ).2) -
    (∑ j : Fin (3*n), step ((leftTrack f.val) j.castSucc).2 ((leftTrack f.val) j.succ).2) = _
  have R := track_inner_score (rightTrack f.val) (right_fixed f.property.1 f.property.2)
  have L := track_inner_score (leftTrack f.val) (left_fixed f.property.1 f.property.2)
  rw [R,L]
  change _ = readScore (decodeTrack (rightTrack f.val) _) - readScore (decodeTrack (leftTrack f.val) _)
  omega

abbrev SideWord (n : ℕ) := {w : Fin (3*n) → Fin 3 // acceptedWord n w}
abbrev TwoWords (n : ℕ) := SideWord n × SideWord n

noncomputable def gridWordEquiv (n : ℕ) (positive : 0<n) :
    GoodGrid (3*n) ≃ TwoWords n × (MidPair × MidPair) :=
  (gridPiecesEquiv (3*n) (by omega)).trans
    (Equiv.prodCongr (Equiv.prodCongr (ladderWordsEquiv n).symm (ladderWordsEquiv n).symm) (Equiv.refl _))

def wordCharge (n : ℕ) (w : SideWord n) : ZMod (2*n) := sideIndex n w.val

lemma grid_winding_mod (n : ℕ) (positive : 0<n) (f : GoodGrid (3*n)) (a : ℤ) :
    gridRise f.val % (6*((2*n:ℕ):ℤ)) = (6*a) % (6*((2*n:ℕ):ℤ)) ↔
      let w := (gridWordEquiv n positive f).1
      wordCharge n w.2 - wordCharge n w.1 = (a:ZMod (2*n)) := by
  let left := (gridWordEquiv n positive f).1.1
  let right := (gridWordEquiv n positive f).1.2
  have gridFormula := winding_by_words f
  change gridRise f.val = score (3*n) right.val - score (3*n) left.val at gridFormula
  have exactScore (w : SideWord n) : 6 * sideIndex n w.val = score (3*n) w.val - boundaryResidue n := by
    have valid := w.property
    unfold sideIndex acceptedWord at *
    omega
  have rise : gridRise f.val = 6*(sideIndex n right.val - sideIndex n left.val) := by
    rw [gridFormula,mul_sub,exactScore,exactScore]
    omega
  change _ ↔ (sideIndex n right.val : ZMod (2*n))-(sideIndex n left.val : ZMod (2*n)) = (a:ZMod (2*n))
  rw [rise,←Int.cast_sub,ZMod.intCast_eq_intCast_iff]
  change 6 * _ ≡ 6 * a [ZMOD 6 * ((2*n:ℕ):ℤ)] ↔ _ ≡ a [ZMOD ((2*n:ℕ):ℤ)]
  rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd,←mul_sub,mul_dvd_mul_iff_left (by decide : (6:ℤ)≠0)]

abbrev ChargedWord (n : ℕ) (c : ZMod (2*n)) :=
  {w : SideWord n // wordCharge n w = c}

abbrev WordDifference (n : ℕ) (c : ZMod (2*n)) :=
  {w : TwoWords n // wordCharge n w.2 - wordCharge n w.1 = c}

def fiberEquiv (n : ℕ) (c : ZMod (2*n)) :
    WordDifference n c ≃ Σ l : ZMod (2*n), ChargedWord n l × ChargedWord n (c+l) where
  toFun w := ⟨wordCharge n w.val.1, ⟨⟨w.val.1,rfl⟩,⟨w.val.2,sub_eq_iff_eq_add.mp w.property⟩⟩⟩
  invFun d := ⟨(d.2.1.val,d.2.2.val), by
    change wordCharge n d.2.2.val - wordCharge n d.2.1.val = c
    rw [d.2.1.property,d.2.2.property,add_sub_cancel_right]⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨i,l,r⟩
    obtain ⟨l,eq⟩ := l
    cases eq
    rfl

lemma charged_card (n : ℕ) (c : ZMod (2*n)) [Fintype (ChargedWord n c)] :
    (Fintype.card (ChargedWord n c):ℂ) = sideBank n c := by
  classical
  unfold sideBank
  let s := univ.filter (fun w : Fin (3*n) → Fin 3 =>
    acceptedWord n w ∧ (sideIndex n w : ZMod (2*n)) = c)
  have members (w : Fin (3*n) → Fin 3) :
      w ∈ s ↔ acceptedWord n w ∧ (sideIndex n w : ZMod (2*n)) = c := by simp [s]
  let e : ChargedWord n c ≃ ↥s := {
    toFun w := ⟨w.val.val,(members _).2 ⟨w.val.property,w.property⟩⟩
    invFun w := ⟨⟨w.val,((members _).1 w.property).1⟩,((members _).1 w.property).2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  change _ = (s.card:ℂ)
  exact congrArg (fun z : ℕ => (z:ℂ))
    ((Fintype.card_congr e).trans (Fintype.card_coe s))

lemma winding_card (n : ℕ) (positive : 0<n) [NeZero (2*n)] (a : ℤ)
    (s : Finset (ColorGrid (3*n)))
    (members : ∀ f, f∈s ↔ gridRule f ∧ gridMarks f ∧
      gridRise f % (6*((2*n:ℕ):ℤ)) = (6*a) % (6*((2*n:ℕ):ℤ))) :
      (s.card:ℂ) = 9 * correlation n (a:ZMod (2*n)) := by
  classical
  let Predicate := fun f : ColorGrid (3*n) =>
    gridRise f % (6*((2*n:ℕ):ℤ)) = (6*a) % (6*((2*n:ℕ):ℤ))
  let q := (a:ZMod (2*n))
  let initial : ↥s ≃ {f : GoodGrid (3*n) // Predicate f.val} := {
    toFun f := ⟨⟨f.val,((members _).1 f.property).1,((members _).1 f.property).2.1⟩,
      ((members _).1 f.property).2.2⟩
    invFun f := ⟨f.val.val,(members _).2 ⟨f.val.property.1,f.val.property.2,f.property⟩⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  let destination := WordDifference n q × (MidPair × MidPair)
  let regroup : {v : TwoWords n × (MidPair × MidPair) //
      wordCharge n v.1.2 - wordCharge n v.1.1 = q} ≃ destination := {
    toFun v := (⟨v.val.1,v.property⟩,v.val.2)
    invFun v := ⟨(v.1.val,v.2),v.1.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have equiv := initial.trans (((gridWordEquiv n positive).subtypeEquiv
    (fun f => grid_winding_mod n positive f a)).trans regroup)
  have cards : s.card = Fintype.card (WordDifference n q × (MidPair × MidPair)) :=
    (Fintype.card_coe s).symm.trans (Fintype.card_congr equiv)
  rw [cards]
  rw [Fintype.card_prod,Fintype.card_prod,midPair_card,Fintype.card_congr (fiberEquiv n q),
    Fintype.card_sigma]
  push_cast
  norm_num
  simp only [Fintype.card_prod,Nat.cast_mul,charged_card]
  unfold correlation cyclicConv
  have reindex : (∑ l : ZMod (2*n), sideBank n l * sideBank n (q+l)) =
      ∑ l : ZMod (2*n), sideBank n (q-l) * sideBank n (-l) := by
    apply Fintype.sum_equiv (Equiv.neg _)
    intro l
    simp [sub_neg_eq_add,mul_comm]
  rw [reindex]
  ring

lemma residue_fin {p : ℕ} [NeZero p] (t : Fin p) :
    ZMod.finEquiv p t = (t.val:ZMod p) := by
  cases p with
  | zero => exact (Fin.elim0 t)
  | succ p =>
    change t = (t.val:ZMod (p+1))
    exact (ZMod.natCast_zmod_val (n:=p+1) t).symm

end PEqualNP.Outside.L_lib_2646_aux.Single

namespace PEqualNP.Outside.L_lib_2646_aux.Single

lemma winding_only_zero (P : ℕ → Prop) : (∀ i < 1, P i) ↔ P 0 := by
  constructor
  · exact fun all => all 0 (by decide)
  · intro atZero i less
    have : i=0 := by omega
    subst i
    exact atZero

lemma winding_classical_ite {A : Type} (a b : ℕ) (x y : A) :
    @ite A (a=b) (Classical.propDecidable _) x y = (if a=b then x else y) :=
  congrArg (fun dec => @ite A (a=b) dec x y) (Subsingleton.elim _ _)

lemma winding_normalize_ite {A : Type} (q : Prop) (dec : Decidable q) (x y : A) :
    @ite A q dec x y = @ite A q (Classical.propDecidable q) x y :=
  congrArg (fun d => @ite A q d x y) (Subsingleton.elim _ _)

open Fin.NatCast in
lemma winding_column_one : ((1:ℕ):Fin 5) = (1:Fin 5) := by decide

noncomputable def windingPostedMass (h p Y : ℕ) (a : ℤ) : ℕ :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let live := fun (x y : Nat) => ∀ i < 1, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
  let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
  (Finset.univ.filter (fun f : Fin 5 → Fin (Y+1) → Fin 3 =>
    let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
    (∀ x ≤ 4, ∀ y ≤ Y,
      (¬ live x y → c x y = 0) ∧
      (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
        (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
    (∀ x ≤ 4, x ≠ 2 →
      let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
      let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
      c x 0 = u ∧ c x Y = b ∧ ∀ i < 1, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
    (∀ i < 1,
      let y := bottom i
      let rise :=
        (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
          step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
        (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
          step (c 1 (y+j)) (c 1 (y+j+1))))
      rise % (6*(p : Int)) = (6*a) % (6*(p : Int))))).card


lemma windingPostedMass_correct (n : ℕ) (positive : 0<n) [NeZero (2*n)] (j t : Fin (2*n)) :
    (windingPostedMass (3*n) (2*n) (1+1*(3*n+1)) ((n:ℤ)-j.val+t.val):ℂ) =
      windingKernel n ((j.val:ZMod (2*n))-(t.val:ZMod (2*n))) := by
  classical
  let a : ℤ := (n:ℤ)-j.val+t.val
  change (windingPostedMass _ _ _ a:ℂ) = _
  rw [show 1+1*(3*n+1) = 3*n+2 by omega]
  unfold windingPostedMass
  have target : (a:ZMod (2*n)) = (n:ZMod (2*n)) -
      ((j.val:ZMod (2*n))-(t.val:ZMod (2*n))) := by
    dsimp [a]
    push_cast
    ring
  rw [windingKernel,←target]
  apply winding_card n positive a
  intro f
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,winding_only_zero,Nat.zero_mul,Nat.add_zero,
    gridRule,gridMarks,gridLive,gridRise,topMark,bottomMark,step]
  simp (config := { singlePass := true }) only [winding_normalize_ite]
  rfl

end PEqualNP.Outside.L_lib_2646_aux.Single


namespace PEqualNP.Outside.L_lib_2646_aux

open Finset

variable {p : ℕ} [NeZero p]

abbrev Vector (p : ℕ) := ZMod p → ℝ

noncomputable def eraseZero (x : Vector p) : Vector p := fun i => if i=0 then 0 else x i

def balanced (x : Vector p) : Prop := (∑ i, x i) = 0 ∧ ‖x‖ = 1

noncomputable def rconv (g x : Vector p) : Vector p := fun i => ∑ j, g (i-j) * x j

noncomputable def peak (g : Vector p) : ℝ := (p:ℝ)*g 0-1

noncomputable def face (g : Vector p) : Vector p := fun i => ((p:ℝ)*g i-1)/peak g

noncomputable def delta : Vector p := fun i => if i=0 then 1 else 0

theorem sum_sub_translate (g : Vector p) (i : ZMod p) : (∑ j, g (i-j)) = ∑ j, g j := by
  apply Fintype.sum_equiv (Equiv.subLeft i)
  intro j
  rfl

theorem sum_const_real (v : ℝ) : (∑ _j : ZMod p, v) = (p:ℝ)*v := by
  simp [ZMod.card]

theorem sum_conv (g x : Vector p) :
    (∑ i, rconv g x i) = (∑ j, g j) * (∑ j, x j) := by
  unfold rconv
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul]
  congr 1
  apply Fintype.sum_equiv (Equiv.subRight j)
  intro i
  rfl

theorem response_row (g x : Vector p) (hx : ∑ j, x j = 0) (i : ZMod p) :
    rconv g x i = ∑ j, (g (i-j)-g i) * eraseZero x j := by
  classical
  have all : (∑ j, (g (i-j)-g i) * x j) = ∑ j, (g (i-j)-g i) * eraseZero x j := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases e : j=0 <;> simp [e,eraseZero]
  rw [← all]
  simp [rconv, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hx]

noncomputable def rowNorm (g : Vector p) (i : ZMod p) : ℝ := ∑ j, |g j - g i|

theorem row_zero (g : Vector p) (gsum : ∑ j,g j=1) (above : ∀ j,g j≤g 0) :
    rowNorm g 0 = peak g := by
  unfold rowNorm peak
  simp_rw [abs_of_nonpos (sub_nonpos.mpr (above _)), neg_sub, Finset.sum_sub_distrib]
  rw [sum_const_real,gsum]

theorem row_bound (g : Vector p) (gsum : ∑ j,g j=1) (strong : ∀ i, i≠0 →
    2/(p:ℝ)-g 0 < g i ∧ g i < g 0) (center : 1/(p:ℝ) < g 0) (i : ZMod p) (ne : i≠0) :
    rowNorm g i < peak g := by
  classical
  let u := g 0
  let lo := 2/(p:ℝ)-u
  have pp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have p0 : (p:ℝ) ≠ 0 := ne_of_gt pp
  have order : lo < u := by
    dsimp [lo,u]
    rw [show (2:ℝ)/(p:ℝ) = 2*(1/(p:ℝ)) by ring]
    linarith
  have hh : lo < g i ∧ g i < u := strong _ ne
  let a := (g i-lo)/(u-lo)
  have aPos : 0 < a := div_pos (sub_pos.mpr hh.1) (sub_pos.mpr order)
  have aLt : a < 1 := (div_lt_iff₀ (sub_pos.mpr order)).mpr (by linarith)
  have a1 : 0 ≤ a := aPos.le
  have b1 : 0 ≤ 1-a := by linarith
  have interp : g i = a*u+(1-a)*lo := by
    have back : a*(u-lo) = g i-lo := div_mul_cancel₀ _ (sub_ne_zero.mpr order.ne')
    linarith
  have within (j : ZMod p) : lo < g j ∧ g j ≤ u := by
    by_cases e : j=0
    · simpa [e,u] using order
    · exact ⟨(strong j e).1, (strong j e).2.le⟩
  have rowHi : (∑ j, |g j-u|) = peak g := row_zero g gsum (fun j => (within j).2)
  have rowLo : (∑ j, |g j-lo|) = peak g := by
    simp_rw [abs_of_nonneg (sub_nonneg.mpr (within _).1.le), Finset.sum_sub_distrib]
    rw [gsum,sum_const_real]
    unfold peak
    dsimp [lo,u]
    field_simp
    <;> ring
  have estimate (j : ZMod p) : |g j-g i| ≤ a*|g j-u|+(1-a)*|g j-lo| := by
    rw [show g j-g i = a*(g j-u)+(1-a)*(g j-lo) by rw [interp]; ring]
    calc
      _ ≤ |a*(g j-u)|+|(1-a)*(g j-lo)| := abs_add_le _ _
      _ = _ := by rw [abs_mul,abs_mul,abs_of_nonneg a1,abs_of_nonneg b1]
  have strict : |g i-g i| < a*|g i-u|+(1-a)*|g i-lo| := by
    rw [sub_self,abs_zero]
    exact add_pos_of_pos_of_nonneg (mul_pos aPos (abs_pos.mpr (sub_ne_zero.mpr hh.2.ne)))
      (mul_nonneg b1 (abs_nonneg _))
  unfold rowNorm
  calc
    _ < ∑ j, (a*|g j-u|+(1-a)*|g j-lo|) :=
      Finset.sum_lt_sum (fun j _ => estimate j) ⟨i,mem_univ _,strict⟩
    _ = peak g := by rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,rowHi,rowLo]; ring

theorem sup_of_support (x : Vector p) (r : ℝ) (r0 : 0 ≤ r)
    (known : ∀ i, i≠0 → |x i|≤r) (attains : ∃ i, i≠0 ∧ |x i|=r) :
    ‖eraseZero x‖ = r := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg r0).mpr
    intro i
    rw [Real.norm_eq_abs]
    by_cases e : i=0 <;> simp [eraseZero,e,r0,known]
  · obtain ⟨i,ni,eq⟩ := attains
    rw [← eq]
    simpa [eraseZero,ni,Real.norm_eq_abs] using norm_le_pi_norm (eraseZero x) i

theorem response_bound (g y : Vector p) (hy : (∑ j,y j)=0) (i : ZMod p) :
    |rconv g y i| ≤ rowNorm g i * ‖eraseZero y‖ := by
  rw [response_row g y hy]
  calc
    _ ≤ ∑ j, |(g (i-j)-g i)*eraseZero y j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (|g (i-j)-g i| * ‖eraseZero y‖) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (eraseZero y) j
    _ = _ := by
      rw [← Finset.sum_mul]
      congr 1
      exact sum_sub_translate (fun j => |g j-g i|) i

end PEqualNP.Outside.L_lib_2646_aux

namespace PEqualNP.Outside.L_lib_2646_aux

open Finset

variable {p : ℕ} [NeZero p]

theorem erase_neg (x : Vector p) : eraseZero (-x) = -eraseZero x := by
  funext i
  by_cases e : i=0 <;> simp [eraseZero,e]

theorem peak_pos (g : Vector p) (center : 1/(p:ℝ) < g 0) : 0 < peak g := by
  have pp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have h := (div_lt_iff₀ pp).mp center
  unfold peak
  linarith [mul_comm (p:ℝ) (g 0)]

theorem face_sum (g : Vector p) (gsum : ∑ j,g j=1) : ∑ j,face g j=0 := by
  unfold face
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, gsum, sum_const_real]
  simp

theorem face_origin (g : Vector p) (d : 0 < peak g) : face g 0 = 1 := by
  unfold face
  exact div_self d.ne'

theorem face_balanced (g : Vector p) (gsum : ∑ j,g j=1)
    (strong : ∀ i, i≠0 → 2/(p:ℝ)-g 0 ≤ g i ∧ g i ≤ g 0)
    (d : 0 < peak g) : balanced (face g) := by
  have pnon : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  refine ⟨face_sum g gsum,le_antisymm ?_ ?_⟩
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    by_cases e : i=0
    · simp [e,face_origin g d]
    · rw [Real.norm_eq_abs,abs_le]
      obtain ⟨low,high⟩ := strong i e
      unfold face
      refine ⟨(le_div_iff₀ d).mpr ?_,(div_le_iff₀ d).mpr ?_⟩
      · have low' := mul_le_mul_of_nonneg_left low pnon.le
        have two : (p:ℝ) * (2/(p:ℝ)) = 2 := by field_simp
        rw [mul_sub,two] at low'
        unfold peak
        linarith
      · have high' := mul_le_mul_of_nonneg_left high pnon.le
        unfold peak
        linarith
  · have hh := norm_le_pi_norm (face g) 0
    simpa [face_origin g d] using hh

theorem face_output (T : Vector p →ₗ[ℝ] Vector p) (g : Vector p)
    (unitMap : T (fun _ => 1) = fun _ => 1) (sourceMap : T g = delta) :
    T (face g) = fun j => ((p:ℝ)*delta j-1)/peak g := by
  have eq : face g = (peak g)⁻¹ • ((p:ℝ) • g - (fun _ => 1)) := by
    funext j
    simp only [face,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    rw [div_eq_mul_inv, mul_comm]
  rw [eq,map_smul,map_sub,map_smul,unitMap,sourceMap]
  funext i
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  rw [div_eq_mul_inv,mul_comm]

theorem pointwise_zero_sum {x y : Vector p} (hx : ∑ j,x j=0) (hy : ∑ j,y j=0)
    (same : ∀ j, j≠0 → x j = y j) : x = y := by
  classical
  funext i
  by_cases e : i=0
  · subst i
    have one := Finset.sum_erase_add univ x (Finset.mem_univ (0 : ZMod p))
    have two := Finset.sum_erase_add univ y (Finset.mem_univ (0 : ZMod p))
    have common : (∑ j ∈ (univ : Finset (ZMod p)).erase 0,x j) =
        ∑ j ∈ (univ : Finset (ZMod p)).erase 0,y j := by
      exact Finset.sum_congr rfl (fun j hj => same j (Finset.ne_of_mem_erase hj))
    rw [hx,common] at one
    rw [hy] at two
    linarith
  · exact same i e

theorem saturated_sum (weight value : Vector p) (r : ℝ)
    (nonneg : ∀ j, 0 ≤ weight j) (bound : ∀ j, value j ≤ r)
    (exactSum : (∑ j,weight j*value j) = r * (∑ j,weight j)) :
    ∀ j, 0 < weight j → value j = r := by
  intro i hi
  have le := bound i
  by_contra distinct
  have strict : (∑ j,weight j*value j) < ∑ j,weight j*r := by
    apply Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (bound j) (nonneg j))
    exact ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (lt_of_le_of_ne le distinct) hi⟩
  rw [exactSum,←Finset.sum_mul,mul_comm] at strict
  exact (lt_irrefl _ strict)

theorem retained_value (T : Vector p →ₗ[ℝ] Vector p) (g : Vector p)
    (j0 : ZMod p) (nonzero : j0≠0)
    (d : 0 < peak g) (unitMap : T (fun _ => 1) = fun _ => 1)
    (sourceMap : T g = delta) : ‖eraseZero (T (face g))‖ = 1/peak g := by
  rw [face_output T g unitMap sourceMap]
  apply sup_of_support _ _ (by positivity)
  · intro i ine
    rw [show delta i = 0 by simp [delta,ine]]
    simp [abs_div,abs_of_pos d]
  · refine ⟨j0,nonzero,?_⟩
    simp [delta, nonzero, abs_div,abs_of_pos d]

theorem classify_extrema (T : Vector p →ₗ[ℝ] Vector p) (g : Vector p)
    (j0 : ZMod p) (nonzero : j0≠0)
    (gsum : ∑ j,g j=1) (center : 1/(p:ℝ) < g 0)
    (strong : ∀ i, i≠0 → 2/(p:ℝ)-g 0 < g i ∧ g i < g 0)
    (sum_preserve : ∀ x, (∑ j,T x j) = ∑ j,x j)
    (unitMap : T (fun _ => 1) = fun _ => 1) (sourceMap : T g = delta)
    (inverse : ∀ x, rconv g (T x) = x) :
    0 < peak g ∧ balanced (face g) ∧ ‖eraseZero (T (face g))‖ = 1/peak g ∧
      ∀ x, balanced x → 1/peak g ≤ ‖eraseZero (T x)‖ ∧
        (‖eraseZero (T x)‖ = 1/peak g ↔ x = face g ∨ x = -face g) := by
  classical
  have d := peak_pos g center
  have vb := face_balanced g gsum (fun i h => ⟨(strong _ h).1.le,(strong _ h).2.le⟩) d
  have rv := retained_value T g j0 nonzero d unitMap sourceMap
  refine ⟨d,vb,rv,?_⟩
  have top (i : ZMod p) : g i ≤ g 0 := by
    by_cases h : i=0
    · rw [h]
    · exact (strong i h).2.le
  have zeroRank : rowNorm g 0 = peak g := row_zero g gsum top
  have rankBound (i : ZMod p) : rowNorm g i ≤ peak g := by
    by_cases h : i=0
    · rw [h,zeroRank]
    · exact (row_bound g gsum strong center i h).le
  have injective : Function.Injective T := by
    intro x y eq
    rw [← inverse x,← inverse y,eq]
  have prod : peak g * (1/peak g) = 1 := by field_simp
  have posPeak (x : Vector p) (bx : balanced x)
      (minimizing : ‖eraseZero (T x)‖ = 1/peak g) (sgn : x 0 = 1) :
      x = face g := by
    let y := T x
    let w : Vector p := fun j => g 0 - g (-j)
    have yy : ∑ j,y j=0 := (sum_preserve x).trans bx.1
    have sumW : (∑ j,w j) = peak g := by
      unfold w peak
      rw [Finset.sum_sub_distrib,sum_const_real]
      have ns : (∑ j,g (-j)) = ∑ j,g j := Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
      rw [ns,gsum]
    have row : x 0 = ∑ j,w j * (-(eraseZero y j)) := by
      rw [← inverse x, response_row g _ yy]
      apply Finset.sum_congr rfl
      intro j _
      simp only [zero_sub,w]
      ring
    have factors : (∑ j,w j * (-(eraseZero y j))) = (1/peak g)*(∑ j,w j) := by
      rw [←row,sgn,sumW,mul_comm,prod]
    have cap (j : ZMod p) : -(eraseZero y j) ≤ 1/peak g := by
      have hb := norm_le_pi_norm (eraseZero y) j
      exact (neg_le_abs _).trans (by simpa [y,Real.norm_eq_abs,minimizing] using hb)
    have yv : ∑ j,T (face g) j=0 := (sum_preserve _).trans vb.1
    apply injective
    apply pointwise_zero_sum yy yv
    intro j jn
    have positive : 0 < w j := sub_pos.mpr ((strong _ (by simpa using jn)).2)
    have ay := saturated_sum w (fun t => -(eraseZero y t)) (1/peak g)
      (fun t => sub_nonneg.mpr (top (-t))) cap factors j positive
    rw [face_output T g unitMap sourceMap]
    change y j = ((p:ℝ)*delta j-1)/peak g
    have vj : delta j = 0 := by simp [delta,jn]
    simp only [vj,mul_zero,zero_sub]
    have ej : eraseZero y j = y j := by simp [eraseZero,jn]
    rw [ej] at ay
    rw [neg_div]
    linarith
  intro x bx
  let r := ‖eraseZero (T x)‖
  have rnon : 0 ≤ r := norm_nonneg _
  have response (i : ZMod p) : |x i| ≤ rowNorm g i * r := by
    have cc := response_bound g (T x) ((sum_preserve x).trans bx.1) i
    rw [inverse x] at cc
    exact cc
  refine ⟨?_,?_⟩
  · by_contra fail
    have rt : r < 1/peak g := lt_of_not_ge fail
    have below (i : ZMod p) : ‖x i‖ < 1 := by
      rw [Real.norm_eq_abs]
      calc
        _ ≤ rowNorm g i * r := response i
        _ ≤ peak g * r := mul_le_mul_of_nonneg_right (rankBound i) rnon
        _ < peak g * (1/peak g) := mul_lt_mul_of_pos_left rt d
        _ = 1 := prod
    have lt : ‖x‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr below
    exact lt.ne bx.2
  · constructor
    · intro optimum
      have others (i : ZMod p) (off : i≠0) : ‖x i‖ < 1 := by
        rw [Real.norm_eq_abs]
        have rowlt := row_bound g gsum strong center i off
        change r = 1/peak g at optimum
        calc
          _ ≤ rowNorm g i * r := response i
          _ = rowNorm g i * (1/peak g) := by rw [optimum]
          _ < peak g * (1/peak g) := mul_lt_mul_of_pos_right rowlt (one_div_pos.mpr d)
          _ = 1 := prod
      have origin : ‖x 0‖ = 1 := by
        have le := (norm_le_pi_norm x 0).trans (le_of_eq bx.2)
        apply le_antisymm le
        by_contra fail
        have each (i : ZMod p) : ‖x i‖ < 1 := by
          by_cases e : i=0
          · rw [e]; exact lt_of_not_ge fail
          · exact others _ e
        exact lt_irrefl (1:ℝ) (bx.2 ▸ (pi_norm_lt_iff zero_lt_one).mpr each)
      rw [Real.norm_eq_abs,abs_eq (show (0:ℝ)≤1 by norm_num)] at origin
      rcases origin with plus | minus
      · exact Or.inl (posPeak x bx optimum plus)
      · have nb : balanced (-x) := by
          constructor
          · simp [Pi.neg_apply,Finset.sum_neg_distrib,bx.1]
          · simpa [norm_neg] using bx.2
        have eq := posPeak (-x) nb (by simpa [map_neg,erase_neg,norm_neg] using optimum)
          (by simp [minus])
        exact Or.inr (neg_eq_iff_eq_neg.mp eq)
    · rintro (rfl | rfl)
      · exact rv
      · simpa [map_neg,erase_neg,norm_neg] using rv

end PEqualNP.Outside.L_lib_2646_aux

namespace PEqualNP.Outside.L_lib_2646_aux.Spectrum

open Finset PEqualNP.Outside.L_lib_2646_aux.Single

variable {p : ℕ} [NeZero p]

abbrev CV (p : ℕ) := ZMod p → ℂ

lemma transform_pointwise (a b : CV p) (k : ZMod p) :
    ZMod.dft (a*b) k = (p:ℂ)⁻¹ * cyclicConv (ZMod.dft a) (ZMod.dft b) k := by
  have p0 : (p:ℂ)≠0 := by exact_mod_cast NeZero.ne p
  have identity : cyclicConv (ZMod.dft a) (ZMod.dft b) =
      fun j => (p:ℂ) * ZMod.dft (a*b) j := by
    apply ZMod.dft.injective
    funext j
    rw [transform_conv, ZMod.dft_const_mul]
    change (ZMod.dft (ZMod.dft a) j)*(ZMod.dft (ZMod.dft b) j) =
      (p:ℂ)*ZMod.dft (ZMod.dft (a*b)) j
    rw [ZMod.dft_dft,ZMod.dft_dft,ZMod.dft_dft]
    simp only [smul_eq_mul,Pi.mul_apply]
    ring
  rw [identity,←mul_assoc,inv_mul_cancel₀ p0,one_mul]

noncomputable def oneWeights (n : ℕ) [NeZero (2*n)] (k : ZMod (2*n)) : ℝ :=
  Complex.normSq (ZMod.dft (sideBank n) k)

lemma oneSpectrum (n : ℕ) [NeZero (2*n)] (k : ZMod (2*n)) :
    ZMod.dft (correlation n) k = (oneWeights n k : ℂ) := by
  unfold correlation oneWeights
  rw [transform_conv,show ZMod.dft (fun j => sideBank n (-j)) k = ZMod.dft (sideBank n) (-k) by
    rw [ZMod.dft_comp_neg],side_reversal]
  exact Complex.mul_conj _

lemma oneWeights_nonneg (n : ℕ) [NeZero (2*n)] (k : ZMod (2*n)) : 0 ≤ oneWeights n k := by
  unfold oneWeights
  exact Complex.normSq_nonneg _

lemma oneWeights_pos (n : ℕ) (hn : 0<n) [NeZero (2*n)] (k : ZMod (2*n))
    (ok : ¬ (n%2=0 ∧ k=(n:ZMod (2*n)))) : 0 < oneWeights n k := by
  unfold oneWeights
  exact lt_of_le_of_ne (Complex.normSq_nonneg _) (fun e =>
    ok ((side_full_spectrum n hn k).mp (Complex.normSq_eq_zero.mp e.symm)))

lemma two_support (n : ℕ) (hn : 0<n) [NeZero (2*n)] (k : ZMod (2*n)) :
    ∃ j, 0 < oneWeights n (k-j) ∧ 0 < oneWeights n j := by
  classical
  by_cases odd : n%2=0
  · let bad : Finset (ZMod (2*n)) := {(n:ZMod (2*n)),k-(n:ZMod (2*n))}
    have some : ∃ j : ZMod (2*n), j ∉ bad := by
      by_contra h
      have whole : (univ : Finset (ZMod (2*n))) ⊆ bad := by
        intro j _
        exact not_not.mp (fun nj => h ⟨j,nj⟩)
      have size := Finset.card_le_card whole
      rw [Finset.card_univ,ZMod.card] at size
      have small : bad.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      omega
    obtain ⟨j,hj⟩ := some
    have a : j ≠ (n:ZMod (2*n)) := fun e => hj (by simp [bad,e])
    have b : k-j ≠ (n:ZMod (2*n)) := by
      intro eq
      have e : j = k-(n:ZMod (2*n)) := by
        rw [←eq]
        abel
      exact hj (by simp [bad,e])
    exact ⟨j,oneWeights_pos n hn _ (fun h => b h.2),oneWeights_pos n hn _ (fun h => a h.2)⟩
  · exact ⟨0,oneWeights_pos n hn _ (fun h => odd h.1),oneWeights_pos n hn _ (fun h => odd h.1)⟩

noncomputable def combine (A B : ZMod p → ℝ) (k : ZMod p) : ℝ :=
  (p:ℝ)⁻¹ * ∑ j, A (k-j)*B j

lemma combine_transform (a b : CV p) (A B : ZMod p → ℝ)
    (ha : ∀ j, ZMod.dft a j = (A j:ℂ)) (hb : ∀ j, ZMod.dft b j = (B j:ℂ))
    (k : ZMod p) : ZMod.dft (a*b) k = (combine A B k:ℂ) := by
  rw [transform_pointwise]
  unfold cyclicConv combine
  push_cast
  simp only [ha,hb]

lemma combine_positive (A B : ZMod p → ℝ) (k : ZMod p)
    (ha : ∀ j, 0 ≤ A j) (hb : ∀ j, 0 ≤ B j) (sample : ∃ j, 0<A (k-j) ∧ 0<B j) :
    0 < combine A B k := by
  have pp : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
  unfold combine
  apply mul_pos (inv_pos.mpr pp)
  have q : (∑ j : ZMod p, (0:ℝ)) < ∑ j : ZMod p, A (k-j)*B j := by
    refine Finset.sum_lt_sum (fun j _ => mul_nonneg (ha _) (hb _)) ?_
    obtain ⟨j,j1,j2⟩ := sample
    exact ⟨j,Finset.mem_univ _,mul_pos j1 j2⟩
  simpa using q

lemma power_spectrum (n : ℕ) (hn : 0<n) [NeZero (2*n)] (m : ℕ) (hm : 2≤m) :
    ∃ W : ZMod (2*n) → ℝ, (∀ j, 0 < W j) ∧
      ∀ j, ZMod.dft (fun k => (correlation n k)^m) j = (W j:ℂ) := by
  have go : ∀ t : ℕ, ∃ W : ZMod (2*n) → ℝ, (∀ j, 0<W j) ∧
      ∀ j, ZMod.dft (fun k => (correlation n k)^(2+t)) j = (W j:ℂ) := by
    intro t
    induction t with
    | zero =>
      refine ⟨combine (oneWeights n) (oneWeights n), ?_,?_⟩
      · intro j
        exact combine_positive _ _ _ (oneWeights_nonneg n) (oneWeights_nonneg n) (two_support n hn j)
      · intro j
        have eq : (fun k => (correlation n k)^(2+0)) = correlation n * correlation n := by
          funext k
          simp [pow_two]
        rw [eq]
        exact combine_transform _ _ _ _ (oneSpectrum n) (oneSpectrum n) j
    | succ t ih =>
      obtain ⟨A,apos,eq⟩ := ih
      refine ⟨combine A (oneWeights n),?_,?_⟩
      · intro k
        refine combine_positive _ _ k (fun j => (apos j).le) (oneWeights_nonneg n) ?_
        obtain ⟨j,_,bj⟩ := two_support n hn k
        exact ⟨j,apos _,bj⟩
      · intro k
        have split : (fun j => (correlation n j)^(2+(t+1))) =
            (fun j => (correlation n j)^(2+t)) * correlation n := by
          funext s
          rw [show 2+(t+1)=2+t+1 by omega,pow_succ]
          rfl
        rw [split]
        exact combine_transform _ _ _ _ eq (oneSpectrum n) k
  obtain ⟨W,hW,transform⟩ := go (m-2)
  rw [show 2+(m-2)=m by omega] at transform
  exact ⟨W,hW,transform⟩

end PEqualNP.Outside.L_lib_2646_aux.Spectrum

namespace PEqualNP.Outside.L_lib_2646_aux.Spectrum

open Finset PEqualNP.Outside.L_lib_2646_aux.Single PEqualNP.Outside.L_lib_2646_aux

variable {p : ℕ} [NeZero p]

noncomputable def lift (x : Vector p) : CV p := fun i => (x i:ℂ)

noncomputable def cdelta : CV p := fun i => if i=0 then 1 else 0

lemma delta_transform : ZMod.dft (cdelta : CV p) = fun _ => 1 := by
  funext k
  rw [ZMod.dft_apply]
  simp only [cdelta,smul_eq_mul,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,zero_mul,neg_zero,AddChar.map_zero_eq_one]

lemma lift_conv (f x : Vector p) : lift (rconv f x) = cyclicConv (lift f) (lift x) := by
  funext k
  simp [lift,rconv,cyclicConv]

lemma lift_inj : Function.Injective (lift (p:=p)) := by
  intro f x eq
  funext k
  exact Complex.ofReal_injective (congrFun eq k)

lemma conv_comm_c (a b : CV p) : cyclicConv a b = cyclicConv b a := by
  apply ZMod.dft.injective
  funext k
  rw [transform_conv,transform_conv,mul_comm]

lemma conv_assoc_c (a b c : CV p) :
    cyclicConv (cyclicConv a b) c = cyclicConv a (cyclicConv b c) := by
  apply ZMod.dft.injective
  funext k
  simp only [transform_conv,mul_assoc]

lemma conv_comm_r (a b : Vector p) : rconv a b = rconv b a := by
  apply lift_inj
  rw [lift_conv,lift_conv,conv_comm_c]

lemma conv_assoc_r (a b c : Vector p) : rconv (rconv a b) c = rconv a (rconv b c) := by
  apply lift_inj
  simp only [lift_conv,conv_assoc_c]

lemma delta_identity (f : Vector p) : rconv delta f = f := by
  classical
  funext k
  unfold rconv
  rw [Finset.sum_eq_single k]
  · simp [delta]
  · intro b _ ne
    simp [delta,sub_eq_zero,ne.symm]
  · simp

lemma sum_delta : ∑ j : ZMod p, delta j = (1:ℝ) := by
  classical
  simp [delta]

noncomputable def convolver (f : Vector p) : Vector p →ₗ[ℝ] Vector p where
  toFun x := rconv f x
  map_add' a b := by
    funext k
    simp [rconv,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    funext k
    simp only [rconv,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)

lemma convolver_unit (f : Vector p) (sum : ∑ j,f j=1) :
    convolver f (fun _ => 1) = fun _ => 1 := by
  funext j
  change (∑ k, f (j-k)*1)=1
  simp only [mul_one]
  exact (sum_sub_translate f j).trans sum

noncomputable def inverseColumn (W : Vector p) : Vector p :=
  fun i => ((ZMod.dft : CV p ≃ₗ[ℂ] CV p).symm (lift (fun k => (W k)⁻¹)) i).re

lemma inverse_column_eq (f W : Vector p) (pos : ∀ j, 0<W j)
    (formula : ∀ j, ZMod.dft (lift f) j = (W j:ℂ)) :
    convolver f (inverseColumn W) = delta := by
  let G := (ZMod.dft : CV p ≃ₗ[ℂ] CV p).symm (lift (fun k => (W k)⁻¹))
  have back (j : ZMod p) : ZMod.dft G j = ((W j:ℂ))⁻¹ := by
    unfold G
    rw [LinearEquiv.apply_symm_apply]
    simp [lift]
  have complex : cyclicConv (lift f) G = cdelta := by
    apply ZMod.dft.injective
    funext j
    rw [transform_conv,formula,back,delta_transform]
    have w0 : (W j:ℂ) ≠ 0 := by exact_mod_cast (pos j).ne'
    exact mul_inv_cancel₀ w0
  funext i
  have atI := congrArg Complex.re (congrFun complex i)
  change (∑ j, f (i-j) * (G j).re) = delta i
  unfold cyclicConv at atI
  simp only [Complex.re_sum,Complex.mul_re,lift,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at atI
  rw [atI]
  by_cases e : i=0 <;> simp [delta,cdelta,e]

lemma inverse_row (f W : Vector p) (pos : ∀ j, 0<W j)
    (formula : ∀ j, ZMod.dft (lift f) j = (W j:ℂ)) (x : Vector p) :
    rconv (inverseColumn W) (convolver f x) = x := by
  change rconv (inverseColumn W) (rconv f x) = x
  rw [←conv_assoc_r,conv_comm_r (inverseColumn W) f]
  have same := inverse_column_eq f W pos formula
  change rconv f (inverseColumn W) = delta at same
  rw [same,delta_identity]

lemma inverse_sum (f W : Vector p) (pos : ∀ j, 0<W j)
    (formula : ∀ j, ZMod.dft (lift f) j = (W j:ℂ)) (normalized : ∑ j,f j=1) :
    ∑ j,inverseColumn W j=1 := by
  have hh := congrArg (fun x : Vector p => ∑ j,x j) (inverse_column_eq f W pos formula)
  change (∑ j,rconv f (inverseColumn W) j) = ∑ j,delta j at hh
  rw [sum_conv,normalized,one_mul,sum_delta] at hh
  exact hh

lemma normalized_weight (f W : Vector p) (formula : ∀ j, ZMod.dft (lift f) j = (W j:ℂ))
    (normalized : ∑ j,f j=1) : W 0 = 1 := by
  have hh := formula 0
  rw [ZMod.dft_apply] at hh
  simp only [mul_zero,neg_zero,AddChar.map_zero_eq_one,one_smul,lift,←Complex.ofReal_sum,
    normalized] at hh
  exact Complex.ofReal_injective hh.symm

lemma inverse_formula (W : Vector p) (i : ZMod p) :
    inverseColumn W i = (p:ℝ)⁻¹ * ∑ j, (W j)⁻¹*(ZMod.stdAddChar (j*i)).re := by
  unfold inverseColumn
  rw [ZMod.invDFT_apply]
  simp only [smul_eq_mul,lift]
  have e : (p:ℂ)⁻¹=Complex.ofReal ((p:ℝ)⁻¹) := by push_cast; rfl
  let z : ℂ := ∑ j, ZMod.stdAddChar (j*i) * Complex.ofReal ((W j)⁻¹)
  change (((p:ℂ)⁻¹) * z).re = _
  calc
    _ = (Complex.ofReal ((p:ℝ)⁻¹)*z).re := congrArg (fun a : ℂ => (a*z).re) e
    _ = (p:ℝ)⁻¹*z.re := by simp [Complex.mul_re]
    _ = _ := by
      unfold z
      rw [Complex.re_sum]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => by rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm])

lemma char_re_bounds (i : ZMod p) : -1 ≤ (ZMod.stdAddChar i).re ∧ (ZMod.stdAddChar i).re ≤ 1 := by
  apply abs_le.mp
  calc
    _ ≤ ‖(ZMod.stdAddChar i : ℂ)‖ := Complex.abs_re_le_norm _
    _ = 1 := by rw [ZMod.stdAddChar_apply,Circle.norm_coe]

lemma char_at_edge (i : ZMod p) (s : ℝ) (square : s*s=1)
    (matchRe : (ZMod.stdAddChar i).re = s) : ZMod.stdAddChar i = (s:ℂ) := by
  have h : Complex.normSq (ZMod.stdAddChar i) = 1 := by
    rw [Complex.normSq_eq_norm_sq,ZMod.stdAddChar_apply,Circle.norm_coe,one_pow]
  rw [Complex.normSq_apply,matchRe,square] at h
  have zero : (ZMod.stdAddChar i).im = 0 := by nlinarith [sq_nonneg ((ZMod.stdAddChar i).im)]
  exact Complex.ext (by simpa using matchRe) (by simpa using zero)

lemma char_strict_high (i : ZMod p) (ne : i≠0) : (ZMod.stdAddChar i).re < 1 := by
  apply lt_of_le_of_ne (char_re_bounds i).2
  intro e
  have z : ZMod.stdAddChar i = (1:ℂ) := by
    simpa using char_at_edge i 1 (by norm_num) e
  apply ne
  apply ZMod.injective_stdAddChar
  simpa using z

lemma char_low_witness (big : 2<p) (i : ZMod p) :
    ∃ j : ZMod p, j≠0 ∧ -1 < (ZMod.stdAddChar (j*i)).re := by
  have one : (1:ZMod p)≠0 := by
    intro eq
    have := congrArg ZMod.val eq
    change (1:ZMod p).val = (0:ZMod p).val at this
    rw [←Nat.cast_one,ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at this
    omega
  by_cases h : -1 < (ZMod.stdAddChar i).re
  · exact ⟨1,one,by simpa using h⟩
  · have e : (ZMod.stdAddChar i).re = -1 := le_antisymm (le_of_not_gt h) (char_re_bounds i).1
    have z : ZMod.stdAddChar i = (-1:ℂ) := by
      simpa using char_at_edge i (-1) (by norm_num) e
    have neqTwo : (2:ZMod p)≠0 := by
      intro eq
      have := congrArg ZMod.val eq
      change (2:ZMod p).val = (0:ZMod p).val at this
      rw [←Nat.cast_two,ZMod.val_natCast_of_lt big,ZMod.val_zero] at this
      omega
    refine ⟨2,neqTwo,?_⟩
    rw [two_mul,AddChar.map_add_eq_mul,z]
    norm_num

lemma inverse_bounds (W : Vector p) (pos : ∀ j, 0<W j) (w0 : W 0=1) (big : 1<p) :
    1/(p:ℝ) < inverseColumn W 0 ∧
    (∀ i, i≠0 → 2/(p:ℝ)-inverseColumn W 0 ≤ inverseColumn W i ∧ inverseColumn W i < inverseColumn W 0) ∧
    (2<p → ∀ i, i≠0 → 2/(p:ℝ)-inverseColumn W 0 < inverseColumn W i ∧ inverseColumn W i < inverseColumn W 0) := by
  classical
  let S : Finset (ZMod p) := univ.erase 0
  let wt : Vector p := fun i => (W i)⁻¹
  let R := ∑ j ∈ S, wt j
  have pp : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
  have pi : 0 < (p:ℝ)⁻¹ := inv_pos.mpr pp
  have one : (1:ZMod p)≠0 := by
    intro eq
    have := congrArg ZMod.val eq
    change (1:ZMod p).val = (0:ZMod p).val at this
    rw [←Nat.cast_one,ZMod.val_natCast_of_lt big,ZMod.val_zero] at this
    omega
  have wp (j : ZMod p) : 0 < wt j := inv_pos.mpr (pos j)
  have positive : 0<R := by
    have rPos : (∑ j ∈ S, (0:ℝ)) < ∑ j ∈ S, wt j := by
      refine Finset.sum_lt_sum (fun j _ => (wp j).le) ⟨1,Finset.mem_erase.mpr ⟨one,mem_univ _⟩,wp _⟩
    simpa [R] using rPos
  have centered (i : ZMod p) :
      inverseColumn W i = (p:ℝ)⁻¹*(1+∑ j ∈ S, wt j*(ZMod.stdAddChar (j*i)).re) := by
    rw [inverse_formula]
    congr 1
    have split := Finset.sum_erase_add (univ : Finset (ZMod p))
      (fun j => wt j * (ZMod.stdAddChar (j*i)).re) (Finset.mem_univ (0 : ZMod p))
    change (∑ j, wt j*(ZMod.stdAddChar (j*i)).re) = _
    rw [←split]
    simp [wt,w0,S,add_comm]
  have origin : inverseColumn W 0 = (p:ℝ)⁻¹*(1+R) := by
    rw [centered]
    simp [R,mul_zero,AddChar.map_zero_eq_one]
  have high (i : ZMod p) (off : i≠0) : inverseColumn W i < inverseColumn W 0 := by
    rw [centered,origin]
    apply mul_lt_mul_of_pos_left _ pi
    simp only [add_lt_add_iff_left]
    apply Finset.sum_lt_sum (fun j _ => by
      exact (mul_le_mul_of_nonneg_left (char_re_bounds (j*i)).2 (wp j).le).trans_eq (mul_one _))
    refine ⟨1,Finset.mem_erase.mpr ⟨one,mem_univ _⟩,?_⟩
    simpa only [one_mul,mul_one] using mul_lt_mul_of_pos_left (char_strict_high i off) (wp 1)
  have low (i : ZMod p) :
      -(∑ j ∈ S, wt j) ≤ ∑ j ∈ S, wt j*(ZMod.stdAddChar (j*i)).re := by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro j _
    simpa only [mul_neg,mul_one] using mul_le_mul_of_nonneg_left (char_re_bounds (j*i)).1 (wp j).le
  refine ⟨?_,?_,?_⟩
  · rw [origin,one_div]
    exact (mul_one (p:ℝ)⁻¹).symm.trans_lt (mul_lt_mul_of_pos_left (by linarith) pi)
  · intro i off
    refine ⟨?_,high i off⟩
    rw [centered i,origin,show (2:ℝ)/(p:ℝ) = 2*(p:ℝ)⁻¹ by ring]
    have hh := mul_le_mul_of_nonneg_left (low i) pi.le
    change (p:ℝ)⁻¹ * (-R) ≤ _ at hh
    linarith
  · intro huge i off
    refine ⟨?_,high i off⟩
    have lo : -(∑ j ∈ S, wt j) < ∑ j ∈ S, wt j*(ZMod.stdAddChar (j*i)).re := by
      rw [←Finset.sum_neg_distrib]
      apply Finset.sum_lt_sum (fun j _ => by
        simpa only [mul_neg,mul_one] using mul_le_mul_of_nonneg_left (char_re_bounds (j*i)).1 (wp j).le)
      obtain ⟨j,jne,better⟩ := char_low_witness huge i
      refine ⟨j,Finset.mem_erase.mpr ⟨jne,mem_univ _⟩,?_⟩
      simpa only [mul_neg,mul_one] using mul_lt_mul_of_pos_left better (wp j)
    rw [centered i,origin,show (2:ℝ)/(p:ℝ) = 2*(p:ℝ)⁻¹ by ring]
    have hh := mul_lt_mul_of_pos_left lo pi
    change (p:ℝ)⁻¹ * (-R) < _ at hh
    linarith

end PEqualNP.Outside.L_lib_2646_aux.Spectrum

namespace PEqualNP.Outside.L_lib_2646_aux.Spectrum

open Finset PEqualNP.Outside.L_lib_2646_aux

theorem two_values : ∀ i : ZMod 2, i=0 ∨ i=1 := by decide +kernel

theorem two_sum (f : Vector 2) : (∑ i, f i) = f 0 + f 1 := by
  have all : (univ : Finset (ZMod 2)) = {0,1} := by decide +kernel
  rw [all,Finset.sum_insert (by decide),Finset.sum_singleton]

theorem classify_two (T : Vector 2 →ₗ[ℝ] Vector 2) (g : Vector 2)
    (gsum : ∑ j,g j=1) (center : 1/(2:ℝ) < g 0)
    (weak : ∀ i, i≠0 → 2/(2:ℝ)-g 0 ≤ g i ∧ g i ≤ g 0)
    (unitMap : T (fun _ => 1) = fun _ => 1) (sourceMap : T g = delta) :
    0 < peak g ∧ balanced (face g) ∧ ‖eraseZero (T (face g))‖ = 1/peak g ∧
      ∀ x, balanced x → 1/peak g ≤ ‖eraseZero (T x)‖ ∧
        (‖eraseZero (T x)‖ = 1/peak g ↔ x = face g ∨ x = -face g) := by
  have center' : 1/((2:ℕ):ℝ) < g 0 := by norm_num at center ⊢; exact center
  have d := peak_pos g center'
  have vb := face_balanced g gsum weak d
  have rv := retained_value T g 1 (by decide) d unitMap sourceMap
  refine ⟨d,vb,rv,?_⟩
  intro x bx
  have xsum := bx.1
  have vsum := vb.1
  rw [two_sum] at xsum vsum
  have vx : face g 0=1 := face_origin g d
  have opp : x 1 = -x 0 := by linarith
  have n0 : ‖x‖≤|x 0| := by
    apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    intro i
    rcases two_values i with rfl | rfl
    · simp [Real.norm_eq_abs]
    · simp [Real.norm_eq_abs,opp]
  have abs1 : |x 0|=1 := le_antisymm
    (by simpa [Real.norm_eq_abs,bx.2] using norm_le_pi_norm x 0)
    (bx.2 ▸ n0)
  have form : x = face g ∨ x = -face g := by
    rw [abs_eq (show (0:ℝ)≤1 by norm_num)] at abs1
    rcases abs1 with plus | minus
    · left
      funext i
      rcases two_values i with rfl | rfl <;> linarith
    · right
      funext i
      rcases two_values i with rfl | rfl <;> simp only [Pi.neg_apply] <;> linarith
  have attained : ‖eraseZero (T x)‖ = 1/peak g := by
    rcases form with rfl | rfl
    · exact rv
    · simpa [map_neg,erase_neg,norm_neg] using rv
  exact ⟨attained.ge, ⟨fun _ => form,fun _ => attained⟩⟩

theorem solve_normalized {p : ℕ} [NeZero p] (pl : 1<p) (f W : Vector p)
    (normalized : ∑ j,f j=1) (pos : ∀ j, 0<W j)
    (formula : ∀ j, ZMod.dft (lift f) j = (W j:ℂ)) :
    ∃ g : Vector p, convolver f g = delta ∧
      (∀ g', convolver f g' = delta → g'=g) ∧
      0 < peak g ∧ balanced (face g) ∧ ‖eraseZero (convolver f (face g))‖ = 1/peak g ∧
      ∀ x, balanced x → 1/peak g ≤ ‖eraseZero (convolver f x)‖ ∧
        (‖eraseZero (convolver f x)‖ = 1/peak g ↔ x = face g ∨ x = -face g) := by
  let g := inverseColumn W
  let T := convolver f
  have sourceMap : T g=delta := inverse_column_eq f W pos formula
  have inv : ∀ x, rconv g (T x)=x := inverse_row f W pos formula
  have unique (g' : Vector p) (h : T g'=delta) : g'=g := by
    exact ((inv g').symm.trans (congrArg (rconv g) (h.trans sourceMap.symm))).trans (inv g)
  refine ⟨g,sourceMap,unique,?_⟩
  have gsum := inverse_sum f W pos formula normalized
  have sums (x : Vector p) : (∑ j,T x j) = ∑ j,x j := by
    change (∑ j,rconv f x j) = _
    rw [sum_conv,normalized,one_mul]
  have unitMap := convolver_unit f normalized
  obtain ⟨center,weak,strong⟩ := inverse_bounds W pos (normalized_weight f W formula normalized) pl
  by_cases small : p=2
  · subst p
    exact classify_two T g gsum center (fun i h => ⟨(weak i h).1,(weak i h).2.le⟩) unitMap sourceMap
  · have big : 2<p := by omega
    have one : (1:ZMod p)≠0 := by
      intro e
      have := congrArg ZMod.val e
      rw [←Nat.cast_one,ZMod.val_natCast_of_lt pl,ZMod.val_zero] at this
      omega
    exact classify_extrema T g 1 one gsum center (strong big) sums unitMap sourceMap inv

end PEqualNP.Outside.L_lib_2646_aux.Spectrum


namespace PEqualNP.Outside.L_lib_2646_aux.StackGeometry

open Finset

def canonical {p : ℕ} (positive : 0 < p) (x : ℤ) : Fin p :=
  ⟨(x % (p:ℤ)).toNat, by
    have bound := Int.emod_lt_of_pos x (by exact_mod_cast positive : (0:ℤ) < (p:ℤ))
    omega⟩

lemma canonical_val {p : ℕ} (positive : 0 < p) (x : ℤ) :
    ((canonical positive x).val:ℤ) = x % (p:ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

def arc {p : ℕ} (positive : 0 < p) (origin : ℤ) (len : ℕ) : Finset (Fin p) :=
  (range len).image (fun j : ℕ => canonical positive (origin+(j:ℤ)))

lemma arc_card {p : ℕ} (positive : 0 < p) (origin : ℤ) (len : ℕ) :
    (arc positive origin len).card ≤ len := by
  simpa [arc] using card_image_le (s := range len)
    (f := fun j => canonical positive (origin+(j:ℤ)))

lemma shiftedCongruence {p : ℕ} (positive : 0 < p) (origin x : ℤ) (r : Fin p) :
    (origin + x) % (p:ℤ) = r.val ↔ x % (p:ℤ) = ((r.val:ℤ) - origin) % (p:ℤ) := by
  have low : (0:ℤ) ≤ (r.val:ℤ) := by omega
  have big : (r.val:ℤ) < (p:ℤ) := by exact_mod_cast r.isLt
  have modVal : (r.val:ℤ) % (p:ℤ) = r.val := Int.emod_eq_of_lt low big
  constructor
  · intro same
    calc
      x % (p:ℤ) = ((origin+x)-origin) % (p:ℤ) := by congr 1 <;> omega
      _ = (r.val-origin) % (p:ℤ) := by
        rw [Int.sub_emod (origin+x) origin, same, Int.sub_emod (r.val:ℤ) origin, modVal]
  · intro same
    calc
      (origin+x) % (p:ℤ) = (origin % (p:ℤ) + x % (p:ℤ)) % (p:ℤ) := Int.add_emod _ _ _
      _ = (origin + ((r.val:ℤ)-origin)) % (p:ℤ) := by
        rw [same]
        exact (Int.add_emod origin ((r.val:ℤ)-origin) (p:ℤ)).symm
      _ = r.val := by rw [show origin + ((r.val:ℤ)-origin) = r.val by omega,modVal]

lemma arc_mem_iff {p : ℕ} (positive : 0 < p) (origin : ℤ) (len : ℕ) (r : Fin p) :
    r ∈ arc positive origin len ↔ ((r.val:ℤ)-origin) % (p:ℤ) < len := by
  let residue := ((r.val:ℤ)-origin) % (p:ℤ)
  have low : 0 ≤ residue := Int.emod_nonneg _ (by omega)
  have high : residue < (p:ℤ) := Int.emod_lt_of_pos _ (by omega)
  constructor
  · intro mem
    obtain ⟨j, hj, eq⟩ := mem_image.mp mem
    have eqMod : (origin+(j:ℤ)) % (p:ℤ) = r.val := by
      have value := canonical_val positive (origin+(j:ℤ))
      change canonical positive (origin+(j:ℤ)) = r at eq
      rw [eq] at value
      exact value.symm
    have hJ := mem_range.mp hj
    have same := (shiftedCongruence positive origin j r).mp eqMod
    by_cases lower : j < p
    · have key : (j:ℤ) % (p:ℤ) = j := Int.emod_eq_of_lt (by omega) (by exact_mod_cast lower)
      change (j:ℤ) % (p:ℤ) = residue at same
      rw [key] at same
      omega
    · change residue < len
      omega
  · intro small
    change residue < len at small
    refine mem_image.mpr ⟨residue.toNat, mem_range.mpr (by omega), ?_⟩
    apply Fin.ext
    suffices eq : (origin+(residue:ℤ)) % (p:ℤ) = r.val by
      apply Int.ofNat_inj.mp
      rw [canonical_val,Int.toNat_of_nonneg low]
      exact eq
    apply (shiftedCongruence positive origin residue r).mpr
    change residue % (p:ℤ) = residue
    exact Int.emod_eq_of_lt low high

lemma prefix_cover (n : ℕ) (length : ℕ → ℕ) (r : ℕ)
    (below : r < ∑ j ∈ range n, length j) :
    ∃ i < n, (∑ j ∈ range i, length j) ≤ r ∧
      r < (∑ j ∈ range i, length j) + length i := by
  induction n with
  | zero => simp at below
  | succ n ih =>
    rw [sum_range_succ] at below
    by_cases early : r < ∑ j ∈ range n, length j
    · obtain ⟨i,hi, hl,hu⟩ := ih early
      exact ⟨i,by omega,hl,hu⟩
    · exact ⟨n,by omega,by omega,below⟩

lemma small_union_missing {p : ℕ} (sets : ℕ → Finset (Fin p)) (n : ℕ)
    (small : (∑ j ∈ range n, (sets j).card) < p) :
    ∃ r : Fin p, ∀ j < n, r ∉ sets j := by
  let cover := (range n).biUnion sets
  have coverSize : cover.card ≤ ∑ j ∈ range n, (sets j).card := card_biUnion_le
  by_contra! bad
  have full : univ ⊆ cover := fun r _ => by
    obtain ⟨j, hj, mem⟩ := bad r
    exact mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem⟩
  have lower : p ≤ cover.card := by simpa using card_le_card full
  omega

lemma prefix_arcs_full {p : ℕ} (positive : 0 < p) (n : ℕ) (length : ℕ → ℕ)
    (full : p ≤ ∑ j ∈ range n, length j) (r : Fin p) :
    ∃ i < n, r ∈ arc positive (∑ j ∈ range i, (length j:ℤ)) (length i) := by
  have below : r.val < ∑ j ∈ range n, length j := lt_of_lt_of_le r.isLt full
  obtain ⟨i,hi,lo,up⟩ := prefix_cover n length r.val below
  refine ⟨i,hi,?_⟩
  rw [arc_mem_iff]
  have diffLow : (0:ℤ) ≤ (r.val:ℤ) - ∑ j ∈ range i, (length j:ℤ) := by
    push_cast at lo
    exact sub_nonneg.mpr (by exact_mod_cast lo)
  have diffHigh : (r.val:ℤ) - ∑ j ∈ range i, (length j:ℤ) < (p:ℤ) := by
    have pos : (0:ℤ) ≤ ∑ j ∈ range i, (length j:ℤ) := sum_nonneg (by simp)
    have rBound := r.isLt
    omega
  rw [Int.emod_eq_of_lt diffLow diffHigh]
  apply sub_lt_iff_lt_add.mpr
  have upInt : (r.val:ℤ) < (∑ j ∈ range i, (length j:ℤ)) + (length i:ℤ) := by exact_mod_cast up
  simpa [add_comm] using upInt

lemma arc_complement {p : ℕ} (positive : 0 < p) (origin : ℤ) (len : ℕ) (r : Fin p) :
    r ∉ arc positive origin len ↔ r ∈ arc positive (origin+(len:ℤ)) (p-len) := by
  let dist := ((r.val:ℤ)-origin) % (p:ℤ)
  have low : 0 ≤ dist := Int.emod_nonneg _ (by omega)
  have high : dist < (p:ℤ) := Int.emod_lt_of_pos _ (by omega)
  by_cases width : len ≤ p
  · rw [arc_mem_iff, arc_mem_iff]
    change ¬ dist < (len:ℤ) ↔ ((r.val:ℤ) - (origin+(len:ℤ))) % (p:ℤ) < ((p-len:ℕ):ℤ)
    have rotate : ((r.val:ℤ) - (origin+(len:ℤ))) % (p:ℤ) = (dist - (len:ℤ)) % (p:ℤ) := by
      rw [show ((r.val:ℤ) - (origin+(len:ℤ))) = (((r.val:ℤ)-origin) - (len:ℤ)) by omega]
      calc
        (((r.val:ℤ)-origin) - (len:ℤ)) % (p:ℤ) = (dist - (len:ℤ) % (p:ℤ)) % (p:ℤ) :=
          Int.sub_emod _ _ _
        _ = (dist - (len:ℤ)) % (p:ℤ) := by
          rw [Int.sub_emod dist (len:ℤ), Int.emod_eq_of_lt low high]
    rw [rotate,Nat.cast_sub width]
    by_cases noWrap : (len:ℤ) ≤ dist
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    · have eq : (dist - (len:ℤ)) % (p:ℤ) = dist - (len:ℤ) + (p:ℤ) := by
        rw [← Int.add_emod_right (dist - (len:ℤ)) (p:ℤ), Int.emod_eq_of_lt (by omega) (by omega)]
      rw [eq]
      omega
  · have all : r ∈ arc positive origin len := (arc_mem_iff _ _ _ _).mpr (by change dist < len; omega)
    constructor
    · intro no
      exact (no all).elim
    · intro none
      simp [arc,show p-len=0 by omega] at none



open Finset

abbrev Color := Fin 3
abbrev Rung := Color × Color

def step (a b : Color) : ℤ :=
  if (a.val + 1) % 3 = b.val then 1 else -1

def rungProper (r : Rung) : Prop := r.1 ≠ r.2

def consecutive (r s : Rung) : Prop := r.1 ≠ s.1 ∧ r.2 ≠ s.2

def potential (r : Rung) : ℤ := if step r.1 r.2 = 1 then 0 else -1

def rotation (r s : Rung) : ℤ :=
  if potential r = potential s then step r.2 s.2 else 0

def pathProper (h : ℕ) (shaft : ℕ → Rung) : Prop :=
  (∀ j ≤ h, rungProper (shaft j)) ∧ (∀ j < h, consecutive (shaft j) (shaft (j+1)))

def innerSum (h : ℕ) (shaft : ℕ → Rung) : ℤ :=
  ∑ j ∈ range h, step (shaft j).2 (shaft (j+1)).2

lemma step_bounds (a b : Color) : -1 ≤ step a b ∧ step a b ≤ 1 := by
  unfold step
  split <;> omega

lemma step_parity (a b : Color) : step a b % 2 = 1 := by
  unfold step
  split <;> decide

lemma step_color : ∀ a b : Color, a ≠ b → step a b % 3 = ((b.val : ℤ) - a.val) % 3 := by
  decide +kernel

lemma rung_transition : ∀ r s : Rung, rungProper r → rungProper s → consecutive r s →
    (potential r = potential s ∨ s = r.swap) ∧
    (step r.2 s.2 = rotation r s + (potential s - potential r)) := by
  unfold rungProper consecutive
  decide +kernel

lemma rotation_bounds (r s : Rung) : -1 ≤ rotation r s ∧ rotation r s ≤ 1 := by
  unfold rotation
  split
  · exact step_bounds _ _
  · omega

lemma rotation_change {r s : Rung} (h : potential r ≠ potential s) : rotation r s = 0 := by
  simp [rotation,h]

lemma potential_eq (r : Rung) : potential r = 0 ∨ potential r = -1 := by
  unfold potential
  split <;> simp

lemma difference_bound {n : ℕ} (f : ℕ → ℤ)
    (bounded : ∀ j < n, -1 ≤ f j ∧ f j ≤ 1) :
    -(n:ℤ) ≤ ∑ j ∈ range n, f j ∧ ∑ j ∈ range n, f j ≤ (n:ℤ) := by
  have lower : ∑ _j ∈ range n, (-1:ℤ) ≤ ∑ j ∈ range n, f j :=
    sum_le_sum (fun j hj => (bounded j (mem_range.mp hj)).1)
  have upper : ∑ j ∈ range n, f j ≤ ∑ _j ∈ range n, (1:ℤ) :=
    sum_le_sum (fun j hj => (bounded j (mem_range.mp hj)).2)
  exact ⟨by simpa using lower, by simpa using upper⟩

lemma difference_bound_with_zero {n k : ℕ} (f : ℕ → ℤ)
    (inside : k < n) (zero : f k = 0)
    (bounded : ∀ j < n, -1 ≤ f j ∧ f j ≤ 1) :
    -(n:ℤ)+1 ≤ ∑ j ∈ range n, f j ∧ ∑ j ∈ range n, f j ≤ (n:ℤ)-1 := by
  have atK : k ∈ range n := mem_range.mpr inside
  have eq := sum_erase_add (range n) f atK
  rw [zero, add_zero] at eq
  have lower : ∑ _j ∈ (range n).erase k, (-1:ℤ) ≤ ∑ j ∈ (range n).erase k, f j :=
    sum_le_sum (fun j hj => (bounded j (mem_range.mp (mem_of_mem_erase hj))).1)
  have upper : ∑ j ∈ (range n).erase k, f j ≤ ∑ _j ∈ (range n).erase k, (1:ℤ) :=
    sum_le_sum (fun j hj => (bounded j (mem_range.mp (mem_of_mem_erase hj))).2)
  rw [eq, sum_const, card_erase_of_mem atK, card_range] at lower
  rw [eq, sum_const, card_erase_of_mem atK, card_range] at upper
  simp only [nsmul_eq_mul, Int.mul_neg, mul_one] at lower upper
  omega

lemma changed_on_path {p : ℕ → ℤ} (h : ℕ) (diff : p 0 ≠ p h) :
    ∃ j < h, p j ≠ p (j+1) := by
  contrapose! diff
  induction h with
  | zero => rfl
  | succ h ih =>
    have early : p 0 = p h := ih (fun j hj => diff j (by omega))
    exact early.trans (diff h (by omega))

lemma telescope (p : ℕ → ℤ) (h : ℕ) :
    ∑ j ∈ range h, (p (j+1) - p j) = p h - p 0 := by
  induction h with
  | zero => simp
  | succ h ih => rw [sum_range_succ,ih]; abel

lemma innerSum_normal {h : ℕ} {shaft : ℕ → Rung} (proper : pathProper h shaft) :
    innerSum h shaft =
      (∑ j ∈ range h, rotation (shaft j) (shaft (j+1))) + (potential (shaft h) - potential (shaft 0)) := by
  unfold innerSum
  rw [← telescope (fun j => potential (shaft j)) h, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  obtain hj := mem_range.mp hj
  exact (rung_transition _ _ (proper.1 j (by omega)) (proper.1 (j+1) (by omega)) (proper.2 j hj)).2

lemma innerSum_bounds {h : ℕ} {shaft : ℕ → Rung} (proper : pathProper h shaft) :
    let loss : ℤ := if potential (shaft 0) = potential (shaft h) then 0 else 1
    let adjusted := innerSum h shaft - (potential (shaft h) - potential (shaft 0))
    (-(h:ℤ) + loss ≤ adjusted ∧ adjusted ≤ (h:ℤ) - loss) := by
  dsimp
  rw [innerSum_normal proper]
  rw [Int.add_sub_cancel]
  split_ifs with same
  · simpa using difference_bound (n:=h) _ (fun j _ => rotation_bounds (shaft j) (shaft (j+1)))
  · obtain ⟨j,hj,gap⟩ := changed_on_path (p := fun i => potential (shaft i)) h same
    exact difference_bound_with_zero _ hj (rotation_change gap) (fun i _ => rotation_bounds (shaft i) (shaft (i+1)))

lemma innerSum_parity (h : ℕ) (shaft : ℕ → Rung) :
    innerSum h shaft % 2 = (h:ℤ) % 2 := by
  induction h with
  | zero => simp [innerSum]
  | succ h ih =>
    unfold innerSum at *
    rw [sum_range_succ]
    have oneStep := step_parity (shaft h).2 (shaft (h+1)).2
    omega

lemma innerSum_color {h : ℕ} {shaft : ℕ → Rung}
    (proper : ∀ j < h, consecutive (shaft j) (shaft (j+1))) :
    innerSum h shaft % 3 = (((shaft h).2.val:ℤ) - (shaft 0).2.val) % 3 := by
  induction h with
  | zero => simp [innerSum]
  | succ h ih =>
    have before := ih (fun j hj => proper j (by omega))
    unfold innerSum at before ⊢
    rw [sum_range_succ]
    have next := step_color _ _ (proper h (by omega)).2
    omega

def shiftColor (z : ℤ) (a : Color) : Color :=
  ⟨(((a.val:ℤ) + z) % 3).toNat, by omega⟩

def shiftRung (z : ℤ) (r : Rung) : Rung :=
  (shiftColor z r.1, shiftColor z r.2)

lemma shiftColor_val (z : ℤ) (a : Color) :
    ((shiftColor z a).val:ℤ) = ((a.val:ℤ) + z) % 3 := by
  unfold shiftColor
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]

lemma shiftColor_zero (a : Color) : shiftColor 0 a = a := by
  apply Fin.ext
  have v := shiftColor_val 0 a
  rw [Int.add_zero, Int.emod_eq_of_lt (by omega) (by exact_mod_cast a.isLt)] at v
  exact_mod_cast v

lemma shiftColor_injective (z : ℤ) : Function.Injective (shiftColor z) := by
  intro a b eq
  have aRange := a.isLt
  have bRange := b.isLt
  have A := shiftColor_val z a
  have B := shiftColor_val z b
  rw [eq] at A
  apply Fin.ext
  omega

lemma shiftRung_proper (z : ℤ) {r : Rung} (good : rungProper r) :
    rungProper (shiftRung z r) := by
  intro eq
  exact good (shiftColor_injective z eq)

lemma shiftRung_zero (r : Rung) : shiftRung 0 r = r := by
  simp [shiftRung,shiftColor_zero]

lemma shift_step (a : Color) (z d : ℤ) (delta : d = 1 ∨ d = -1) :
    shiftColor z a ≠ shiftColor (z+d) a ∧
      step (shiftColor z a) (shiftColor (z+d) a) = d := by
  have valOld := shiftColor_val z a
  have valNew := shiftColor_val (z+d) a
  have distinct : shiftColor z a ≠ shiftColor (z+d) a := by
    intro eq
    rw [eq] at valOld
    omega
  refine ⟨distinct,?_⟩
  have residue := step_color _ _ distinct
  obtain ⟨lo,hi⟩ := step_bounds (shiftColor z a) (shiftColor (z+d) a)
  omega

lemma shiftRung_potential (z : ℤ) {r : Rung} (good : rungProper r) :
    potential (shiftRung z r) = potential r := by
  have lo := step_bounds r.1 r.2
  have hi := step_bounds (shiftColor z r.1) (shiftColor z r.2)
  have R := step_color _ _ good
  have S := step_color _ _ (shiftRung_proper z good)
  change step (shiftColor z r.1) (shiftColor z r.2) % 3 =
    (((shiftColor z r.2).val:ℤ) - (shiftColor z r.1).val) % 3 at S
  have A := shiftColor_val z r.1
  have B := shiftColor_val z r.2
  have same : step (shiftColor z r.1) (shiftColor z r.2) = step r.1 r.2 := by omega
  unfold potential shiftRung
  rw [same]

lemma translatedWalk (r : Rung) (good : rungProper r) (h : ℕ) (total : ℤ)
    (lower : -(h:ℤ) ≤ total) (upper : total ≤ (h:ℤ)) (parity : total % 2 = (h:ℤ) % 2) :
    ∃ shaft : ℕ → Rung, pathProper h shaft ∧ shaft 0 = r ∧
      shaft h = shiftRung total r ∧ innerSum h shaft = total := by
  let rises : ℤ := ((h:ℤ) + total) / 2
  have risesBounds : 0 ≤ rises ∧ rises ≤ (h:ℤ) := by dsimp [rises]; omega
  have endOffset : 2 * rises - (h:ℤ) = total := by dsimp [rises]; omega
  let offset : ℕ → ℤ := fun j => if (j:ℤ) ≤ rises then (j:ℤ) else 2*rises - (j:ℤ)
  have start : offset 0 = 0 := by simp [offset,risesBounds.1]
  have last : offset h = total := by
    unfold offset
    split <;> omega
  have compare (j : ℕ) : offset (j+1) - offset j = 1 ∨ offset (j+1) - offset j = -1 := by
    dsimp [offset]
    split_ifs <;> omega
  let shaft := fun j => shiftRung (offset j) r
  have moves (j : ℕ) (v : Color) :
      shiftColor (offset j) v ≠ shiftColor (offset (j+1)) v ∧
        step (shiftColor (offset j) v) (shiftColor (offset (j+1)) v) = offset (j+1)-offset j := by
    have t := shift_step v (offset j) (offset (j+1)-offset j) (compare j)
    rwa [show offset j + (offset (j+1) - offset j) = offset (j+1) by omega] at t
  refine ⟨shaft, ⟨fun j _ => shiftRung_proper _ good, fun j _ => ⟨(moves j r.1).1,(moves j r.2).1⟩⟩,
    by simp [shaft,start,shiftRung_zero], by simp [shaft,last], ?_⟩
  unfold innerSum
  trans ∑ j ∈ range h, (offset (j+1) - offset j)
  · exact sum_congr rfl (fun j _ => (moves j r.2).2)
  · rw [telescope, last, start, sub_zero]


lemma sameColor_sameRung : ∀ r s : Rung, rungProper r → rungProper s →
    potential r = potential s → r.2 = s.2 → r = s := by
  unfold rungProper
  decide +kernel

lemma shiftRung_to {a b : Rung} {z : ℤ} (aGood : rungProper a) (bGood : rungProper b)
    (orient : potential a = potential b) (color : z % 3 = ((b.2.val:ℤ) - a.2.val) % 3) :
    shiftRung z a = b := by
  apply sameColor_sameRung _ _ (shiftRung_proper z aGood) bGood
    ((shiftRung_potential z aGood).trans orient)
  change shiftColor z a.2 = b.2
  apply Fin.ext
  have value := shiftColor_val z a.2
  have bound := b.2.isLt
  omega

lemma swapped_orientation : ∀ a b : Rung, rungProper a → potential a ≠ potential b →
    potential a.swap = potential b ∧ step a.2 a.1 = potential b - potential a := by
  unfold rungProper
  decide +kernel

lemma innerSum_cons (r : Rung) (shaft : ℕ → Rung) (h : ℕ) :
    innerSum (h+1) (fun j => match j with | 0 => r | k+1 => shaft k) =
      step r.2 (shaft 0).2 + innerSum h shaft := by
  unfold innerSum
  rw [sum_range_succ']
  exact add_comm _ _

lemma ladder_exists (a b : Rung) (aGood : rungProper a) (bGood : rungProper b)
    (h : ℕ) (positive : 0 < h) (score : ℤ)
    (parity : score % 2 = (h:ℤ) % 2)
    (color : score % 3 = ((b.2.val:ℤ) - a.2.val) % 3)
    (fits : let loss : ℤ := if potential a = potential b then 0 else 1
            let adjusted := score - (potential b - potential a)
            (-(h:ℤ) + loss ≤ adjusted ∧ adjusted ≤ (h:ℤ) - loss)) :
    ∃ shaft : ℕ → Rung, pathProper h shaft ∧ shaft 0 = a ∧
      shaft h = b ∧ innerSum h shaft = score := by
  by_cases same : potential a = potential b
  · have fits' : -(h:ℤ) ≤ score ∧ score ≤ (h:ℤ) := by simpa [same] using fits
    obtain ⟨shaft,proper,start,finish,value⟩ := translatedWalk a aGood h score fits'.1 fits'.2 parity
    exact ⟨shaft,proper,start,finish.trans (shiftRung_to aGood bGood same color),value⟩
  · have aSwapGood : rungProper a.swap := fun eq => aGood eq.symm
    have aSwapSteps : consecutive a a.swap := ⟨aGood,Ne.symm aGood⟩
    obtain ⟨newOrient,flipCost⟩ := swapped_orientation a b aGood same
    let d := h-1
    have len : d+1=h := by dsimp [d]; omega
    have lenInt : (d:ℤ)+1 = (h:ℤ) := by exact_mod_cast len
    let rest := score - step a.2 a.1
    have restFits : -(d:ℤ) ≤ rest ∧ rest ≤ (d:ℤ) := by
      have inequality : -(h:ℤ)+1 ≤ rest ∧ rest ≤ (h:ℤ)-1 := by
        simpa [same,rest,flipCost] using fits
      omega
    have restParity : rest % 2 = (d:ℤ) % 2 := by
      have e := step_parity a.2 a.1
      dsimp [rest]; omega
    have restColor : rest % 3 = ((b.2.val:ℤ) - a.swap.2.val) % 3 := by
      have e := step_color a.2 a.1 (Ne.symm aGood)
      change (score - step a.2 a.1) % 3 = ((b.2.val:ℤ) - a.1.val) % 3
      omega
    obtain ⟨tail,tailGood,tailStart,tailFinish,tailValue⟩ :=
      translatedWalk a.swap aSwapGood d rest restFits.1 restFits.2 restParity
    have last : tail d = b :=
      tailFinish.trans (shiftRung_to aSwapGood bGood newOrient restColor)
    let shaft : ℕ → Rung := fun j => match j with | 0 => a | k+1 => tail k
    have good : pathProper (d+1) shaft := by
      refine ⟨?_,?_⟩
      · intro j hj
        cases j with
        | zero => exact aGood
        | succ k => exact tailGood.1 k (by omega)
      · intro j hj
        cases j with
        | zero =>
          change consecutive a (tail 0)
          rw [tailStart]
          exact aSwapSteps
        | succ k => exact tailGood.2 k (by omega)
    refine ⟨shaft,len ▸ good,rfl,?_ ,?_⟩
    · rw [← len]
      exact last
    · rw [← len]
      change innerSum (d+1) (fun j => match j with | 0 => a | k+1 => tail k) = score
      rw [innerSum_cons,tailStart,tailValue]
      dsimp [rest]
      omega

def orientationLoss (a b : Rung) : ℕ :=
  if potential a = potential b then 0 else 1

def ladderBase (h : ℕ) (a b : Rung) : ℤ :=
  potential b - potential a - ((h:ℤ) - (orientationLoss a b : ℤ))

def ladderOffset (h : ℕ) (a b : Rung) : ℕ :=
  ((2 * ((b.2.val:ℤ) - a.2.val - ladderBase h a b)) % 3).toNat

def ladderStart (h : ℕ) (a b : Rung) : ℤ :=
  ladderBase h a b + 2 * (ladderOffset h a b : ℤ)

def ladderCount (h : ℕ) (a b : Rung) : ℕ :=
  (h - orientationLoss a b + 3 - ladderOffset h a b) / 3

lemma orientationLoss_bound (a b : Rung) : orientationLoss a b ≤ 1 := by
  unfold orientationLoss
  split <;> omega

lemma ladderOffset_val (h : ℕ) (a b : Rung) :
    (ladderOffset h a b : ℤ) = (2 * ((b.2.val:ℤ) - a.2.val - ladderBase h a b)) % 3 := by
  unfold ladderOffset
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]

lemma ladderOffset_bound (h : ℕ) (a b : Rung) : ladderOffset h a b < 3 := by
  have eq := ladderOffset_val h a b
  omega

lemma ladderBase_parity (h : ℕ) (a b : Rung) :
    ladderBase h a b % 2 = (h:ℤ) % 2 := by
  rcases potential_eq a with pa | pa <;> rcases potential_eq b with pb | pb <;>
    simp [ladderBase,orientationLoss,pa,pb] <;> omega

lemma exactLadderScores (h : ℕ) (positive : 0 < h) (a b : Rung)
    (aGood : rungProper a) (bGood : rungProper b) (score : ℤ) :
    (∃ shaft : ℕ → Rung, pathProper h shaft ∧
      shaft 0 = a ∧ shaft h = b ∧ innerSum h shaft = score) ↔
    ∃ j < ladderCount h a b, score = ladderStart h a b + 6 * (j:ℤ) := by
  let loss := orientationLoss a b
  let off := ladderOffset h a b
  let start := ladderBase h a b
  have lossBound : loss ≤ h := by have := orientationLoss_bound a b; omega
  have offBound : off < 3 := ladderOffset_bound h a b
  have offVal : (off:ℤ) = (2 * ((b.2.val:ℤ) - a.2.val - start)) % 3 := ladderOffset_val h a b
  have startVal : start = potential b - potential a - ((h:ℤ) - (loss:ℤ)) := rfl
  have startMod : start % 2 = (h:ℤ) % 2 := ladderBase_parity h a b
  have countVal : ladderCount h a b = ((h-loss+3-off)/3) := rfl
  have countSub : off ≤ h-loss+3 := by omega
  have countInt : (ladderCount h a b : ℤ) = ((h:ℤ) - (loss:ℤ) + 3 - (off:ℤ))/3 := by
    rw [countVal]
    push_cast [Nat.cast_sub lossBound, Nat.cast_sub countSub]
    rfl
  have firstVal : ladderStart h a b = start + 2 * (off:ℤ) := rfl
  have lossInt : (loss : ℤ) = if potential a = potential b then 0 else 1 := by
    by_cases eq : potential a = potential b <;> simp [loss,orientationLoss,eq]
  constructor
  · rintro ⟨shaft,proper,first,last,value⟩
    have bounds := innerSum_bounds proper
    have parity := innerSum_parity h shaft
    have colors := innerSum_color proper.2
    rw [first,last,value] at bounds colors
    rw [value] at parity
    rw [← lossInt] at bounds
    let k := (score - start - 2 * (off:ℤ))/6
    have nonnegative : 0 ≤ k := by dsimp [k]; omega
    have kInt : (k.toNat:ℤ) = k := Int.toNat_of_nonneg nonnegative
    refine ⟨k.toNat,?_,?_⟩
    · rw [← Int.ofNat_lt, kInt,countInt]
      dsimp [k]; omega
    · rw [kInt,firstVal]
      dsimp [k]; omega
  · rintro ⟨j,inRange,eq⟩
    have inRangeInt : (j:ℤ) < (ladderCount h a b : ℤ) := by exact_mod_cast inRange
    rw [countInt] at inRangeInt
    rw [firstVal] at eq
    have parity : score % 2 = (h:ℤ) % 2 := by omega
    have colors : score % 3 = ((b.2.val:ℤ) - a.2.val) % 3 := by omega
    apply ladder_exists a b aGood bGood h positive score parity colors
    rw [←lossInt]
    omega

lemma ladderCount_floor {h : ℕ} (positive : 0 < h) (a b : Rung) :
    h/3 ≤ ladderCount h a b := by
  have loss := orientationLoss_bound a b
  have offset := ladderOffset_bound h a b
  unfold ladderCount
  omega

lemma ladderMinimized {h : ℕ} (positive : 0 < h) :
    ∃ a b : Rung, rungProper a ∧ rungProper b ∧ ladderCount h a b = h/3 := by
  let a : Rung := (0,1)
  let k : ℤ := 4 - (h:ℤ) + (a.2.val:ℤ) - (a.1.val:ℤ)
  let b := shiftRung k a.swap
  have aGood : rungProper a := by unfold rungProper a; decide
  have flipGood : rungProper a.swap := fun eq => aGood eq.symm
  refine ⟨a,b,aGood,shiftRung_proper k flipGood,?_⟩
  have aPot : potential a = 0 := by decide
  have flipPot : potential a.swap = -1 := by decide
  have bPot : potential b = -1 := (shiftRung_potential k flipGood).trans flipPot
  have loss : orientationLoss a b = 1 := by simp [orientationLoss, aPot, bPot]
  have base : ladderBase h a b = -(h:ℤ) := by simp [ladderBase, loss, aPot, bPot]; omega
  have bColor : (b.2.val:ℤ) = ((a.1.val:ℤ)+k)%3 := shiftColor_val k a.1
  have off := ladderOffset_val h a b
  have offIs : ladderOffset h a b = 2 := by dsimp [k] at bColor; omega
  simp only [ladderCount,loss,offIs]
  omega

structure Ends where
  leftBottom : Rung
  leftTop : Rung
  rightBottom : Rung
  rightTop : Rung

def cross (a c : Color) : ℤ := if a = c then 0 else -2 * step a c

lemma cross_exact : ∀ a b c : Color, a ≠ b → b ≠ c → step a b + step b c = cross a c := by
  decide +kernel

lemma cross_congruences : ∀ a c : Color,
    cross a c % 2 = 0 ∧ cross a c % 3 = ((c.val:ℤ) - a.val) % 3 := by
  decide +kernel

def Ends.good (e : Ends) : Prop :=
  rungProper e.leftBottom ∧ rungProper e.leftTop ∧
    rungProper e.rightBottom ∧ rungProper e.rightTop

def Ends.across (e : Ends) : ℤ :=
  cross e.leftBottom.2 e.rightBottom.2 - cross e.leftTop.2 e.rightTop.2

def Ends.leftCount (e : Ends) (h : ℕ) : ℕ := ladderCount h e.leftBottom e.leftTop
def Ends.rightCount (e : Ends) (h : ℕ) : ℕ := ladderCount h e.rightBottom e.rightTop
def Ends.leftStart (e : Ends) (h : ℕ) : ℤ := ladderStart h e.leftBottom e.leftTop
def Ends.rightStart (e : Ends) (h : ℕ) : ℤ := ladderStart h e.rightBottom e.rightTop

def Ends.span (e : Ends) (h : ℕ) : ℕ :=
  if e.leftCount h = 0 ∨ e.rightCount h = 0 then 0 else e.leftCount h + e.rightCount h - 1

def Ends.firstNumerator (e : Ends) (h : ℕ) : ℤ :=
  e.across + e.rightStart h - (e.leftStart h + 6 * (e.leftCount h - 1 : ℤ))

def Ends.first (e : Ends) (h : ℕ) : ℤ := e.firstNumerator h / 6

def Ends.realizes (e : Ends) (h : ℕ) (w : ℤ) : Prop :=
  ∃ l r : ℕ → Rung, pathProper h l ∧ pathProper h r ∧
    l 0 = e.leftBottom ∧ l h = e.leftTop ∧ r 0 = e.rightBottom ∧
    r h = e.rightTop ∧ e.across + innerSum h r - innerSum h l = 6*w

lemma hole_divisible {e : Ends} {h : ℕ} {l r : ℕ → Rung} (lp : pathProper h l) (rp : pathProper h r)
    (l0 : l 0 = e.leftBottom) (lH : l h = e.leftTop)
    (r0 : r 0 = e.rightBottom) (rH : r h = e.rightTop) :
    (e.across + innerSum h r - innerSum h l) % 6 = 0 := by
  have lp2 := innerSum_parity h l
  have rp2 := innerSum_parity h r
  have lp3 := innerSum_color lp.2
  have rp3 := innerSum_color rp.2
  rw [l0,lH] at lp3
  rw [r0,rH] at rp3
  have low := cross_congruences e.leftBottom.2 e.rightBottom.2
  have high := cross_congruences e.leftTop.2 e.rightTop.2
  unfold Ends.across
  omega

lemma first_exact {e : Ends} {h : ℕ} (height : 0 < h) (good : e.good)
    (hasL : 0 < e.leftCount h) (hasR : 0 < e.rightCount h) :
    e.firstNumerator h = 6 * e.first h := by
  obtain ⟨l, lp, l0, lH, lS⟩ :=
    (exactLadderScores h height e.leftBottom e.leftTop good.1 good.2.1
      (e.leftStart h + 6 * ((e.leftCount h-1:ℕ):ℤ))).mpr
      ⟨e.leftCount h-1, by change _ < e.leftCount h; omega, rfl⟩
  obtain ⟨r, rp, r0, rH, rS⟩ :=
    (exactLadderScores h height e.rightBottom e.rightTop good.2.2.1 good.2.2.2
      (e.rightStart h)).mpr ⟨0, hasR, by simp [Ends.rightStart]⟩
  have div := hole_divisible lp rp l0 lH r0 rH
  rw [lS,rS] at div
  change (e.across + e.rightStart h - (e.leftStart h + 6*((e.leftCount h-1:ℕ):ℤ))) % 6 = 0 at div
  push_cast [Nat.cast_sub (show 1 ≤ e.leftCount h by omega)] at div
  change e.firstNumerator h % 6 = 0 at div
  unfold Ends.first
  omega

lemma holeExact (e : Ends) (h : ℕ) (height : 0 < h) (good : e.good) (w : ℤ) :
    e.realizes h w ↔ ∃ j < e.span h, w = e.first h + (j:ℤ) := by
  constructor
  · rintro ⟨l,r,lp,rp,l0,lH,r0,rH,total⟩
    obtain ⟨i,hi,lS⟩ :=
      (exactLadderScores h height e.leftBottom e.leftTop good.1 good.2.1 (innerSum h l)).mp
        ⟨l,lp,l0,lH,rfl⟩
    obtain ⟨j,hj,rS⟩ :=
      (exactLadderScores h height e.rightBottom e.rightTop good.2.2.1 good.2.2.2 (innerSum h r)).mp
        ⟨r,rp,r0,rH,rfl⟩
    change i < e.leftCount h at hi
    change j < e.rightCount h at hj
    change innerSum h l = e.leftStart h + 6 * (i:ℤ) at lS
    change innerSum h r = e.rightStart h + 6 * (j:ℤ) at rS
    have hasL : 0 < e.leftCount h := by omega
    have hasR : 0 < e.rightCount h := by omega
    have exact := first_exact height good hasL hasR
    refine ⟨(e.leftCount h - 1 - i) + j, ?_, ?_⟩
    · unfold Ends.span
      simp only [show e.leftCount h ≠ 0 by omega, show e.rightCount h ≠ 0 by omega, false_or, ite_false]
      omega
    · rw [lS,rS] at total
      unfold Ends.firstNumerator at exact
      omega
  · rintro ⟨j,inRange,value⟩
    have hasL : 0 < e.leftCount h := by
      by_contra! zero
      simp [Ends.span,show e.leftCount h = 0 by omega] at inRange
    have hasR : 0 < e.rightCount h := by
      by_contra! zero
      simp [Ends.span,show e.rightCount h = 0 by omega] at inRange
    have size : e.span h = e.leftCount h + e.rightCount h - 1 := by
      simp [Ends.span,show e.leftCount h ≠ 0 by omega,show e.rightCount h ≠ 0 by omega]
    rw [size] at inRange
    let jR := min j (e.rightCount h - 1)
    let jL := e.leftCount h - 1 - (j-jR)
    have rIndex : jR < e.rightCount h := by
      have := min_le_right j (e.rightCount h - 1)
      dsimp [jR]
      omega
    have lIndex : jL < e.leftCount h := by dsimp [jL]; omega
    have difference : (e.leftCount h:ℤ)-1-(jL:ℤ)+(jR:ℤ) = (j:ℤ) := by
      dsimp [jL,jR]
      omega
    obtain ⟨l,lp,l0,lH,lS⟩ :=
      (exactLadderScores h height e.leftBottom e.leftTop good.1 good.2.1
        (e.leftStart h + 6*(jL:ℤ))).mpr ⟨jL,lIndex,rfl⟩
    obtain ⟨r,rp,r0,rH,rS⟩ :=
      (exactLadderScores h height e.rightBottom e.rightTop good.2.2.1 good.2.2.2
        (e.rightStart h + 6*(jR:ℤ))).mpr ⟨jR,rIndex,rfl⟩
    refine ⟨l,r,lp,rp,l0,lH,r0,rH,?_⟩
    rw [lS,rS]
    have first := first_exact height good hasL hasR
    unfold Ends.firstNumerator at first
    omega

lemma hole_span_floor (e : Ends) {h : ℕ} (height : 0 < h) : 2*(h/3)-1 ≤ e.span h := by
  have L : h/3 ≤ e.leftCount h := ladderCount_floor height _ _
  have R : h/3 ≤ e.rightCount h := ladderCount_floor height _ _
  unfold Ends.span
  split <;> omega

def symmetricEnds (a b : Rung) : Ends := ⟨a,b,a,b⟩

lemma symmetric_minimal {h : ℕ} {a b : Rung} (size : ladderCount h a b = h/3) :
    (symmetricEnds a b).span h = 2*(h/3)-1 := by
  simp only [Ends.span,symmetricEnds,Ends.leftCount,Ends.rightCount,size]
  split <;> omega

def bottom (H : ℕ → ℕ) (i : ℕ) : ℕ := 1 + ∑ j ∈ range i, (H j+1)
def top (H : ℕ → ℕ) (i : ℕ) : ℕ := bottom H i+H i

def X (i : Fin 4) : ℕ := if i.val < 2 then i.val else i.val+1

def Y (n : ℕ) (H : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j = 0 then 0 else if j = 2*n+1 then bottom H n else
    bottom H ((j-1)/2) + (if j % 2 = 0 then H ((j-1)/2) else 0)

def live (n : ℕ) (H : ℕ → ℕ) (x y : ℕ) : Prop :=
  ∀ i < n, ¬ (x = 2 ∧ bottom H i < y ∧ y < top H i)

def band (H : ℕ → ℕ) (i y : ℕ) : Prop :=
  bottom H i ≤ y ∧ y ≤ top H i

lemma bottom_zero (H : ℕ → ℕ) : bottom H 0 = 1 := by simp [bottom]
lemma bottom_succ (H : ℕ → ℕ) (i : ℕ) : bottom H (i+1) = top H i+1 := by
  simp only [bottom,top,sum_range_succ]
  omega

lemma bottom_pos (H : ℕ → ℕ) (i : ℕ) : 0 < bottom H i := by unfold bottom; omega

lemma bottom_mono (H : ℕ → ℕ) : Monotone (bottom H) :=
  monotone_nat_of_le_succ (fun i => by rw [bottom_succ]; unfold top; omega)

lemma band_short {H : ℕ → ℕ} {n i y : ℕ} (hi : i < n) (inBand : band H i y) :
    0 < y ∧ y < bottom H n := by
  have ceil := bottom_mono H (show i+1 ≤ n by omega)
  rw [bottom_succ] at ceil
  have pos := bottom_pos H i
  exact ⟨by have := inBand.1; omega, by have := inBand.2; omega⟩

lemma band_unique_of_order {H : ℕ → ℕ} {i j y : ℕ} (lt : i < j)
    (a : band H i y) (b : band H j y) : False := by
  have m := bottom_mono H (show i+1 ≤ j by omega)
  rw [bottom_succ] at m
  obtain ⟨_,a⟩ := a
  obtain ⟨b,_⟩ := b
  omega

lemma band_unique {H : ℕ → ℕ} {i j y : ℕ} (a : band H i y) (b : band H j y) : i = j := by
  rcases lt_trichotomy i j with lt | same | gt
  · exact (band_unique_of_order lt a b).elim
  · exact same
  · exact (band_unique_of_order gt b a).elim

lemma band_exists (H : ℕ → ℕ) {n y : ℕ} (lo : 0 < y) (hi : y < bottom H n) :
    ∃ i < n, band H i y := by
  induction n with
  | zero => rw [bottom_zero] at hi; omega
  | succ n ih =>
    by_cases lower : y < bottom H n
    · obtain ⟨i,hi,band⟩ := ih lower
      exact ⟨i,by omega,band⟩
    · rw [bottom_succ] at hi
      exact ⟨n,by omega,by unfold band; omega⟩

lemma bottom_band (H : ℕ → ℕ) (i : ℕ) : band H i (bottom H i) := by
  unfold band top; omega

lemma top_band (H : ℕ → ℕ) (i : ℕ) : band H i (top H i) := by
  unfold band top; omega

lemma Y_odd (n : ℕ) (H : ℕ → ℕ) {i : ℕ} (hi : i ≤ n) :
    Y n H (2*i+1) = bottom H i := by
  unfold Y
  rw [if_neg (by omega)]
  split_ifs with last even
  · congr 1; omega
  · omega
  · rw [show (2*i+1-1)/2 = i by omega,Nat.add_zero]

lemma Y_even (n : ℕ) (H : ℕ → ℕ) {i : ℕ} (hi : i+1 ≤ n) :
    Y n H (2*i+2) = top H i := by
  unfold Y top
  rw [if_neg (by omega),if_neg (by omega),if_pos (by omega),show (2*i+2-1)/2 = i by omega]

lemma Y_zero (n : ℕ) (H : ℕ → ℕ) : Y n H 0 = 0 := by simp [Y]

lemma marked_in_grid (n : ℕ) (H : ℕ → ℕ) {j : ℕ} (hj : j ≤ 2*n+1) :
    Y n H j ≤ bottom H n ∧ ∀ x, live n H x (Y n H j) := by
  have options : j=0 ∨ (∃ i ≤ n, j=2*i+1) ∨ ∃ i < n, j=2*i+2 := by
    let i := (j-1)/2
    have residue := Nat.mod_lt (j-1) (show 0<2 by decide)
    by_cases z : j=0
    · exact Or.inl z
    · have cases : j=2*i+1 ∨ j=2*i+2 := by dsimp [i]; omega
      rcases cases with h | h
      · exact Or.inr (Or.inl ⟨i,by omega,h⟩)
      · exact Or.inr (Or.inr ⟨i,by omega,h⟩)
  rcases options with rfl | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · rw [Y_zero]; refine ⟨by omega,?_⟩
    intro x k hk bad
    have positive := bottom_pos H k
    have below := bad.2.1
    omega
  · rw [Y_odd n H hi]
    refine ⟨bottom_mono H hi,?_⟩
    intro x k hk bad
    have eq := band_unique (bottom_band H i) ⟨le_of_lt bad.2.1,le_of_lt bad.2.2⟩
    subst k
    exact (lt_irrefl _) bad.2.1
  · rw [Y_even n H (by omega)]
    have reach := band_short hi (top_band H i)
    refine ⟨by omega,?_⟩
    intro x k hk bad
    have eq := band_unique (top_band H i) ⟨le_of_lt bad.2.1,le_of_lt bad.2.2⟩
    subst k
    exact (lt_irrefl _) bad.2.2

lemma strip_adjacent (n : ℕ) (H : ℕ → ℕ) {i : ℕ} (hi : i ≤ n) :
    Y n H (2*i) + 1 = Y n H (2*i+1) := by
  rw [Y_odd n H hi]
  cases i with
  | zero => simp [Y_zero,bottom_zero]
  | succ k =>
    rw [show 2*(k+1) = 2*k+2 by omega,Y_even n H hi,bottom_succ]

lemma live_in_band_iff {n : ℕ} {H : ℕ → ℕ} {i x y : ℕ} (hi : i < n)
    (inBand : band H i y) :
    live n H x y ↔ x ≠ 2 ∨ y = bottom H i ∨ y = top H i := by
  constructor
  · intro alive
    have never := alive i hi
    obtain ⟨low,high⟩ := inBand
    by_cases notTwo : x ≠ 2
    · exact Or.inl notTwo
    · right
      push_neg at notTwo
      by_contra! neither
      exact never ⟨notTwo,by omega,by omega⟩
  · intro added k hk bad
    have eq := band_unique inBand ⟨le_of_lt bad.2.1,le_of_lt bad.2.2⟩
    subst k
    rcases added with notTwo | rfl | rfl
    · exact notTwo bad.1
    · exact (lt_irrefl _) bad.2.1
    · exact (lt_irrefl _) bad.2.2

abbrev Marked := Fin 4 → ℕ → Color
abbrev Coloring := ℕ → ℕ → Color

def leftMark (C : Marked) (j : ℕ) : Rung := (C 0 j,C 1 j)
def rightMark (C : Marked) (j : ℕ) : Rung := (C 3 j,C 2 j)

def holeEnds (C : Marked) (i : ℕ) : Ends :=
  ⟨leftMark C (2*i+1), leftMark C (2*i+2), rightMark C (2*i+1), rightMark C (2*i+2)⟩

def markRow (C : Marked) (mid : ℕ → Color) (x j : ℕ) : Color :=
  match x with
  | 0 => C 0 j
  | 1 => C 1 j
  | 2 => mid j
  | 3 => C 2 j
  | _ => C 3 j

structure RowsGood (n : ℕ) (C : Marked) (mid : ℕ → Color) : Prop where
  rows : ∀ j ≤ 2*n+1, ∀ x < 4, markRow C mid x j ≠ markRow C mid (x+1) j
  joins : ∀ i ≤ n, ∀ x ≤ 4, markRow C mid x (2*i) ≠ markRow C mid x (2*i+1)

def stackProper (n : ℕ) (H : ℕ → ℕ) (f : Coloring) : Prop :=
  ∀ x ≤ 4, ∀ y ≤ bottom H n, live n H x y →
    (x < 4 → live n H (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < bottom H n → live n H x (y+1) → f x y ≠ f x (y+1))

def writesMarks (n : ℕ) (H : ℕ → ℕ) (C : Marked) (f : Coloring) : Prop :=
  ∀ i : Fin 4, ∀ j ≤ 2*n+1, f (X i) (Y n H j) = C i j

def winding (H : ℕ → ℕ) (f : Coloring) (i : ℕ) : ℤ :=
  (∑ j ∈ range 2, (step (f (1+j) (bottom H i)) (f (2+j) (bottom H i)) -
    step (f (1+j) (top H i)) (f (2+j) (top H i)))) +
  (∑ j ∈ range (H i), (step (f 3 (bottom H i+j)) (f 3 (bottom H i+j+1)) -
    step (f 1 (bottom H i+j)) (f 1 (bottom H i+j+1))))

def stackFits (n : ℕ) {g : ℕ} (p : ℕ) (H : ℕ → ℕ)
    (group : ℕ → Fin g) (C : Marked) (z : ℕ → ℤ) : Prop :=
  ∃ f : Coloring, stackProper n H f ∧ writesMarks n H C f ∧
    ∃ shift : Fin g → ℤ, ∀ i < n, ∃ w : ℤ,
      (w-z i) % (p:ℤ) = (shift (group i)) % (p:ℤ) ∧ winding H f i = 6*w

def offsetFits (n : ℕ) {g : ℕ} (p : ℕ) (H : ℕ → ℕ)
    (group : ℕ → Fin g) (C : Marked) (z : ℕ → ℤ) : Prop :=
  ∃ mid, RowsGood n C mid ∧ ∃ shift : Fin g → ℤ, ∀ i < n, ∃ w : ℤ,
    (w-z i) % (p:ℤ) = (shift (group i)) % (p:ℤ) ∧ (holeEnds C i).realizes (H i) w

lemma markRow_X (C : Marked) (mid : ℕ → Color) (i : Fin 4) (j : ℕ) :
    markRow C mid (X i) j = C i j := by
  fin_cases i <;> rfl

lemma rows_good_ends {n : ℕ} {C : Marked} {mid : ℕ → Color}
    (rows : RowsGood n C mid) {i : ℕ} (hi : i < n) : (holeEnds C i).good :=
  ⟨rows.rows _ (by omega) 0 (by decide), rows.rows _ (by omega) 0 (by decide),
    (rows.rows _ (by omega) 3 (by decide)).symm, (rows.rows _ (by omega) 3 (by decide)).symm⟩

lemma winding_with_ends (H : ℕ → ℕ) (f : Coloring) (i : ℕ) (e : Ends)
    (lb : f 1 (bottom H i) = e.leftBottom.2) (lt : f 1 (top H i) = e.leftTop.2)
    (rb : f 3 (bottom H i) = e.rightBottom.2) (rt : f 3 (top H i) = e.rightTop.2)
    (bottom12 : f 1 (bottom H i) ≠ f 2 (bottom H i))
    (bottom23 : f 2 (bottom H i) ≠ f 3 (bottom H i))
    (top12 : f 1 (top H i) ≠ f 2 (top H i))
    (top23 : f 2 (top H i) ≠ f 3 (top H i)) :
    winding H f i = e.across +
      innerSum (H i) (fun j => (f 4 (bottom H i+j), f 3 (bottom H i+j))) -
      innerSum (H i) (fun j => (f 0 (bottom H i+j), f 1 (bottom H i+j))) := by
  have low := cross_exact _ _ _ bottom12 bottom23
  have high := cross_exact _ _ _ top12 top23
  rw [lb,rb] at low
  rw [lt,rt] at high
  unfold winding Ends.across innerSum
  simp only [sum_sub_distrib, sum_range_succ, sum_range_zero, zero_add,
    Nat.reduceAdd, Prod.snd, Nat.add_assoc]
  rw [lb,rb,lt,rt]
  omega

lemma stack_extract {n g p : ℕ} {H : ℕ → ℕ} {group : ℕ → Fin g}
    {C : Marked} {z : ℕ → ℤ} (source : stackFits n p H group C z) :
    offsetFits n p H group C z := by
  obtain ⟨f,proper,marks,shift,witness⟩ := source
  let mid := fun j => f 2 (Y n H j)
  have markEval (j : ℕ) (hj : j ≤ 2*n+1) (x : ℕ) (hx : x ≤ 4) :
      markRow C mid x j = f x (Y n H j) := by
    interval_cases x
    · exact (marks 0 j hj).symm
    · exact (marks 1 j hj).symm
    · rfl
    · exact (marks 2 j hj).symm
    · exact (marks 3 j hj).symm
  have rowGood : RowsGood n C mid := by
    constructor
    · intro j hj x hx
      have row := marked_in_grid n H hj
      rw [markEval j hj x (by omega),markEval j hj (x+1) (by omega)]
      exact (proper x (by omega) (Y n H j) row.1 (row.2 x)).1 hx (row.2 _)
    · intro j hj x hx
      have low := marked_in_grid n H (j:=2*j) (by omega)
      have high := marked_in_grid n H (j:=2*j+1) (by omega)
      have adjacent := strip_adjacent n H hj
      rw [markEval _ (by omega) x hx,markEval _ (by omega) x hx,←adjacent]
      rw [←adjacent] at high
      exact (proper x hx _ low.1 (low.2 x)).2 (by omega) (high.2 x)
  refine ⟨mid,rowGood,shift,?_⟩
  intro i hi
  obtain ⟨w,congruent,total⟩ := witness i hi
  refine ⟨w,congruent,?_⟩
  let l := fun j => (f 0 (bottom H i+j), f 1 (bottom H i+j))
  let r := fun j => (f 4 (bottom H i+j), f 3 (bottom H i+j))
  have inBand (j : ℕ) (hj : j ≤ H i) : band H i (bottom H i+j) := by unfold band top; omega
  have keep (j x : ℕ) (hj : j ≤ H i) (hx : x ≠ 2) :
      live n H x (bottom H i+j) := (live_in_band_iff hi (inBand j hj)).mpr (Or.inl hx)
  have inside (j : ℕ) (hj : j ≤ H i) : bottom H i+j < bottom H n :=
    (band_short hi (inBand j hj)).2
  have hLeft : pathProper (H i) l := by
    constructor
    · intro j hj
      exact (proper 0 (by decide) _ (by have := inside j hj; omega) (keep j 0 hj (by decide))).1
        (by decide) (keep j 1 hj (by decide))
    · intro j hj
      refine ⟨?_,?_⟩
      · have hor := proper 0 (by decide) (bottom H i+j) (by have := inside j (by omega); omega)
          (keep j 0 (by omega) (by decide))
        exact hor.2 (inside j (by omega)) (by simpa [Nat.add_assoc] using keep (j+1) 0 (by omega) (by decide))
      · have hor := proper 1 (by decide) (bottom H i+j) (by have := inside j (by omega); omega)
          (keep j 1 (by omega) (by decide))
        exact hor.2 (inside j (by omega)) (by simpa [Nat.add_assoc] using keep (j+1) 1 (by omega) (by decide))
  have hRight : pathProper (H i) r := by
    constructor
    · intro j hj
      exact ((proper 3 (by decide) _ (by have := inside j hj; omega) (keep j 3 hj (by decide))).1
        (by decide) (keep j 4 hj (by decide))).symm
    · intro j hj
      refine ⟨?_,?_⟩
      · have hor := proper 4 (by decide) (bottom H i+j) (by have := inside j (by omega); omega)
          (keep j 4 (by omega) (by decide))
        exact hor.2 (inside j (by omega)) (by simpa [Nat.add_assoc] using keep (j+1) 4 (by omega) (by decide))
      · have hor := proper 3 (by decide) (bottom H i+j) (by have := inside j (by omega); omega)
          (keep j 3 (by omega) (by decide))
        exact hor.2 (inside j (by omega)) (by simpa [Nat.add_assoc] using keep (j+1) 3 (by omega) (by decide))
  have atBottom (x : Fin 4) : f (X x) (bottom H i) = C x (2*i+1) := by
    rw [←Y_odd n H (show i ≤ n by omega)]
    exact marks _ _ (by omega)
  have atTop (x : Fin 4) : f (X x) (top H i) = C x (2*i+2) := by
    rw [←Y_even n H (show i+1 ≤ n by omega)]
    exact marks _ _ (by omega)
  have l0 : l 0 = (holeEnds C i).leftBottom :=
    Prod.ext (atBottom 0) (atBottom 1)
  have r0 : r 0 = (holeEnds C i).rightBottom :=
    Prod.ext (atBottom 3) (atBottom 2)
  have lH : l (H i) = (holeEnds C i).leftTop :=
    Prod.ext (atTop 0) (atTop 1)
  have rH : r (H i) = (holeEnds C i).rightTop :=
    Prod.ext (atTop 3) (atTop 2)
  refine ⟨l,r,hLeft,hRight,l0,lH,r0,rH,?_⟩
  rw [←total]
  symm
  apply winding_with_ends _ _ _ _ (atBottom 1) (atTop 1) (atBottom 2) (atTop 2)
  · rw [←Y_odd n H (show i ≤ n by omega)]
    have row := marked_in_grid n H (j:=2*i+1) (by omega)
    exact (proper 1 (by decide) _ row.1 (row.2 1)).1 (by decide) (row.2 2)
  · rw [←Y_odd n H (show i ≤ n by omega)]
    have row := marked_in_grid n H (j:=2*i+1) (by omega)
    exact (proper 2 (by decide) _ row.1 (row.2 2)).1 (by decide) (row.2 3)
  · rw [←Y_even n H (show i+1 ≤ n by omega)]
    have row := marked_in_grid n H (j:=2*i+2) (by omega)
    exact (proper 1 (by decide) _ row.1 (row.2 1)).1 (by decide) (row.2 2)
  · rw [←Y_even n H (show i+1 ≤ n by omega)]
    have row := marked_in_grid n H (j:=2*i+2) (by omega)
    exact (proper 2 (by decide) _ row.1 (row.2 2)).1 (by decide) (row.2 3)

structure Pieces (n : ℕ) (H : ℕ → ℕ) (C : Marked) where
  left : ℕ → ℕ → Rung
  right : ℕ → ℕ → Rung
  leftProper : ∀ i < n, pathProper (H i) (left i)
  rightProper : ∀ i < n, pathProper (H i) (right i)
  leftBottom : ∀ i < n, left i 0 = (holeEnds C i).leftBottom
  leftTop : ∀ i < n, left i (H i) = (holeEnds C i).leftTop
  rightBottom : ∀ i < n, right i 0 = (holeEnds C i).rightBottom
  rightTop : ∀ i < n, right i (H i) = (holeEnds C i).rightTop

noncomputable def holeAt (n : ℕ) (H : ℕ → ℕ) (y : ℕ) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if found : ∃ i < n, band H i y then Classical.choose found else 0

lemma holeAt_eq {n : ℕ} {H : ℕ → ℕ} {i y : ℕ} (hi : i < n) (hb : band H i y) :
    holeAt n H y = i := by
  classical
  have found : ∃ j < n, band H j y := ⟨i,hi,hb⟩
  unfold holeAt
  simp only [dif_pos found]
  exact band_unique (Classical.choose_spec found).2 hb

def paintRow (l r : Rung) (mid : Color) (x : ℕ) : Color :=
  match x with
  | 0 => l.1
  | 1 => l.2
  | 2 => mid
  | 3 => r.2
  | _ => r.1

def piecesMid (H : ℕ → ℕ) (mid : ℕ → Color) (i j : ℕ) : Color :=
  if j=0 then mid (2*i+1) else if j=H i then mid (2*i+2) else 0

noncomputable def filled {n : ℕ} {H : ℕ → ℕ} {C : Marked} (P : Pieces n H C)
    (mid : ℕ → Color) (x y : ℕ) : Color :=
  if y=0 then markRow C mid x 0
  else if y=bottom H n then markRow C mid x (2*n+1)
  else
    let i := holeAt n H y
    let j := y-bottom H i
    paintRow (P.left i j) (P.right i j) (piecesMid H mid i j) x

lemma filled_band {n : ℕ} {H : ℕ → ℕ} {C : Marked} (P : Pieces n H C)
    (mid : ℕ → Color) {i y : ℕ} (hi : i < n) (hb : band H i y) (x : ℕ) :
    filled P mid x y = paintRow (P.left i (y-bottom H i)) (P.right i (y-bottom H i))
      (piecesMid H mid i (y-bottom H i)) x := by
  have inside := band_short hi hb
  unfold filled
  rw [if_neg (by omega), if_neg (by omega), holeAt_eq hi hb]

lemma paint_marks (C : Marked) (mid : ℕ → Color) (j x : ℕ) :
    paintRow (leftMark C j) (rightMark C j) (mid j) x = markRow C mid x j := by
  rcases x with _ | _ | _ | _ | x <;> rfl

lemma filled_bottom {n : ℕ} {H : ℕ → ℕ} {C : Marked} (P : Pieces n H C)
    (mid : ℕ → Color) {i : ℕ} (hi : i < n) (x : ℕ) :
    filled P mid x (bottom H i) = markRow C mid x (2*i+1) := by
  rw [filled_band P mid hi (bottom_band H i), Nat.sub_self, P.leftBottom i hi, P.rightBottom i hi]
  simp only [piecesMid,ite_true,holeEnds]
  exact paint_marks C mid _ x

lemma filled_top {n : ℕ} {H : ℕ → ℕ} {C : Marked} (P : Pieces n H C)
    (mid : ℕ → Color) {i : ℕ} (hi : i < n) (height : 0 < H i) (x : ℕ) :
    filled P mid x (top H i) = markRow C mid x (2*i+2) := by
  rw [filled_band P mid hi (top_band H i),show top H i-bottom H i = H i by unfold top; omega,
    P.leftTop i hi,P.rightTop i hi]
  simp only [piecesMid,show H i ≠ 0 by omega,ite_false,ite_true,holeEnds]
  exact paint_marks C mid _ x

lemma filled_marks {n : ℕ} {H : ℕ → ℕ} {C : Marked} (P : Pieces n H C) (mid : ℕ → Color)
    (height : ∀ i < n, 2 ≤ H i) {j : ℕ} (hj : j ≤ 2*n+1) (x : ℕ) :
    filled P mid x (Y n H j) = markRow C mid x j := by
  have options : j=0 ∨ (∃ i ≤ n, j=2*i+1) ∨ ∃ i < n, j=2*i+2 := by
    let i := (j-1)/2
    have residue := Nat.mod_lt (j-1) (show 0<2 by decide)
    by_cases z : j=0
    · exact Or.inl z
    · have cases : j=2*i+1 ∨ j=2*i+2 := by dsimp [i]; omega
      rcases cases with h | h
      · exact Or.inr (Or.inl ⟨i,by omega,h⟩)
      · exact Or.inr (Or.inr ⟨i,by omega,h⟩)
  rcases options with rfl | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · simp [Y_zero,filled]
  · rw [Y_odd n H hi]
    rcases lt_or_eq_of_le hi with lt | rfl
    · exact filled_bottom P mid lt x
    · simp [filled,(bottom_pos H i).ne']
  · rw [Y_even n H (by omega)]
    have wide := height i hi
    exact filled_top P mid hi (by omega) x

lemma local_marks_proper {n : ℕ} {H : ℕ → ℕ} {C : Marked}
    {P : Pieces n H C} {mid : ℕ → Color} (rows : RowsGood n C mid)
    (size : ∀ i < n, 2 ≤ H i) {j x : ℕ} (hj : j ≤ 2*n+1) (hx : x < 4) :
    filled P mid x (Y n H j) ≠ filled P mid (x+1) (Y n H j) := by
  rw [filled_marks P mid size hj x, filled_marks P mid size hj (x+1)]
  exact rows.rows j hj x hx

lemma strip_proper_step {n : ℕ} {H : ℕ → ℕ} {C : Marked}
    {P : Pieces n H C} {mid : ℕ → Color} (rows : RowsGood n C mid)
    (size : ∀ i < n, 2 ≤ H i) {i x : ℕ} (hi : i ≤ n) (hx : x ≤ 4) :
    filled P mid x (Y n H (2*i)) ≠ filled P mid x (Y n H (2*i)+1) := by
  rw [strip_adjacent n H hi, filled_marks P mid size (by omega), filled_marks P mid size (by omega)]
  exact rows.joins i hi x hx

lemma filled_proper {n : ℕ} {H : ℕ → ℕ} {C : Marked} {P : Pieces n H C}
    {mid : ℕ → Color} (rows : RowsGood n C mid) (size : ∀ i < n, 2 ≤ H i) :
    stackProper n H (filled P mid) := by
  intro x hx y hy alive
  constructor
  · intro hx' neighbor
    by_cases y0 : y = 0
    · rw [y0,←Y_zero n H]
      exact local_marks_proper rows size (by omega) hx'
    by_cases yc : y = bottom H n
    · rw [yc,←Y_odd n H (i:=n) le_rfl]
      exact local_marks_proper rows size (by omega) hx'
    obtain ⟨i,hi,inBand⟩ := band_exists H (by omega) (show y < bottom H n by omega)
    by_cases yb : y = bottom H i
    · rw [yb,←Y_odd n H (show i ≤ n by omega)]
      exact local_marks_proper rows size (by omega) hx'
    by_cases yt : y = top H i
    · rw [yt,←Y_even n H (show i+1 ≤ n by omega)]
      exact local_marks_proper rows size (by omega) hx'
    have noCenter : x ≠ 2 := by
      rcases (live_in_band_iff hi inBand).mp alive with yes | b | t
      · exact yes
      · exact (yb b).elim
      · exact (yt t).elim
    have nextNoCenter : x+1 ≠ 2 := by
      rcases (live_in_band_iff hi inBand).mp neighbor with yes | b | t
      · exact yes
      · exact (yb b).elim
      · exact (yt t).elim
    have depth : y-bottom H i ≤ H i := by have high := inBand.2; unfold top at high; omega
    rw [filled_band P mid hi inBand, filled_band P mid hi inBand]
    have sides : x=0 ∨ x=3 := by omega
    rcases sides with rfl | rfl
    · exact (P.leftProper i hi).1 _ depth
    · exact ((P.rightProper i hi).1 _ depth).symm
  · intro hy' neighbor
    by_cases y0 : y=0
    · rw [y0,←Y_zero n H]
      exact strip_proper_step rows size (i:=0) (by omega) hx
    obtain ⟨i,hi,inBand⟩ := band_exists H (by omega) hy'
    by_cases yt : y = top H i
    · have even := Y_even n H (show i+1 ≤ n by omega)
      have geom : y = Y n H (2*(i+1)) := by
        rw [show 2*(i+1)=2*i+2 by omega,even,yt]
      rw [geom]
      exact strip_proper_step rows size (i:=i+1) (by omega) hx
    have head := inBand.1
    have tail := inBand.2
    have nextInBand : band H i (y+1) := ⟨by omega,by omega⟩
    have depth : y-bottom H i < H i := by unfold top at tail yt; omega
    have noCenter : x ≠ 2 := by
      intro equal
      have cur : y=bottom H i ∨ y=top H i :=
        ((live_in_band_iff hi inBand).mp alive).resolve_left (fun nope => nope equal)
      have succ : y+1=bottom H i ∨ y+1=top H i :=
        ((live_in_band_iff hi nextInBand).mp neighbor).resolve_left (fun nope => nope equal)
      have width := size i hi
      unfold top at cur succ
      omega
    rw [filled_band P mid hi inBand, filled_band P mid hi nextInBand,
      show y+1-bottom H i = y-bottom H i+1 by omega]
    have L := (P.leftProper i hi).2 _ depth
    have R := (P.rightProper i hi).2 _ depth
    interval_cases x
    · exact L.1
    · exact L.2
    · exact (noCenter rfl).elim
    · exact R.2
    · exact R.1

lemma read_piece {n : ℕ} {H : ℕ → ℕ} {C : Marked} (P : Pieces n H C)
    (mid : ℕ → Color) {i : ℕ} (hi : i < n) {j : ℕ} (hj : j ≤ H i) :
    (filled P mid 0 (bottom H i+j), filled P mid 1 (bottom H i+j)) = P.left i j ∧
    (filled P mid 4 (bottom H i+j), filled P mid 3 (bottom H i+j)) = P.right i j := by
  have inside : band H i (bottom H i+j) := by unfold band top; omega
  simp [filled_band P mid hi inside,paintRow]

lemma innerSum_congr {h : ℕ} {p q : ℕ → Rung} (eq : ∀ j ≤ h, p j = q j) :
    innerSum h p = innerSum h q := by
  unfold innerSum
  apply sum_congr rfl
  intro j hj
  have inside := mem_range.mp hj
  rw [eq j (by omega),eq (j+1) (by omega)]

lemma filled_winding {n : ℕ} {H : ℕ → ℕ} {C : Marked} {P : Pieces n H C}
    {mid : ℕ → Color} (rows : RowsGood n C mid) (size : ∀ i < n, 2 ≤ H i)
    {i : ℕ} (hi : i < n) :
    winding H (filled P mid) i = (holeEnds C i).across +
      innerSum (H i) (P.right i) - innerSum (H i) (P.left i) := by
  let e := holeEnds C i
  have b x : filled P mid x (bottom H i) = markRow C mid x (2*i+1) :=
    filled_bottom P mid hi x
  have ht := size i hi
  have t x : filled P mid x (top H i) = markRow C mid x (2*i+2) :=
    filled_top P mid hi (by omega) x
  have b12 : filled P mid 1 (bottom H i) ≠ filled P mid 2 (bottom H i) := by
    rw [b 1,b 2]
    exact rows.rows _ (by omega) 1 (by decide)
  have b23 : filled P mid 2 (bottom H i) ≠ filled P mid 3 (bottom H i) := by
    rw [b 2,b 3]
    exact rows.rows _ (by omega) 2 (by decide)
  have t12 : filled P mid 1 (top H i) ≠ filled P mid 2 (top H i) := by
    rw [t 1,t 2]
    exact rows.rows _ (by omega) 1 (by decide)
  have t23 : filled P mid 2 (top H i) ≠ filled P mid 3 (top H i) := by
    rw [t 2,t 3]
    exact rows.rows _ (by omega) 2 (by decide)
  rw [winding_with_ends H (filled P mid) i e (b 1) (t 1) (b 3) (t 3) b12 b23 t12 t23,
    innerSum_congr (fun j hj => (read_piece P mid hi hj).2),
    innerSum_congr (fun j hj => (read_piece P mid hi hj).1)]

end PEqualNP.Outside.L_lib_2646_aux.StackGeometry

namespace PEqualNP.Outside.L_lib_2646_aux.StackCount

open scoped BigOperators
noncomputable section

variable {W : Type*} [Fintype W] [DecidableEq W] {p : ℕ}

def reads (M : W → Fin p → ℝ) (w : W) (x : Fin p→ℝ) : ℝ :=
  ∑ t : Fin p, x t*M w t

def recovers (M : W → Fin p → ℝ) (A : Finset W) : Prop :=
  ∀ S : Finset W, S⊆A → S.card≤p-1 → ∀ y : W→ℝ,
    ∃ x : Fin p→ℝ, (∑ t, x t)=0 ∧ ∀ w∈S, reads M w x=y w

def misses (M : W → Fin p → ℝ) (A : Finset W) (i j : Fin p) : Finset W := by
  classical
  exact A.filter (fun w => M w i=0 ∧ M w j=0)

lemma misses_capacity {M : W → Fin p → ℝ} {A : Finset W} (recover : recovers M A) {i j : Fin p}
    (ne : i≠j) (pRoom : 2≤p) : (misses M A i j).card ≤ p-2 := by
  classical
  by_contra! many
  obtain ⟨S,sub,size⟩ := Finset.exists_subset_card_eq (s:=misses M A i j) (n:=p-1) (by omega)
  let remain : Finset (Fin p) := (Finset.univ.erase i).erase j
  let project : (remain→ℝ) →ₗ[ℝ] (S→ℝ) := {
    toFun := fun x w=>∑ t : remain, x t*M w.val t.val
    map_add' := by intro a b; ext w; simp [add_mul,Finset.sum_add_distrib]
    map_smul' := by intro c a; ext w; simp [Finset.mul_sum,mul_assoc] }
  have capacity : remain.card=p-2 := by
    dsimp only [remain]
    rw [Finset.card_erase_of_mem (by simp [ne.symm]),Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
    omega
  have onto : Function.Surjective project := by
    intro y
    let Y (w : W) : ℝ := if h : w∈S then y ⟨w,h⟩ else 0
    have sA : S⊆A := sub.trans (Finset.filter_subset _ _)
    obtain ⟨x,_,yes⟩ := recover S sA (le_of_eq size) Y
    refine ⟨fun t=>x t.val,funext fun w=>?_⟩
    have color : M w.val i=0 ∧ M w.val j=0 := (Finset.mem_filter.mp (sub w.property)).2
    change (∑ t : remain, x t.val * M w.val t.val)=y w
    calc
      _ = ∑ t∈remain, x t*M w.val t := by
        rw [Finset.univ_eq_attach remain]
        exact Finset.sum_attach remain (fun t=>x t*M w.val t)
      _ = reads M w.val x := by
        unfold reads
        apply Finset.sum_subset (Finset.subset_univ _)
        intro t _ missing
        have which : t=i ∨ t=j := by
          simp only [remain,Finset.mem_erase,Finset.mem_univ,and_true,not_and,not_not] at missing
          by_cases eq : t=j
          · exact Or.inr eq
          · exact Or.inl (missing eq)
        rcases which with rfl | rfl
        · simp [color.1]
        · simp [color.2]
      _ = y w := (yes w.val w.property).trans (dif_pos w.property)
  have dim := LinearMap.finrank_le_finrank_of_surjective (f:=project) onto
  have smaller : S.card≤remain.card := by simpa using dim
  omega

def cycleInterval (p w : ℕ) [NeZero p] (a : Fin p) : Finset (Fin p) :=
  (Finset.range w).image (fun j=>Fin.ofNat p (a.val+j))

def cycleNext (i : Fin p) [NeZero p] : Fin p := Fin.ofNat p (i.val+1)

lemma cycle_next_ne [NeZero p] (enough : 2≤p) (i : Fin p) : i≠cycleNext i := by
  intro eq
  have x := i.isLt
  have e := congrArg Fin.val eq
  change i.val=(i.val+1)%p at e
  by_cases h : i.val+1<p
  · rw [Nat.mod_eq_of_lt h] at e
    omega
  · have split : i.val+1=p := by omega
    rw [split,Nat.mod_self] at e
    omega

lemma cycle_succ_shift [NeZero p] (a : Fin p) (j : ℕ) :
    cycleNext (Fin.ofNat p (a.val+j))=Fin.ofNat p (a.val+(j+1)) := by
  apply Fin.ext
  change (((a.val+j)%p)+1)%p=(a.val+(j+1))%p
  rw [Nat.add_mod ((a.val+j)%p) 1,Nat.mod_mod,←Nat.add_mod,Nat.add_assoc]

lemma mod_one_wrap {a p : ℕ} (bound : a<2*p) :
    a%p=if a<p then a else a-p := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega : p≤a),Nat.mod_eq_of_lt (by omega : a-p<p)]

lemma interval_size [NeZero p] (a : Fin p) {w : ℕ} (bound : w≤p) :
    (cycleInterval p w a).card=w := by
  unfold cycleInterval
  rw [Finset.card_image_of_injOn,Finset.card_range]
  intro i hi j hj same
  have iLt := Finset.mem_range.mp hi
  have jLt := Finset.mem_range.mp hj
  have lim := a.isLt
  have eq := congrArg Fin.val same
  change (a.val+i)%p=(a.val+j)%p at eq
  rw [mod_one_wrap (by omega : a.val+i<2*p), mod_one_wrap (by omega : a.val+j<2*p)] at eq
  split_ifs at eq <;> omega

lemma consecutive_zeros_upper [NeZero p] {width : ℕ} (widthPos : 2≤width) (widthCap : width<p)
    {M : W→Fin p→ℝ} {A : Finset W} (recover : recovers M A)
    (coverage : ∀ w∈A, ∃ a : Fin p, ∀ i∈cycleInterval p width a, M w i=0) :
    A.card ≤ p*(p-2)/(width-1) := by
  classical
  let Bad (i : Fin p) := misses M A i (cycleNext i)
  let Used (w : W) := (Finset.univ : Finset (Fin p)).filter (fun i=>w∈Bad i)
  have perRow (w : W) (h : w∈A) : width-1 ≤ (Used w).card := by
    obtain ⟨a,takes⟩ := coverage w h
    have claim : cycleInterval p (width-1) a ⊆ Used w := by
      intro t ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      have less := Finset.mem_range.mp hi
      have first : Fin.ofNat p (a.val+i) ∈ cycleInterval p width a :=
        Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩
      have second : Fin.ofNat p (a.val+(i+1)) ∈ cycleInterval p width a :=
        Finset.mem_image.mpr ⟨i+1,Finset.mem_range.mpr (by omega),rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨h,takes _ first,?_⟩⟩
      rw [cycle_succ_shift]
      exact takes _ second
    simpa [interval_size a (by omega : width-1≤p)] using Finset.card_le_card claim
  have perPair (i : Fin p) : (Bad i).card≤p-2 :=
    misses_capacity recover (cycle_next_ne (by omega) i) (by omega)
  have swap : (∑ w∈A, (Used w).card) = ∑ i : Fin p, (Bad i).card := by
    have first (w : W) : (Used w).card = ∑ i : Fin p, (if w∈Bad i then 1 else 0) := by
      rw [Finset.sum_boole]
      simp [Used]
    have second (i : Fin p) :
        (Bad i).card = ∑ w∈A, (if w∈Bad i then 1 else 0) := by
      rw [Finset.sum_boole]
      have eq : A.filter (fun w=>w∈Bad i)=Bad i := by
        ext w
        simp only [Finset.mem_filter]
        exact ⟨And.right,fun h=>⟨(Finset.filter_subset _ _) h,h⟩⟩
      simp [eq]
    rw [Finset.sum_congr rfl (fun w _=>first w),Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _=>(second i).symm)
  apply (Nat.le_div_iff_mul_le (by omega : 0<width-1)).mpr
  calc
    A.card*(width-1) = ∑ _∈A, (width-1) := by simp
    _ ≤ ∑ w∈A, (Used w).card := Finset.sum_le_sum perRow
    _ = ∑ i : Fin p, (Bad i).card := swap
    _ ≤ ∑ _ : Fin p, (p-2) := Finset.sum_le_sum (fun i _=>perPair i)
    _ = p*(p-2) := by simp

section Zero
open scoped BigOperators

def compass (a b : Fin 3) : ℤ := if (a.val+1)%3=b.val then 1 else -1

lemma opposite (a b : Fin 3) (ne : a≠b) : compass a b+compass b a=0 := by
  revert a b
  decide

lemma step_lands (a b : Fin 3) (ne : a≠b) :
    ((a.val:ℤ)+compass a b)%3=b.val := by
  revert a b
  decide

def trackScore (f : ℕ→Fin 3) (h : ℕ) : ℤ :=
  ∑ j∈Finset.range h, compass (f j) (f (j+1))

lemma track_between (f : ℕ→Fin 3) (h : ℕ) : -(h:ℤ)≤trackScore f h ∧ trackScore f h≤h := by
  unfold trackScore
  have lower : ∀ j : ℕ, (-1:ℤ)≤compass (f j) (f (j+1)) := by intro j; unfold compass; split_ifs <;> norm_num
  have upper : ∀ j : ℕ, compass (f j) (f (j+1))≤(1:ℤ) := by intro j; unfold compass; split_ifs <;> norm_num
  constructor
  · calc
      _ = ∑ _ ∈ Finset.range h, (-1:ℤ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun j _=>lower j)
  · calc
      _ ≤ ∑ _ ∈ Finset.range h, (1:ℤ) := Finset.sum_le_sum (fun j _=>upper j)
      _ = _ := by simp

lemma track_lands (f : ℕ→Fin 3) (h : ℕ) (proper : ∀ j<h, f j≠f (j+1)) :
    ((f 0).val+trackScore f h)%3=(f h).val := by
  induction h with
  | zero =>
      have bound := (f 0).isLt
      have bound' : (0:ℤ)≤(f 0).val ∧ ((f 0).val:ℤ)<3 := by omega
      simp [trackScore,Int.emod_eq_of_lt bound'.1 bound'.2]
  | succ h ih =>
      have prev := ih (fun j l=>proper j (by omega))
      unfold trackScore at prev ⊢
      have one := step_lands (f h) (f (h+1)) (proper h (by omega))
      rw [Finset.sum_range_succ,←add_assoc,Int.add_emod,prev]
      have reduced : ((f h).val:ℤ)%3=(f h).val :=
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (f h).isLt)
      rw [Int.add_emod,reduced] at one
      exact one

lemma bounded_winding_track (f : ℕ→Fin 3) (n : ℕ) (proper : ∀ j<3*n, f j≠f (j+1))
    (first : f 0=0) (last : f (3*n)=1) :
    -(3*(n:ℤ))<trackScore f (3*n) ∧ trackScore f (3*n)<3*(n:ℤ) := by
  have e := track_lands f (3*n) proper
  rw [first,last] at e
  norm_num at e
  have bound := track_between f (3*n)
  push_cast at bound
  omega

def rowBase (h i : ℕ) := 1+i*(h+1)

def liveSlot (h m x y : ℕ) : Prop :=
  ∀ j<m, ¬(x=2 ∧ rowBase h j<y ∧ y<rowBase h j+h)

abbrev Mesh (h m : ℕ) := Fin 5 → Fin (rowBase h m+1) → Fin 3

def atCell {h m : ℕ} (g : Mesh h m) (x y : ℕ) : Fin 3 :=
  g (Fin.ofNat 5 x) (Fin.ofNat (rowBase h m+1) y)

def meshProper {h m : ℕ} (g : Mesh h m) : Prop :=
  ∀ x≤4, ∀ y≤rowBase h m,
    (¬liveSlot h m x y → atCell g x y=0) ∧
    (liveSlot h m x y →
      (x<4 → liveSlot h m (x+1) y → atCell g x y≠atCell g (x+1) y) ∧
      (y<rowBase h m → liveSlot h m x (y+1) → atCell g x y≠atCell g x (y+1)))

def meshMarks {h m : ℕ} (g : Mesh h m) : Prop :=
  ∀ x≤4, x≠2 →
    let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
    let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
    atCell g x 0=u ∧ atCell g x (rowBase h m)=b ∧
      ∀ j<m, atCell g x (rowBase h j)=b ∧ atCell g x (rowBase h j+h)=u

def meshRise {h m : ℕ} (g : Mesh h m) (i : ℕ) : ℤ :=
  let y := rowBase h i
  (∑ x∈Finset.range 2, (compass (atCell g (1+x) y) (atCell g (2+x) y) -
    compass (atCell g (1+x) (y+h)) (atCell g (2+x) (y+h)))) +
    (∑ j∈Finset.range h, (compass (atCell g 3 (y+j)) (atCell g 3 (y+j+1)) -
      compass (atCell g 1 (y+j)) (atCell g 1 (y+j+1))))

lemma rowBase_adjacent (h i : ℕ) : rowBase h (i+1)=rowBase h i+h+1 := by
  simp [rowBase,Nat.add_mul]
  omega

lemma rowBase_mono (h : ℕ) : Monotone (rowBase h) := by
  intro i j order
  have le := Nat.mul_le_mul_right (h+1) order
  unfold rowBase
  omega

lemma base_live (h m i x : ℕ) : liveSlot h m x (rowBase h i) := by
  rintro j _ ⟨_,above,below⟩
  by_cases order : j < i
  · have diff := rowBase_mono h (show j+1 ≤ i by omega)
    rw [rowBase_adjacent] at diff
    omega
  · have diff := rowBase_mono h (show i ≤ j by omega)
    omega

lemma roof_live (h m i x : ℕ) : liveSlot h m x (rowBase h i+h) := by
  rintro j _ ⟨_,above,below⟩
  by_cases order : i < j
  · have diff := rowBase_mono h (show i+1 ≤ j by omega)
    rw [rowBase_adjacent] at diff
    omega
  · have diff := rowBase_mono h (show j ≤ i by omega)
    omega

lemma roof_below {h m i : ℕ} (atI : i<m) : rowBase h i+h<rowBase h m := by
  have diff := rowBase_mono h (show i+1≤m by omega)
  rw [rowBase_adjacent] at diff
  omega

lemma side_live {h m x y : ℕ} (side : x≠2) : liveSlot h m x y :=
  fun _ _ law=>side law.1

lemma mesh_winding_bound {m n : ℕ} {g : Mesh (3*n) m} (good : meshProper g)
    (marked : meshMarks g) {i : ℕ} (hi : i<m) :
    -(6*(n:ℤ))<meshRise g i ∧ meshRise g i<6*(n:ℤ) := by
  let y := rowBase (3*n) i
  have below := roof_below (h:=3*n) hi
  change y+3*n<rowBase (3*n) m at below
  have left := (marked 1 (by decide) (by decide)).2.2 i hi
  have right := (marked 3 (by decide) (by decide)).2.2 i hi
  change atCell g 1 y=0 ∧ atCell g 1 (y+3*n)=1 at left
  change atCell g 3 y=0 ∧ atCell g 3 (y+3*n)=1 at right
  have edges (x : ℕ) (cap : x≤4) (side : x≠2) (j : ℕ) (lt : j<3*n) :
      atCell g x (y+j)≠atCell g x (y+(j+1)) := by
    rw [←Nat.add_assoc]
    exact ((good x cap (y+j) (by omega)).2 (side_live side)).2 (by omega) (side_live side)
  have leftBound := bounded_winding_track (fun j=>atCell g 1 (y+j)) n
    (edges 1 (by decide) (by decide)) (by simpa using left.1) left.2
  have rightBound := bounded_winding_track (fun j=>atCell g 3 (y+j)) n
    (edges 3 (by decide) (by decide)) (by simpa using right.1) right.2
  have lowNe : atCell g 1 y≠atCell g 2 y :=
    ((good 1 (by decide) y (by omega)).2 (base_live _ _ _ _)).1 (by decide) (base_live _ _ _ _)
  have highNe : atCell g 1 (y+3*n)≠atCell g 2 (y+3*n) :=
    ((good 1 (by decide) (y+3*n) (by omega)).2 (roof_live _ _ _ _)).1 (by decide) (roof_live _ _ _ _)
  have low := opposite _ _ lowNe
  have high := opposite _ _ highNe
  rw [left.1] at low
  rw [left.2] at high
  have horizontal :
      (∑ x∈Finset.range 2, (compass (atCell g (1+x) y) (atCell g (2+x) y) -
        compass (atCell g (1+x) (y+3*n)) (atCell g (2+x) (y+3*n))))=0 := by
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.reduceAdd]
    rw [left.1,left.2,right.1,right.2]
    omega
  have exactRise : meshRise g i =
      trackScore (fun j=>atCell g 3 (y+j)) (3*n) -
        trackScore (fun j=>atCell g 1 (y+j)) (3*n) := by
    unfold meshRise
    dsimp only
    rw [horizontal,zero_add,Finset.sum_sub_distrib]
    rfl
  rw [exactRise]
  omega

noncomputable def meshMass (n m : ℕ) [NeZero m] (w : Fin m→Fin (2*n)) (t : Fin (2*n)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun f : Mesh (3*n) m =>
    meshProper f ∧ meshMarks f ∧
      ∀ i<m, meshRise f i % (6*((2*n:ℕ):ℤ)) =
        (6*((n:ℤ)-(w (Fin.ofNat m i)).val+t.val)) % (6*((2*n:ℕ):ℤ)))).card

lemma zero_phase {n m : ℕ} [NeZero m] (positive : 0<n) (w : Fin m→Fin (2*n)) (t : Fin (2*n))
    (taken : t∈Finset.univ.image w) : meshMass n m w t=0 := by
  classical
  obtain ⟨i,_,eq⟩ := Finset.mem_image.mp taken
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro g hg
  obtain ⟨_,rule,marks,res⟩ := Finset.mem_filter.mp hg
  have bound := mesh_winding_bound rule marks i.isLt
  have rise := res i.val i.isLt
  have addr : Fin.ofNat m i.val=i := by apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt
  rw [addr,eq] at rise
  let N := (6:ℤ)*n
  have pos : 0<N := by dsimp [N]; positivity
  have sum : 6*((2*n:ℕ):ℤ)=2*N := by dsimp [N]; push_cast; ring
  rw [sum,show 6*((n:ℤ)-t.val+t.val)=N by dsimp [N]; ring, Int.emod_eq_of_lt pos.le (by omega : N<2*N)] at rise
  change -N<meshRise g i.val ∧ meshRise g i.val<N at bound
  by_cases raised : 0≤meshRise g i.val
  · rw [Int.emod_eq_of_lt raised (by omega : meshRise g i.val<2*N)] at rise
    omega
  · have lo : 0 ≤ meshRise g i.val+2*N := by omega
    have high : meshRise g i.val+2*N < 2*N := by omega
    have unwrapped : meshRise g i.val % (2*N)=meshRise g i.val+2*N := by
      calc
        _ = (meshRise g i.val+2*N) % (2*N) := by simp [Int.add_emod]
        _ = _ := Int.emod_eq_of_lt lo high
    rw [unwrapped] at rise
    omega

end Zero

namespace Stack

open PEqualNP.Outside.L_lib_2646_aux.StackGeometry

def flat (h : ℕ) : ℕ→ℕ := fun _=>h

lemma flat_base (h i : ℕ) : bottom (flat h) i=rowBase h i := by
  induction i with
  | zero => simp [bottom_zero,rowBase]
  | succ i ih =>
    rw [bottom_succ,top,ih,rowBase_adjacent]
    rfl

lemma flat_roof (h i : ℕ) : top (flat h) i=rowBase h i+h := by
  rw [top,flat_base]
  rfl

lemma flat_live (h m x y : ℕ) :
    live m (flat h) x y ↔ liveSlot h m x y := by
  simp only [live,liveSlot,flat_base,flat_roof]

lemma actual_cell {h m : ℕ} (g : Mesh h m) (x : Fin 5) (y : Fin (rowBase h m+1)) :
    atCell g x.val y.val=g x y := by
  simp [atCell,Fin.ofNat_val_eq_self]

def upperMark (x : ℕ) : Fin 3 := if x=0 ∨ x=4 then 0 else 1
def lowerMark (x : ℕ) : Fin 3 := if x=0 ∨ x=4 then 1 else 0

def prescribed : Marked := fun i j=>if j%2=0 then upperMark (X i) else lowerMark (X i)

lemma marked_bottom (i : ℕ) :
    (holeEnds prescribed i).leftBottom=(1,0) ∧ (holeEnds prescribed i).rightBottom=(1,0) := by
  have odd : (2*i+1)%2≠0 := by omega
  simp [holeEnds,leftMark,rightMark,prescribed,odd,X,lowerMark]

lemma marked_top (i : ℕ) :
    (holeEnds prescribed i).leftTop=(0,1) ∧ (holeEnds prescribed i).rightTop=(0,1) := by
  have even : (2*i+2)%2=0 := by omega
  simp [holeEnds,leftMark,rightMark,prescribed,even,X,upperMark]

def borders (h : ℕ) (L : Fin (h+1)→Rung) : Prop :=
  pathProper h (fun j=>L (Fin.ofNat (h+1) j)) ∧
  L 0=(1,0) ∧ L (Fin.last h)=(0,1)

abbrev Track (h : ℕ) := {L : Fin (h+1)→Rung // borders h L}

noncomputable instance (h : ℕ) : Fintype (Track h) := Fintype.ofFinite _

lemma finite_offset {h : ℕ} {j : ℕ} (cap : j≤h) :
    (Fin.ofNat (h+1) j).val=j :=
  Nat.mod_eq_of_lt (by omega)

def outerLane : Bool→ℕ | false=>0 | true=>4
def innerLane : Bool→ℕ | false=>1 | true=>3

def sampleTrack {h m : ℕ} (g : Mesh h m) (i : Fin m) (right : Bool) :
    Fin (h+1)→Rung := fun j=>
  (atCell g (outerLane right) (rowBase h i.val+j.val),atCell g (innerLane right) (rowBase h i.val+j.val))

lemma track_reading {h m : ℕ} {g : Mesh h m} (rule : meshProper g) (marks : meshMarks g)
    (i : Fin m) (right : Bool) : borders h (sampleTrack g i right) := by
  classical
  have p := roof_below (h:=h) i.isLt
  have outer : outerLane right≤4 := by cases right <;> decide
  have inner : innerLane right≤4 := by cases right <;> decide
  have outerside : outerLane right≠2 := by cases right <;> decide
  have innerside : innerLane right≠2 := by cases right <;> decide
  have inside (j : ℕ) (cap : j≤h) : rowBase h i.val+j<rowBase h m := by omega
  have hEdge (j : ℕ) (cap : j≤h) :
      atCell g (outerLane right) (rowBase h i.val+j) ≠
        atCell g (innerLane right) (rowBase h i.val+j) := by
    cases right
    · exact ((rule 0 (by decide) _ (by have := inside j cap; omega)).2 (side_live (by decide))).1
        (by decide) (side_live (by decide))
    · exact (((rule 3 (by decide) _ (by have := inside j cap; omega)).2 (side_live (by decide))).1
        (by decide) (side_live (by decide))).symm
  have vEdge (x j : ℕ) (side : x≠2) (capX : x≤4) (capJ : j<h) :
      atCell g x (rowBase h i.val+j) ≠ atCell g x (rowBase h i.val+(j+1)) := by
    rw [←Nat.add_assoc]
    exact ((rule x capX _ (by have := inside j (by omega); omega)).2 (side_live side)).2
      (inside j (by omega)) (side_live side)
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro j cap
    change atCell g (outerLane right) (rowBase h i.val+(Fin.ofNat (h+1) j).val) ≠
      atCell g (innerLane right) (rowBase h i.val+(Fin.ofNat (h+1) j).val)
    rw [finite_offset cap]
    exact hEdge j cap
  · intro j cap
    unfold consecutive sampleTrack
    simp only [finite_offset (by omega : j≤h),finite_offset (by omega : j+1≤h)]
    exact ⟨vEdge _ _ outerside outer cap,vEdge _ _ innerside inner cap⟩
  · have a := (marks (outerLane right) outer outerside).2.2 _ i.isLt
    have b := (marks (innerLane right) inner innerside).2.2 _ i.isLt
    cases right <;> exact Prod.ext a.1 b.1
  · have a := (marks (outerLane right) outer outerside).2.2 _ i.isLt
    have b := (marks (innerLane right) inner innerside).2.2 _ i.isLt
    cases right <;> exact Prod.ext a.2 b.2

def centerGood (z : Fin 3×Fin 3) : Prop := z.1≠1 ∧ z.2≠0 ∧ z.1≠z.2

instance (z : Fin 3×Fin 3) : Decidable (centerGood z) := inferInstanceAs (Decidable (_∧_∧_))

abbrev Middle := {z : Fin 3×Fin 3 // centerGood z}

lemma center_card : Fintype.card Middle=3 := by decide

def sampleMid {h m : ℕ} (g : Mesh h m) (i : Fin (m+1)) : Fin 3×Fin 3 :=
  (atCell g 2 (rowBase h i.val-1),atCell g 2 (rowBase h i.val))

lemma center_reading {h m : ℕ} {g : Mesh h m} (rule : meshProper g) (marks : meshMarks g)
    (i : Fin (m+1)) : centerGood (sampleMid g i) := by
  have q := i.isLt
  let lower := rowBase h i.val-1
  let upper := rowBase h i.val
  have yUp : upper≤rowBase h m := rowBase_mono h (by omega)
  have above : lower+1=upper := by dsimp [lower,upper,rowBase]; omega
  have liveU : liveSlot h m 2 upper := base_live _ _ _ _
  have liveL : liveSlot h m 2 lower := by
    by_cases bottomGrid : i.val=0
    · have x : lower=0 := by simp [lower,bottomGrid,rowBase]
      rw [x]
      exact fun j _ e=>by omega
    · have natural : i.val-1+1=i.val := by omega
      have x : lower=rowBase h (i.val-1)+h := by
        have eq := rowBase_adjacent h (i.val-1)
        rw [natural] at eq
        dsimp [lower]
        omega
      rw [x]
      exact roof_live _ _ _ _
  have uColor : atCell g 1 upper=0 := by
    by_cases last : i.val=m
    · change atCell g 1 (rowBase h i.val)=0
      rw [last]
      exact (marks 1 (by decide) (by decide)).2.1
    · exact ((marks 1 (by decide) (by decide)).2.2 _ (by omega : i.val<m)).1
  have lColor : atCell g 1 lower=1 := by
    by_cases first : i.val=0
    · have x : lower=0 := by simp [lower,first,rowBase]
      rw [x]
      exact (marks 1 (by decide) (by decide)).1
    · have natural : i.val-1+1=i.val := by omega
      have x : lower=rowBase h (i.val-1)+h := by
        have eq := rowBase_adjacent h (i.val-1)
        rw [natural] at eq
        dsimp [lower]
        omega
      rw [x]
      exact ((marks 1 (by decide) (by decide)).2.2 _ (by omega : i.val-1<m)).2
  have lNe := (((rule 1 (by decide) lower (by omega)).2 (side_live (by decide))).1 (by decide) liveL).symm
  have uNe := (((rule 1 (by decide) upper yUp).2 (side_live (by decide))).1 (by decide) liveU).symm
  have vNe := ((rule 2 (by decide) lower (by omega)).2 liveL).2 (by omega)
    (by rw [above]; exact liveU)
  rw [lColor] at lNe
  rw [uColor] at uNe
  rw [above] at vNe
  exact ⟨lNe,uNe,vNe⟩

abbrev ReadyMesh (h m : ℕ) := {g : Mesh h m // meshProper g ∧ meshMarks g}
abbrev MeshParts (h m : ℕ) := (Fin m→Track h×Track h) × (Fin (m+1)→Middle)

def readMesh {h m : ℕ} (g : ReadyMesh h m) : MeshParts h m :=
  (fun i=> (⟨sampleTrack g.val i false,track_reading g.property.1 g.property.2 i false⟩,
     ⟨sampleTrack g.val i true,track_reading g.property.1 g.property.2 i true⟩),
   fun i=>⟨sampleMid g.val i,center_reading g.property.1 g.property.2 i⟩)

end Stack

namespace Stack

open PEqualNP.Outside.L_lib_2646_aux.StackGeometry

def centerPaint {m : ℕ} (d : Fin (m+1)→Middle) (j : ℕ) : Fin 3 :=
  if fit : j/2 < m+1 then
    if j%2=0 then (d ⟨j/2,fit⟩).val.1 else (d ⟨j/2,fit⟩).val.2
  else 0

lemma center_even {m : ℕ} (d : Fin (m+1)→Middle) (i : Fin (m+1)) :
    centerPaint d (2*i.val)=(d i).val.1 := by
  unfold centerPaint
  have e : (2*i.val)/2=i.val := by omega
  simp [e,i.isLt,show (2*i.val)%2=0 by omega]

lemma center_odd {m : ℕ} (d : Fin (m+1)→Middle) (i : Fin (m+1)) :
    centerPaint d (2*i.val+1)=(d i).val.2 := by
  unfold centerPaint
  have e : (2*i.val+1)/2=i.val := by omega
  simp [e,i.isLt,show (2*i.val+1)%2≠0 by omega]

lemma center_rows {m : ℕ} (d : Fin (m+1)→Middle) :
    RowsGood m prescribed (centerPaint d) := by
  constructor
  · intro j fit x hx
    let i : Fin (m+1) := ⟨j/2,by omega⟩
    obtain ⟨one,zero,pair⟩ := (d i).property
    by_cases parity : j%2=0
    · have e : j=2*i.val := by dsimp [i]; omega
      rw [e]
      interval_cases x <;>
        simp [markRow,prescribed,X,upperMark,center_even,show (2*i.val)%2=0 by omega] <;>
        first | exact one | exact one.symm
    · have e : j=2*i.val+1 := by dsimp [i]; omega
      rw [e]
      interval_cases x <;>
        simp [markRow,prescribed,X,lowerMark,center_odd,show (2*i.val+1)%2≠0 by omega] <;>
        first | exact zero | exact zero.symm
  · intro i hi x hx
    let t : Fin (m+1) := ⟨i,by omega⟩
    change markRow prescribed (centerPaint d) x (2*t.val) ≠
      markRow prescribed (centerPaint d) x (2*t.val+1)
    obtain ⟨one,zero,unequal⟩ := (d t).property
    interval_cases x <;>
      simp [markRow,prescribed,X,upperMark,lowerMark,center_even,center_odd,
        show (2*t.val)%2=0 by omega,show (2*t.val+1)%2≠0 by omega] <;>
      exact unequal

lemma y_even {m h : ℕ} (i : Fin (m+1)) :
    Y m (flat h) (2*i.val)=rowBase h i.val-1 := by
  have fit := i.isLt
  by_cases base : i.val=0
  · simp [base,Y_zero,rowBase]
  · have index : 2*i.val=2*(i.val-1)+2 := by omega
    rw [index,Y_even m (flat h) (show i.val-1+1≤m by omega),flat_roof]
    have adjacent := rowBase_adjacent h (i.val-1)
    rw [show i.val-1+1=i.val by omega] at adjacent
    omega

lemma y_odd {m h : ℕ} (i : Fin (m+1)) :
    Y m (flat h) (2*i.val+1)=rowBase h i.val := by
  rw [Y_odd m (flat h) (show i.val≤m by have := i.isLt; omega),flat_base]

def trackAt {h : ℕ} (l : Track h) (j : ℕ) : Rung := l.val (Fin.ofNat (h+1) j)

lemma track_last {h : ℕ} (l : Track h) : trackAt l h=(0,1) := by
  unfold trackAt
  rw [show Fin.ofNat (h+1) h = Fin.last h by apply Fin.ext; exact finite_offset (Nat.le_refl h)]
  exact l.property.2.2

def chooseTrack {h m : ℕ} (d : Fin m→Track h×Track h) (right : Bool)
    (i j : ℕ) : Rung :=
  if hi : i < m then trackAt (if right then (d ⟨i,hi⟩).2 else (d ⟨i,hi⟩).1) j else (0,1)

lemma choose_track {h m : ℕ} (d : Fin m→Track h×Track h) (i : Fin m) (j : ℕ) :
    chooseTrack d false i.val j=trackAt (d i).1 j ∧ chooseTrack d true i.val j=trackAt (d i).2 j := by
  simp [chooseTrack,i.isLt]

def pieces {h m : ℕ} (d : Fin m→Track h×Track h) : Pieces m (flat h) prescribed where
  left := chooseTrack d false
  right := chooseTrack d true
  leftProper := by
    intro i hi
    change pathProper h (chooseTrack d false i)
    have chosen : chooseTrack d false i = trackAt (d ⟨i,hi⟩).1 := by
      funext j
      simp [chooseTrack,hi]
    rw [chosen]
    exact (d ⟨i,hi⟩).1.property.1
  rightProper := by
    intro i hi
    change pathProper h (chooseTrack d true i)
    have chosen : chooseTrack d true i = trackAt (d ⟨i,hi⟩).2 := by
      funext j
      simp [chooseTrack,hi]
    rw [chosen]
    exact (d ⟨i,hi⟩).2.property.1
  leftBottom := by
    intro i hi
    rw [(marked_bottom i).1]
    simpa [chooseTrack,hi,trackAt] using (d ⟨i,hi⟩).1.property.2.1
  leftTop := by
    intro i hi
    rw [(marked_top i).1]
    simp [chooseTrack,hi,flat,track_last]
  rightBottom := by
    intro i hi
    rw [(marked_bottom i).2]
    simpa [chooseTrack,hi,trackAt] using (d ⟨i,hi⟩).2.property.2.1
  rightTop := by
    intro i hi
    rw [(marked_top i).2]
    simp [chooseTrack,hi,flat,track_last]

noncomputable def paintMesh {h m : ℕ} (d : MeshParts h m) : Mesh h m :=
  fun x y=>filled (pieces d.1) (centerPaint d.2) x.val y.val

lemma paint_at {h m : ℕ} (d : MeshParts h m) {x y : ℕ} (hx : x≤4) (hy : y≤rowBase h m) :
    atCell (paintMesh d) x y=filled (pieces d.1) (centerPaint d.2) x y := by
  change filled (pieces d.1) (centerPaint d.2) (x%5) (y%(rowBase h m+1)) = _
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

lemma legal_paint {h m : ℕ} (large : 2≤h) (d : MeshParts h m) : meshProper (paintMesh d) := by
  classical
  intro x hx y hy
  constructor
  · intro blocked
    have hole : ∃ i < m, x=2 ∧ rowBase h i<y ∧ y<rowBase h i+h := by
      by_contra! G
      exact blocked (fun i small ⟨eq,start,finish⟩=>Nat.not_lt_of_ge (G i small eq start) finish)
    obtain ⟨i,inside,rfl,above,below⟩ := hole
    have b : band (flat h) i y := by
      unfold band
      rw [flat_base,flat_roof]
      exact ⟨by omega,by omega⟩
    rw [paint_at d hx hy,filled_band (pieces d.1) (centerPaint d.2) inside b]
    simp only [paintRow,piecesMid]
    rw [flat_base,flat,if_neg (by omega),if_neg (by omega)]
  · intro alive
    have good := filled_proper (P:=pieces d.1) (center_rows d.2) (fun _ _=>large)
    have val := good x hx y (by simpa [flat_base] using hy) ((flat_live ..).mpr alive)
    refine ⟨?_,?_⟩
    · intro e near
      rw [paint_at d hx hy,paint_at d (by omega) hy]
      exact val.1 e ((flat_live ..).mpr near)
    · intro e near
      rw [paint_at d hx hy,paint_at d hx (by omega)]
      exact val.2 (by rwa [flat_base]) ((flat_live ..).mpr near)

lemma painted_marks {h m : ℕ} (large : 2≤h) (d : MeshParts h m) : meshMarks (paintMesh d) := by
  intro x hx no
  have existsLane : ∃ i : Fin 4, X i=x := by
    interval_cases x
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact (no rfl).elim
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  obtain ⟨lane,rfl⟩ := existsLane
  have whereMark (j : ℕ) (jBound : j≤2*m+1) :
      atCell (paintMesh d) (X lane) (Y m (flat h) j)=prescribed lane j := by
    have fit := (marked_in_grid m (flat h) jBound).1
    rw [flat_base] at fit
    rw [paint_at d hx fit]
    have this := filled_marks (pieces d.1) (centerPaint d.2) (fun _ _=>large) jBound (X lane)
    rwa [markRow_X] at this
  refine ⟨?_,?_,?_⟩
  · have base := whereMark 0 (by omega)
    simpa [Y_zero,prescribed,upperMark] using base
  · have roof := whereMark (2*m+1) (by omega)
    rw [Y_odd m (flat h) (Nat.le_refl m),flat_base] at roof
    simpa [prescribed,lowerMark,show (2*m+1)%2≠0 by omega] using roof
  · intro i hi
    have low := whereMark (2*i+1) (by omega)
    have high := whereMark (2*i+2) (by omega)
    rw [Y_odd m (flat h) (show i≤m by omega),flat_base] at low
    rw [Y_even m (flat h) (show i+1≤m by omega),flat_roof] at high
    exact ⟨by simpa [prescribed,lowerMark,show (2*i+1)%2≠0 by omega] using low,
      by simpa [prescribed,upperMark,show (2*i+2)%2=0 by omega] using high⟩

noncomputable def makeMesh {h m : ℕ} (large : 2≤h) (d : MeshParts h m) : ReadyMesh h m :=
  ⟨paintMesh d,legal_paint large d,painted_marks large d⟩

end Stack

namespace Stack

open PEqualNP.Outside.L_lib_2646_aux.StackGeometry

lemma read_made {h m : ℕ} (large : 2≤h) (d : MeshParts h m) :
    readMesh (makeMesh large d)=d := by
  have trackPair (i : Fin m) (j : Fin (h+1)) :
      sampleTrack (paintMesh d) i false j=(d.1 i).1.val j ∧
        sampleTrack (paintMesh d) i true j=(d.1 i).2.val j := by
    have jh := j.isLt
    have under := roof_below (h:=h) i.isLt
    have fit : rowBase h i.val+j.val≤rowBase h m := by omega
    have e := read_piece (pieces d.1) (centerPaint d.2) i.isLt (by omega : j.val≤h)
    rw [flat_base] at e
    have chosen := choose_track d.1 i j.val
    change (filled _ _ 0 _ , filled _ _ 1 _) = chooseTrack d.1 false i.val j.val ∧
      (filled _ _ 4 _ , filled _ _ 3 _) = chooseTrack d.1 true i.val j.val at e
    simp only [sampleTrack,outerLane,innerLane,paint_at d (by decide : (0:ℕ)≤4) fit,
      paint_at d (by decide : (1:ℕ)≤4) fit,paint_at d (by decide : (4:ℕ)≤4) fit,
      paint_at d (by decide : (3:ℕ)≤4) fit]
    simpa only [chosen.1,chosen.2,trackAt,Fin.ofNat_val_eq_self] using e
  have centerPair (i : Fin (m+1)) : sampleMid (paintMesh d) i=(d.2 i).val := by
    unfold sampleMid
    apply Prod.ext
    · have fit : 2*i.val≤2*m+1 := by have := i.isLt; omega
      have located := (marked_in_grid m (flat h) fit).1
      rw [y_even i,flat_base] at located
      have mark := filled_marks (pieces d.1) (centerPaint d.2) (fun _ _=>large) fit 2
      rw [y_even i] at mark
      change _ = centerPaint d.2 (2*i.val) at mark
      dsimp only
      rw [paint_at d (by decide) located,mark,center_even]
    · have fit : 2*i.val+1≤2*m+1 := by have := i.isLt; omega
      have located := (marked_in_grid m (flat h) fit).1
      rw [y_odd i,flat_base] at located
      have mark := filled_marks (pieces d.1) (centerPaint d.2) (fun _ _=>large) fit 2
      rw [y_odd i] at mark
      change _ = centerPaint d.2 (2*i.val+1) at mark
      dsimp only
      rw [paint_at d (by decide) located,mark,center_odd]
  apply Prod.ext
  · funext i
    apply Prod.ext
    · apply Subtype.ext
      funext j
      exact (trackPair i j).1
    · apply Subtype.ext
      funext j
      exact (trackPair i j).2
  · funext i
    apply Subtype.ext
    exact centerPair i

lemma read_mesh_injective {h m : ℕ} : Function.Injective (@readMesh h m) := by
  intro g f eq
  have middle (i : Fin (m+1)) : sampleMid g.val i=sampleMid f.val i :=
    congrArg (fun d : MeshParts h m=>(d.2 i).val) eq
  have col (i : Fin m) (j : Fin (h+1)) (b : Bool) :
      sampleTrack g.val i b j=sampleTrack f.val i b j := by
    cases b
    · exact congrArg (fun d : MeshParts h m=>(d.1 i).1.val j) eq
    · exact congrArg (fun d : MeshParts h m=>(d.1 i).2.val j) eq
  apply Subtype.ext
  funext x y
  rw [←actual_cell g.val x y,←actual_cell f.val x y]
  let r := x.val
  let s := y.val
  have rCap : r≤4 := by have := x.isLt; omega
  have sCap : s≤rowBase h m := by have := y.isLt; omega
  change atCell g.val r s=atCell f.val r s
  by_cases bottomGrid : s=0
  · rw [bottomGrid]
    by_cases center : r=2
    · rw [center]
      have ms := congrArg Prod.fst (middle (0:Fin (m+1)))
      simpa [sampleMid,rowBase] using ms
    · exact ((g.property.2 r rCap center).1).trans ((f.property.2 r rCap center).1).symm
  by_cases topGrid : s=rowBase h m
  · rw [topGrid]
    by_cases center : r=2
    · rw [center]
      exact congrArg Prod.snd (middle (Fin.last m))
    · exact ((g.property.2 r rCap center).2.1).trans ((f.property.2 r rCap center).2.1).symm
  obtain ⟨i,hi,bandInfo⟩ := band_exists (flat h) (show 0<s by omega)
    (show s<bottom (flat h) m by rw [flat_base]; omega)
  unfold band at bandInfo
  rw [flat_base,flat_roof] at bandInfo
  let i' : Fin m := ⟨i,hi⟩
  let j : Fin (h+1) := ⟨s-rowBase h i,by have := bandInfo.2; omega⟩
  have position : rowBase h i'.val+j.val=s := by dsimp [i',j]; have := bandInfo.1; omega
  interval_cases r
  · have e := congrArg Prod.fst (col i' j false)
    simpa only [sampleTrack,outerLane,position] using e
  · have e := congrArg Prod.snd (col i' j false)
    simpa only [sampleTrack,innerLane,position] using e
  · by_cases base : s=rowBase h i
    · rw [base]
      exact congrArg Prod.snd (middle i'.castSucc)
    · by_cases roof : s=rowBase h i+h
      · rw [roof]
        have e := congrArg Prod.fst (middle i'.succ)
        change atCell g.val 2 (rowBase h (i+1)-1)=atCell f.val 2 (rowBase h (i+1)-1) at e
        rwa [rowBase_adjacent,show rowBase h i+h+1-1=rowBase h i+h by omega] at e
      · have dead : ¬liveSlot h m 2 s := by
          exact fun live=>live i hi ⟨rfl,by have := bandInfo.1; omega,by have := bandInfo.2; omega⟩
        exact ((g.property.1 2 (by decide) s sCap).1 dead).trans
          ((f.property.1 2 (by decide) s sCap).1 dead).symm
  · have e := congrArg Prod.snd (col i' j true)
    simpa only [sampleTrack,innerLane,position] using e
  · have e := congrArg Prod.fst (col i' j true)
    simpa only [sampleTrack,outerLane,position] using e

noncomputable def meshIso (h m : ℕ) (large : 2≤h) : ReadyMesh h m ≃ MeshParts h m :=
  Equiv.ofBijective readMesh ⟨read_mesh_injective,fun d=>⟨makeMesh large d,read_made large d⟩⟩

end Stack

namespace Stack

open PEqualNP.Outside.L_lib_2646_aux.StackGeometry
open scoped BigOperators

def tracksRise {h : ℕ} (d : Track h×Track h) : ℤ :=
  innerSum h (trackAt d.2)-innerSum h (trackAt d.1)

lemma paint_rise {h m : ℕ} (large : 2≤h) (d : MeshParts h m) (i : Fin m) :
    meshRise (paintMesh d) i.val=tracksRise (d.1 i) := by
  let f := filled (pieces d.1) (centerPaint d.2)
  have below := roof_below (h:=h) i.isLt
  have congruent : meshRise (paintMesh d) i.val=winding (flat h) f i.val := by
    unfold meshRise winding
    rw [flat_base,flat_roof]
    dsimp only [flat]
    apply congrArg₂ (·+·)
    · apply Finset.sum_congr rfl
      intro x hx
      have cap := Finset.mem_range.mp hx
      rw [paint_at d (by omega : 1+x≤4) (by omega : rowBase h i.val≤rowBase h m),
        paint_at d (by omega : 2+x≤4) (by omega : rowBase h i.val≤rowBase h m),
        paint_at d (by omega : 1+x≤4) below.le,
        paint_at d (by omega : 2+x≤4) below.le]
      rfl
    · apply Finset.sum_congr rfl
      intro j hj
      have cap := Finset.mem_range.mp hj
      have left : rowBase h i.val+j≤rowBase h m := by omega
      have right : rowBase h i.val+j+1≤rowBase h m := by omega
      rw [paint_at d (by decide : (3:ℕ)≤4) left,paint_at d (by decide : (3:ℕ)≤4) right,
        paint_at d (by decide : (1:ℕ)≤4) left,paint_at d (by decide : (1:ℕ)≤4) right]
      rfl
  rw [congruent]
  dsimp only [f]
  rw [filled_winding (P:=pieces d.1) (center_rows d.2) (fun _ _=>large) i.isLt]
  have acrossZero : (holeEnds prescribed i.val).across=0 := by
    unfold Ends.across
    rw [(marked_bottom i.val).1,(marked_bottom i.val).2,(marked_top i.val).1,(marked_top i.val).2]
    decide
  rw [acrossZero,zero_add]
  unfold tracksRise
  apply congrArg₂ (·-·)
  · apply innerSum_congr
    intro j _
    exact (choose_track d.1 i j).2
  · apply innerSum_congr
    intro j _
    exact (choose_track d.1 i j).1

lemma rise_read {h m : ℕ} (large : 2≤h) (g : ReadyMesh h m) (i : Fin m) :
    meshRise g.val i.val=tracksRise ((readMesh g).1 i) := by
  have eq := read_mesh_injective (read_made large (readMesh g))
  simpa [makeMesh] using (congrArg (fun f : ReadyMesh h m=>meshRise f.val i.val) eq).symm.trans
    (paint_rise large (readMesh g) i)

def compatibleTrack (n : ℕ) (a : ℤ) (d : Track (3*n)×Track (3*n)) : Prop :=
  tracksRise d % (6*((2*n:ℕ):ℤ)) = (6*a) % (6*((2*n:ℕ):ℤ))

abbrev LocalPairs (n : ℕ) (a : ℤ) := {d : Track (3*n)×Track (3*n) // compatibleTrack n a d}

noncomputable instance (n : ℕ) (a : ℤ) : Fintype (LocalPairs n a) := Fintype.ofFinite _

noncomputable def localMass (n : ℕ) (a : ℤ) : ℕ := Fintype.card (LocalPairs n a)

def request {n m : ℕ} (w : Fin m→Fin (2*n)) (t : Fin (2*n)) (i : Fin m) : ℤ :=
  (n:ℤ)-(w i).val+t.val

lemma stack_factors {n m : ℕ} [NeZero m] (positive : 0<n) (w : Fin m→Fin (2*n)) (t : Fin (2*n)) :
    meshMass n m w t=3^(m+1)*(∏ i : Fin m, localMass n (request w t i)) := by
  classical
  have large : 2≤3*n := by omega
  let G := (Finset.univ : Finset (Mesh (3*n) m)).filter (fun f =>
    meshProper f ∧ meshMarks f ∧
      ∀ i<m, meshRise f i % (6*((2*n:ℕ):ℤ)) =
        (6*((n:ℤ)-(w (Fin.ofNat m i)).val+t.val)) % (6*((2*n:ℕ):ℤ)))
  let Good (f : ReadyMesh (3*n) m) : Prop := ∀ i : Fin m,
    meshRise f.val i.val % (6*((2*n:ℕ):ℤ)) =
      (6*request w t i) % (6*((2*n:ℕ):ℤ))
  let Start : G ≃ {f : ReadyMesh (3*n) m // Good f} := {
    toFun := fun f=>⟨⟨f.val,(Finset.mem_filter.mp f.property).2.1,
      (Finset.mem_filter.mp f.property).2.2.1⟩,fun i=>by
        simpa only [request,Fin.ofNat_val_eq_self] using
          (Finset.mem_filter.mp f.property).2.2.2 i.val i.isLt⟩
    invFun := fun f=>⟨f.val.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.val.property.1,
      f.val.property.2,fun i hi=>by
        have e : Fin.ofNat m i = (⟨i,hi⟩ : Fin m) := by
          apply Fin.ext
          exact Nat.mod_eq_of_lt hi
        rw [e]
        exact f.property ⟨i,hi⟩⟩⟩
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl }
  let Fit (d : MeshParts (3*n) m) : Prop :=
    ∀ i, compatibleTrack n (request w t i) (d.1 i)
  let mid := (meshIso (3*n) m large).subtypeEquiv (p:=Good) (q:=Fit)
    (fun g=>by
      unfold Good Fit compatibleTrack
      apply forall_congr'
      intro i
      change _ ↔ tracksRise ((readMesh g).1 i) % _ = _
      rw [rise_read large])
  let independent : {d : MeshParts (3*n) m // Fit d} ≃
      (∀ i : Fin m, LocalPairs n (request w t i)) × (Fin (m+1)→Middle) := {
    toFun := fun d=>(fun i=>⟨d.val.1 i,d.property i⟩,d.val.2)
    invFun := fun d=>⟨(fun i=>(d.1 i).val,d.2),fun i=>(d.1 i).property⟩
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl }
  change G.card = _
  rw [←Fintype.card_coe G,Fintype.card_congr (Start.trans (mid.trans independent)),
    Fintype.card_prod,Fintype.card_pi,Fintype.card_fun,center_card,Fintype.card_fin]
  exact Nat.mul_comm _ _

end Stack

end
end PEqualNP.Outside.L_lib_2646_aux.StackCount

namespace PEqualNP.Outside.L_lib_2646_aux.Readings

open Finset PEqualNP.Outside.L_lib_2646_aux.Single PEqualNP.Outside.L_lib_2646_aux.StackCount
open PEqualNP.Outside.L_lib_2646_aux PEqualNP.Outside.L_lib_2646_aux.Spectrum

lemma memberFilter {A : Type} {q : A → Prop} {d : DecidablePred q} {S : Finset A} {x : A} :
    x ∈ @Finset.filter A q d S ↔ x ∈ S ∧ q x := Finset.mem_filter

lemma memberAll {A : Type} {F : Fintype A} (x : A) :
    x ∈ @Finset.univ A F := @Finset.mem_univ A F x

lemma filter_card_match {A : Type} {P Q : A → Prop} {D : DecidablePred P}
    {F G : Fintype A} {EQ : DecidablePred Q}
    (rel : ∀ x, P x ↔ Q x) :
    (@Finset.filter A P D (@Finset.univ A F)).card =
      (@Finset.filter A Q EQ (@Finset.univ A G)).card := by
  apply congrArg Finset.card
  apply Finset.ext
  intro x
  rw [memberFilter,memberFilter]
  simp only [memberAll,true_and,rel]

lemma compass_classical (a b : Fin 3) :
    compass a b = @ite ℤ ((a.val+1)%3=b.val) (Classical.propDecidable _) 1 (-1) :=
  winding_normalize_ite _ _ _ _

lemma one_raw (n : ℕ) (v t : Fin (2*n)) :
    meshMass n 1 (fun _ => v) t =
      windingPostedMass (3*n) (2*n) (1+1*(3*n+1)) ((n:ℤ)-v.val+t.val) := by
  unfold meshMass windingPostedMass
  dsimp only [Mesh,rowBase]
  apply filter_card_match
  intro f
  unfold meshProper meshMarks meshRise
  simp only [rowBase,atCell,liveSlot,compass_classical]
  simp (config := {singlePass := true}) only [winding_normalize_ite]

lemma local_autocorrelation (n : ℕ) (nn : 0<n) [NeZero (2*n)] (v t : Fin (2*n)) :
    (Stack.localMass n ((n:ℤ)-v.val+t.val):ℂ) =
      correlation n ((n:ZMod (2*n))-(v.val:ZMod (2*n))+(t.val:ZMod (2*n))) := by
  have factor := Stack.stack_factors nn (m:=1) (fun _ => v) t
  simp only [Fin.prod_univ_one,Stack.request] at factor
  have count := windingPostedMass_correct n nn v t
  rw [←one_raw, factor, windingKernel] at count
  push_cast at count
  norm_num at count
  have address :
      (n:ZMod (2*n)) - ((v.val:ZMod (2*n))-(t.val:ZMod (2*n))) =
        (n:ZMod (2*n))-(v.val:ZMod (2*n))+(t.val:ZMod (2*n)) := by abel
  rw [address] at count
  exact count

lemma all_autocorrelation {n m : ℕ} [NeZero m] [NeZero (2*n)] (nn : 0<n)
    (w : Fin m → Fin (2*n)) (t : Fin (2*n)) :
    (meshMass n m w t:ℂ) =
      (3:ℂ)^(m+1) * ∏ i : Fin m,
        correlation n ((n:ZMod (2*n))-((w i).val:ZMod (2*n))+(t.val:ZMod (2*n))) := by
  rw [Stack.stack_factors nn w t]
  push_cast
  exact congrArg ((3:ℂ)^(m+1) * ·) (Finset.prod_congr rfl
    (fun i _ => local_autocorrelation n nn (w i) t))

lemma correlation_even (n : ℕ) [NeZero (2*n)] (q : ZMod (2*n)) :
    correlation n (-q) = correlation n q := by
  unfold correlation cyclicConv
  apply Fintype.sum_equiv (Equiv.addRight q)
  intro j
  change sideBank n (-q-j) * sideBank n (-j) =
    sideBank n (q-(j+q)) * sideBank n (-(j+q))
  rw [show q-(j+q) = -j by abel, show -(j+q) = -q-j by abel,mul_comm]

noncomputable def realCorr (n : ℕ) [NeZero (2*n)] (j : ZMod (2*n)) : ℝ :=
  (correlation n j).re

lemma correlation_real (n : ℕ) [NeZero (2*n)] (j : ZMod (2*n)) :
    (realCorr n j:ℂ) = correlation n j := by
  have isReal : starRingEnd ℂ (correlation n j) = correlation n j := by
    unfold correlation cyclicConv
    simp only [map_sum,map_mul,sideBank_real]
  have hi := congrArg Complex.im isReal
  simp at hi
  apply Complex.ext
  · simp [realCorr]
  · simp only [Complex.ofReal_im]
    linarith

lemma correlation_mass_const {n m : ℕ} [NeZero m] [NeZero (2*n)] (nn : 0<n)
    (v t : Fin (2*n)) :
    (meshMass n m (fun _ => v) t:ℝ) =
      (3:ℝ)^(m+1) * (realCorr n ((n:ZMod (2*n))-(v.val:ZMod (2*n))+(t.val:ZMod (2*n))))^m := by
  apply Complex.ofReal_injective
  push_cast
  rw [correlation_real,all_autocorrelation nn]
  simp

end PEqualNP.Outside.L_lib_2646_aux.Readings

namespace PEqualNP.Outside.L_lib_2646_aux.Readings

open Finset PEqualNP.Outside.L_lib_2646_aux
open PEqualNP.Outside.L_lib_2646_aux.Single PEqualNP.Outside.L_lib_2646_aux.Spectrum
open PEqualNP.Outside.L_lib_2646_aux.StackCount

noncomputable def powered (n m : ℕ) [NeZero (2*n)] : Vector (2*n) :=
  fun j => (realCorr n j)^m

noncomputable def total (n m : ℕ) [NeZero (2*n)] : ℝ := ∑ j, powered n m j

noncomputable def normalized (n m : ℕ) [NeZero (2*n)] : Vector (2*n) :=
  fun j => powered n m j / total n m

lemma normalize_spectrum {n m : ℕ} [NeZero (2*n)] (nn : 0<n) (mm : 2≤m) :
    0 < total n m ∧ (∑ j, normalized n m j)=1 ∧
      ∃ W : Vector (2*n), (∀ j, 0<W j) ∧
        ∀ j, ZMod.dft (lift (normalized n m)) j = (W j:ℂ) := by
  obtain ⟨A,pos,formula⟩ := power_spectrum n nn m mm
  have lifted : lift (powered n m) = fun j => (correlation n j)^m := by
    funext j
    unfold lift powered
    push_cast
    rw [correlation_real]
  have sumEq : total n m = A 0 := by
    apply Complex.ofReal_injective
    have atZero := formula 0
    rw [←lifted,ZMod.dft_apply] at atZero
    simpa only [mul_zero,neg_zero,AddChar.map_zero_eq_one,one_smul,lift,←Complex.ofReal_sum,total] using atZero
  have tPos : 0 < total n m := sumEq ▸ pos 0
  refine ⟨tPos, ?_,fun j => A j / total n m, fun j => div_pos (pos j) tPos,?_⟩
  · unfold normalized
    simp_rw [div_eq_mul_inv]
    rw [←Finset.sum_mul]
    exact mul_inv_cancel₀ tPos.ne'
  · intro j
    have divide : lift (normalized n m) = fun k => (Complex.ofReal ((total n m)⁻¹)) * lift (powered n m) k := by
      funext k
      unfold lift normalized
      rw [div_eq_inv_mul,Complex.ofReal_mul]
    rw [divide,ZMod.dft_const_mul,lifted]
    dsimp only
    rw [formula]
    push_cast
    rw [div_eq_inv_mul]

noncomputable def meshScale (n m : ℕ) [NeZero m] [NeZero (2*n)] : ℝ :=
  ∑ t : Fin (2*n), (meshMass n m (fun _ => Fin.ofNat (2*n) 0) t:ℝ)

lemma mesh_scale {n m : ℕ} [NeZero m] [NeZero (2*n)] (nn : 0<n) :
    meshScale n m = (3:ℝ)^(m+1) * total n m := by
  unfold meshScale total
  simp_rw [correlation_mass_const nn]
  rw [←Finset.mul_sum]
  congr 1
  let e := (ZMod.finEquiv (2*n)).toEquiv.trans (Equiv.addLeft (n:ZMod (2*n)))
  apply Fintype.sum_equiv e
  intro x
  unfold powered
  have ev : e x = (n:ZMod (2*n))+(x.val:ZMod (2*n)) := by
    change (n:ZMod (2*n)) + ZMod.finEquiv (2*n) x = _
    rw [residue_fin]
  simp [ev]

noncomputable def meshReading {n m : ℕ} [NeZero m] [NeZero (2*n)]
    (x : Fin (2*n) → ℝ) (j : Fin (2*n)) : ℝ :=
  (∑ t : Fin (2*n), x t * (meshMass n m (fun _ => Fin.ofNat (2*n) (n+j.val)) t:ℝ)) /
    meshScale n m

lemma mesh_reading {n m : ℕ} [NeZero m] [NeZero (2*n)] (nn : 0<n)
    (positive : 0 < total n m) (x : Fin (2*n) → ℝ) (j : Fin (2*n)) :
    meshReading (m:=m) x j = convolver (normalized n m)
      (fun z => x ((ZMod.finEquiv (2*n)).symm z)) (ZMod.finEquiv (2*n) j) := by
  unfold meshReading
  rw [mesh_scale nn,div_eq_mul_inv,Finset.sum_mul]
  change _ = rconv (normalized n m) (fun z => x ((ZMod.finEquiv (2*n)).symm z)) _
  unfold rconv
  let e := (ZMod.finEquiv (2*n)).toEquiv
  apply Fintype.sum_equiv e
  intro t
  rw [correlation_mass_const nn]
  change _ = normalized n m (e j-e t) * x (e.symm (e t))
  rw [e.symm_apply_apply]
  have addr : ((Fin.ofNat (2*n) (n+j.val)).val:ZMod (2*n)) =
      (n:ZMod (2*n))+(j.val:ZMod (2*n)) := by
    change ((n+j.val)%(2*n):ZMod (2*n)) = _
    rw [ZMod.natCast_mod,Nat.cast_add]
  rw [addr]
  have signed : (n:ZMod (2*n))-((n:ZMod (2*n))+(j.val:ZMod (2*n)))+(t.val:ZMod (2*n)) =
      -(e j - e t) := by
    change _ = -(ZMod.finEquiv (2*n) j - ZMod.finEquiv (2*n) t)
    rw [residue_fin,residue_fin]
    abel
  rw [signed]
  unfold normalized powered realCorr
  rw [correlation_even]
  have nonzero : ((3:ℝ)^(m+1)) ≠ 0 := by positivity
  field_simp [nonzero,positive.ne']
  <;> ring

end PEqualNP.Outside.L_lib_2646_aux.Readings

namespace PEqualNP.Outside.L_lib_2646_aux.Readings

open Finset PEqualNP.Outside.L_lib_2646_aux PEqualNP.Outside.L_lib_2646_aux.Spectrum
open PEqualNP.Outside.L_lib_2646_aux.Single (residue_fin)

lemma norm_relabel {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (x : B → ℝ) :
    ‖fun j => x (e j)‖ = ‖x‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => norm_le_pi_norm x (e j))
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact norm_le_pi_norm (fun j => x (e j)) i

theorem transfer_result {p : ℕ} [NeZero p] (wide : 1<p) (f W : Vector p)
    (sumF : ∑ j,f j=1) (pos : ∀ j, 0<W j)
    (formula : ∀ j, ZMod.dft (lift f) j = (W j:ℂ))
    (rd : (Fin p → ℝ) → Fin p → ℝ)
    (relates : ∀ x j, rd x j = convolver f (fun z => x ((ZMod.finEquiv p).symm z)) (ZMod.finEquiv p j)) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let zero := Fin.ofNat p 0
    let admissible := fun (x : Fin p → ℝ) => (∑ j,x j)=0 ∧ ‖x‖=1
    let retained := fun (x : Fin p → ℝ) => ‖fun j : Fin p => if j=zero then (0:ℝ) else rd x j‖
    ∃ g : Fin p → ℝ, (∀ j, rd g j = if j=zero then 1 else 0) ∧
      (∀ g', (∀ j, rd g' j = if j=zero then 1 else 0) → g'=g) ∧
      let D := (p:ℝ)*g zero-1
      let v := fun i => ((p:ℝ)*g i-1)/D
      0<D ∧ admissible v ∧ retained v=1/D ∧
        ∀ x, admissible x → 1/D≤retained x ∧
          (retained x=1/D ↔ x=v ∨ x = -v) := by
  dsimp only
  let e := (ZMod.finEquiv p).toEquiv
  let extend (x : Fin p → ℝ) : Vector p := fun j => x (e.symm j)
  let pull (x : Vector p) : Fin p → ℝ := fun j => x (e j)
  let zero := Fin.ofNat p 0
  have iz : e zero=0 := by
    change ZMod.finEquiv p (Fin.ofNat p 0) = 0
    rw [residue_fin]
    simp
  have atZero (j : Fin p) : e j=0 ↔ j=zero :=
    iz ▸ e.injective.eq_iff
  have exPu (x : Vector p) : extend (pull x)=x := by funext j; simp [extend,pull]
  have puEx (x : Fin p → ℝ) : pull (extend x)=x := by funext j; simp [extend,pull]
  have exInj : Function.Injective extend := by
    intro x y eq
    rw [←puEx x,←puEx y,eq]
  have exNorm (x : Fin p → ℝ) : ‖extend x‖=‖x‖ := norm_relabel e.symm x
  have exSum (x : Fin p → ℝ) : (∑ j,extend x j)=∑ j,x j :=
    Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have laws (x : Fin p → ℝ) : balanced (extend x) ↔ (∑ j,x j)=0 ∧ ‖x‖=1 := by
    unfold balanced
    rw [exSum,exNorm]
  have masks (x : Fin p → ℝ) :
      (‖fun j : Fin p => @ite ℝ (j=zero) (Classical.propDecidable _) 0 (rd x j)‖) =
        ‖eraseZero (convolver f (extend x))‖ := by
    have term : (fun j : Fin p => @ite ℝ (j=zero) (Classical.propDecidable _) 0 (rd x j)) =
        pull (eraseZero (convolver f (extend x))) := by
      funext j
      have value : rd x j = convolver f (extend x) (e j) := relates x j
      by_cases off : j=zero
      · subst j
        simp [pull,eraseZero,iz]
      · have no : e j≠0 := fun h => off ((atZero j).mp h)
        simp [pull,eraseZero,off,no,value]
    rw [term]
    exact norm_relabel e _
  obtain ⟨g,col,unique,d,vg,vgOut,best⟩ := solve_normalized wide f W sumF pos formula
  refine ⟨pull g, ?_,?_,?_⟩
  · intro j
    have go : rd (pull g) j = convolver f (extend (pull g)) (e j) := relates _ _
    rw [go,exPu,col]
    simp [delta,atZero,zero]
  · intro g' base
    apply exInj
    rw [exPu]
    apply unique
    funext k
    obtain ⟨j,rfl⟩ := e.surjective k
    have go : rd g' j = convolver f (extend g') (e j) := relates _ _
    rw [←go,base]
    simp [delta,atZero,zero]
  let D := (p:ℝ)*(pull g) zero-1
  let v : Fin p → ℝ := fun i => ((p:ℝ)*(pull g) i-1)/D
  have D_eq : D = peak g := by unfold D pull peak; rw [iz]
  have vEq : v = pull (face g) := by
    funext i
    change ((p:ℝ)*g (e i)-1)/D = _
    rw [D_eq]
    rfl
  have vPush : extend v = face g := by rw [vEq,exPu]
  change 0<D ∧ ((∑ j,v j)=0 ∧ ‖v‖=1) ∧ _ = 1/D ∧ _
  rw [D_eq]
  refine ⟨d,(laws v).mp (vPush.symm ▸ vg),?_,?_⟩
  · rw [masks,vPush]
    exact vgOut
  · intro x hx
    have valid := (laws x).mpr hx
    obtain ⟨bound,char⟩ := best (extend x) valid
    rw [masks]
    change 1/D ≤ ‖eraseZero (convolver f (extend x))‖ ∧
      (‖eraseZero (convolver f (extend x))‖ = 1/D ↔ x=v ∨ x= -v)
    rw [D_eq]
    refine ⟨bound,char.trans ?_⟩
    have exNeg : extend (-v) = -(extend v) := rfl
    rw [←vPush,←exNeg]
    exact or_congr (exInj.eq_iff) (exInj.eq_iff)

end PEqualNP.Outside.L_lib_2646_aux.Readings

theorem PEqualNP.Outside.L_lib_2646 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k length : Nat,
  let n := k+1
  let m := length+2
  let p := 2*n
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let mass := fun (word : Fin m → Fin p) (t : Fin p) =>
    let Y := bottom (m)
    let live := fun (x y : Nat) => ∀ i < m, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
    let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
    let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) (name : Nat → Nat) (t : Nat) =>
      let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
      (∀ x ≤ 4, ∀ y ≤ Y,
        (¬ live x y → c x y = 0) ∧
        (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
          (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
      (∀ x ≤ 4, x ≠ 2 →
        let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
        let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
        c x 0 = u ∧ c x Y = b ∧ ∀ i < m, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
      (∀ i < m,
        let y := bottom i
        let rise :=
          (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
            step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
          (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
            step (c 1 (y+j)) (c 1 (y+j+1))))
        rise % (6*(p : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*(p : Int)))
    (Finset.univ.filter (fun f : Fin 5 → Fin (Y+1) → Fin 3 => ok f (fun i => (word (Fin.ofNat m i)).val) t.val)).card
  let scale : ℝ := ∑ t : Fin p, (mass (fun _ => Fin.ofNat p 0) t : ℝ)
  let reading := fun (x : Fin p → ℝ) (w : Fin m → Fin p) =>
    (∑ t : Fin p, x t * (mass w t : ℝ)) / scale
  let admissible := fun (x : Fin p → ℝ) => (∑ t : Fin p, x t) = 0 ∧ ‖x‖ = 1
  let base := fun (x : Fin p → ℝ) (j : Fin p) =>
    reading x (fun _ => Fin.ofNat p (n+j.val))
  let zero := Fin.ofNat p 0
  let retained := fun (x : Fin p → ℝ) =>
    ‖fun j : Fin p => if j = zero then (0 : ℝ) else base x j‖
  ∃ g : Fin p → ℝ,
    (∀ j, base g j = if j = zero then 1 else 0) ∧
    (∀ g' : Fin p → ℝ, (∀ j, base g' j = if j = zero then 1 else 0) → g' = g) ∧
    let D := (p : ℝ)*g zero-1
    let v := fun t : Fin p => ((p : ℝ)*g t-1)/D
    0 < D ∧ admissible v ∧ retained v = 1/D ∧
      ∀ x, admissible x → 1/D ≤ retained x ∧
        (retained x = 1/D ↔ x = v ∨ x = -v)) := by
  intro k length n m p h bottom mass scale reading admissible base zero retained
  have nn : 0<n := by dsimp [n]; omega
  have mm : 2≤m := by dsimp [m]; omega
  have pp : 1<p := by dsimp [p]; omega
  let _ : NeZero m := ⟨by omega⟩
  let _ : NeZero p := ⟨by omega⟩
  have massExact (w : Fin m → Fin p) (t : Fin p) :
      mass w t = PEqualNP.Outside.L_lib_2646_aux.StackCount.meshMass n m w t := by
    unfold mass PEqualNP.Outside.L_lib_2646_aux.StackCount.meshMass
    dsimp only [bottom,h,p,PEqualNP.Outside.L_lib_2646_aux.StackCount.Mesh,
      PEqualNP.Outside.L_lib_2646_aux.StackCount.rowBase]
    apply PEqualNP.Outside.L_lib_2646_aux.Readings.filter_card_match
    intro f
    unfold PEqualNP.Outside.L_lib_2646_aux.StackCount.meshProper
      PEqualNP.Outside.L_lib_2646_aux.StackCount.meshMarks PEqualNP.Outside.L_lib_2646_aux.StackCount.meshRise
    simp only [bottom,h,p,PEqualNP.Outside.L_lib_2646_aux.StackCount.rowBase,
      PEqualNP.Outside.L_lib_2646_aux.StackCount.atCell,
      PEqualNP.Outside.L_lib_2646_aux.StackCount.liveSlot,
      PEqualNP.Outside.L_lib_2646_aux.Readings.compass_classical]
    simp (config := {singlePass := true}) only [PEqualNP.Outside.L_lib_2646_aux.Single.winding_normalize_ite]
  obtain ⟨positive,totalNormal,W,Wpos,Wspec⟩ :=
    PEqualNP.Outside.L_lib_2646_aux.Readings.normalize_spectrum nn mm
  apply PEqualNP.Outside.L_lib_2646_aux.Readings.transfer_result pp
    (PEqualNP.Outside.L_lib_2646_aux.Readings.normalized n m) W totalNormal Wpos Wspec base
  intro x j
  have hread : base x j = PEqualNP.Outside.L_lib_2646_aux.Readings.meshReading (m:=m) x j := by
    unfold base reading scale PEqualNP.Outside.L_lib_2646_aux.Readings.meshReading
      PEqualNP.Outside.L_lib_2646_aux.Readings.meshScale
    simp only [massExact]
    rfl
  rw [hread]
  exact PEqualNP.Outside.L_lib_2646_aux.Readings.mesh_reading nn positive x j
