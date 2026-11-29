import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

namespace PEqualNP.Outside.L_lib_2512

def gain (W S i j : ℕ) : ℕ := min (i * j) ((W - i) * (S - j))

lemma squareBound (a b W : ℕ) (h : a+b ≤ W) : a*b ≤ W^2/4 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  have hsq : (a+b)^2 ≤ W^2 := Nat.pow_le_pow_left h 2
  have ht : (a*b)*4 ≤ (a+b)^2 := by
    zify
    nlinarith [sq_nonneg ((a : ℤ) - b)]
  exact ht.trans hsq

lemma halfProduct (W : ℕ) : (W/2)*(W-W/2) = W^2/4 := by
  let a := W/2
  have hmod := Nat.mod_add_div W 2
  have hlt := Nat.mod_lt W (by decide : 0 < 2)
  rcases (show W%2 = 0 ∨ W%2 = 1 by omega) with h0 | h1
  · have hW : W = 2*a := by dsimp [a]; omega
    have hd : W-a=a := by omega
    change a*(W-a) = W^2/4
    rw [hd, hW]
    have he : (2*a)^2 = 4*(a*a)+0 := by ring
    rw [he, Nat.mul_add_div (by decide : 0 < 4)]
    simp
  · have hW : W = 2*a+1 := by dsimp [a]; omega
    have hd : W-a=a+1 := by omega
    change a*(W-a) = W^2/4
    rw [hd, hW]
    have he : (2*a+1)^2 = 4*(a*(a+1))+1 := by ring
    rw [he, Nat.mul_add_div (by decide : 0 < 4)]
    rfl

lemma narrow (S : ℕ) (hS : 0 < S) :
    (∀ i j : ℕ, i ≤ S-1 → j ≤ S → gain (S-1) S i j ≤ (S-1)^2/4) ∧
    ∃ i j : ℕ, i ≤ S-1 ∧ j ≤ S ∧ gain (S-1) S i j = (S-1)^2/4 := by
  let W := S-1
  have hw : S = W+1 := by dsimp [W]; omega
  constructor
  · intro i j hi hj
    change min (i*j) ((W-i)*(S-j)) ≤ W^2/4
    by_cases h : i+j ≤ W
    · exact (min_le_left _ _).trans (squareBound i j W h)
    · exact (min_le_right _ _).trans (squareBound (W-i) (S-j) W (by change i≤W at hi; omega))
  · let i := W/2
    let j := W-i
    have hi : i ≤ W := Nat.div_le_self _ _
    have hij : W-i=j ∧ S-j=i+1 := by
      constructor
      · rfl
      · dsimp [j]
        omega
    have hj : j ≤ S := by dsimp [j]; omega
    refine ⟨i,j,hi,hj,?_⟩
    change min (i*j) ((W-i)*(S-j)) = W^2/4
    rw [hij.1, hij.2, min_eq_left]
    · exact halfProduct W
    · have h := Nat.mul_le_mul_left j (Nat.le_succ i)
      simpa only [Nat.mul_comm i j] using h

lemma cubeRoot {S : ℕ} (hS : 0 < S) :
    let t := (S : ℝ) ^ (1/3 : ℝ)
    1 ≤ t ∧ t^3 = (S : ℝ) := by
  dsimp only
  have hs : 0 ≤ (S:ℝ) := Nat.cast_nonneg _
  constructor
  · exact Real.one_le_rpow (by exact_mod_cast hS) (by norm_num)
  · rw [← Real.rpow_mul_natCast hs]
    norm_num

lemma approxSlope {α κ t : ℝ} (ht : 1 ≤ t)
    (hBad : ∀ (q : ℕ) (p : ℤ), 0 < q → κ ≤ (q:ℝ) * |(q:ℝ)*α-(p:ℝ)|) :
    ∃ r : ℚ, (r.den : ℝ) ≤ t ∧ κ*t ≤ (r.den:ℝ) ∧
      (r.den:ℝ)*|α-(r.num:ℝ)/(r.den:ℝ)| ≤ 1/t := by
  let T := ⌊t⌋₊
  have hT : 0 < T := (Nat.one_le_floor_iff t).mpr ht
  have ht₀ : 0 < t := by linarith
  have hTle : (T:ℝ) ≤ t := Nat.floor_le ht₀.le
  have htT : t ≤ (T:ℝ)+1 := (Nat.lt_floor_add_one t).le
  obtain ⟨r, hr, hqT⟩ := Real.exists_rat_abs_sub_le_and_den_le α hT
  let q := r.den
  have hq : 0 < q := r.pos
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  have har : |α - (r:ℝ)| ≤ 1/(t*(q:ℝ)) := by
    apply hr.trans
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos ht₀ hqr)
      (mul_le_mul_of_nonneg_right htT hqr.le)
  have hsc : (q:ℝ)*|α-(r.num:ℝ)/(q:ℝ)| ≤ 1/t := by
    have hm := mul_le_mul_of_nonneg_left har hqr.le
    rw [Rat.cast_def] at hm
    change (q:ℝ)*|α-(r.num:ℝ)/(q:ℝ)| ≤ (q:ℝ)*(1/(t*(q:ℝ))) at hm
    have he : (q:ℝ)*(1/(t*(q:ℝ))) = 1/t := by field_simp [ht₀.ne', hqr.ne']
    rwa [he] at hm
  have he : |(q:ℝ)*α-(r.num:ℝ)| = (q:ℝ)*|α-(r.num:ℝ)/(q:ℝ)| := by
    calc
      |(q:ℝ)*α-(r.num:ℝ)| = |(q:ℝ)*(α-(r.num:ℝ)/(q:ℝ))| := by
        congr 1
        field_simp [hqr.ne']
      _ = (q:ℝ)*|α-(r.num:ℝ)/(q:ℝ)| := by rw [abs_mul, abs_of_pos hqr]
  have hb := hBad q r.num hq
  have hle := hb.trans (mul_le_mul_of_nonneg_left (he.trans_le hsc) hqr.le)
  refine ⟨r, (Nat.cast_le.mpr hqT).trans hTle, ?_, hsc⟩
  apply (le_div_iff₀ ht₀).mp
  simpa [div_eq_mul_inv] using hle

lemma mesh (p : ℤ) (q : ℕ) (hq : 0 < q) (cop : p.natAbs.Coprime q) (z : ℝ) :
    ∃ (d : ℕ) (i : ℤ), d < q ∧ |z-(i:ℝ)-(d:ℝ)*(p:ℝ)/(q:ℝ)| ≤ 1/(q:ℝ) := by
  let Q : ℤ := q
  let a := Int.gcdA p Q
  let b := Int.gcdB p Q
  let m := ⌊(q:ℝ)*z⌋
  let d := (a*m) % Q
  let k := (a*m) / Q
  let i := b*m+p*k
  have hQ : 0 < Q := by
    change 0 < (q:ℤ)
    exact_mod_cast hq
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  have hd₀ : 0 ≤ d := Int.emod_nonneg _ hQ.ne'
  have hd₁ : d < Q := Int.emod_lt_of_pos _ hQ
  have hd : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd₀
  have gcd : Int.gcd p Q = 1 := by simpa [Int.gcd_def, Q, Nat.Coprime] using cop
  have bez : p*a+Q*b=1 := by
    have h := Int.gcd_eq_gcd_ab p Q
    simpa [gcd, a, b] using h.symm
  have hdiv : d+Q*k=a*m := by
    rw [Int.mul_comm Q k]
    exact Int.emod_add_ediv_mul (a*m) Q
  have hidentity : p*d+Q*i=m := by
    calc
      p*d+Q*i = p*(d+Q*k)+(Q*b)*m := by dsimp [i]; ring
      _ = (p*a+Q*b)*m := by rw [hdiv]; ring
      _ = m := by simp [bez]
  have he : (p:ℝ)*(d.toNat:ℝ)+(q:ℝ)*(i:ℝ)=(m:ℝ) := by
    have hdreal : (d.toNat:ℝ) = (d:ℝ) := by exact_mod_cast hd
    rw [hdreal]
    exact_mod_cast (show p*d+(q:ℤ)*i=m from hidentity)
  have hf₁ : (m:ℝ) ≤ (q:ℝ)*z := Int.floor_le _
  have hf₂ : (q:ℝ)*z < (m:ℝ)+1 := Int.lt_floor_add_one _
  refine ⟨d.toNat,i, ?_, ?_⟩
  · have hh : (d.toNat:ℤ) < (q:ℤ) := by rw [hd]; exact hd₁
    exact_mod_cast hh
  · have hs : z-(i:ℝ)-(d.toNat:ℝ)*(p:ℝ)/(q:ℝ) = ((q:ℝ)*z-(m:ℝ))/(q:ℝ) := by
      field_simp [hqr.ne']
      nlinarith only [he]
    rw [hs, abs_div, abs_of_pos hqr]
    apply div_le_div_of_nonneg_right _ hqr.le
    rw [abs_of_nonneg (sub_nonneg.mpr hf₁)]
    linarith

lemma clamp {W : ℕ} {B D : ℝ} (lo : 0 ≤ B) (hi : B ≤ W) (i : ℤ)
    (h : |(i:ℝ)-B| ≤ D) : ∃ n : ℕ, n ≤ W ∧ |(n:ℝ)-B| ≤ D := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  by_cases hsmall : i < 0
  · refine ⟨0, Nat.zero_le _, abs_le.mpr ?_⟩
    have h': (i:ℝ) < 0 := by exact_mod_cast hsmall
    push_cast
    constructor <;> linarith
  · by_cases hbig : (W:ℤ) < i
    · refine ⟨W, le_rfl, abs_le.mpr ?_⟩
      have h': (W:ℝ) < (i:ℝ) := by exact_mod_cast hbig
      constructor <;> linarith
    · have hn : 0 ≤ i := le_of_not_gt hsmall
      have he := Int.toNat_of_nonneg hn
      have hb : (i.toNat:ℤ) ≤ W := by rw [he]; exact le_of_not_gt hbig
      refine ⟨i.toNat, by exact_mod_cast hb, ?_⟩
      have hh : (i.toNat:ℝ) = (i:ℝ) := by exact_mod_cast he
      simpa only [hh] using h

lemma area (W S i j D : ℝ) (hs : 0 < S) (jLo : 0 ≤ j) (jHi : j ≤ S)
    (hd : 0 ≤ D) (herr : |i-(W-j*(W/S))| ≤ D) :
    W*S ≤ 4 * min (i*j) ((W-i)*(S-j)) + 4*((W/S)*(j-S/2)^2+D*S) := by
  let β := W/S
  let B := W-j*β
  have hb : β*S = W := div_mul_cancel₀ _ hs.ne'
  have hx : B*j = W*S/4-β*(j-S/2)^2 := by
    dsimp [B]
    linear_combination (S/4-j)*hb
  have hy : (W-B)*(S-j) = W*S/4-β*(j-S/2)^2 := by
    dsimp [B]
    linear_combination (S/4)*hb
  obtain ⟨hleft, hright⟩ := abs_le.mp herr
  change -D ≤ i-B at hleft
  change i-B ≤ D at hright
  have h₁ := mul_le_mul_of_nonneg_right hleft jLo
  have h₂ := mul_le_mul_of_nonneg_right hright (sub_nonneg.mpr jHi)
  have h₃ := mul_le_mul_of_nonneg_left jHi hd
  have h₄ := mul_le_mul_of_nonneg_left (show S-j≤S by linarith) hd
  have l₁ : W*S/4-β*(j-S/2)^2-D*S ≤ i*j := by
    nlinarith only [h₁, h₃, hx]
  have l₂ : W*S/4-β*(j-S/2)^2-D*S ≤ (W-i)*(S-j) := by
    nlinarith only [h₂, h₄, hy]
  have hl := le_min l₁ l₂
  nlinarith only [hl]

lemma abs_sub_sub (a b c : ℝ) : |a-b-c| ≤ |a|+|b|+|c| := by
  have tri (x y : ℝ) : |x-y| ≤ |x|+|y| := by
    simpa only [sub_eq_add_neg, abs_neg] using (abs_add_le x (-y))
  calc
    |a-b-c| ≤ |a-b|+|c| := tri (a-b) c
    _ ≤ |a|+|b|+|c| := add_le_add (tri a b) (le_refl |c|)

lemma castGain {W S i j : ℕ} (hi : i ≤ W) (hj : j ≤ S) : (gain W S i j : ℝ) =
    min ((i:ℝ)*(j:ℝ)) (((W:ℝ)-i)*((S:ℝ)-j)) := by
  unfold gain
  rw [Nat.cast_min, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hi, Nat.cast_sub hj]

set_option maxHeartbeats 1000000 in
lemma broad (α : ℝ) (hα : 0 < α)
    (hBad : ∃ κ : ℝ, 0 < κ ∧ ∀ (q : ℕ) (p : ℤ), 0 < q → κ ≤ (q:ℝ)*|(q:ℝ)*α-(p:ℝ)|)
    (H : ℝ) (hH : 0 ≤ H) : ∃ C : ℝ, 0 < C ∧ ∀ W S : ℕ, 0 < W → 0 < S →
    let t := (S:ℝ)^(1/3:ℝ)
    |(W:ℝ)-α*(S:ℝ)| ≤ H*t →
    ∃ i j : ℕ, i ≤ W ∧ j ≤ S ∧ |(i:ℝ)-(W:ℝ)/2| ≤ C*t ∧ |(j:ℝ)-(S:ℝ)/2| ≤ C*t ∧
      (W:ℝ)*(S:ℝ) ≤ 4*(gain W S i j:ℝ)+C*t^2 := by
  obtain ⟨κ, hκ, hk⟩ := hBad
  let A := α+H
  let R := H+1+1/κ
  let C := 1+64*A+4+4*(4*A+R)+R+2*A
  have hAp : 0 < A := by dsimp [A]; linarith
  have hRp : 0 < R := by dsimp [R]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₁ : 64*A ≤ C := by dsimp [C]; linarith
  have hC₂ : 4 ≤ C := by dsimp [C]; linarith
  have hC₃ : 4*(4*A+R) ≤ C := by dsimp [C]; linarith
  have hC₄ : R+2*A ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro W S hW hS
  dsimp only
  let t := (S:ℝ)^(1/3:ℝ)
  change |(W:ℝ)-α*(S:ℝ)| ≤ H*t → _
  intro hnear
  have hT : 1 ≤ t ∧ t^3=(S:ℝ) := cubeRoot hS
  have ht₀ : 0 < t := by linarith [hT.1]
  have hs₀ : 0 < (S:ℝ) := by exact_mod_cast hS
  have hw₀ : 0 < (W:ℝ) := by exact_mod_cast hW
  have htSq : 1 ≤ t^2 := by nlinarith only [hT.1, sq_nonneg (t-1)]
  have htS : t ≤ (S:ℝ) := by
    rw [← hT.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr htSq) ht₀.le]
  have hwA : (W:ℝ) ≤ A*(S:ℝ) := by
    have h := (abs_le.mp hnear).2
    have hh := mul_le_mul_of_nonneg_left htS hH
    dsimp [A]
    nlinarith only [h,hh]
  by_cases htSmall : t < 2
  · have hs8 : (S:ℝ) ≤ 8 := by
      rw [← hT.2]
      calc
        t^3 ≤ (2:ℝ)^3 := pow_le_pow_left₀ ht₀.le htSmall.le 3
        _ = 8 := by norm_num
    have hw8 : (W:ℝ) ≤ A*8 := hwA.trans (mul_le_mul_of_nonneg_left hs8 hAp.le)
    have hCT : C ≤ C*t := by nlinarith only [hT.1, hC.le, mul_nonneg hC.le (sub_nonneg.mpr hT.1)]
    have hCTA : C ≤ C*t^2 := by nlinarith only [htSq, mul_nonneg hC.le (sub_nonneg.mpr htSq)]
    refine ⟨0,0,Nat.zero_le _,Nat.zero_le _,?_,?_,?_⟩
    · simp only [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (W:ℝ)/2)]
      linarith only [hw8, hC₁, hAp, hCT]
    · simp only [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (S:ℝ)/2)]
      linarith only [hs8,hC₂,hCT]
    · have harea := mul_le_mul hw8 hs8 hs₀.le (by positivity : 0 ≤ A*8)
      change (W:ℝ)*(S:ℝ) ≤ 4*(gain W S 0 0:ℝ)+C*t^2
      have hz : gain W S 0 0 = 0 := by simp [gain]
      rw [hz, Nat.cast_zero, mul_zero, zero_add]
      nlinarith only [harea,hC₁,hCTA]
  have ht2 : 2 ≤ t := le_of_not_gt htSmall
  let β := (W:ℝ)/(S:ℝ)
  have hβ : 0 ≤ β := div_nonneg hw₀.le hs₀.le
  have hbA : β ≤ A := (div_le_iff₀ hs₀).mpr hwA
  have drift : |β-α| ≤ H/t^2 := by
    have he : β-α = ((W:ℝ)-α*(S:ℝ))/(S:ℝ) := by
      dsimp [β]
      field_simp [hs₀.ne']
    rw [he,abs_div,abs_of_pos hs₀]
    calc
      |(W:ℝ)-α*(S:ℝ)|/(S:ℝ) ≤ H*t/(S:ℝ) := div_le_div_of_nonneg_right hnear hs₀.le
      _ = H/t^2 := by rw [← hT.2]; field_simp [ht₀.ne']
  obtain ⟨r, hqle, hqlow, hApprox⟩ := approxSlope hT.1 hk
  let q := r.den
  let p := r.num
  let j₀ := ⌊(S:ℝ)/2⌋₊
  let z := (W:ℝ)-(j₀:ℝ)*β
  have hqpos : 0 < q := r.pos
  have hqposR : 0 < (q:ℝ) := by exact_mod_cast hqpos
  obtain ⟨d,i,hd,hdist⟩ := mesh p q hqpos r.reduced z
  let j := j₀+d
  have hJ0 : (j₀:ℝ) ≤ (S:ℝ)/2 := Nat.floor_le (by positivity)
  have hJ1 : (S:ℝ)/2 < (j₀:ℝ)+1 := Nat.lt_floor_add_one _
  have hdle : (d:ℝ) ≤ (q:ℝ) := by exact_mod_cast hd.le
  have hdt : (d:ℝ) ≤ t := hdle.trans hqle
  have hd₀ : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  have htS₂ : 2*t ≤ (S:ℝ) := by
    have hq2 : 2 ≤ t^2 := by nlinarith only [ht2,sq_nonneg (t-2)]
    rw [← hT.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq2) ht₀.le]
  have hJ : j ≤ S := by
    have hh : (j:ℝ) ≤ (S:ℝ) := by
      simp only [j, Nat.cast_add]
      linarith only [hJ0,hdt,htS₂]
    exact_mod_cast hh
  have hJR : (j:ℝ) ≤ (S:ℝ) := by exact_mod_cast hJ
  have hJmid : |(j:ℝ)-(S:ℝ)/2| ≤ 2*t := by
    rw [abs_le]
    simp only [j, Nat.cast_add]
    constructor <;> linarith only [hJ0,hJ1,hdt,hd₀,hT.1]
  let B := (W:ℝ)-(j:ℝ)*β
  have hB₀ : 0 ≤ B := by
    have h := mul_le_mul_of_nonneg_right hJR hβ
    have he : (S:ℝ)*β=(W:ℝ) := by rw [mul_comm]; exact div_mul_cancel₀ _ hs₀.ne'
    change 0 ≤ (W:ℝ)-(j:ℝ)*β
    linarith only [h,he]
  have hBW : B ≤ (W:ℝ) := by dsimp [B]; exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hβ)
  have hMesh : 1/(q:ℝ) ≤ (1/κ)/t := by
    rw [div_div]
    exact one_div_le_one_div_of_le (mul_pos hκ ht₀) hqlow
  have hDrift : |(d:ℝ)*(β-α)| ≤ H/t := by
    rw [abs_mul, abs_of_nonneg hd₀]
    have h := mul_le_mul hdt drift (abs_nonneg _) ht₀.le
    have he : t*(H/t^2) = H/t := by field_simp [ht₀.ne']
    exact h.trans_eq he
  have hApprox' : |(d:ℝ)*(α-(p:ℝ)/(q:ℝ))| ≤ 1/t := by
    rw [abs_mul, abs_of_nonneg hd₀]
    exact (mul_le_mul_of_nonneg_right hdle (abs_nonneg _)).trans hApprox
  have hClose : |(i:ℝ)-B| ≤ R/t := by
    rw [abs_sub_comm]
    have hB : B-(i:ℝ) = (z-(i:ℝ)-(d:ℝ)*(p:ℝ)/(q:ℝ))
        -(d:ℝ)*(β-α)-(d:ℝ)*(α-(p:ℝ)/(q:ℝ)) := by
      dsimp [B,z,j]
      push_cast
      ring
    rw [hB]
    calc
      |(z-(i:ℝ)-(d:ℝ)*(p:ℝ)/(q:ℝ))-(d:ℝ)*(β-α)-(d:ℝ)*(α-(p:ℝ)/(q:ℝ))|
          ≤ |z-(i:ℝ)-(d:ℝ)*(p:ℝ)/(q:ℝ)|+|(d:ℝ)*(β-α)|+|(d:ℝ)*(α-(p:ℝ)/(q:ℝ))| :=
            abs_sub_sub (z-(i:ℝ)-(d:ℝ)*(p:ℝ)/(q:ℝ)) ((d:ℝ)*(β-α))
              ((d:ℝ)*(α-(p:ℝ)/(q:ℝ)))
      _ ≤ (1/κ)/t + H/t + 1/t := add_le_add (add_le_add (hdist.trans hMesh) hDrift) hApprox'
      _ = R/t := by dsimp [R]; ring
  obtain ⟨u, hu, huB⟩ := clamp hB₀ hBW i hClose
  have hRDiv : R/t ≤ R*t := by
    apply (div_le_iff₀ ht₀).mpr
    nlinarith only [mul_nonneg hRp.le (sub_nonneg.mpr htSq)]
  have hTWO : 2 ≤ C := by linarith only [hC₂]
  have hJfinal := hJmid.trans (mul_le_mul_of_nonneg_right hTWO ht₀.le)
  have hBmid : |B-(W:ℝ)/2| ≤ (2*A)*t := by
    have bEq : (S:ℝ)*β = (W:ℝ) := by rw [mul_comm]; exact div_mul_cancel₀ _ hs₀.ne'
    have he : B-(W:ℝ)/2 = β*((S:ℝ)/2-(j:ℝ)) := by dsimp [B]; nlinarith only [bEq]
    rw [he, abs_mul, abs_of_nonneg hβ, abs_sub_comm]
    have hx := mul_le_mul hbA hJmid (abs_nonneg _) hAp.le
    nlinarith only [hx]
  have hUfinal : |(u:ℝ)-(W:ℝ)/2| ≤ C*t := by
    calc
      |(u:ℝ)-(W:ℝ)/2| = |((u:ℝ)-B)+(B-(W:ℝ)/2)| := by congr 1; ring
      _ ≤ |(u:ℝ)-B|+|B-(W:ℝ)/2| := abs_add_le _ _
      _ ≤ R*t+(2*A)*t := add_le_add (huB.trans hRDiv) hBmid
      _ = (R+2*A)*t := by ring
      _ ≤ C*t := mul_le_mul_of_nonneg_right hC₄ ht₀.le
  refine ⟨u,j,hu,hJ,hUfinal,hJfinal,?_⟩
  rw [castGain hu hJ]
  have hArea := area (W:ℝ) (S:ℝ) (u:ℝ) (j:ℝ) (R/t) hs₀ (Nat.cast_nonneg _) hJR (div_nonneg hRp.le ht₀.le) huB
  have hSquare : ((j:ℝ)-(S:ℝ)/2)^2 ≤ 4*t^2 := by
    obtain ⟨hh₁,hh₂⟩ := abs_le.mp hJmid
    nlinarith only [mul_nonneg (show 0 ≤ 2*t-((j:ℝ)-(S:ℝ)/2) by linarith only [hh₂])
      (show 0 ≤ 2*t+((j:ℝ)-(S:ℝ)/2) by linarith only [hh₁])]
  have hMul := mul_le_mul hbA hSquare (sq_nonneg ((j:ℝ)-(S:ℝ)/2)) hAp.le
  have hErr : (R/t)*(S:ℝ) = R*t^2 := by rw [←hT.2]; field_simp [ht₀.ne']
  have hCgain := mul_le_mul_of_nonneg_right hC₃ (sq_nonneg t)
  change (W:ℝ)*(S:ℝ) ≤ 4*min ((u:ℝ)*(j:ℝ)) (((W:ℝ)-u)*((S:ℝ)-j)) +
    4*(β*((j:ℝ)-(S:ℝ)/2)^2+(R/t)*(S:ℝ)) at hArea
  rw [hErr] at hArea
  nlinarith only [hArea,hMul,hCgain]

end PEqualNP.Outside.L_lib_2512

theorem PEqualNP.Outside.L_lib_2512 :
  let gain := fun W S i j : Nat => min (i*j) ((W-i)*(S-j))
  (∀ α : ℝ, 0 < α →
    (∃ κ : ℝ, 0 < κ ∧ ∀ (q : Nat) (p : ℤ), 0 < q →
      κ ≤ (q : ℝ) * |(q : ℝ)*α-(p : ℝ)|) →
    ∀ H : ℝ, 0 ≤ H → ∃ C : ℝ, 0 < C ∧
      ∀ W S : Nat, 0 < W → 0 < S →
      let t := (S : ℝ) ^ (1/3 : ℝ)
      |(W : ℝ)-α*(S : ℝ)| ≤ H*t →
      ∃ i j : Nat, i ≤ W ∧ j ≤ S ∧
        |(i : ℝ)-(W : ℝ)/2| ≤ C*t ∧ |(j : ℝ)-(S : ℝ)/2| ≤ C*t ∧
        (W : ℝ)*(S : ℝ) ≤ 4*(gain W S i j : ℝ)+C*t^2) ∧
  (∀ S : Nat, 0 < S → let W := S-1
    (∀ i j : Nat, i ≤ W → j ≤ S → gain W S i j ≤ W^2/4) ∧
    ∃ i j : Nat, i ≤ W ∧ j ≤ S ∧ gain W S i j = W^2/4) := by
  dsimp only
  exact ⟨PEqualNP.Outside.L_lib_2512.broad, PEqualNP.Outside.L_lib_2512.narrow⟩
