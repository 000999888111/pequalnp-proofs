import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_2669_aux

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


def good (α : ℝ) (B H : ℕ) (p q P Q : ℤ) : Prop :=
  p*Q-P*q=1 ∧ q.natAbs ≤ H ∧ Q.natAbs ≤ H ∧
  |(p:ℝ)+α*(q:ℝ)| *(H:ℝ) ≤ B ∧ |(P:ℝ)+α*(Q:ℝ)| *(H:ℝ) ≤ B

lemma castNatAbs (z : ℤ) : (z.natAbs:ℝ) = |(z:ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

lemma basis {α κ : ℝ} (hκ : 0 < κ)
    (hbad : ∀ (q : ℕ) (p : ℤ), 0 < q → κ ≤ (q:ℝ)*|(q:ℝ)*α-(p:ℝ)|)
    {B : ℕ} (hB : 1+1/κ ≤ (B:ℝ)) {H : ℕ} (hH : 1 ≤ H) :
    ∃ p q P Q, good α B H p q P Q := by
  have hHr : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hHpos : 0 < (H:ℝ) := by linarith
  obtain ⟨r,hqH,hκH,hr⟩ := approxSlope hHr hbad
  let p : ℤ := -r.num
  let q : ℤ := r.den
  have hqNat : 0 < r.den := r.pos
  have hq₀ : 0 < q := by
    change (0:ℤ) < (r.den:ℤ)
    exact_mod_cast hqNat
  have hq : 0 < (q:ℝ) := by exact_mod_cast hq₀
  let a := Int.gcdA p q
  let b := Int.gcdB p q
  have gcd : Int.gcd p q=1 := by
    simpa [Int.gcd_def, p, q, Nat.Coprime] using r.reduced
  have hb : p*a+q*b=1 := by
    have h := Int.gcd_eq_gcd_ab p q
    simpa only [gcd, Int.natCast_one, a, b] using h.symm
  let Q := a%q
  let P := -b-p*(a/q)
  have hQ₀ : 0 ≤ Q := Int.emod_nonneg _ hq₀.ne'
  have hQq : Q<q := Int.emod_lt_of_pos _ hq₀
  have hEuclid : Q+(a/q)*q=a := Int.emod_add_ediv_mul _ _
  have hd : p*Q-P*q=1 := by
    calc
      p*Q-P*q = p*(Q+(a/q)*q)+q*b := by dsimp [P]; ring
      _ = 1 := by rw [hEuclid,hb]
  have hqcast : (q:ℝ)=(r.den:ℝ) := Int.cast_natCast _
  have hQR : 0 ≤ (Q:ℝ) := by exact_mod_cast hQ₀
  have hQle : (Q:ℝ) ≤ (q:ℝ) := by exact_mod_cast hQq.le
  have hpEq : |(p:ℝ)+α*(q:ℝ)| = (q:ℝ)*|α-(r.num:ℝ)/(q:ℝ)| := by
    calc
      |(p:ℝ)+α*(q:ℝ)| = |(q:ℝ)*(α-(r.num:ℝ)/(q:ℝ))| := by
        congr 1
        rw [show (p:ℝ) = -(r.num:ℝ) by simp [p]]
        field_simp [hq.ne'] <;> ring
      _ = _ := by rw [abs_mul, abs_of_pos hq]
  have hp : |(p:ℝ)+α*(q:ℝ)| *(H:ℝ) ≤ 1 := by
    apply (le_div_iff₀ hHpos).mp
    rw [hpEq,hqcast]
    exact hr
  have hDetR : (p:ℝ)*(Q:ℝ)-(P:ℝ)*(q:ℝ)=1 := by exact_mod_cast hd
  have hEq : ((P:ℝ)+α*(Q:ℝ))*(q:ℝ)=((p:ℝ)+α*(q:ℝ))*(Q:ℝ)-1 := by
    linear_combination -hDetR
  have hpq : |(P:ℝ)+α*(Q:ℝ)| *(q:ℝ) ≤ |(p:ℝ)+α*(q:ℝ)| *(Q:ℝ)+1 := by
    calc
      _ = |((P:ℝ)+α*(Q:ℝ))*(q:ℝ)| := by rw [abs_mul,abs_of_pos hq]
      _ = |((p:ℝ)+α*(q:ℝ))*(Q:ℝ)-1| := by rw [hEq]
      _ ≤ _ := by
        have ht := abs_add_le (((p:ℝ)+α*(q:ℝ))*(Q:ℝ)) (-1)
        simpa only [←sub_eq_add_neg,abs_neg,abs_one,abs_mul,abs_of_nonneg hQR] using ht
  have hP : |(P:ℝ)+α*(Q:ℝ)| *(H:ℝ) ≤ 1+1/κ := by
    have hκHq : κ*(H:ℝ) ≤ (q:ℝ) := by rwa [hqcast]
    have hHq : (H:ℝ) ≤ (q:ℝ)/κ := (le_div_iff₀ hκ).mpr (by simpa only [mul_comm] using hκHq)
    have hh := mul_le_mul_of_nonneg_right hpq hHpos.le
    have hh' := mul_le_mul_of_nonneg_right hp hQR
    apply (mul_le_mul_iff_right₀ hq).mp
    have he : (1/κ)*(q:ℝ)=(q:ℝ)/κ := by ring
    nlinarith only [hh,hh',hHq,hQle,he]
  have hqAbs : q.natAbs ≤ H := by
    have hh : (q.natAbs:ℝ) ≤ (H:ℝ) := by rw [castNatAbs,abs_of_pos hq,hqcast]; exact hqH
    exact_mod_cast hh
  have hQAbs : Q.natAbs ≤ H := by
    have hqHreal : (q:ℝ) ≤ (H:ℝ) := by rw [hqcast]; exact hqH
    have hh : (Q.natAbs:ℝ) ≤ (H:ℝ) := by rw [castNatAbs,abs_of_nonneg hQR]; exact hQle.trans hqHreal
    exact_mod_cast hh
  have hone : (1:ℝ) ≤ B := by linarith only [hB,div_pos (by norm_num : (0:ℝ)<1) hκ]
  exact ⟨p,q,P,Q,hd,hqAbs,hQAbs,hp.trans hone,hP.trans hB⟩

lemma parityPoint (W S : ℕ) (p q P Q : ℤ) (det : p*Q-P*q=1) :
    ∃ (a b I J : ℤ), 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧
      2*I-(W:ℤ)=a*p+b*P ∧ 2*J-(S:ℤ)=a*q+b*Q := by
  let a₀ := -((W:ℤ)*Q)+(S:ℤ)*P
  let b₀ := -((S:ℤ)*p)+(W:ℤ)*q
  let a := a₀%2
  let b := b₀%2
  let a₁ := a₀/2
  let b₁ := b₀/2
  let I := -(p*a₁+P*b₁)
  let J := -(q*a₁+Q*b₁)
  have ha : a+2*a₁=a₀ := by
    rw [Int.mul_comm 2 a₁]
    exact Int.emod_add_ediv_mul a₀ 2
  have hb : b+2*b₁=b₀ := by
    rw [Int.mul_comm 2 b₁]
    exact Int.emod_add_ediv_mul b₀ 2
  have hW : p*a₀+P*b₀=-(W:ℤ) := by
    dsimp [a₀,b₀]
    linear_combination -(W:ℤ)*det
  have hS : q*a₀+Q*b₀=-(S:ℤ) := by
    dsimp [a₀,b₀]
    linear_combination -(S:ℤ)*det
  have ha₀ : 0 ≤ a := Int.emod_nonneg _ (by decide)
  have hb₀ : 0 ≤ b := Int.emod_nonneg _ (by decide)
  have ha₁ : a < 2 := Int.emod_lt_of_pos _ (by decide)
  have hb₁ : b < 2 := Int.emod_lt_of_pos _ (by decide)
  refine ⟨a,b,I,J,ha₀,by omega,hb₀,by omega,?_,?_⟩
  · dsimp [I]
    linear_combination -hW-p*ha-P*hb
  · dsimp [J]
    linear_combination -hS-q*ha-Q*hb

lemma parityBounds {α : ℝ} {B H : ℕ} (hα : 0 < α) (hH : 1 ≤ H) {p q P Q a b : ℤ}
    (hg : good α B H p q P Q)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    let u := (a:ℝ)*(p:ℝ)+(b:ℝ)*(P:ℝ)
    let v := (a:ℝ)*(q:ℝ)+(b:ℝ)*(Q:ℝ)
    |v| ≤ 2*(H:ℝ) ∧ |u+α*v| *(H:ℝ) ≤ 2*(B:ℝ) ∧ |u| ≤ (2*α+2*(B:ℝ))*(H:ℝ) := by
  let u := (a:ℝ)*(p:ℝ)+(b:ℝ)*(P:ℝ)
  let v := (a:ℝ)*(q:ℝ)+(b:ℝ)*(Q:ℝ)
  change |v| ≤ 2*(H:ℝ) ∧ |u+α*v| *(H:ℝ) ≤ 2*(B:ℝ) ∧ |u| ≤ (2*α+2*(B:ℝ))*(H:ℝ)
  have haR : 0 ≤ (a:ℝ) := by exact_mod_cast ha
  have hbR : 0 ≤ (b:ℝ) := by exact_mod_cast hb
  have haR' : (a:ℝ) ≤ 1 := by exact_mod_cast ha'
  have hbR' : (b:ℝ) ≤ 1 := by exact_mod_cast hb'
  have hq : |(q:ℝ)| ≤ H := by rw [← castNatAbs]; exact_mod_cast hg.2.1
  have hQ : |(Q:ℝ)| ≤ H := by rw [← castNatAbs]; exact_mod_cast hg.2.2.1
  have hHr : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : 0 ≤ (H:ℝ) := Nat.cast_nonneg _
  have hv : |v| ≤ 2*(H:ℝ) := by
    dsimp [v]
    calc
      _ ≤ |(a:ℝ)*(q:ℝ)|+|(b:ℝ)*(Q:ℝ)| := abs_add_le _ _
      _ ≤ (1:ℝ)*(H:ℝ)+1*(H:ℝ) := by
        rw [abs_mul,abs_mul,abs_of_nonneg haR,abs_of_nonneg hbR]
        exact add_le_add (mul_le_mul haR' hq (abs_nonneg _) zero_le_one)
          (mul_le_mul hbR' hQ (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  have he : u+α*v=(a:ℝ)*((p:ℝ)+α*(q:ℝ))+(b:ℝ)*((P:ℝ)+α*(Q:ℝ)) := by dsimp [u,v]; ring
  have hl : |u+α*v| *(H:ℝ) ≤ 2*(B:ℝ) := by
    rw [he]
    calc
      _ ≤ (|(a:ℝ)*((p:ℝ)+α*(q:ℝ))|+|(b:ℝ)*((P:ℝ)+α*(Q:ℝ))|)*(H:ℝ) :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) hH0
      _ = (a:ℝ)*(|(p:ℝ)+α*(q:ℝ)| *(H:ℝ))+(b:ℝ)*(|(P:ℝ)+α*(Q:ℝ)| *(H:ℝ)) := by
        rw [abs_mul,abs_mul,abs_of_nonneg haR,abs_of_nonneg hbR]
        ring
      _ ≤ 1*(B:ℝ)+1*(B:ℝ) := add_le_add
        (mul_le_mul haR' hg.2.2.2.1 (mul_nonneg (abs_nonneg _) hH0) zero_le_one)
        (mul_le_mul hbR' hg.2.2.2.2 (mul_nonneg (abs_nonneg _) hH0) zero_le_one)
      _ = _ := by ring
  refine ⟨hv,hl,?_⟩
  have hu : u=(u+α*v)-α*v := by ring
  have hh : |u+α*v| ≤ (2*(B:ℝ))*(H:ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_left hHr (abs_nonneg (u+α*v))
    have h₂ := mul_le_mul_of_nonneg_left hHr (show 0 ≤ 2*(B:ℝ) by positivity)
    linarith only [h₁,h₂,hl]
  rw [hu,sub_eq_add_neg]
  calc
    _ ≤ |u+α*v|+|-(α*v)| := abs_add_le _ _
    _ ≤ (2*(B:ℝ))*(H:ℝ)+α*(2*(H:ℝ)) := by
      rw [abs_neg,abs_mul,abs_of_pos hα]
      exact add_le_add hh (mul_le_mul_of_nonneg_left hv hα.le)
    _ = _ := by ring

lemma intPoint {W : ℕ} {I : ℤ} (h : |2*(I:ℝ)-(W:ℝ)| ≤ (W:ℝ)) :
    ∃ i : ℕ, i ≤ W ∧ (i:ℝ)=(I:ℝ) := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp h
  have hI : 0 ≤ I := by exact_mod_cast (show 0 ≤ (I:ℝ) by linarith only [hlo])
  have hEq := Int.toNat_of_nonneg hI
  refine ⟨I.toNat,?_,by exact_mod_cast hEq⟩
  have hl : (I:ℝ) ≤ (W:ℝ) := by linarith only [hhi]
  have hz : I ≤ (W:ℤ) := by exact_mod_cast hl
  exact_mod_cast (show (I.toNat:ℤ) ≤ (W:ℤ) by rwa [hEq])

def gain (W S i j : ℕ) : ℕ := min (i*j) ((W-i)*(S-j))

lemma castGain {W S i j : ℕ} (hi : i ≤ W) (hj : j ≤ S) : (gain W S i j : ℝ) =
    min ((i:ℝ)*(j:ℝ)) (((W:ℝ)-i)*((S:ℝ)-j)) := by
  unfold gain
  rw [Nat.cast_min, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hi, Nat.cast_sub hj]

lemma deficit (W S i j : ℝ) :
    let u := 2*i-W
    let v := 2*j-S
    W*S-4*min (i*j) ((W-i)*(S-j)) = |S*u+W*v|-u*v := by
  let u := 2*i-W
  let v := 2*j-S
  change W*S-4*min (i*j) ((W-i)*(S-j)) = |S*u+W*v|-u*v
  have h₁ : 4*(i*j)=W*S+u*v+(S*u+W*v) := by dsimp [u,v]; ring
  have h₂ : 4*((W-i)*(S-j))=W*S+u*v-(S*u+W*v) := by dsimp [u,v]; ring
  rcases le_total 0 (S*u+W*v) with h | h
  · have he : (W-i)*(S-j) ≤ i*j := by nlinarith only [h,h₁,h₂]
    rw [min_eq_right he,abs_of_nonneg h]
    nlinarith only [h₂]
  · have he : i*j ≤ (W-i)*(S-j) := by nlinarith only [h,h₁,h₂]
    rw [min_eq_left he,abs_of_nonpos h]
    nlinarith only [h₁]

lemma sideDeficit (W S i j : ℝ) (hS : 0 < S) (hj₀ : 0 ≤ j) (hjS : j ≤ S) :
    (W/S)*(2*j-S)^2 ≤ W*S-4*min (i*j) ((W-i)*(S-j)) := by
  let m := W*(S-j)/S
  have h₀ : m*j = (W*j/S)*(S-j) := by dsimp [m]; ring
  have h₁ : W-m = W*j/S := by dsimp [m]; field_simp [hS.ne'] <;> ring
  have he : W*S-4*(m*j)=(W/S)*(2*j-S)^2 := by dsimp [m]; field_simp [hS.ne'] <;> ring
  have hmin : min (i*j) ((W-i)*(S-j)) ≤ m*j := by
    by_cases hi : i≤m
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hi hj₀)
    · have hp := mul_le_mul_of_nonneg_right (sub_le_sub_left (le_of_not_ge hi) W)
          (sub_nonneg.mpr hjS)
      rw [h₁,←h₀] at hp
      exact (min_le_right _ _).trans hp
  rw [←he]
  linarith only [hmin]

lemma bisection {α : ℝ} {B C W S H : ℕ} (hα : 0<α) (hH : 1≤H)
    {p q P Q : ℤ} (hg : good α B H p q P Q)
    (hW : (2*α+2*(B:ℝ))*(H:ℝ) ≤ (W:ℝ)) (hS : 2*(H:ℝ) ≤ (S:ℝ))
    (hSup : (S:ℝ) ≤ 8*(H:ℝ)^3) (hne : |(W:ℝ)-α*(S:ℝ)| ≤ (C:ℝ)*(H:ℝ)) :
    ∃ i j : ℕ, i≤W ∧ j≤S ∧
      (W:ℝ)*(S:ℝ)-4*(gain W S i j:ℝ) ≤ (16*(B:ℝ)+2*(C:ℝ)+2*(2*α+2*(B:ℝ)))*(H:ℝ)^2 := by
  obtain ⟨a,b,I,J,ha,ha',hb,hb',hu,hv⟩ := parityPoint W S p q P Q hg.1
  obtain ⟨hV,hLin,hU⟩ := parityBounds hα hH hg ha ha' hb hb'
  have hUr : 2*(I:ℝ)-(W:ℝ)=(a:ℝ)*(p:ℝ)+(b:ℝ)*(P:ℝ) := by exact_mod_cast hu
  have hVr : 2*(J:ℝ)-(S:ℝ)=(a:ℝ)*(q:ℝ)+(b:ℝ)*(Q:ℝ) := by exact_mod_cast hv
  obtain ⟨i,hi,hiEq⟩ := intPoint (by rw [hUr]; exact hU.trans hW)
  obtain ⟨j,hj,hjEq⟩ := intPoint (by rw [hVr]; exact hV.trans hS)
  let u := 2*(i:ℝ)-(W:ℝ)
  let v := 2*(j:ℝ)-(S:ℝ)
  have huh : |u| ≤ (2*α+2*(B:ℝ))*(H:ℝ) := by dsimp [u]; rw [hiEq,hUr]; exact hU
  have hvh : |v| ≤ 2*(H:ℝ) := by dsimp [v]; rw [hjEq,hVr]; exact hV
  have hlu : |u+α*v| *(H:ℝ) ≤ 2*(B:ℝ) := by dsimp [u,v]; rw [hiEq,hjEq,hUr,hVr]; exact hLin
  have hHr : 0<(H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have hq := (le_div_iff₀ hHr).mpr hlu
  have hE : (S:ℝ)*u+(W:ℝ)*v=(S:ℝ)*(u+α*v)+((W:ℝ)-α*(S:ℝ))*v := by ring
  have hL : |(S:ℝ)*u+(W:ℝ)*v| ≤ (16*(B:ℝ)+2*(C:ℝ))*(H:ℝ)^2 := by
    rw [hE]
    calc
      _ ≤ |(S:ℝ)*(u+α*v)|+|((W:ℝ)-α*(S:ℝ))*v| := abs_add_le _ _
      _ ≤ (8*(H:ℝ)^3)*(2*(B:ℝ)/(H:ℝ))+((C:ℝ)*(H:ℝ))*(2*(H:ℝ)) := by
        rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg S)]
        exact add_le_add (mul_le_mul hSup hq (abs_nonneg _) (by positivity))
          (mul_le_mul hne hvh (abs_nonneg _) (by positivity))
      _ = _ := by field_simp [hHr.ne'] <;> ring
  have hp : |u*v| ≤ ((2*α+2*(B:ℝ))*(H:ℝ))*(2*(H:ℝ)) := by
    rw [abs_mul]
    exact mul_le_mul huh hvh (abs_nonneg _) (by positivity)
  refine ⟨i,j,hi,hj,?_⟩
  rw [castGain hi hj]
  have hdf := deficit (W:ℝ) (S:ℝ) (i:ℝ) (j:ℝ)
  change (W:ℝ)*(S:ℝ)-4*min ((i:ℝ)*(j:ℝ)) (((W:ℝ)-i)*((S:ℝ)-j)) =
    |(S:ℝ)*u+(W:ℝ)*v|-u*v at hdf
  rw [hdf]
  nlinarith only [hL,hp,neg_le_abs (u*v)]

lemma absFromSquare {z h A : ℝ} (hh : 0 ≤ h) (hA : 0 ≤ A) (hSq : z^2 ≤ A*h^2) :
    |z| ≤ (1+A)*h := by
  have hOne : A ≤ (1+A)^2 := by nlinarith only [hA,sq_nonneg A]
  have he : ((1+A)*h)^2=(1+A)^2*h^2 := by ring
  apply (sq_le_sq₀ (abs_nonneg z) (mul_nonneg (by linarith) hh)).mp
  rw [sq_abs,he]
  exact hSq.trans (mul_le_mul_of_nonneg_right hOne (sq_nonneg h))

lemma triangleSub (x y : ℝ) : |x-y| ≤ |x|+|y| := by
  simpa only [sub_eq_add_neg,abs_neg] using abs_add_le x (-y)

lemma coefficient {α H B V Z u v p q : ℝ} (hV : 0 ≤ V)
    (hq : |q| ≤ H) (hp : |p+α*q| *H ≤ B)
    (hu : H*|u+α*v| ≤ Z) (hv : |v| ≤ V*H) : |q*u-p*v| ≤ Z+V*B := by
  have he : q*u-p*v=q*(u+α*v)-v*(p+α*q) := by ring
  rw [he]
  calc
    _ ≤ |q*(u+α*v)|+|v*(p+α*q)| := triangleSub _ _
    _ = |q| *|u+α*v|+|v| *|p+α*q| := by rw [abs_mul,abs_mul]
    _ ≤ H*|u+α*v|+(V*H)*|p+α*q| := add_le_add
      (mul_le_mul_of_nonneg_right hq (abs_nonneg _)) (mul_le_mul_of_nonneg_right hv (abs_nonneg _))
    _ = H*|u+α*v|+V*(|p+α*q| *H) := by ring
    _ ≤ Z+V*B := add_le_add hu (mul_le_mul_of_nonneg_left hp hV)

set_option maxHeartbeats 1600000 in
lemma result (α : ℝ) (hα : 0<α)
    (hBad : ∃ κ : ℝ, 0<κ ∧ ∀ (q : ℕ) (p : ℤ), 0<q → κ ≤ (q:ℝ)*|(q:ℝ)*α-(p:ℝ)|)
    (C : ℕ) : ∃ B K : ℕ, ∀ H : ℕ, 1≤H →
      (∃ p q P Q, good α B H p q P Q) ∧
      ∀ p q P Q, good α B H p q P Q → ∀ W S : ℕ, 0<W → H^3≤S → S≤8*H^3 →
        |(W:ℝ)-α*(S:ℝ)|≤(C:ℝ)*(H:ℝ) →
        ∀ i j : ℕ, i≤W → j≤S →
          (∀ a b : ℕ, a≤W → b≤S → gain W S a b ≤ gain W S i j+C*H^2) →
          ∃ k l : ℤ, k.natAbs≤K ∧ l.natAbs≤K ∧
            2*(i:ℤ)-(W:ℤ)=k*p+l*P ∧ 2*(j:ℤ)-(S:ℤ)=k*q+l*Q := by
  obtain ⟨κ,hκ,hbad⟩ := hBad
  let B := ⌈1+1/κ⌉₊
  have hB : 1+1/κ ≤ (B:ℝ) := Nat.le_ceil _
  let A := α+(C:ℝ)
  let M := 2+(2*(C:ℝ)+2*(B:ℝ))/α
  let D := (8*α*M+(C:ℝ))*(8*M) + (16*(B:ℝ)+2*(C:ℝ)+2*(2*α+2*(B:ℝ))) + 4*(C:ℝ)
  let U := 1+D*A
  let V := 1+2*D/α+8*M
  let Z := D+U*V+(C:ℝ)*V
  let K := ⌈Z+V*(B:ℝ)⌉₊
  have hK : Z+V*(B:ℝ) ≤ (K:ℝ) := Nat.le_ceil _
  have hA : 0≤A := by dsimp [A]; positivity
  have hM : 2≤M := by dsimp [M]; exact le_add_of_nonneg_right (by positivity)
  have hM₀ : 0≤M := by linarith only [hM]
  have hD : 0≤D := by dsimp [D]; positivity
  have hU : 0≤U := by dsimp [U]; positivity
  have hV : 0≤V := by dsimp [V]; positivity
  refine ⟨B,K,?_⟩
  intro H hH
  refine ⟨basis hκ hbad hB hH,?_⟩
  intro p q P Q hg W S hW hSlo hSup hnear i j hi hj hbest
  have hH1 : (1:ℝ)≤(H:ℝ) := by exact_mod_cast hH
  have hrH : 0<(H:ℝ) := by linarith only [hH1]
  have hH0 : 0≤(H:ℝ) := hrH.le
  have hfW : 0<(W:ℝ) := by exact_mod_cast hW
  have hsLo : (H:ℝ)^3≤(S:ℝ) := by exact_mod_cast hSlo
  have hsUp : (S:ℝ)≤8*(H:ℝ)^3 := by exact_mod_cast hSup
  have hs0 : 0<(S:ℝ) := (pow_pos hrH _).trans_le hsLo
  have hs1 : (H:ℝ)≤(S:ℝ) := by
    have hh : (1:ℝ)≤(H:ℝ)^2 := by nlinarith only [hH1,sq_nonneg ((H:ℝ)-1)]
    have hp := mul_le_mul_of_nonneg_right hh hH0
    have hd : (H:ℝ)≤(H:ℝ)^3 := by nlinarith only [hp]
    exact hd.trans hsLo
  obtain ⟨hwLo,hwUp⟩ := abs_le.mp hnear
  have hwA : (W:ℝ) ≤ A*(S:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hs1 (Nat.cast_nonneg C)
    dsimp [A]
    nlinarith only [h,hwUp]
  have hrA : (W:ℝ)/(S:ℝ)≤A := (div_le_iff₀ hs0).mpr hwA
  have largeScale (h : M≤(H:ℝ)^2) : 2*α+2*(C:ℝ)+2*(B:ℝ) ≤ α*(H:ℝ)^2 := by
    have hh := mul_le_mul_of_nonneg_left h hα.le
    have he : α*M=2*α+2*(C:ℝ)+2*(B:ℝ) := by dsimp [M]; field_simp [hα.ne'] <;> ring
    rwa [he] at hh
  have smallS (h : (H:ℝ)^2≤M) : (S:ℝ) ≤ (8*M)*(H:ℝ) := by
    have hh := mul_le_mul_of_nonneg_right h hH0
    nlinarith only [hsUp,hh]
  have smallW (h : (H:ℝ)^2≤M) : (W:ℝ)≤(8*α*M+(C:ℝ))*(H:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left (smallS h) hα.le
    nlinarith only [hwUp,hh]
  have hd : (W:ℝ)*(S:ℝ)-4*(gain W S i j:ℝ) ≤ D*(H:ℝ)^2 := by
    by_cases hlarge : M≤(H:ℝ)^2
    · have hm := mul_le_mul_of_nonneg_right (largeScale hlarge) hH0
      have hM' : 2≤(H:ℝ)^2 := hM.trans hlarge
      have hms := mul_le_mul_of_nonneg_right hM' hH0
      have hSbig : 2*(H:ℝ)≤(S:ℝ) := by nlinarith only [hms,hsLo]
      have hWx := mul_le_mul_of_nonneg_left hsLo hα.le
      have hWbig : (2*α+2*(B:ℝ))*(H:ℝ)≤(W:ℝ) := by
        nlinarith only [hm,hWx,hwLo,mul_nonneg (Nat.cast_nonneg C) hH0]
      obtain ⟨a,b,ha,hb,hgain⟩ := bisection hα hH hg hWbig hSbig hsUp hnear
      have hn : (gain W S a b:ℝ) ≤ (gain W S i j:ℝ)+(C:ℝ)*(H:ℝ)^2 := by
        exact_mod_cast hbest a b ha hb
      have hp : 0≤((8*α*M+(C:ℝ))*(8*M))*(H:ℝ)^2 := by positivity
      dsimp [D]
      nlinarith only [hgain,hn,hp]
    · have hsmall : (H:ℝ)^2≤M := le_of_not_ge hlarge
      have hBound := mul_le_mul (smallW hsmall) (smallS hsmall) hs0.le (by positivity)
      have hGain0 : 0≤(gain W S i j:ℝ) := Nat.cast_nonneg _
      have hRest : 0≤(16*(B:ℝ)+2*(C:ℝ)+2*(2*α+2*(B:ℝ))+4*(C:ℝ))*(H:ℝ)^2 := by positivity
      dsimp [D]
      nlinarith only [hBound,hGain0,hRest]
  let u := 2*(i:ℝ)-(W:ℝ)
  let v := 2*(j:ℝ)-(S:ℝ)
  have hir : (i:ℝ)≤(W:ℝ) := by exact_mod_cast hi
  have hjr : (j:ℝ)≤(S:ℝ) := by exact_mod_cast hj
  have had := deficit (W:ℝ) (S:ℝ) (i:ℝ) (j:ℝ)
  change (W:ℝ)*(S:ℝ)-4*min ((i:ℝ)*(j:ℝ)) (((W:ℝ)-i)*((S:ℝ)-j)) =
    |(S:ℝ)*u+(W:ℝ)*v|-u*v at had
  have hdu : ((S:ℝ)/(W:ℝ))*u^2 ≤ (W:ℝ)*(S:ℝ)-4*(gain W S i j:ℝ) := by
    rw [castGain hi hj]
    have h := sideDeficit (S:ℝ) (W:ℝ) (j:ℝ) (i:ℝ) hfW (Nat.cast_nonneg _) hir
    simpa only [u,mul_comm] using h
  have hdv : ((W:ℝ)/(S:ℝ))*v^2 ≤ (W:ℝ)*(S:ℝ)-4*(gain W S i j:ℝ) := by
    rw [castGain hi hj]
    exact sideDeficit (W:ℝ) (S:ℝ) (i:ℝ) (j:ℝ) hs0 (Nat.cast_nonneg _) hjr
  have hu : |u|≤U*(H:ℝ) := by
    have hr₀ := div_nonneg hfW.le hs0.le
    have hm := mul_le_mul_of_nonneg_left (hdu.trans hd) hr₀
    have he : ((W:ℝ)/(S:ℝ))*(((S:ℝ)/(W:ℝ))*u^2)=u^2 := by
      field_simp [hfW.ne',hs0.ne'] <;> ring
    rw [he] at hm
    have hh := hm.trans (mul_le_mul_of_nonneg_right hrA (by positivity : 0≤D*(H:ℝ)^2))
    have hsq : u^2≤(D*A)*(H:ℝ)^2 := by nlinarith only [hh]
    exact absFromSquare hH0 (mul_nonneg hD hA) hsq
  have hv : |v|≤V*(H:ℝ) := by
    by_cases hlarge : M≤(H:ℝ)^2
    · have hp := mul_le_mul_of_nonneg_right (largeScale hlarge) hH0
      have hs := mul_le_mul_of_nonneg_left hsLo hα.le
      have hw : (α/2)*(S:ℝ)≤(W:ℝ) := by
        nlinarith only [hp,hs,hwLo,mul_nonneg hα.le hH0,mul_nonneg (Nat.cast_nonneg B) hH0]
      have hr : α/2≤(W:ℝ)/(S:ℝ) := (le_div_iff₀ hs0).mpr hw
      have hh := (mul_le_mul_of_nonneg_right hr (sq_nonneg v)).trans (hdv.trans hd)
      have hmul := mul_le_mul_of_nonneg_left hh (show 0≤2/α by positivity)
      have he : (2/α)*((α/2)*v^2)=v^2 := by field_simp [hα.ne'] <;> ring
      rw [he] at hmul
      have hsq : v^2≤(2*D/α)*(H:ℝ)^2 := by
        calc
          v^2 ≤ (2/α)*(D*(H:ℝ)^2) := hmul
          _ = (2*D/α)*(H:ℝ)^2 := by field_simp [hα.ne'] <;> ring
      exact (absFromSquare hH0 (show 0≤2*D/α by positivity) hsq).trans
        (mul_le_mul_of_nonneg_right (show 1+2*D/α≤V by dsimp [V]; linarith only [hM₀]) hH0)
    · have hx : |v|≤(S:ℝ) := by
        dsimp [v]
        apply abs_le.mpr
        have hj₀ : 0≤(j:ℝ) := Nat.cast_nonneg _
        constructor <;> linarith only [hj₀,hjr]
      have hm := smallS (le_of_not_ge hlarge)
      exact hx.trans (hm.trans (mul_le_mul_of_nonneg_right
        (show 8*M≤V by dsimp [V]; linarith only [(show 0≤2*D/α by positivity)]) hH0))
  have huv : u*v≤(U*V)*(H:ℝ)^2 := by
    have hp := mul_le_mul hu hv (abs_nonneg _) (mul_nonneg hU hH0)
    have h := le_abs_self (u*v)
    rw [abs_mul] at h
    nlinarith only [hp,h]
  have ht : |(S:ℝ)*u+(W:ℝ)*v|≤(D+U*V)*(H:ℝ)^2 := by
    rw [castGain hi hj,had] at hd
    nlinarith only [hd,huv]
  have hl : (H:ℝ)*|u+α*v|≤Z := by
    have he : (S:ℝ)*(u+α*v)=(S:ℝ)*u+(W:ℝ)*v-((W:ℝ)-α*(S:ℝ))*v := by ring
    have hdist : |((W:ℝ)-α*(S:ℝ))*v|≤((C:ℝ)*V)*(H:ℝ)^2 := by
      rw [abs_mul]
      have h := mul_le_mul hnear hv (abs_nonneg _) (by positivity)
      nlinarith only [h]
    have hSabs : (S:ℝ)*|u+α*v|≤Z*(H:ℝ)^2 := by
      calc
        _ = |(S:ℝ)*(u+α*v)| := by rw [abs_mul,abs_of_pos hs0]
        _ = |(S:ℝ)*u+(W:ℝ)*v-((W:ℝ)-α*(S:ℝ))*v| := by rw [he]
        _ ≤ _ := by
          have h := triangleSub ((S:ℝ)*u+(W:ℝ)*v) (((W:ℝ)-α*(S:ℝ))*v)
          dsimp [Z]
          nlinarith only [h,ht,hdist]
    have hh := (mul_le_mul_of_nonneg_right hsLo (abs_nonneg (u+α*v))).trans hSabs
    apply (mul_le_mul_iff_right₀ (pow_pos hrH 2)).mp
    nlinarith only [hh]
  let uZ : ℤ := 2*(i:ℤ)-(W:ℤ)
  let vZ : ℤ := 2*(j:ℤ)-(S:ℤ)
  have huEq : (uZ:ℝ)=u := by simp [uZ,u,Int.cast_sub,Int.cast_mul]
  have hvEq : (vZ:ℝ)=v := by simp [vZ,v,Int.cast_sub,Int.cast_mul]
  let k : ℤ := Q*uZ-P*vZ
  let l : ℤ := p*vZ-q*uZ
  have hq : |(q:ℝ)|≤(H:ℝ) := by rw [←castNatAbs]; exact_mod_cast hg.2.1
  have hQ : |(Q:ℝ)|≤(H:ℝ) := by rw [←castNatAbs]; exact_mod_cast hg.2.2.1
  have hk : |(k:ℝ)|≤Z+V*(B:ℝ) := by
    simpa only [k,Int.cast_sub,Int.cast_mul,huEq,hvEq] using
      coefficient hV hQ hg.2.2.2.2 hl hv
  have hl' : |(l:ℝ)|≤Z+V*(B:ℝ) := by
    have he : (l:ℝ)=-((q:ℝ)*u-(p:ℝ)*v) := by
      simp only [l,Int.cast_sub,Int.cast_mul,huEq,hvEq]
      ring
    rw [he,abs_neg]
    exact coefficient hV hq hg.2.2.2.1 hl hv
  have hkK : k.natAbs ≤ K := by
    have h : (k.natAbs:ℝ) ≤ (K:ℝ) := by rw [castNatAbs]; exact hk.trans hK
    exact_mod_cast h
  have hlK : l.natAbs ≤ K := by
    have h : (l.natAbs:ℝ) ≤ (K:ℝ) := by rw [castNatAbs]; exact hl'.trans hK
    exact_mod_cast h
  have he : p*Q-P*q=1 := hg.1
  refine ⟨k,l,hkK,hlK,?_⟩
  constructor
  · change uZ=k*p+l*P
    dsimp [k,l]
    linear_combination -uZ*he
  · change vZ=k*q+l*Q
    dsimp [k,l]
    linear_combination -vZ*he

end PEqualNP.Outside.L_lib_2669_aux

theorem PEqualNP.Outside.L_lib_2669 :
  ∀ α : ℝ, 0 < α →
   (∃ κ : ℝ, 0 < κ ∧ ∀ (q : Nat) (p : ℤ), 0 < q →
     κ ≤ (q : ℝ) * |(q : ℝ)*α-(p : ℝ)|) →
   ∀ C : Nat, ∃ B K : Nat, ∀ H : Nat, 1 ≤ H →
     let good := fun (p q P Q : ℤ) =>
       p*Q-P*q = 1 ∧ q.natAbs ≤ H ∧ Q.natAbs ≤ H ∧
       |(p : ℝ)+α*(q : ℝ)| * (H : ℝ) ≤ B ∧ |(P : ℝ)+α*(Q : ℝ)| * (H : ℝ) ≤ B
     (∃ p q P Q, good p q P Q) ∧
     ∀ p q P Q, good p q P Q → ∀ W S : Nat, 0 < W → H^3 ≤ S → S ≤ 8*H^3 →
       |(W : ℝ)-α*(S : ℝ)| ≤ (C : ℝ)*H →
       let gain := fun i j : Nat => min (i*j) ((W-i)*(S-j))
       ∀ i j : Nat, i ≤ W → j ≤ S →
         (∀ a b : Nat, a ≤ W → b ≤ S → gain a b ≤ gain i j + C*H^2) →
         ∃ k l : ℤ, k.natAbs ≤ K ∧ l.natAbs ≤ K ∧
           2*(i : ℤ)-(W : ℤ) = k*p+l*P ∧ 2*(j : ℤ)-(S : ℤ) = k*q+l*Q :=
  PEqualNP.Outside.L_lib_2669_aux.result
