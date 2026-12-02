import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_244_aux

open Finset

def enc (M : ℕ) {D : ℕ} (u : Fin D → ℕ) : ℕ := ∑ d, u d * M ^ (d : ℕ)

theorem enc_succ (M : ℕ) {D : ℕ} (u : Fin (D + 1) → ℕ) :
    enc M u = u 0 + M * enc M (fun i : Fin D => u i.succ) := by
  unfold enc
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem enc_lt (M : ℕ) : ∀ (D : ℕ) (u : Fin D → ℕ), (∀ d, u d < M) → enc M u < M ^ D
  | 0, u, _ => by simp [enc]
  | D + 1, u, hu => by
    have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) (hu 0)
    have ih := enc_lt M D (fun i => u i.succ) (fun i => hu _)
    have h0 := hu 0
    rw [enc_succ, pow_succ]
    nlinarith

theorem enc_inj (M : ℕ) : ∀ (D : ℕ) (u u' : Fin D → ℕ), (∀ d, u d < M) → (∀ d, u' d < M) →
    enc M u = enc M u' → u = u'
  | 0, _, _, _, _, _ => funext (fun d => d.elim0)
  | D + 1, u, u', hu, hu', h => by
    have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) (hu 0)
    rw [enc_succ, enc_succ] at h
    have h0 : u 0 = u' 0 := by
      have := congrArg (· % M) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hu 0), Nat.mod_eq_of_lt (hu' 0)] at this
      exact this
    rw [h0] at h
    have h1 := Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel h)
    have hrest := enc_inj M D (fun i => u i.succ) (fun i => u' i.succ) (fun i => hu _) (fun i => hu' _) h1
    funext d
    refine Fin.cases ?_ ?_ d
    · exact h0
    · intro i
      exact congrFun hrest i

theorem enc_lin (M a b : ℕ) {D : ℕ} (x y : Fin D → ℕ) :
    enc M (fun d => a * x d + b * y d) = a * enc M x + b * enc M y := by
  unfold enc
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem enc_smul (M c : ℕ) {D : ℕ} (z : Fin D → ℕ) :
    enc M (fun d => c * z d) = c * enc M z := by
  unfold enc
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

def Good (B r : ℕ) {D : ℕ} (x : Fin D → ℕ) : Prop := (∀ d, x d < B) ∧ ∑ d, x d ^ 2 = r

theorem conv (w B r : ℕ) {D : ℕ} (α β : ℕ) (hα : 0 < α) (hβ : 0 < β) (hw : α + β < w)
    (x y z : Fin D → ℕ) (hx : Good B r x) (hy : Good B r y) (hz : Good B r z)
    (h : α * enc (w * B) x + β * enc (w * B) y = (α + β) * enc (w * B) z) : x = y ∧ x = z := by
  have hd : (fun d => α * x d + β * y d) = (fun d => (α + β) * z d) := by
    apply enc_inj (w * B) D
    · intro d
      have h1 : α * x d ≤ α * B := Nat.mul_le_mul_left _ (le_of_lt (hx.1 d))
      have h2 : β * y d ≤ β * B := Nat.mul_le_mul_left _ (le_of_lt (hy.1 d))
      have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hx.1 d)
      have h3 : (α + β) * B < w * B := Nat.mul_lt_mul_of_pos_right hw hB
      nlinarith
    · intro d
      have h1 : (α + β) * z d ≤ (α + β) * B := Nat.mul_le_mul_left _ (le_of_lt (hz.1 d))
      have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hz.1 d)
      have h3 : (α + β) * B < w * B := Nat.mul_lt_mul_of_pos_right hw hB
      omega
    · rw [enc_lin, enc_smul]
      exact h
  have hpt : ∀ d, x d = y d := by
    have key : ∑ d, ((α : ℤ) * β * ((x d : ℤ) - y d) ^ 2) = 0 := by
      have hp : ∀ d, ((α : ℤ) * β * ((x d : ℤ) - y d) ^ 2) =
          ((α : ℤ) + β) * α * (x d : ℤ) ^ 2 + ((α : ℤ) + β) * β * (y d : ℤ) ^ 2
            - ((α : ℤ) + β) ^ 2 * (z d : ℤ) ^ 2 := by
        intro d
        have e1 : α * x d + β * y d = (α + β) * z d := congrFun hd d
        have e2 : (α : ℤ) * x d + β * y d = ((α : ℤ) + β) * z d := by exact_mod_cast e1
        have e3 : ((α : ℤ) + β) ^ 2 * (z d : ℤ) ^ 2 = ((α : ℤ) * x d + β * y d) ^ 2 := by
          rw [e2]; ring
        rw [e3]; ring
      rw [Finset.sum_congr rfl (fun d _ => hp d), Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      have sx : ∑ d, ((x d : ℤ)) ^ 2 = r := by exact_mod_cast hx.2
      have sy : ∑ d, ((y d : ℤ)) ^ 2 = r := by exact_mod_cast hy.2
      have sz : ∑ d, ((z d : ℤ)) ^ 2 = r := by exact_mod_cast hz.2
      rw [sx, sy, sz]
      ring
    have hnn : ∀ d ∈ (univ : Finset (Fin D)), 0 ≤ ((α : ℤ) * β * ((x d : ℤ) - y d) ^ 2) := by
      intro d _
      positivity
    have hz0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp key
    intro d
    have e := hz0 d (Finset.mem_univ d)
    have hab : (0 : ℤ) < α * β := by positivity
    have e2 : ((x d : ℤ) - y d) ^ 2 = 0 := (mul_eq_zero.mp e).resolve_left (ne_of_gt hab)
    have e3 : (x d : ℤ) - y d = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp e2
    omega
  refine ⟨funext hpt, funext fun d => ?_⟩
  have e1 : α * x d + β * y d = (α + β) * z d := congrFun hd d
  rw [← hpt d] at e1
  have : (α + β) * x d = (α + β) * z d := by rw [← e1]; ring
  exact Nat.eq_of_mul_eq_mul_left (by omega) this

theorem tri_sorted (w B r : ℕ) {D : ℕ} (i j m : ℕ) (hij : i < j) (hjm : j < m) (hmw : m < w)
    (x y z : Fin D → ℕ) (hx : Good B r x) (hy : Good B r y) (hz : Good B r z)
    (h : ((j : ℤ) - i) * enc (w * B) x + ((m : ℤ) - j) * enc (w * B) y
      = ((m : ℤ) - i) * enc (w * B) z) : x = y ∧ x = z := by
  obtain ⟨α, rfl⟩ := Nat.exists_eq_add_of_lt hij
  obtain ⟨β, rfl⟩ := Nat.exists_eq_add_of_lt hjm
  apply conv w B r (α + 1) (β + 1) (by omega) (by omega) (by omega) x y z hx hy hz
  have : (((α + 1 : ℕ) : ℤ)) * enc (w * B) x + ((β + 1 : ℕ) : ℤ) * enc (w * B) y
      = (((α + 1) + (β + 1) : ℕ) : ℤ) * enc (w * B) z := by
    push_cast at h ⊢
    linear_combination h
  exact_mod_cast this

theorem tri_any (w B r : ℕ) {D : ℕ} (a b c : ℕ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a < w) (hb : b < w) (hc : c < w)
    (u u1 u2 : Fin D → ℕ) (hu : Good B r u) (hu1 : Good B r u1) (hu2 : Good B r u2)
    (h : ((b : ℤ) - a) * enc (w * B) u + ((c : ℤ) - b) * enc (w * B) u2
      + ((a : ℤ) - c) * enc (w * B) u1 = 0) : u = u1 := by
  rcases Nat.lt_or_gt_of_ne hab with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hbc with h3 | h3
  ·
    exact (tri_sorted w B r a b c h1 h3 hc u u2 u1 hu hu2 hu1 (by linear_combination h)).2
  ·
    have e := tri_sorted w B r a c b h2 h3 hb u1 u2 u hu1 hu2 hu (by linear_combination -h)
    exact e.2.symm
  · omega
  ·
    have e := tri_sorted w B r c a b h2 h1 hb u1 u u2 hu1 hu hu2 (by linear_combination h)
    exact e.1.symm
  ·
    exact (tri_sorted w B r b a c h1 h2 hc u u1 u2 hu hu1 hu2 (by linear_combination -h)).1
  · omega
  ·
    have e := tri_sorted w B r b c a h3 h2 ha u2 u1 u hu2 hu1 hu (by linear_combination h)
    exact e.2.symm.trans e.1
  ·
    have e := tri_sorted w B r c b a h3 h1 ha u2 u u1 hu2 hu hu1 (by linear_combination -h)
    exact e.1.symm.trans e.2

theorem sphere_exists (D B : ℕ) : ∃ (A : Finset (Fin D → Fin B)) (r : ℕ),
    (∀ u ∈ A, ∑ d, ((u d : ℕ)) ^ 2 = r) ∧ B ^ D ≤ A.card * (D * B ^ 2 + 1) := by
  classical
  let f : (Fin D → Fin B) → ℕ := fun u => ∑ d, ((u d : ℕ)) ^ 2
  let K := D * B ^ 2 + 1
  have hmaps : ((univ : Finset (Fin D → Fin B)) : Set (Fin D → Fin B)).MapsTo f (range K) := by
    intro u _
    simp only [coe_range, Set.mem_Iio]
    have : f u ≤ D * B ^ 2 := by
      have hle : ∀ d ∈ (univ : Finset (Fin D)), ((u d : ℕ)) ^ 2 ≤ B ^ 2 :=
        fun d _ => Nat.pow_le_pow_left (le_of_lt (u d).isLt) 2
      calc f u ≤ ∑ _d : Fin D, B ^ 2 := Finset.sum_le_sum hle
        _ = D * B ^ 2 := by simp
    omega
  by_contra hcon
  push Not at hcon
  have hcard := card_eq_sum_card_fiberwise hmaps
  have hcu : (univ : Finset (Fin D → Fin B)).card = B ^ D := by simp
  have hlt : ∑ y ∈ range K, (univ.filter (fun u => f u = y)).card * K < ∑ _y ∈ range K, B ^ D := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨0, by simp [K]⟩
    · intro y _
      exact hcon (univ.filter (fun u => f u = y)) y (fun u hu => (Finset.mem_filter.mp hu).2)
  rw [← Finset.sum_mul, ← hcard, hcu] at hlt
  simp only [sum_const, card_range, smul_eq_mul] at hlt
  rw [mul_comm] at hlt
  exact lt_irrefl _ hlt

def E (w B : ℕ) {D : ℕ} (u : Fin D → Fin B) : ℕ := enc (w * B) (fun d => (u d : ℕ))

def val (w B D p : ℕ) (u : Fin D → Fin B) (a : ℕ) : ℕ :=
  (p + a * E w B u) + a * (2 * w * (w * B) ^ D)

theorem E_lt (w B : ℕ) {D : ℕ} (hw : 1 ≤ w) (u : Fin D → Fin B) : E w B u < (w * B) ^ D :=
  enc_lt (w * B) D _ (fun d => lt_of_lt_of_le (u d).isLt (Nat.le_mul_of_pos_left B hw))

theorem E_inj (w B : ℕ) {D : ℕ} (hw : 1 ≤ w) {u₁ u₂ : Fin D → Fin B} (h : E w B u₁ = E w B u₂) :
    u₁ = u₂ := by
  have := enc_inj (w * B) D _ _ (fun d => lt_of_lt_of_le (u₁ d).isLt (Nat.le_mul_of_pos_left B hw))
    (fun d => lt_of_lt_of_le (u₂ d).isLt (Nat.le_mul_of_pos_left B hw)) h
  funext d
  exact Fin.ext (congrFun this d)

theorem off_lt (w B D p : ℕ) (hw : 1 ≤ w) (u : Fin D → Fin B) (a : ℕ)
    (hp : p < w * (w * B) ^ D) (ha : a < w) : p + a * E w B u < 2 * w * (w * B) ^ D := by
  have h1 := E_lt w B hw u
  have h2 : a * E w B u ≤ a * (w * B) ^ D := Nat.mul_le_mul_left _ h1.le
  have h3 : a * (w * B) ^ D < w * (w * B) ^ D :=
    Nat.mul_lt_mul_of_pos_right ha (lt_of_le_of_lt (Nat.zero_le _) h1)
  have h4 : 2 * w * (w * B) ^ D = w * (w * B) ^ D + w * (w * B) ^ D := by ring
  omega

theorem val_lt (v w B D p : ℕ) (hw : 1 ≤ w) (u : Fin D → Fin B) (a : ℕ)
    (hp : p < w * (w * B) ^ D) (ha : a < w) (hv : 2 * w ^ 2 * (w * B) ^ D ≤ v) :
    val w B D p u a < v := by
  have h1 := off_lt w B D p hw u a hp ha
  have h2 : a * (2 * w * (w * B) ^ D) + 2 * w * (w * B) ^ D ≤ w * (2 * w * (w * B) ^ D) := by
    have : a + 1 ≤ w := ha
    calc a * (2 * w * (w * B) ^ D) + 2 * w * (w * B) ^ D = (a + 1) * (2 * w * (w * B) ^ D) := by ring
      _ ≤ w * (2 * w * (w * B) ^ D) := Nat.mul_le_mul_right _ this
  have h3 : w * (2 * w * (w * B) ^ D) = 2 * w ^ 2 * (w * B) ^ D := by ring
  unfold val
  omega

theorem layer (S a₁ a₂ o₁ o₂ : ℕ) (h₁ : o₁ < S) (h₂ : o₂ < S) (h : o₁ + a₁ * S = o₂ + a₂ * S) :
    a₁ = a₂ ∧ o₁ = o₂ := by
  have hS : 0 < S := lt_of_le_of_lt (Nat.zero_le _) h₁
  have e1 := congrArg (· / S) h
  have e2 := congrArg (· % S) h
  simp only [Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt h₁, Nat.div_eq_of_lt h₂,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at e1 e2
  exact ⟨by omega, e2⟩

theorem val_eq (w B D : ℕ) (hw : 1 ≤ w) {p₁ p₂ a₁ a₂ : ℕ} {u₁ u₂ : Fin D → Fin B}
    (hp₁ : p₁ < w * (w * B) ^ D) (hp₂ : p₂ < w * (w * B) ^ D) (ha₁ : a₁ < w) (ha₂ : a₂ < w)
    (h : val w B D p₁ u₁ a₁ = val w B D p₂ u₂ a₂) :
    a₁ = a₂ ∧ p₁ + a₁ * E w B u₁ = p₂ + a₂ * E w B u₂ :=
  layer _ _ _ _ _ (off_lt w B D p₁ hw u₁ a₁ hp₁ ha₁) (off_lt w B D p₂ hw u₂ a₂ hp₂ ha₂) h

theorem two_meet (w B D : ℕ) (hw : 1 ≤ w) {p₁ p₂ a₁ b₁ a₂ b₂ : ℕ} {u₁ u₂ : Fin D → Fin B}
    (hp₁ : p₁ < w * (w * B) ^ D) (hp₂ : p₂ < w * (w * B) ^ D) (ha₁ : a₁ < w) (hb₁ : b₁ < w)
    (ha₂ : a₂ < w) (hb₂ : b₂ < w) (hab : a₁ ≠ b₁)
    (h1 : val w B D p₁ u₁ a₁ = val w B D p₂ u₂ a₂) (h2 : val w B D p₁ u₁ b₁ = val w B D p₂ u₂ b₂) :
    p₁ = p₂ ∧ u₁ = u₂ := by
  obtain ⟨ea, oa⟩ := val_eq w B D hw hp₁ hp₂ ha₁ ha₂ h1
  obtain ⟨eb, ob⟩ := val_eq w B D hw hp₁ hp₂ hb₁ hb₂ h2
  subst a₂
  subst b₂
  have hE : E w B u₁ = E w B u₂ := by
    have z : ((a₁ : ℤ) - b₁) * ((E w B u₁ : ℤ) - E w B u₂) = 0 := by
      have oa' : (p₁ : ℤ) + a₁ * E w B u₁ = p₂ + a₁ * E w B u₂ := by exact_mod_cast oa
      have ob' : (p₁ : ℤ) + b₁ * E w B u₁ = p₂ + b₁ * E w B u₂ := by exact_mod_cast ob
      linear_combination oa' - ob'
    rcases mul_eq_zero.mp z with h | h
    · exact absurd (by omega : a₁ = b₁) hab
    · omega
  refine ⟨?_, E_inj w B hw hE⟩
  rw [hE] at oa
  omega

theorem no_tri (w B D r : ℕ) (hw : 1 ≤ w) {p p₁ p₂ a b c₁ c₂ c₃ c₄ : ℕ} {u u₁ u₂ : Fin D → Fin B}
    (hp : p < w * (w * B) ^ D) (hp₁ : p₁ < w * (w * B) ^ D) (hp₂ : p₂ < w * (w * B) ^ D)
    (hu : Good B r (fun d => (u d : ℕ))) (hu₁ : Good B r (fun d => (u₁ d : ℕ)))
    (hu₂ : Good B r (fun d => (u₂ d : ℕ)))
    (ha : a < w) (hb : b < w) (hc₁ : c₁ < w) (hc₂ : c₂ < w) (hc₃ : c₃ < w) (hc₄ : c₄ < w)
    (hab : a ≠ b)
    (h1 : val w B D p₁ u₁ c₁ = val w B D p u a) (h2 : val w B D p₁ u₁ c₂ = val w B D p₂ u₂ c₄)
    (h3 : val w B D p₂ u₂ c₃ = val w B D p u b)
    (hz : ∀ c, c < w → val w B D p u c ≠ val w B D p₁ u₁ c₂) : False := by
  obtain ⟨e1, o1⟩ := val_eq w B D hw hp₁ hp hc₁ ha h1
  obtain ⟨e2, o2⟩ := val_eq w B D hw hp₁ hp₂ hc₂ hc₄ h2
  obtain ⟨e3, o3⟩ := val_eq w B D hw hp₂ hp hc₃ hb h3
  subst c₁
  subst c₃
  subst c₄
  have hca : c₂ ≠ a := by
    intro hc
    apply hz a ha
    rw [hc]
    exact h1.symm
  have hcb : c₂ ≠ b := by
    intro hc
    apply hz b hb
    rw [h2, hc]
    exact h3.symm
  have rel : ((b : ℤ) - a) * E w B u + ((c₂ : ℤ) - b) * E w B u₂ + ((a : ℤ) - c₂) * E w B u₁ = 0 := by
    have o1' : (p₁ : ℤ) + a * E w B u₁ = p + a * E w B u := by exact_mod_cast o1
    have o2' : (p₁ : ℤ) + c₂ * E w B u₁ = p₂ + c₂ * E w B u₂ := by exact_mod_cast o2
    have o3' : (p₂ : ℤ) + b * E w B u₂ = p + b * E w B u := by exact_mod_cast o3
    linear_combination o1' - o2' - o3'
  have hdu := tri_any w B r a b c₂ hab (Ne.symm hca) (Ne.symm hcb) ha hb hc₂ _ _ _ hu hu₁ hu₂ rel
  have hE : E w B u = E w B u₁ := congrArg (enc (w * B)) hdu
  rw [← hE] at o1
  have hpp : p₁ = p := by omega
  apply hz c₂ hc₂
  unfold val
  rw [hpp, hE]

theorem main (v w D B T : ℕ) (hw : 1 ≤ w) (hB : 1 ≤ B) (hv : 2 * w ^ 2 * (w * B) ^ D ≤ v)
    (hT : 2 ^ T * (D * B ^ 2 + 1) ≤ w * (w * B) ^ D * B ^ D) :
    ∃ (L : ℕ) (blk : Fin L → Fin w → Fin v), 2 ^ T ≤ L ∧ (∀ t : Fin L, ∀ a b : Fin w, (a : ℕ) < (b : ℕ) → (blk t a : ℕ) < (blk t b : ℕ)) ∧ (∀ t₁ t₂ : Fin L, t₁ ≠ t₂ → ∀ a₁ b₁ a₂ b₂ : Fin w, a₁ ≠ b₁ → blk t₁ a₁ = blk t₂ a₂ → blk t₁ b₁ = blk t₂ b₂ → False) ∧ (∀ t : Fin L, ∀ a b : Fin w, a ≠ b → ∀ z : Fin v, (∀ c : Fin w, blk t c ≠ z) → (∃ t₁ : Fin L, (t₁ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, blk t₁ c₁ = blk t a ∧ blk t₁ c₂ = z)) → (∃ t₂ : Fin L, (t₂ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, blk t₂ c₁ = blk t b ∧ blk t₂ c₂ = z)) → False) := by
  classical
  obtain ⟨A, r, hA, hAc⟩ := sphere_exists D B
  let ι := Fin (w * (w * B) ^ D) × A
  let blk0 : ι → Fin w → Fin v := fun i a =>
    ⟨val w B D i.1 i.2.1 a, val_lt v w B D i.1 hw i.2.1 a i.1.isLt a.isLt hv⟩
  let eqv := Fintype.equivFin ι
  have good : ∀ i : ι, Good B r (fun d => ((i.2.1 d : Fin B) : ℕ)) :=
    fun i => ⟨fun d => (i.2.1 d).isLt, hA _ i.2.2⟩
  refine ⟨Fintype.card ι, fun t => blk0 (eqv.symm t), ?_, ?_, ?_, ?_⟩
  · have hc : Fintype.card ι = w * (w * B) ^ D * A.card := by
      simp only [ι, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    rw [hc]
    have hK : 0 < D * B ^ 2 + 1 := Nat.succ_pos _
    apply Nat.le_of_mul_le_mul_right _ hK
    calc 2 ^ T * (D * B ^ 2 + 1) ≤ w * (w * B) ^ D * B ^ D := hT
      _ ≤ w * (w * B) ^ D * (A.card * (D * B ^ 2 + 1)) := Nat.mul_le_mul_left _ hAc
      _ = w * (w * B) ^ D * A.card * (D * B ^ 2 + 1) := by ring
  · intro t a b hab
    show val w B D (eqv.symm t).1 (eqv.symm t).2.1 a < val w B D (eqv.symm t).1 (eqv.symm t).2.1 b
    unfold val
    have h1 : (a : ℕ) * E w B (eqv.symm t).2.1 ≤ b * E w B (eqv.symm t).2.1 :=
      Nat.mul_le_mul_right _ hab.le
    have hS : 0 < 2 * w * (w * B) ^ D :=
      Nat.mul_pos (Nat.mul_pos (by norm_num) hw) (pow_pos (Nat.mul_pos hw hB) D)
    have h2 : (a : ℕ) * (2 * w * (w * B) ^ D) < b * (2 * w * (w * B) ^ D) :=
      Nat.mul_lt_mul_of_pos_right hab hS
    omega
  · intro t₁ t₂ hne a₁ b₁ a₂ b₂ hab h1 h2
    have e1 : val w B D (eqv.symm t₁).1 (eqv.symm t₁).2.1 a₁
        = val w B D (eqv.symm t₂).1 (eqv.symm t₂).2.1 a₂ := congrArg Fin.val h1
    have e2 : val w B D (eqv.symm t₁).1 (eqv.symm t₁).2.1 b₁
        = val w B D (eqv.symm t₂).1 (eqv.symm t₂).2.1 b₂ := congrArg Fin.val h2
    obtain ⟨hp, hu⟩ := two_meet w B D hw (eqv.symm t₁).1.isLt (eqv.symm t₂).1.isLt a₁.isLt b₁.isLt
      a₂.isLt b₂.isLt (fun h => hab (Fin.ext h)) e1 e2
    apply hne
    apply eqv.symm.injective
    exact Prod.ext (Fin.ext hp) (Subtype.ext hu)
  · rintro t a b hab z hz ⟨t₁, -, c₁, c₂, h1, h2⟩ ⟨t₂, -, c₃, c₄, h3, h4⟩
    have e1 : val w B D (eqv.symm t₁).1 (eqv.symm t₁).2.1 c₁
        = val w B D (eqv.symm t).1 (eqv.symm t).2.1 a := congrArg Fin.val h1
    have e2 : val w B D (eqv.symm t₁).1 (eqv.symm t₁).2.1 c₂
        = val w B D (eqv.symm t₂).1 (eqv.symm t₂).2.1 c₄ := congrArg Fin.val (h2.trans h4.symm)
    have e3 : val w B D (eqv.symm t₂).1 (eqv.symm t₂).2.1 c₃
        = val w B D (eqv.symm t).1 (eqv.symm t).2.1 b := congrArg Fin.val h3
    refine no_tri w B D r hw (eqv.symm t).1.isLt (eqv.symm t₁).1.isLt (eqv.symm t₂).1.isLt
      (good _) (good _) (good _) a.isLt b.isLt c₁.isLt c₂.isLt c₃.isLt c₄.isLt
      (fun h => hab (Fin.ext h)) e1 e2 e3 ?_
    intro c hc heq
    apply hz ⟨c, hc⟩
    rw [← h2]
    exact Fin.ext heq

end PEqualNP.Outside.L_clb_244_aux

theorem PEqualNP.Outside.L_clb_244 : (∀ (v w D B T : ℕ), 1 ≤ w → 1 ≤ D → 1 ≤ B → 2 * w ^ 2 * (w * B) ^ D ≤ v → 2 ^ T * (D * B ^ 2 + 1) ≤ w * (w * B) ^ D * B ^ D → ∃ (L : ℕ) (blk : Fin L → Fin w → Fin v), 2 ^ T ≤ L ∧ (∀ t : Fin L, ∀ a b : Fin w, (a : ℕ) < (b : ℕ) → (blk t a : ℕ) < (blk t b : ℕ)) ∧ (∀ t₁ t₂ : Fin L, t₁ ≠ t₂ → ∀ a₁ b₁ a₂ b₂ : Fin w, a₁ ≠ b₁ → blk t₁ a₁ = blk t₂ a₂ → blk t₁ b₁ = blk t₂ b₂ → False) ∧ (∀ t : Fin L, ∀ a b : Fin w, a ≠ b → ∀ z : Fin v, (∀ c : Fin w, blk t c ≠ z) → (∃ t₁ : Fin L, (t₁ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, blk t₁ c₁ = blk t a ∧ blk t₁ c₂ = z)) → (∃ t₂ : Fin L, (t₂ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, blk t₂ c₁ = blk t b ∧ blk t₂ c₂ = z)) → False)) := by
  intro v w D B T hw _ hB hv hT
  exact PEqualNP.Outside.L_clb_244_aux.main v w D B T hw hB hv hT
