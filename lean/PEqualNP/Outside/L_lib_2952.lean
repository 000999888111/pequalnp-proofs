import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2952
open Finset

def ln (a b c : Fin 3) : Prop := (a = b ∧ b = c) ∨ (a ≠ b ∧ b ≠ c ∧ a ≠ c)
instance (a b c : Fin 3) : Decidable (ln a b c) := by unfold ln; infer_instance
def bp (x r : ℕ) : Fin 3 := if x.testBit r then 1 else 0
def bn (x r : ℕ) : Fin 3 := if x.testBit r then 2 else 0

theorem ln_rot {a b c : Fin 3} (h : ln a b c) : ln b c a := by revert h; revert a b c; decide
theorem ln_sw {a b c : Fin 3} (h : ln a b c) : ln b a c := by revert h; revert a b c; decide
theorem ln_bp {x y z r : ℕ} (h : ln (bp x r) (bp y r) (bp z r)) : x.testBit r = y.testBit r := by
  revert h; unfold bp
  cases x.testBit r <;> cases y.testBit r <;> cases z.testBit r <;> decide
theorem ln_bn {x y z r : ℕ} (h : ln (bn x r) (bn y r) (bn z r)) : x.testBit r = y.testBit r := by
  revert h; unfold bn
  cases x.testBit r <;> cases y.testBit r <;> cases z.testBit r <;> decide
theorem ln_mix {x y r : ℕ} (h : ln (bn x r) (bp y r) 0) : x.testBit r = y.testBit r := by
  revert h; unfold bn bp
  cases x.testBit r <;> cases y.testBit r <;> decide
theorem ln_mix' (x r : ℕ) : ln (bn x r) (bp x r) 0 := by
  unfold bn bp
  cases x.testBit r <;> decide

theorem bits {k a b : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) (h : ∀ r < k, a.testBit r = b.testBit r) : a = b := by
  refine Nat.eq_of_testBit_eq fun r => ?_
  by_cases hr : r < k
  · exact h r hr
  · have hp : 2 ^ k ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hp), Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hp)]

abbrev Src (n k : ℕ) := (Bool × Fin 3 × Fin n × Fin n) ⊕ Fin (2 ^ (2 * k + 1 + 1))

section
variable {n k : ℕ}

def mark : Src n k → Fin 3
  | .inl (true, _) => 0
  | .inl (false, _) => 1
  | .inr _ => 1
def tag : Src n k → Fin 3
  | .inl (true, e) => e.1
  | .inl (false, _) => 0
  | .inr _ => 0
def nm : Src n k → ℕ
  | .inl (_, e) => e.1.val * (2 ^ k * 2 ^ k) + e.2.1.val * 2 ^ k + e.2.2.val
  | .inr j => 3 * (2 ^ k * 2 ^ k) + j.val
def dg (τ : Fin 3) (a b c r : ℕ) : Fin 3 := if c = τ.val then bp a r else if c = (τ.val + 1) % 3 then bn b r else 0
def dig : Src n k → ℕ → Fin 3
  | .inl (true, e), p => dg e.1 e.2.1.val e.2.2.val (p / k) (p % k)
  | .inl (false, e), p => bp (nm (k := k) (n := n) (.inl (false, e))) p
  | .inr j, p => bp (nm (n := n) (.inr j)) p

def lab (s : Src n k) : Fin (2 + max (3 * k) (2 * k + 3)) → Fin 3 :=
  fun i => if i.val = 0 then mark s else if i.val = 1 then tag s else dig s (i.val - 2)

theorem lab0 (s : Src n k) : lab s ⟨0, by omega⟩ = mark s := by simp [lab]
theorem lab1 (s : Src n k) : lab s ⟨1, by omega⟩ = tag s := by simp [lab]
theorem lab2 (s : Src n k) (p : ℕ) (hp : p < max (3 * k) (2 * k + 3)) : lab s ⟨2 + p, by omega⟩ = dig s p := by
  unfold lab
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]

theorem digP (τ : Fin 3) (a b : Fin n) (c r : ℕ) (hr : r < k) : dig (k := k) (.inl (true, (τ, a, b))) (k * c + r) = dg τ a.val b.val c r := by
  unfold dig
  dsimp only
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

variable (hn : n ≤ 2 ^ k)

include hn in
theorem nm_lt (s : Src n k) : nm s < 2 ^ (2 * k + 3) := by
  have e1 : 2 ^ (2 * k + 3) = 8 * (2 ^ k * 2 ^ k) := by ring
  have e2 : 2 ^ (2 * k + 1 + 1) = 4 * (2 ^ k * 2 ^ k) := by ring
  rw [e1]
  rcases s with ⟨b, τ, x, y⟩ | j
  · unfold nm
    dsimp only
    have h1 := τ.isLt; have h2 := x.isLt; have h3 := y.isLt
    have h4 : x.val * 2 ^ k + 2 ^ k ≤ 2 ^ k * 2 ^ k := by
      have : (x.val + 1) * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
      linarith
    have h5 : τ.val * (2 ^ k * 2 ^ k) ≤ 2 * (2 ^ k * 2 ^ k) := Nat.mul_le_mul_right _ (by omega)
    omega
  · unfold nm
    dsimp only
    have := lt_of_lt_of_eq j.isLt e2
    omega

theorem aux {Q q q' r r' : ℕ} (h : q * Q + r = q' * Q + r') (hr : r < Q) (hr' : r' < Q) : q = q' ∧ r = r' := by
  have hq : q = q' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · have : (q + 1) * Q ≤ q' * Q := Nat.mul_le_mul_right _ hl
      nlinarith
    · have : (q' + 1) * Q ≤ q * Q := Nat.mul_le_mul_right _ hl
      nlinarith
  subst hq
  exact ⟨rfl, by omega⟩

include hn in
theorem nm_inj (s s' : Src n k) (hs : mark s = 1) (hs' : mark s' = 1) (h : nm s = nm s') : s = s' := by
  have small : ∀ (τ : Fin 3) (x y : Fin n), x.val * 2 ^ k + y.val < 2 ^ k * 2 ^ k ∧ nm (k := k) (.inl (false, (τ, x, y))) = τ.val * (2 ^ k * 2 ^ k) + (x.val * 2 ^ k + y.val) := by
    intro τ x y
    have h2 := x.isLt; have h3 := y.isLt
    have : (x.val + 1) * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
    refine ⟨by linarith, ?_⟩
    unfold nm; dsimp only; ring
  have cross : ∀ (τ : Fin 3) (x y : Fin n) (j : Fin (2 ^ (2 * k + 1 + 1))), nm (k := k) (.inl (false, (τ, x, y))) ≠ nm (n := n) (.inr j) := by
    intro τ x y j he
    obtain ⟨a, b⟩ := small τ x y
    rw [b] at he
    unfold nm at he
    dsimp only at he
    have h5 : τ.val * (2 ^ k * 2 ^ k) ≤ 2 * (2 ^ k * 2 ^ k) := Nat.mul_le_mul_right _ (by have := τ.isLt; omega)
    omega
  rcases s with ⟨b, τ, x, y⟩ | j <;> rcases s' with ⟨b', τ', x', y'⟩ | j'
  · cases b
    · cases b'
      · obtain ⟨a1, a2⟩ := small τ x y
        obtain ⟨b1, b2⟩ := small τ' x' y'
        rw [a2, b2] at h
        obtain ⟨c1, c2⟩ := aux h a1 b1
        obtain ⟨d1, d2⟩ := aux c2 (by have := y.isLt; omega) (by have := y'.isLt; omega)
        rw [Fin.ext c1, Fin.ext d1, Fin.ext d2]
      · simp [mark] at hs'
    · simp [mark] at hs
  · cases b
    · exact absurd h (cross τ x y j')
    · simp [mark] at hs
  · cases b'
    · exact absurd h.symm (cross τ' x' y' j)
    · simp [mark] at hs'
  · unfold nm at h
    dsimp only at h
    rw [Fin.ext (show j.val = j'.val by omega)]

theorem dig_m (s : Src n k) (hs : mark s = 1) (p : ℕ) : dig s p = bp (nm s) p := by
  rcases s with ⟨b, e⟩ | j
  · cases b
    · rfl
    · simp [mark] at hs
  · rfl

theorem mark01 (s : Src n k) : (∃ τ a b, s = .inl (true, (τ, a, b))) ∨ mark s = 1 := by
  rcases s with ⟨b, τ, x, y⟩ | j
  · cases b
    · exact Or.inr rfl
    · exact Or.inl ⟨τ, x, y, rfl⟩
  · exact Or.inr rfl

def LN (s1 s2 s3 : Src n k) : Prop := ∀ i, ln (lab s1 i) (lab s2 i) (lab s3 i)

theorem LN_dig {s1 s2 s3 : Src n k} (h : LN s1 s2 s3) (p : ℕ) (hp : p < max (3 * k) (2 * k + 3)) : ln (dig s1 p) (dig s2 p) (dig s3 p) := by
  have := h ⟨2 + p, by omega⟩
  rwa [lab2 _ p hp, lab2 _ p hp, lab2 _ p hp] at this

theorem LN_dg {τ1 τ2 τ3 : Fin 3} {a1 a2 a3 b1 b2 b3 : Fin n} (h : LN (k := k) (.inl (true, (τ1, a1, b1))) (.inl (true, (τ2, a2, b2))) (.inl (true, (τ3, a3, b3))))
    (c : ℕ) (hc : c < 3) (r : ℕ) (hr : r < k) : ln (dg τ1 a1 b1 c r) (dg τ2 a2 b2 c r) (dg τ3 a3 b3 c r) := by
  have hb : k * c + r < 3 * k := by
    have : k * c ≤ k * 2 := Nat.mul_le_mul_left _ (by omega)
    omega
  have := LN_dig h (k * c + r) (lt_of_lt_of_le hb (le_max_left _ _))
  rwa [digP _ _ _ _ _ hr, digP _ _ _ _ _ hr, digP _ _ _ _ _ hr] at this

include hn in

theorem same {τ : Fin 3} {a1 a2 a3 b1 b2 b3 : Fin n} (h : LN (k := k) (.inl (true, (τ, a1, b1))) (.inl (true, (τ, a2, b2))) (.inl (true, (τ, a3, b3)))) :
    a1 = a2 ∧ b1 = b2 := by
  have g := LN_dg h
  constructor
  · refine Fin.ext (bits (lt_of_lt_of_le a1.isLt hn) (lt_of_lt_of_le a2.isLt hn) fun r hr => ?_)
    have := g τ.val τ.isLt r hr
    unfold dg at this
    rw [if_pos rfl, if_pos rfl, if_pos rfl] at this
    exact ln_bp this
  · refine Fin.ext (bits (lt_of_lt_of_le b1.isLt hn) (lt_of_lt_of_le b2.isLt hn) fun r hr => ?_)
    have := g ((τ.val + 1) % 3) (Nat.mod_lt _ (by norm_num)) r hr
    unfold dg at this
    have hne : ¬ ((τ.val + 1) % 3 = τ.val) := by have := τ.isLt; omega
    rw [if_neg hne, if_neg hne, if_neg hne, if_pos rfl, if_pos rfl, if_pos rfl] at this
    exact ln_bn this

include hn in
theorem lab_inj : Function.Injective (lab (n := n) (k := k)) := by
  intro s s' h
  have hL : LN s s' s' := fun i => by rw [h]; left; exact ⟨rfl, rfl⟩
  have hm : mark s = mark s' := by rw [← lab0, ← lab0, h]
  have ht : tag s = tag s' := by rw [← lab1, ← lab1, h]
  rcases mark01 s with ⟨τ, a, b, rfl⟩ | hs
  · rcases mark01 s' with ⟨τ', a', b', rfl⟩ | hs'
    · have ht' : τ = τ' := ht
      subst ht'
      obtain ⟨e1, e2⟩ := same hn hL
      rw [e1, e2]
    · rw [hs'] at hm; simp [mark] at hm
  · have hs' : mark s' = 1 := hm ▸ hs
    refine nm_inj hn s s' hs hs' (bits (nm_lt hn s) (nm_lt hn s') fun r hr => ?_)
    have := LN_dig hL r (lt_of_lt_of_le hr (le_max_right _ _))
    rw [dig_m s hs, dig_m s' hs'] at this
    exact ln_bp this

def sxy (u : Fin n × Fin n × Fin n) : Src n k := .inl (true, (0, u.1, u.2.1))
def syz (u : Fin n × Fin n × Fin n) : Src n k := .inl (true, (1, u.2.1, u.2.2))
def szx (u : Fin n × Fin n × Fin n) : Src n k := .inl (true, (2, u.2.2, u.1))

include hn in
theorem ordered {a1 a2 a3 b1 b2 b3 : Fin n} (h : LN (k := k) (.inl (true, (0, a1, b1))) (.inl (true, (1, a2, b2))) (.inl (true, (2, a3, b3)))) :
    ∃ u, (Sum.inl (true, (0, a1, b1)) : Src n k) = sxy u ∧ (Sum.inl (true, (1, a2, b2)) : Src n k) = syz u ∧ (Sum.inl (true, (2, a3, b3)) : Src n k) = szx u := by
  have g := LN_dg h
  have lt : ∀ a : Fin n, a.val < 2 ^ k := fun a => lt_of_lt_of_le a.isLt hn
  have e1 : b1 = a2 := Fin.ext (bits (lt _) (lt _) fun r hr => ln_mix (by
    have := g 1 (by norm_num) r hr
    simpa [dg] using this))
  have e2 : b2 = a3 := Fin.ext (bits (lt _) (lt _) fun r hr => ln_mix (ln_rot (by
    have := g 2 (by norm_num) r hr
    simpa [dg] using this)))
  have e3 : b3 = a1 := Fin.ext (bits (lt _) (lt _) fun r hr => ln_mix (ln_rot (ln_rot (by
    have := g 0 (by norm_num) r hr
    simpa [dg] using this))))
  subst e1; subst e2; subst e3
  exact ⟨(b3, b1, b2), rfl, rfl, rfl⟩

theorem LN_rot {s1 s2 s3 : Src n k} (h : LN s1 s2 s3) : LN s2 s3 s1 := fun i => ln_rot (h i)
theorem LN_sw {s1 s2 s3 : Src n k} (h : LN s1 s2 s3) : LN s2 s1 s3 := fun i => ln_sw (h i)

include hn in
theorem key (s1 s2 s3 : Src n k) (h12 : s1 ≠ s2) (h : LN s1 s2 s3) :
    ∃ u, (sxy u = s1 ∨ sxy u = s2 ∨ sxy u = s3) ∧ (syz u = s1 ∨ syz u = s2 ∨ syz u = s3) ∧ (szx u = s1 ∨ szx u = s2 ∨ szx u = s3) := by
  have hm := h ⟨0, by omega⟩
  rw [lab0, lab0, lab0] at hm
  have ht := h ⟨1, by omega⟩
  rw [lab1, lab1, lab1] at ht
  rcases mark01 s1 with ⟨τ1, a1, b1, rfl⟩ | m1 <;> rcases mark01 s2 with ⟨τ2, a2, b2, rfl⟩ | m2 <;> rcases mark01 s3 with ⟨τ3, a3, b3, rfl⟩ | m3
  · have ht' : ln τ1 τ2 τ3 := ht
    have six : ∀ x y z : Fin 3, ln x y z → (x = y ∧ y = z) ∨ (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 1 ∧ y = 2 ∧ z = 0) ∨ (x = 2 ∧ y = 0 ∧ z = 1) ∨
      (x = 1 ∧ y = 0 ∧ z = 2) ∨ (x = 0 ∧ y = 2 ∧ z = 1) ∨ (x = 2 ∧ y = 1 ∧ z = 0) := by
      intro x y z h
      unfold ln at h
      revert h
      revert x y z
      decide
    rcases six _ _ _ ht' with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨e1, e2⟩ := same hn h
      subst e1; subst e2
      exact absurd rfl h12
    · obtain ⟨u, x, y, z⟩ := ordered hn h
      exact ⟨u, Or.inl x.symm, Or.inr (Or.inl y.symm), Or.inr (Or.inr z.symm)⟩
    · obtain ⟨u, x, y, z⟩ := ordered hn (LN_rot (LN_rot h))
      exact ⟨u, Or.inr (Or.inr x.symm), Or.inl y.symm, Or.inr (Or.inl z.symm)⟩
    · obtain ⟨u, x, y, z⟩ := ordered hn (LN_rot h)
      exact ⟨u, Or.inr (Or.inl x.symm), Or.inr (Or.inr y.symm), Or.inl z.symm⟩
    · obtain ⟨u, x, y, z⟩ := ordered hn (LN_sw h)
      exact ⟨u, Or.inr (Or.inl x.symm), Or.inl y.symm, Or.inr (Or.inr z.symm)⟩
    · obtain ⟨u, x, y, z⟩ := ordered hn (LN_rot (LN_sw h))
      exact ⟨u, Or.inl x.symm, Or.inr (Or.inr y.symm), Or.inr (Or.inl z.symm)⟩
    · obtain ⟨u, x, y, z⟩ := ordered hn (LN_rot (LN_rot (LN_sw h)))
      exact ⟨u, Or.inr (Or.inr x.symm), Or.inr (Or.inl y.symm), Or.inl z.symm⟩
  all_goals first
    | (exfalso
       have hm1 : mark s1 = 1 := m1
       have hm2 : mark s2 = 1 := m2
       have hm3 : mark s3 = 1 := m3
       refine h12 (nm_inj hn s1 s2 m1 m2 (bits (nm_lt hn s1) (nm_lt hn s2) fun r hr => ?_))
       have := LN_dig h r (lt_of_lt_of_le hr (le_max_right _ _))
       rw [dig_m s1 m1, dig_m s2 m2, dig_m s3 m3] at this
       exact ln_bp this)
    | (exfalso
       have z : ∀ τ a b, mark (.inl (true, (τ, a, b)) : Src n k) = 0 := fun _ _ _ => rfl
       simp only [z] at hm
       try rw [m1] at hm
       try rw [m2] at hm
       try rw [m3] at hm
       revert hm
       decide)

theorem tri_LN (u : Fin n × Fin n × Fin n) : LN (k := k) (sxy u) (syz u) (szx u) := by
  intro i
  unfold lab
  by_cases h0 : i.val = 0
  · simp only [h0, if_true]; left; exact ⟨rfl, rfl⟩
  · by_cases h1 : i.val = 1
    · simp only [h0, h1, if_true, if_false]
      right
      change (0 : Fin 3) ≠ 1 ∧ (1 : Fin 3) ≠ 2 ∧ (0 : Fin 3) ≠ 2
      decide
    · simp only [h0, h1, if_false]
      unfold sxy syz szx dig
      dsimp only
      generalize (i.val - 2) / k = c
      generalize (i.val - 2) % k = r
      rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ 3 ≤ c by omega) with rfl | rfl | rfl | hc
      · have := ln_rot (ln_mix' u.1.val r)
        simpa [dg] using this
      · have := ln_mix' u.2.1.val r
        simpa [dg] using this
      · have := ln_rot (ln_rot (ln_mix' u.2.2.val r))
        simpa [dg] using this
      · have : ∀ (τ : Fin 3) a b, dg τ a b c r = 0 := by
          intro τ a b
          unfold dg
          have := τ.isLt
          rw [if_neg (by omega), if_neg (by omega)]
        rw [this, this, this]; left; exact ⟨rfl, rfl⟩

end

def OK {L : ℕ} (b : Finset (Fin L → Fin 3)) : Prop :=
  ∀ i, (∀ u ∈ b, ∀ v ∈ b, u i = v i) ∨ (∀ u ∈ b, ∀ v ∈ b, u i = v i → u = v)

theorem OK_two {L : ℕ} (b : Finset (Fin L → Fin 3)) (h : b.card ≤ 2) : OK b := by
  intro i
  by_contra hno
  push Not at hno
  obtain ⟨⟨u, hu, v, hv, huv⟩, ⟨x, hx, y, hy, hxy, hne⟩⟩ := hno
  have hne' : u ≠ v := fun e => huv (by rw [e])
  have hb : b = {u, v} := (eq_of_subset_of_card_le (by intro z hz; rcases mem_insert.1 hz with rfl | hz; exacts [hu, mem_singleton.1 hz ▸ hv]) (by rw [card_pair hne']; exact h)).symm
  rw [hb] at hx hy
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact hne rfl
  · exact huv hxy
  · exact huv hxy.symm
  · exact hne rfl

theorem OK_three {L : ℕ} (a b c : Fin L → Fin 3) (h : ∀ i, ln (a i) (b i) (c i)) : OK {a, b, c} := by
  intro i
  rcases h i with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · left
    intro u hu v hv
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp [h1, h2]
  · right
    intro u hu v hv e
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> first | rfl | exact absurd e h1 | exact absurd e h2 | exact absurd e h3 | exact absurd e.symm h1 | exact absurd e.symm h2 | exact absurd e.symm h3

theorem OK_card {L : ℕ} (b : Finset (Fin L → Fin 3)) (h : OK b) : b.card ≤ 3 := by
  by_cases hc : ∃ i, ∀ u ∈ b, ∀ v ∈ b, u i = v i → u = v
  · obtain ⟨i, hi⟩ := hc
    have : (b.image fun u => u i).card = b.card := card_image_of_injOn fun u hu v hv e => hi u hu v hv e
    rw [← this]
    exact (card_le_univ _).trans (by simp)
  · push Not at hc
    have : b.card ≤ 1 := card_le_one.2 fun u hu v hv => by
      funext i
      rcases h i with h1 | h1
      · exact h1 u hu v hv
      · obtain ⟨x, hx, y, hy, e, hne⟩ := hc i
        exact absurd (h1 x hx y hy e) hne
    omega

theorem OK_ln {L : ℕ} (b : Finset (Fin L → Fin 3)) (h : OK b) (x y z : Fin L → Fin 3) (hx : x ∈ b) (hy : y ∈ b) (hz : z ∈ b) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (i : Fin L) :
    ln (x i) (y i) (z i) := by
  rcases h i with h1 | h1
  · exact Or.inl ⟨h1 x hx y hy, h1 y hy z hz⟩
  · exact Or.inr ⟨fun e => hxy (h1 _ hx _ hy e), fun e => hyz (h1 _ hy _ hz e), fun e => hxz (h1 _ hx _ hz e)⟩

theorem pairs {α : Type} [DecidableEq α] : ∀ (m : ℕ) (R : Finset α), R.card ≤ 2 * m → ∃ g : ℕ → Finset α, (∀ j, (g j).card ≤ 2) ∧ ∀ w, w ∈ R ↔ ∃ j < m, w ∈ g j := by
  intro m
  induction m with
  | zero =>
    intro R h
    have : R = ∅ := card_eq_zero.1 (by omega)
    subst this
    exact ⟨fun _ => ∅, fun _ => by simp, fun w => by simp⟩
  | succ m ih =>
    intro R h
    obtain ⟨Q, hQ, hc⟩ := exists_subset_card_eq (s := R) (n := min 2 R.card) (min_le_right _ _)
    obtain ⟨g, g1, g2⟩ := ih (R \ Q) (by rw [card_sdiff_of_subset hQ, hc]; omega)
    refine ⟨fun j => if j = m then Q else g j, fun j => ?_, fun w => ?_⟩
    · dsimp only; split_ifs
      · omega
      · exact g1 j
    · constructor
      · intro hw
        by_cases hq : w ∈ Q
        · exact ⟨m, by omega, by simpa using hq⟩
        · obtain ⟨j, hj, hjw⟩ := (g2 w).1 (mem_sdiff.2 ⟨hw, hq⟩)
          exact ⟨j, by omega, by dsimp only; rw [if_neg (by omega)]; exact hjw⟩
      · rintro ⟨j, hj, hw⟩
        dsimp only at hw
        by_cases hm : j = m
        · rw [if_pos hm] at hw; exact hQ hw
        · rw [if_neg hm] at hw
          exact (mem_sdiff.1 ((g2 w).2 ⟨j, by omega, hw⟩)).1

theorem full {α : Type} [DecidableEq α] (A : Finset α) (B t : ℕ) (hB : 0 < B) (hA : 2 * B + t ≤ A.card) (bank : Fin B → Finset α) (hc : ∀ j, (bank j).card ≤ 3)
    (hcov : ∀ w ∈ A, ∃ j, w ∈ bank j) : ∃ (J : Finset (Fin B)) (f : α → Fin B), t ≤ J.card ∧ ∀ j ∈ J, 3 ≤ ((A.filter fun w => f w = j)).card ∧ ∀ w ∈ A.filter (fun w => f w = j), w ∈ bank j := by
  classical
  haveI : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  choose! f hf using hcov
  have fs : ∀ j, A.filter (fun w => f w = j) ⊆ bank j := fun j w hw => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hw
    rw [← h2]; exact hf w h1
  refine ⟨univ.filter fun j => 3 ≤ (A.filter fun w => f w = j).card, f, ?_, fun j hj => ⟨(mem_filter.1 hj).2, fun w hw => fs j hw⟩⟩
  have hs : A.card = ∑ j, (A.filter fun w => f w = j).card := card_eq_sum_card_fiberwise (fun _ _ => mem_coe.2 (mem_univ _))
  have hle : ∀ j, (A.filter fun w => f w = j).card ≤ 2 + if 3 ≤ (A.filter fun w => f w = j).card then 1 else 0 := by
    intro j
    have := (card_le_card (fs j)).trans (hc j)
    split_ifs <;> omega
  have := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin B))) => hle j
  rw [← hs, sum_add_distrib, ← card_filter, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

end PEqualNP.Outside.L_lib_2952

namespace PEqualNP.Outside.L_lib_2952
open Finset

section
variable {n k : ℕ}

def SA (G : Finset (Fin 3 × Fin n × Fin n)) (t : ℕ) : Finset (Src n k) :=
  (univ.image fun e : Fin 3 × Fin n × Fin n => (Sum.inl (decide (e ∈ G), e) : Src n k)) ∪
    ((univ.filter fun j : Fin (2 ^ (2 * k + 1 + 1)) => j.val < 2 ^ (2 * k + 1 + 1) - 3 * n * n + t).image fun j => (Sum.inr j : Src n k))

theorem SA_card (hn : n ≤ 2 ^ k) (G : Finset (Fin 3 × Fin n × Fin n)) (t : ℕ) (ht : t ≤ 3 * n * n) : (SA (k := k) G t).card = 2 * 2 ^ (2 * k + 1) + t := by
  have hM : 3 * n * n ≤ 2 ^ (2 * k + 1 + 1) := by
    have : n * n ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul hn hn
    have e : 2 ^ (2 * k + 1 + 1) = 4 * (2 ^ k * 2 ^ k) := by ring
    nlinarith
  have e2 : 2 ^ (2 * k + 1 + 1) = 2 * 2 ^ (2 * k + 1) := by ring
  unfold SA
  rw [card_union_of_disjoint, card_image_of_injective, card_image_of_injective]
  · have hc : (univ : Finset (Fin 3 × Fin n × Fin n)).card = 3 * n * n := by
      simp [Fintype.card_prod, mul_assoc]
    have hf : (univ.filter fun j : Fin (2 ^ (2 * k + 1 + 1)) => j.val < 2 ^ (2 * k + 1 + 1) - 3 * n * n + t).card = 2 ^ (2 * k + 1 + 1) - 3 * n * n + t := by
      have hi : ((univ.filter fun j : Fin (2 ^ (2 * k + 1 + 1)) => j.val < 2 ^ (2 * k + 1 + 1) - 3 * n * n + t).image Fin.val) = range (2 ^ (2 * k + 1 + 1) - 3 * n * n + t) := by
        ext x
        simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
      rw [← card_image_of_injective _ Fin.val_injective, hi, card_range]
    rw [hc, hf]
    omega
  · exact fun a b h => Sum.inr.inj h
  · intro a b h
    exact (Prod.ext_iff.1 (Sum.inl.inj h)).2
  · rw [disjoint_left]
    intro x h1 h2
    obtain ⟨_, _, rfl⟩ := mem_image.1 h1
    obtain ⟨_, _, h⟩ := mem_image.1 h2
    cases h

theorem SA_mem (G : Finset (Fin 3 × Fin n × Fin n)) (t : ℕ) (e : Fin 3 × Fin n × Fin n) : (Sum.inl (true, e) : Src n k) ∈ SA G t ↔ e ∈ G := by
  unfold SA
  constructor
  · intro h
    rcases mem_union.1 h with h | h
    · obtain ⟨e', _, h⟩ := mem_image.1 h
      have := Sum.inl.inj h
      rw [Prod.mk.injEq] at this
      obtain ⟨h1, rfl⟩ := this
      exact of_decide_eq_true h1
    · obtain ⟨_, _, h⟩ := mem_image.1 h
      cases h
  · intro h
    exact mem_union_left _ (mem_image.2 ⟨e, mem_univ _, by rw [decide_eq_true h]⟩)

theorem core (hn : n ≤ 2 ^ k) (G : Finset (Fin 3 × Fin n × Fin n)) (t : ℕ) (ht : t ≤ 3 * n * n) :
    (∃ pack : Finset (Fin n × Fin n × Fin n), t ≤ pack.card ∧
        (∀ u ∈ pack, ((0 : Fin 3), u.1, u.2.1) ∈ G ∧ ((1 : Fin 3), u.2.1, u.2.2) ∈ G ∧ ((2 : Fin 3), u.2.2, u.1) ∈ G) ∧
        Set.InjOn (fun u : Fin n × Fin n × Fin n => ((0 : Fin 3), u.1, u.2.1)) (↑pack) ∧ Set.InjOn (fun u : Fin n × Fin n × Fin n => ((1 : Fin 3), u.2.1, u.2.2)) (↑pack) ∧
        Set.InjOn (fun u : Fin n × Fin n × Fin n => ((2 : Fin 3), u.2.2, u.1)) (↑pack)) ↔
      ∃ bank : Fin (2 ^ (2 * k + 1)) → Finset (Fin (2 + max (3 * k) (2 * k + 3)) → Fin 3),
        (∀ w, w ∈ (SA (k := k) G t).image lab ↔ ∃ j, w ∈ bank j) ∧ ∀ j, OK (bank j) := by
  classical
  have hc := SA_card (k := k) hn G t ht
  have li := lab_inj (n := n) (k := k) hn
  have hcA : ((SA (k := k) G t).image lab).card = 2 * 2 ^ (2 * k + 1) + t := by rw [card_image_of_injective _ li, hc]
  constructor
  · rintro ⟨pack, h1, h2, i1, i2, i3⟩
    obtain ⟨P, hP, hPc⟩ := exists_subset_card_eq h1
    let U : Finset (Src n k) := P.image sxy ∪ (P.image syz ∪ P.image szx)
    have hU : U ⊆ SA G t := by
      intro s hs
      rcases mem_union.1 hs with h | h
      · obtain ⟨u, hu, rfl⟩ := mem_image.1 h
        exact (SA_mem G t _).2 (h2 u (hP hu)).1
      · rcases mem_union.1 h with h | h
        · obtain ⟨u, hu, rfl⟩ := mem_image.1 h
          exact (SA_mem G t _).2 (h2 u (hP hu)).2.1
        · obtain ⟨u, hu, rfl⟩ := mem_image.1 h
          exact (SA_mem G t _).2 (h2 u (hP hu)).2.2
    have hUc : U.card = 3 * t := by
      have c1 : (P.image (sxy (k := k))).card = t := by
        rw [card_image_of_injOn, hPc]
        intro u hu v hv e
        exact i1 (hP hu) (hP hv) (Prod.ext_iff.1 (Sum.inl.inj e)).2
      have c2 : (P.image (syz (k := k))).card = t := by
        rw [card_image_of_injOn, hPc]
        intro u hu v hv e
        exact i2 (hP hu) (hP hv) (Prod.ext_iff.1 (Sum.inl.inj e)).2
      have c3 : (P.image (szx (k := k))).card = t := by
        rw [card_image_of_injOn, hPc]
        intro u hu v hv e
        exact i3 (hP hu) (hP hv) (Prod.ext_iff.1 (Sum.inl.inj e)).2
      have tags : (∀ s ∈ P.image (sxy (k := k)), tag s = 0) ∧ (∀ s ∈ P.image (syz (k := k)), tag s = 1) ∧ (∀ s ∈ P.image (szx (k := k)), tag s = 2) := by
        refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩ <;> (obtain ⟨u, _, rfl⟩ := mem_image.1 hs; rfl)
      have d2 : Disjoint (P.image (syz (k := k))) (P.image szx) := by
        rw [disjoint_left]; intro s a b
        have x := tags.2.1 s a; have y := tags.2.2 s b
        rw [x] at y; revert y; decide
      have d1 : Disjoint (P.image (sxy (k := k))) (P.image syz ∪ P.image szx) := by
        rw [disjoint_left]; intro s a b
        have x := tags.1 s a
        rcases mem_union.1 b with b | b
        · have y := tags.2.1 s b
          rw [x] at y; revert y; decide
        · have y := tags.2.2 s b
          rw [x] at y; revert y; decide
      dsimp only [U]
      rw [card_union_of_disjoint d1, card_union_of_disjoint d2, c1, c2, c3]; omega
    have hle := card_le_card hU
    rw [hUc, hc] at hle
    obtain ⟨g, g1, g2⟩ := pairs (2 ^ (2 * k + 1) - t) ((SA (k := k) G t \ U).image lab) (by
      rw [card_image_of_injective _ li, card_sdiff_of_subset hU, hc, hUc]; omega)
    let E := P.equivFin
    let tr : Fin n × Fin n × Fin n → Finset (Fin (2 + max (3 * k) (2 * k + 3)) → Fin 3) := fun u => {lab (k := k) (sxy u), lab (syz u), lab (szx u)}
    refine ⟨fun j => if h : j.val < P.card then tr (E.symm ⟨j.val, h⟩).val else g (j.val - t), fun w => ?_, fun j => ?_⟩
    · constructor
      · intro hw
        obtain ⟨s, hs, rfl⟩ := mem_image.1 hw
        by_cases hsU : s ∈ U
        · have : ∃ u ∈ P, lab s ∈ tr u := by
            rcases mem_union.1 hsU with h | h
            · obtain ⟨u, hu, rfl⟩ := mem_image.1 h
              exact ⟨u, hu, by simp [tr]⟩
            · rcases mem_union.1 h with h | h
              · obtain ⟨u, hu, rfl⟩ := mem_image.1 h
                exact ⟨u, hu, by simp [tr]⟩
              · obtain ⟨u, hu, rfl⟩ := mem_image.1 h
                exact ⟨u, hu, by simp [tr]⟩
          obtain ⟨u, hu, hm⟩ := this
          have hlt := (E ⟨u, hu⟩).isLt
          refine ⟨⟨(E ⟨u, hu⟩).val, by omega⟩, ?_⟩
          dsimp only
          rw [dif_pos hlt]
          have : E.symm ⟨(E ⟨u, hu⟩).val, hlt⟩ = ⟨u, hu⟩ := E.symm_apply_apply _
          rw [this]; exact hm
        · obtain ⟨j, hj, hm⟩ := (g2 (lab s)).1 (mem_image_of_mem _ (mem_sdiff.2 ⟨hs, hsU⟩))
          refine ⟨⟨t + j, by omega⟩, ?_⟩
          dsimp only
          rw [dif_neg (by omega), Nat.add_sub_cancel_left]; exact hm
      · rintro ⟨j, hj⟩
        dsimp only at hj
        split_ifs at hj with h
        · have hu := (E.symm ⟨j.val, h⟩).2
          have mm : ∀ s ∈ U, lab s ∈ (SA (k := k) G t).image lab := fun s hs => mem_image_of_mem _ (hU hs)
          simp only [tr, mem_insert, mem_singleton] at hj
          rcases hj with rfl | rfl | rfl
          · exact mm _ (mem_union_left _ (mem_image_of_mem _ hu))
          · exact mm _ (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ hu)))
          · exact mm _ (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hu)))
        · have hj2 := j.isLt
          have := (g2 w).2 ⟨j.val - t, by omega, hj⟩
          exact image_subset_image sdiff_subset this
    · dsimp only
      split_ifs
      · exact OK_three _ _ _ (tri_LN _)
      · exact OK_two _ (g1 _)
  · rintro ⟨bank, b1, b2⟩
    obtain ⟨J, f, hJ, hf⟩ := full ((SA (k := k) G t).image lab) (2 ^ (2 * k + 1)) t (by positivity) (by rw [hcA]) bank (fun j => OK_card _ (b2 j)) (fun w hw => (b1 w).1 hw)
    have ex : ∀ j ∈ J, ∃ u : Fin n × Fin n × Fin n, (sxy (k := k) u ∈ SA G t ∧ f (lab (sxy u)) = j) ∧ (syz (k := k) u ∈ SA G t ∧ f (lab (syz u)) = j) ∧ (szx (k := k) u ∈ SA G t ∧ f (lab (szx u)) = j) := by
      intro j hj
      obtain ⟨h3, hb⟩ := hf j hj
      obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.1 (show 2 < _ from h3)
      have mx := hb x hx; have my := hb y hy; have mz := hb z hz
      obtain ⟨px, fx⟩ := mem_filter.1 hx
      obtain ⟨py, fy⟩ := mem_filter.1 hy
      obtain ⟨pz, fz⟩ := mem_filter.1 hz
      obtain ⟨s1, hs1, rfl⟩ := mem_image.1 px
      obtain ⟨s2, hs2, rfl⟩ := mem_image.1 py
      obtain ⟨s3, hs3, rfl⟩ := mem_image.1 pz
      obtain ⟨u, k1, k2, k3⟩ := key hn s1 s2 s3 (fun e => hxy (by rw [e])) (fun i => OK_ln _ (b2 j) _ _ _ mx my mz hxy hyz hxz i)
      have done : ∀ s, (s = s1 ∨ s = s2 ∨ s = s3) → s ∈ SA G t ∧ f (lab s) = j := by
        rintro s (rfl | rfl | rfl)
        · exact ⟨hs1, fx⟩
        · exact ⟨hs2, fy⟩
        · exact ⟨hs3, fz⟩
      exact ⟨u, done _ k1, done _ k2, done _ k3⟩
    have ex' : ∀ j : J, ∃ u : Fin n × Fin n × Fin n, (sxy (k := k) u ∈ SA G t ∧ f (lab (sxy u)) = j) ∧ (syz (k := k) u ∈ SA G t ∧ f (lab (syz u)) = j) ∧ (szx (k := k) u ∈ SA G t ∧ f (lab (szx u)) = j) := fun j => ex j.1 j.2
    choose q q1 q2 q3 using ex'
    refine ⟨univ.image q, ?_, ?_, ?_, ?_, ?_⟩
    · rw [card_image_of_injective, card_univ, Fintype.card_coe]
      · exact hJ
      · intro a b e
        refine Subtype.ext ?_
        rw [← (q1 a).2, ← (q1 b).2, e]
    · intro u hu
      obtain ⟨j, _, rfl⟩ := mem_image.1 hu
      exact ⟨(SA_mem G t _).1 (q1 j).1, (SA_mem G t _).1 (q2 j).1, (SA_mem G t _).1 (q3 j).1⟩
    · intro u hu v hv e
      obtain ⟨a, _, rfl⟩ := mem_image.1 (mem_coe.1 hu)
      obtain ⟨b, _, rfl⟩ := mem_image.1 (mem_coe.1 hv)
      have : a = b := Subtype.ext (by
        rw [← (q1 a).2, ← (q1 b).2]
        exact congrArg (fun e => f (lab (k := k) (n := n) (.inl (true, e)))) e)
      rw [this]
    · intro u hu v hv e
      obtain ⟨a, _, rfl⟩ := mem_image.1 (mem_coe.1 hu)
      obtain ⟨b, _, rfl⟩ := mem_image.1 (mem_coe.1 hv)
      have : a = b := Subtype.ext (by
        rw [← (q2 a).2, ← (q2 b).2]
        exact congrArg (fun e => f (lab (k := k) (n := n) (.inl (true, e)))) e)
      rw [this]
    · intro u hu v hv e
      obtain ⟨a, _, rfl⟩ := mem_image.1 (mem_coe.1 hu)
      obtain ⟨b, _, rfl⟩ := mem_image.1 (mem_coe.1 hv)
      have : a = b := Subtype.ext (by
        rw [← (q3 a).2, ← (q3 b).2]
        exact congrArg (fun e => f (lab (k := k) (n := n) (.inl (true, e)))) e)
      rw [this]

end
end PEqualNP.Outside.L_lib_2952

theorem PEqualNP.Outside.L_lib_2952 : (∀ n k : Nat, n ≤ 2^k →
  let H := Fin n
  let E := Fin 3 × H × H
  let T := H × H × H
  let W := Fin (2 + max (3*k) (2*k+3)) → Fin 3
  let r := 2*k+1
  let C := 2^(r+1)
  let M := 3*n*n
  let xy := fun u : T => ((0 : Fin 3),u.1,u.2.1)
  let yz := fun u : T => ((1 : Fin 3),u.2.1,u.2.2)
  let zx := fun u : T => ((2 : Fin 3),u.2.2,u.1)
  ∃ label : (Bool × E) ⊕ Fin C → W, Function.Injective label ∧
    ∀ (G : Finset E) (t : Nat), t ≤ M →
      let A := (Finset.univ.image (fun e : E => label (.inl (decide (e ∈ G),e)))) ∪
        ((Finset.univ.filter (fun j : Fin C => j.val < C-M+t)).image
          (fun j => label (.inr j)))
      (∃ pack : Finset T, t ≤ pack.card ∧
        (∀ u ∈ pack, xy u ∈ G ∧ yz u ∈ G ∧ zx u ∈ G) ∧
        Set.InjOn xy (↑pack) ∧ Set.InjOn yz (↑pack) ∧ Set.InjOn zx (↑pack)) ↔
      ∃ bank : Fin (2^r) → Finset W,
        (∀ w, w ∈ A ↔ ∃ j, w ∈ bank j) ∧
        ∀ j i, (∀ u ∈ bank j, ∀ v ∈ bank j, u i = v i) ∨
          (∀ u ∈ bank j, ∀ v ∈ bank j, u i = v i → u = v)) := by
  intro n k hn H E T W r C M xy yz zx
  refine ⟨PEqualNP.Outside.L_lib_2952.lab (n := n) (k := k), PEqualNP.Outside.L_lib_2952.lab_inj hn, fun G t ht => ?_⟩
  have h := PEqualNP.Outside.L_lib_2952.core (k := k) hn G t ht
  unfold PEqualNP.Outside.L_lib_2952.SA at h
  rw [Finset.image_union, Finset.image_image, Finset.image_image] at h
  exact h
