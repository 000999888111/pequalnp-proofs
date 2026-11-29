import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1991_aux

abbrev Ver (k n : ℕ) := Sum (Sum (Fin k) (Fin k)) (Fin n)

def Computes (k n m : ℕ) (src dst : Fin m → Ver k n) (allow : Fin n → Fin 3 → Bool)
    (D : Fin k → Fin k → Bool) : Prop :=
  ∀ x y : Fin k → Fin 3,
    (∀ i j, D i j = true → x i ≠ 0 ∨ y j ≠ 0) ↔
    ∃ f : Fin n → Fin 3, (∀ v, allow v (f v) = true) ∧
      ∀ e, Sum.elim (Sum.elim x y) f (src e) ≠ Sum.elim (Sum.elim x y) f (dst e)

theorem iso {k : ℕ} (D : Fin k → Fin k → Bool) (i j : Fin k) (x y : Fin k → Fin 3)
    (hx : ∀ a, x a = 0 ↔ a = i) (hy : ∀ b, y b = 0 ↔ b = j) :
    (∀ a b, D a b = true → x a ≠ 0 ∨ y b ≠ 0) ↔ D i j = false := by
  constructor
  · intro h
    by_contra hD
    rcases h i j (by simpa using hD) with h1 | h1
    · exact h1 ((hx i).2 rfl)
    · exact h1 ((hy j).2 rfl)
  · intro hD a b hab
    by_cases ha : a = i
    · by_cases hb : b = j
      · subst ha; subst hb; rw [hD] at hab; exact absurd hab (by simp)
      · exact Or.inr fun h => hb ((hy b).1 h)
    · exact Or.inl fun h => ha ((hx a).1 h)

theorem unique {k n m : ℕ} {src dst : Fin m → Ver k n} {allow : Fin n → Fin 3 → Bool}
    {D₁ D₂ : Fin k → Fin k → Bool} (h₁ : Computes k n m src dst allow D₁)
    (h₂ : Computes k n m src dst allow D₂) : D₁ = D₂ := by
  funext i j
  let x : Fin k → Fin 3 := fun a => if a = i then 0 else 1
  let y : Fin k → Fin 3 := fun b => if b = j then 0 else 1
  have hx : ∀ a, x a = 0 ↔ a = i := by intro a; by_cases h : a = i <;> simp [x, h]
  have hy : ∀ b, y b = 0 ↔ b = j := by intro b; by_cases h : b = j <;> simp [y, h]
  have e : D₁ i j = false ↔ D₂ i j = false :=
    (iso D₁ i j x y hx hy).symm.trans ((h₁ x y).trans ((h₂ x y).symm.trans (iso D₂ i j x y hx hy)))
  cases h : D₁ i j <;> cases h' : D₂ i j <;> simp_all

abbrev Code (k S : ℕ) :=
  Σ (n : Fin S) (m : Fin S), (Fin m → Ver k n) × (Fin m → Ver k n) × (Fin n → Fin 3 → Bool)

def CC {k S : ℕ} (c : Code k S) (D : Fin k → Fin k → Bool) : Prop :=
  Computes k c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 D

theorem term_le (L S a b c : ℕ) (ha : a ≤ 2 ^ (2 * L)) (hb : b ≤ S) (hc : c ≤ S) :
    a ^ b * (a ^ b * (2 ^ 3) ^ c) ≤ 2 ^ (4 * L * S + 3 * S) := by
  calc a ^ b * (a ^ b * (2 ^ 3) ^ c) ≤ (2 ^ (2 * L)) ^ b * ((2 ^ (2 * L)) ^ b * (2 ^ 3) ^ c) := by
        gcongr
    _ ≤ (2 ^ (2 * L)) ^ S * ((2 ^ (2 * L)) ^ S * (2 ^ 3) ^ S) := by
        gcongr
    _ = 2 ^ (4 * L * S + 3 * S) := by
        simp only [← pow_mul, ← pow_add]; ring_nf

theorem card_code (k S L : ℕ) (hS : S ≤ k * k) (hL : k + 2 < 2 ^ L) :
    Fintype.card (Code k S) ≤ 2 ^ (4 * L * S + 5 * S) := by
  have hbase : ∀ n : Fin S, k + k + (n : ℕ) ≤ 2 ^ (2 * L) := by
    intro n
    have h1 : (k + 2) * (k + 2) < 2 ^ L * 2 ^ L := Nat.mul_lt_mul'' hL hL
    have h2 : (2 : ℕ) ^ (2 * L) = 2 ^ L * 2 ^ L := by rw [two_mul, pow_add]
    have h3 := n.isLt
    nlinarith
  simp only [Code, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_bool]
  calc _ ≤ ∑ _n : Fin S, ∑ _m : Fin S, 2 ^ (4 * L * S + 3 * S) := by
        apply Finset.sum_le_sum; intro n _; apply Finset.sum_le_sum; intro m _
        exact term_le L S _ _ _ (hbase n) m.isLt.le n.isLt.le
    _ = S * S * 2 ^ (4 * L * S + 3 * S) := by simp [Finset.sum_const, Finset.card_univ]; ring
    _ ≤ 2 ^ S * 2 ^ S * 2 ^ (4 * L * S + 3 * S) := by
        gcongr <;> exact Nat.lt_two_pow_self.le
    _ = 2 ^ (4 * L * S + 5 * S) := by rw [← pow_add, ← pow_add]; ring_nf

theorem exists_hard (k : ℕ) : ∃ D : Fin k → Fin k → Bool, ∀ (n m : ℕ) (src dst : Fin m → Ver k n)
    (allow : Fin n → Fin 3 → Bool), Computes k n m src dst allow D →
    k ^ 2 ≤ 128 * (n + m + 1) * (Nat.log2 (k + 2) + 1) := by
  classical
  have hL : k + 2 < 2 ^ (Nat.log2 (k + 2) + 1) := Nat.lt_log2_self
  set L := Nat.log2 (k + 2) + 1 with hLdef
  have hL1 : 1 ≤ L := by omega
  have h128 : 0 < 128 * L := by omega
  set S := k ^ 2 / (128 * L) with hSdef
  have hSle : S * (128 * L) ≤ k ^ 2 := Nat.div_mul_le_self _ _
  have hk2 : k ^ 2 = k * k := sq k
  by_contra hcon
  push Not at hcon
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · obtain ⟨n, m, _, _, _, _, hlt⟩ := hcon (fun _ _ => false)
      simp [h0] at hlt
    · exact h0
  have key : ∀ D : Fin k → Fin k → Bool, ∃ c : Code k S, CC c D := by
    intro D
    obtain ⟨n, m, src, dst, allow, hc, hlt⟩ := hcon D
    have hnm : n + m + 1 ≤ S := (Nat.le_div_iff_mul_le h128).2 (by nlinarith)
    exact ⟨⟨⟨n, by omega⟩, ⟨m, by omega⟩, src, dst, allow⟩, hc⟩
  choose g hg using key
  have inj : Function.Injective g := by
    intro D₁ D₂ h
    have h2 := hg D₂
    rw [← h] at h2
    exact unique (hg D₁) h2
  have hcard := Fintype.card_le_of_injective g inj
  have hSk : S ≤ k * k := by nlinarith
  have hc := card_code k S L hSk hL
  have h9 : 4 * L * S + 5 * S < k * k := by
    rcases Nat.eq_zero_or_pos S with hS0 | hS0
    · rw [hS0]; simpa using Nat.mul_pos hk hk
    · have := Nat.mul_pos hL1 hS0
      nlinarith
  have hD : Fintype.card (Fin k → Fin k → Bool) = 2 ^ (k * k) := by
    simp [← pow_mul]
  have hlt : 2 ^ (4 * L * S + 5 * S) < 2 ^ (k * k) := Nat.pow_lt_pow_right (by norm_num) h9
  omega

end PEqualNP.Outside.L_lib_1991_aux

theorem PEqualNP.Outside.L_lib_1991 : (∀ k : Nat, ∃ D : Fin k → Fin k → Bool,
  ∀ (n m : Nat),
  let P := Sum (Fin k) (Fin k)
  let V := Sum P (Fin n)
  ∀ (src dst : Fin m → V) (allow : Fin n → Fin 3 → Bool),
    (∀ x y : Fin k → Fin 3,
      (∀ i j, D i j = true → x i ≠ 0 ∨ y j ≠ 0) ↔
      ∃ f : Fin n → Fin 3, (∀ v, allow v (f v) = true) ∧
        let col : V → Fin 3 := Sum.elim (Sum.elim x y) f
        ∀ e, col (src e) ≠ col (dst e)) →
    k^2 ≤ 128*(n+m+1)*(Nat.log2 (k+2)+1)) := by
  intro k
  obtain ⟨D, hD⟩ := PEqualNP.Outside.L_lib_1991_aux.exists_hard k
  refine ⟨D, ?_⟩
  intro n m _ _ src dst allow h
  exact hD n m src dst allow h
