import Mathlib
import PEqualNP.Library.L3463
import PEqualNP.Library.L3467
import PEqualNP.Library.L3468
import PEqualNP.Library.L3469
import PEqualNP.Library.L3470
import PEqualNP.Library.L3471
import PEqualNP.Library.L3472

/-! L-lib-3474: the parametric AND/OR floor for k-clique (a known result rebuilt; conjecture until
checked). Proof: the approximation principle (L3469) with approximators the families of sets of
size at most ℓ, at most m = ℓ!(p-1)^ℓ of them; positive tests the k-sets (edge bits by L3471),
negative tests the colourings with k-1 colours (edge bits by L3472); input i is the family of the
one pair with edge index i; the AND and OR operations are chosen from L3467 and L3468. An empty
output family misses every k-set; a non-empty one holds a set of size at most ℓ, rainbow for at
least half of the colourings (L3463), each of them a false accept. -/

namespace PEqualNP.Library.Floor3474

theorem r11 :
∀ (n k ℓ p : ℕ) (A B : Finset (Finset (Fin n))),
  2 ≤ k → 2 ≤ ℓ → ℓ * (ℓ - 1) ≤ k - 1 → 2 ≤ p →
  A.card ≤ ℓ.factorial * (p - 1) ^ ℓ → B.card ≤ ℓ.factorial * (p - 1) ^ ℓ →
  (∀ Z ∈ A, Z.card ≤ ℓ) → (∀ Z ∈ B, Z.card ≤ ℓ) →
  ∃ A' : Finset (Finset (Fin n)), A'.card ≤ ℓ.factorial * (p - 1) ^ ℓ ∧ (∀ Z ∈ A', Z.card ≤ ℓ) ∧
    (∀ K : Finset (Fin n), (∃ Z ∈ A, Z ⊆ K) ∨ (∃ Z ∈ B, Z ⊆ K) → ∃ Z ∈ A', Z ⊆ K) ∧
    (Finset.univ.filter (fun f : Fin n → Fin (k - 1) =>
      (∃ Z ∈ A', ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b) ∧
      ¬ ((∃ Z ∈ A, ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b) ∨ (∃ Z ∈ B, ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b)))).card ≤
      (ℓ.factorial * (p - 1) ^ ℓ) * (ℓ.factorial * (p - 1) ^ ℓ) * ((k - 1) ^ n / 2 ^ p)
 := PEqualNP.Library.L3468

/-- A family accepts a vertex set when one of its sets lies inside it. -/
def vp {n : ℕ} (A : Finset (Finset (Fin n))) (K : Finset (Fin n)) : Bool :=
  decide (∃ Z ∈ A, Z ⊆ K)

/-- A family accepts a colouring when one of its sets is rainbow under it. -/
def vq {n c : ℕ} (A : Finset (Finset (Fin n))) (f : Fin n → Fin c) : Bool :=
  decide (∃ Z ∈ A, ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b)

/-- The edge bits of a vertex set. -/
def xp (n : ℕ) (K : Finset (Fin n)) : List Bool :=
  List.ofFn (fun e : Fin (n * (n - 1) / 2) => decide (∃ a ∈ K, ∃ b ∈ K, (a : ℕ) < (b : ℕ) ∧ (b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ) = (e : ℕ)))

/-- The edge bits of a colouring. -/
def xq (n c : ℕ) (f : Fin n → Fin c) : List Bool :=
  List.ofFn (fun e : Fin (n * (n - 1) / 2) => decide (∃ a b : Fin n, (a : ℕ) < (b : ℕ) ∧ (b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ) = (e : ℕ) ∧ f a ≠ f b))

/-- The input approximator: the family of the pairs with edge index `i` (one pair or none). -/
def inp (n : ℕ) (i : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun W : Finset (Fin n) => W.card = 2 ∧ ∃ a ∈ W, ∃ b ∈ W, (a : ℕ) < (b : ℕ) ∧ (b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ) = i)

theorem pair_eq {n : ℕ} (W : Finset (Fin n)) (a b : Fin n) (hW : W.card = 2) (ha : a ∈ W)
    (hb : b ∈ W) (hab : a ≠ b) : W = {a, b} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  · rw [hW, Finset.card_pair hab]

theorem inp_card (n i : ℕ) : (inp n i).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro W hW W' hW'
  simp only [inp, Finset.mem_filter, Finset.mem_univ, true_and] at hW hW'
  obtain ⟨hW, a, ha, b, hb, hab, he⟩ := hW
  obtain ⟨hW', c, hc, d, hd, hcd, he'⟩ := hW'
  obtain ⟨h1, h2⟩ := (PEqualNP.Library.L3470 n).1 a b c d hab hcd (he.trans he'.symm)
  subst h1 h2
  rw [pair_eq W a b hW ha hb (fun h => by rw [h] at hab; exact lt_irrefl _ hab),
    pair_eq W' a b hW' hc hd (fun h => by rw [h] at hab; exact lt_irrefl _ hab)]

theorem inp_small (n i : ℕ) : ∀ Z ∈ inp n i, Z.card ≤ 2 := by
  intro Z hZ
  simp only [inp, Finset.mem_filter] at hZ
  omega

end PEqualNP.Library.Floor3474

open PEqualNP.Library.Floor3474 in
theorem PEqualNP.Library.L3474 :
∀ (n k ℓ p : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
  2 ≤ ℓ → ℓ * (ℓ - 1) ≤ k - 1 → ℓ < k → k ≤ n → 2 ≤ p →
  PEqualNP.MetaComplexity.Monotone2 C →
  (∀ x : Fin (n * (n - 1) / 2) → Bool, (C.eval (List.ofFn x) = true ↔ (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) →
  n.choose k ≤ C.size * ((ℓ.factorial * (p - 1) ^ ℓ) * (ℓ.factorial * (p - 1) ^ ℓ) * (n - ℓ - 1).choose (k - ℓ - 1)) ∨
  2 ^ p ≤ 2 * C.size * ((ℓ.factorial * (p - 1) ^ ℓ) * (ℓ.factorial * (p - 1) ^ ℓ))
 := by
  intro n k ℓ p C hl hll hlk hkn hp hM hC
  have hk2 : 2 ≤ k := by omega
  set m := ℓ.factorial * (p - 1) ^ ℓ with hm
  have hm1 : 1 ≤ m := Nat.mul_pos (Nat.factorial_pos ℓ) (pow_pos (by omega) ℓ)
  have hand : ∀ A B : Finset (Finset (Fin n)), ∃ A' : Finset (Finset (Fin n)),
      (A.card ≤ m ∧ ∀ Z ∈ A, Z.card ≤ ℓ) → (B.card ≤ m ∧ ∀ Z ∈ B, Z.card ≤ ℓ) →
      (A'.card ≤ m ∧ ∀ Z ∈ A', Z.card ≤ ℓ) ∧
      (Finset.univ.filter (fun K : Finset (Fin n) => K.card = k ∧ (∃ Z ∈ A, Z ⊆ K) ∧ (∃ Z ∈ B, Z ⊆ K) ∧
        ¬ ∃ Z ∈ A', Z ⊆ K)).card ≤ m * m * (n - ℓ - 1).choose (k - ℓ - 1) ∧
      (Finset.univ.filter (fun f : Fin n → Fin (k - 1) =>
        (∃ Z ∈ A', ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b) ∧
        ¬ ((∃ Z ∈ A, ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b) ∧ (∃ Z ∈ B, ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b)))).card ≤
        m * m * ((k - 1) ^ n / 2 ^ p) := by
    intro A B
    by_cases h : (A.card ≤ m ∧ ∀ Z ∈ A, Z.card ≤ ℓ) ∧ (B.card ≤ m ∧ ∀ Z ∈ B, Z.card ≤ ℓ)
    · obtain ⟨A', h1, h2, h3, h4⟩ :=
        PEqualNP.Library.L3467 n k ℓ p A B hk2 hl hll hlk hkn hp h.1.1 h.2.1 h.1.2 h.2.2
      exact ⟨A', fun _ _ => ⟨⟨h1, h2⟩, h3, h4⟩⟩
    · exact ⟨∅, fun ha hb => absurd ⟨ha, hb⟩ h⟩
  have hor : ∀ A B : Finset (Finset (Fin n)), ∃ A' : Finset (Finset (Fin n)),
      (A.card ≤ m ∧ ∀ Z ∈ A, Z.card ≤ ℓ) → (B.card ≤ m ∧ ∀ Z ∈ B, Z.card ≤ ℓ) →
      (A'.card ≤ m ∧ ∀ Z ∈ A', Z.card ≤ ℓ) ∧
      (∀ K : Finset (Fin n), (∃ Z ∈ A, Z ⊆ K) ∨ (∃ Z ∈ B, Z ⊆ K) → ∃ Z ∈ A', Z ⊆ K) ∧
      (Finset.univ.filter (fun f : Fin n → Fin (k - 1) =>
        (∃ Z ∈ A', ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b) ∧
        ¬ ((∃ Z ∈ A, ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b) ∨ (∃ Z ∈ B, ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b)))).card ≤
        m * m * ((k - 1) ^ n / 2 ^ p) := by
    intro A B
    by_cases h : (A.card ≤ m ∧ ∀ Z ∈ A, Z.card ≤ ℓ) ∧ (B.card ≤ m ∧ ∀ Z ∈ B, Z.card ≤ ℓ)
    · obtain ⟨A', h1, h2, h3, h4⟩ :=
        PEqualNP.Library.Floor3474.r11 n k ℓ p A B hk2 hl hll hp h.1.1 h.2.1 h.1.2 h.2.2
      exact ⟨A', fun _ _ => ⟨⟨h1, h2⟩, h3, h4⟩⟩
    · exact ⟨∅, fun ha hb => absurd ⟨ha, hb⟩ h⟩
  choose andA handA using hand
  choose orA horA using hor
  have hR := PEqualNP.Library.L3469 C (n * (n - 1) / 2) (Finset.powersetCard k Finset.univ)
    (Finset.univ : Finset (Fin n → Fin (k - 1))) (xp n) (xq n (k - 1)) vp vq
    (fun A : Finset (Finset (Fin n)) => A.card ≤ m ∧ ∀ Z ∈ A, Z.card ≤ ℓ) (inp n) {∅} ∅ andA orA
    (m * m * (n - ℓ - 1).choose (k - ℓ - 1)) (m * m * ((k - 1) ^ n / 2 ^ p)) hM
    ⟨by simpa using hm1, by simp⟩ ⟨by simp, by simp⟩
    (fun i _ => ⟨(inp_card n i).trans hm1, fun Z hZ => (inp_small n i Z hZ).trans hl⟩)
    (fun a b ha hb => ⟨((handA a b) ha hb).1, ((horA a b) ha hb).1⟩)
    (by
      intro K _
      refine ⟨by simp [xp], by simp [vp], by simp [vp], ?_⟩
      intro i hi
      rw [show (xp n K).getD i false = _ from (PEqualNP.Library.L3471 n k K).1 i hi]
      exact decide_eq_decide.mpr Iff.rfl)
    (by
      intro f _
      refine ⟨by simp [xq], by simp [vq], by simp [vq], ?_⟩
      intro i hi
      rw [show (xq n (k - 1) f).getD i false = _ from (PEqualNP.Library.L3472 n k f).1 i hi]
      exact decide_eq_decide.mpr Iff.rfl)
    (by
      intro a b ha hb
      obtain ⟨-, hA1, hA2⟩ := handA a b ha hb
      obtain ⟨-, hO1, hO2⟩ := horA a b ha hb
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine le_trans (Finset.card_le_card ?_) hA1
        intro K hK
        simp only [vp, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_univ, true_and,
          Bool.and_eq_true, decide_eq_true_eq, decide_eq_false_iff_not] at hK ⊢
        exact ⟨hK.1.2, hK.2.1.1, hK.2.1.2, hK.2.2⟩
      · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)]
        · exact Nat.zero_le _
        intro K _ hK
        simp only [vp, Bool.or_eq_true, decide_eq_true_eq, decide_eq_false_iff_not] at hK
        exact hK.2 (hO1 K hK.1)
      · refine le_trans (Finset.card_le_card ?_) hA2
        intro f hf
        simp only [vq, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not] at hf ⊢
        refine ⟨hf.1, ?_⟩
        rintro ⟨h1, h2⟩
        rcases hf.2 with h | h
        · exact h h1
        · exact h h2
      · refine le_trans (Finset.card_le_card ?_) hO2
        intro f hf
        simp only [vq, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not] at hf ⊢
        refine ⟨hf.1, ?_⟩
        rintro (h | h)
        · exact hf.2.1 h
        · exact hf.2.2 h)
  obtain ⟨d, ⟨hdc, hdZ⟩, hPe, hQe⟩ := hR
  have hevP : ∀ K ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), C.eval (xp n K) = true := by
    intro K hK
    rw [Finset.mem_powersetCard] at hK
    exact (hC _).2 ((PEqualNP.Library.L3471 n k K).2 hK.2)
  have hevQ : ∀ f : Fin n → Fin (k - 1), C.eval (xq n (k - 1) f) = false := by
    intro f
    rw [Bool.eq_false_iff]
    intro h
    exact (PEqualNP.Library.L3472 n k f).2 hk2 ((hC _).1 h)
  rcases d.eq_empty_or_nonempty with hd | ⟨Z, hZ⟩
  · left
    have hfull : (Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
        (fun s => C.eval (xp n s) = true ∧ vp d s = false) =
        Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
      apply Finset.filter_true_of_mem
      intro K hK
      exact ⟨hevP K hK, by simp [vp, hd]⟩
    rw [hfull, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hPe
    exact hPe
  · right
    set X := (k - 1) ^ n with hX
    have hX0 : 0 < X := pow_pos (by omega) n
    set G := (Finset.univ : Finset (Fin n → Fin (k - 1))).filter
      (fun f => ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b) with hG
    have hB := PEqualNP.Library.L3463 n k ℓ Z hk2 hll (hdZ Z hZ)
    have hGB : G.card + ((Finset.univ : Finset (Fin n → Fin (k - 1))).filter
        (fun f => ¬ ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b)).card = X := by
      have hu : (Finset.univ : Finset (Fin n → Fin (k - 1))).card = X := by
        simp [hX, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      rw [← hu, hG]
      first
        | exact Finset.card_filter_add_card_filter_not _
        | exact Finset.filter_card_add_filter_neg_card_eq_card _
    have hGsub : G ⊆ (Finset.univ : Finset (Fin n → Fin (k - 1))).filter
        (fun t => vq d t = true ∧ C.eval (xq n (k - 1) t) = false) := by
      intro f hf
      simp only [hG, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, vq, decide_eq_true_eq]
      exact ⟨⟨Z, hZ, hf⟩, hevQ f⟩
    have hG2 : X ≤ 2 * G.card := by omega
    have hGq := (Finset.card_le_card hGsub).trans hQe
    have hq : X / 2 ^ p * 2 ^ p ≤ X := Nat.div_mul_le_self X (2 ^ p)
    have h1 : X ≤ 2 * C.size * (m * m) * (X / 2 ^ p) := by
      calc X ≤ 2 * G.card := hG2
        _ ≤ 2 * (C.size * (m * m * (X / 2 ^ p))) := Nat.mul_le_mul_left 2 hGq
        _ = 2 * C.size * (m * m) * (X / 2 ^ p) := by ring
    have h2 : 2 ^ p * X ≤ 2 * C.size * (m * m) * X := by
      calc 2 ^ p * X ≤ 2 ^ p * (2 * C.size * (m * m) * (X / 2 ^ p)) := Nat.mul_le_mul_left _ h1
        _ = 2 * C.size * (m * m) * (X / 2 ^ p * 2 ^ p) := by ring
        _ ≤ 2 * C.size * (m * m) * X := Nat.mul_le_mul_left _ hq
    exact Nat.le_of_mul_le_mul_right h2 hX0
