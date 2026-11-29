import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_705

theorem card_rng (m a b : ℕ) (h : b ≤ m)
    [DecidablePred (fun i : Fin m => a ≤ i.val ∧ i.val < b)] :
    (Finset.univ.filter (fun i : Fin m => a ≤ i.val ∧ i.val < b)).card = b - a := by
  rw [← Nat.card_Ico a b]
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_Ico]
    omega
  · intro i _ j _ hij
    exact Fin.ext hij
  · intro x hx
    simp only [Finset.mem_Ico] at hx
    exact ⟨⟨x, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩

theorem card_rng_not (m a b : ℕ) (h : b ≤ m) (hab : a ≤ b)
    [inst : ∀ i : Fin m, Decidable (¬ (a ≤ i.val ∧ i.val < b))] :
    (Finset.univ.filter (fun i : Fin m => ¬ (a ≤ i.val ∧ i.val < b))).card = m - (b - a) := by
  have h1 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m))) (fun i : Fin m => a ≤ i.val ∧ i.val < b)
  rw [card_rng m a b h, Finset.card_univ, Fintype.card_fin] at h1
  omega

theorem arith_a (n x r s S P Q D : ℕ) (hn : 3*r+4*s < n) (hx : x ≤ r) (hS : S = n - x) (hxn : x ≤ n)
    (hP : 4*P ≤ S) (hQ : Q ≤ s) (hD : D ≤ x + (P + Q)) : ¬ n < 2*D := by omega

theorem arith_b (n x r s S P Q D : ℕ) (hn : 3*r+4*s < n) (hx : x ≤ r) (hS : S = n - x) (hxn : x ≤ n)
    (hP : 4*P ≤ S) (hQ : Q ≤ s) (hD : S ≤ D + (P + Q)) : n < 2*D := by omega

theorem deg_bound (t : ℕ) (ht : 0 < t) (Y : Finset (Fin (22*t)))
    (hY : ∀ j, j ∈ Y ↔ ¬ (5*t+1 ≤ j.val ∧ j.val < 7*t+1))
    (R : Fin (22*t) → Fin (22*t) → Prop) {_ : ∀ i, DecidablePred (R i)}
    (hR : ∀ i j, R i j ↔ ((i.val = 0 ∧ 1 ≤ j.val ∧ j.val < 7*t+1) ∨
      (j.val = 0 ∧ 1 ≤ i.val ∧ i.val < 7*t+1))) :
    ∀ i ∈ Y, 4 * (Y.filter (R i)).card ≤ Y.card := by
  have hYc : Y.card = 20*t := by
    have hYe : Y = Finset.univ.filter (fun j : Fin (22*t) => ¬ (5*t+1 ≤ j.val ∧ j.val < 7*t+1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hY]
    rw [hYe, card_rng_not _ _ _ (by omega) (by omega)]
    omega
  intro i _
  rw [hYc]
  by_cases hi0 : i.val = 0
  · have hsub : Y.filter (R i) ⊆ Finset.univ.filter (fun j : Fin (22*t) => 1 ≤ j.val ∧ j.val < 5*t+1) := by
      intro j hj
      rw [Finset.mem_filter, hY, hR] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have := Finset.card_le_card hsub
    rw [card_rng _ _ _ (by omega)] at this
    omega
  · have hsub : Y.filter (R i) ⊆ Finset.univ.filter (fun j : Fin (22*t) => 0 ≤ j.val ∧ j.val < 1) := by
      intro j hj
      rw [Finset.mem_filter, hY, hR] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have := Finset.card_le_card hsub
    rw [card_rng _ _ _ (by omega)] at this
    omega

theorem cfalse_card (t : ℕ) (ht : 0 < t) (Y : Finset (Fin (22*t)))
    (hY : ∀ j, j ∈ Y ↔ ¬ (5*t+1 ≤ j.val ∧ j.val < 7*t+1))
    (P : Fin (22*t) → Prop) {_ : DecidablePred P} (hP : ∀ j, P j ↔ (7*t+1 ≤ j.val ∧ j.val < 11*t+1)) :
    (Y.filter P).card = 4*t := by
  have he : Y.filter P = Finset.univ.filter (fun j : Fin (22*t) => 7*t+1 ≤ j.val ∧ j.val < 11*t+1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hY, hP]
    omega
  rw [he, card_rng _ _ _ (by omega)]
  omega

theorem diff_card (t : ℕ) (ht : 0 < t) (P : Fin (22*t) → Prop) {_ : DecidablePred P}
    (hP : ∀ j, P j ↔ ¬ (1 ≤ j.val ∧ j.val < 11*t+1)) :
    2 * (Finset.univ.filter P).card = 22*t := by
  rw [Finset.filter_congr (fun j _ => hP j), card_rng_not _ _ _ (by omega) (by omega)]
  omega

end PEqualNP.Outside.L_pcx_705

theorem PEqualNP.Outside.L_pcx_705 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
(∀ n r s : ℕ, 3*r+4*s < n → ∀ E : Fin n → Fin n → Bool,
  let V : Finset (Fin n) := Finset.univ
  let good := fun (X : Finset (Fin n)) (f : Fin n → Bool) =>
    ∀ v ∈ V \ X, 4*((V \ X).filter (fun j => E v j ≠ decide (f v ≠ f j))).card ≤ (V \ X).card
  let decode := fun (c : Fin n → Bool) (v : Fin n) =>
    decide (n < 2*(V.filter (fun j => E v j ≠ c j)).card)
  let near := fun (X : Finset (Fin n)) (c f : Fin n → Bool) (b : Bool) =>
    ((V \ X).filter (fun j => xor (c j) b ≠ f j)).card ≤ s
  (∀ X : Finset (Fin n), X.card ≤ r → ∀ f c b, good X f → near X c f b →
    ∀ v ∈ V \ X, xor (decode c v) b = f v) ∧
  ∀ B : Finset (Fin n → Bool),
    (∀ X : Finset (Fin n), X.card ≤ r → ∀ f, good X f →
      ∃ c ∈ B, ∃ b, near X c f b) →
    ∀ X : Finset (Fin n), X.card ≤ r →
      ((∃ f, good X f) ↔ ∃ c ∈ B, good X (decode c))) ∧
∀ t : ℕ, 0 < t →
  let n := 22*t
  let V : Finset (Fin n) := Finset.univ
  ∃ (E : Fin n → Fin n → Bool) (X : Finset (Fin n)) (c : Fin n → Bool) (v : Fin n),
    (∀ i, E i i = false) ∧ (∀ i j, E i j = E j i) ∧ X.card = 2*t ∧ v ∈ V \ X ∧
    (∀ i ∈ V \ X, 4*((V \ X).filter (fun j => E i j = true)).card ≤ (V \ X).card) ∧
    ((V \ X).filter (fun j => c j = false)).card = 4*t ∧
    2*(V.filter (fun j => E v j ≠ c j)).card = n) := by
  refine ⟨?_, ?_⟩
  · letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    intro n r s hn E V good decode near
    have key : ∀ X : Finset (Fin n), X.card ≤ r → ∀ f c b, good X f → near X c f b →
        ∀ v ∈ V \ X, xor (decode c v) b = f v := by
      intro X hX f c b hg hnear v hv
      have hgv := hg v hv
      have hXn : X.card ≤ n := by
        have := Finset.card_le_univ X
        rwa [Fintype.card_fin] at this
      have hS : (V \ X).card = n - X.card := by
        simp only [V, Finset.card_univ_sdiff, Fintype.card_fin]
      have hdec : decode c v = decide (n < 2 * (V.filter (fun j => E v j ≠ c j)).card) := rfl
      have hQ : ((V \ X).filter (fun j => xor (c j) b ≠ f j)).card ≤ s := hnear
      by_cases hb : f v = b
      · have hsub : V.filter (fun j => E v j ≠ c j) ⊆ X ∪
            (((V \ X).filter (fun j => E v j ≠ decide (f v ≠ f j))) ∪
              ((V \ X).filter (fun j => xor (c j) b ≠ f j))) := by
          intro j hj
          rw [Finset.mem_filter] at hj
          by_cases hjX : j ∈ X
          · exact Finset.mem_union_left _ hjX
          · apply Finset.mem_union_right
            have hjS : j ∈ V \ X := by simp [V, hjX]
            by_contra hcon
            simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and, not_not] at hcon
            obtain ⟨h1, h2⟩ := hcon
            have e1 := h1 hjS
            have e2 := h2 hjS
            apply hj.2
            rw [e1, ← e2, ← hb]
            cases f v <;> cases c j <;> simp
        have hD := le_trans (Finset.card_le_card hsub)
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (Finset.card_union_le _ _) _))
        have hlt : ¬ (n < 2 * (V.filter (fun j => E v j ≠ c j)).card) :=
          PEqualNP.Outside.L_pcx_705.arith_a _ _ _ _ _ _ _ _ hn hX hS hXn hgv hQ hD
        rw [hdec, ← hb]
        simp [hlt]
      · have hsub : V \ X ⊆ V.filter (fun j => E v j ≠ c j) ∪
            (((V \ X).filter (fun j => E v j ≠ decide (f v ≠ f j))) ∪
              ((V \ X).filter (fun j => xor (c j) b ≠ f j))) := by
          intro j hjS
          by_contra hcon
          simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and, not_not] at hcon
          obtain ⟨h0, h1, h2⟩ := hcon
          have e1 := h1 hjS
          have e2 := h2 hjS
          apply hb
          have e0 := h0 (Finset.mem_univ j)
          rw [e1, ← e2] at e0
          revert e0
          cases f v <;> cases b <;> cases c j <;> simp
        have hD := le_trans (Finset.card_le_card hsub)
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (Finset.card_union_le _ _) _))
        have hlt : n < 2 * (V.filter (fun j => E v j ≠ c j)).card :=
          PEqualNP.Outside.L_pcx_705.arith_b _ _ _ _ _ _ _ _ hn hX hS hXn hgv hQ hD
        rw [hdec]
        simp only [hlt, decide_true]
        cases hfv : f v <;> cases b <;> simp_all
    refine ⟨key, ?_⟩
    intro B hB X hX
    constructor
    · rintro ⟨f, hf⟩
      obtain ⟨c, hc, b, hnear⟩ := hB X hX f hf
      refine ⟨c, hc, ?_⟩
      have hd : ∀ j ∈ V \ X, decode c j = xor (f j) b := by
        intro j hj
        have := key X hX f c b hf hnear j hj
        rw [← this]
        cases decode c j <;> cases b <;> rfl
      intro v hv
      have h0 := hf v hv
      have heq : ((V \ X).filter fun j => E v j ≠ decide (decode c v ≠ decode c j)) =
          (V \ X).filter fun j => E v j ≠ decide (f v ≠ f j) := by
        apply Finset.filter_congr
        intro j hj
        rw [hd v hv, hd j hj]
        cases f v <;> cases f j <;> cases b <;> simp
      show 4 * ((V \ X).filter fun j => E v j ≠ decide (decode c v ≠ decode c j)).card ≤ (V \ X).card
      rw [heq]
      exact h0
    · rintro ⟨c, _, hg⟩
      exact ⟨decode c, hg⟩
  · intro t ht n V
    have hn : n = 22 * t := rfl
    refine ⟨fun i j => decide ((i.val = 0 ∧ 1 ≤ j.val ∧ j.val < 7*t+1) ∨
        (j.val = 0 ∧ 1 ≤ i.val ∧ i.val < 7*t+1)),
      Finset.univ.filter (fun i : Fin n => 5*t+1 ≤ i.val ∧ i.val < 7*t+1),
      fun j => decide (¬ (7*t+1 ≤ j.val ∧ j.val < 11*t+1)), ⟨0, by omega⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      simp only [decide_eq_false_iff_not]
      omega
    · intro i j
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_iff]
      constructor <;> intro h <;> omega
    · rw [PEqualNP.Outside.L_pcx_705.card_rng n _ _ (by omega)]
      omega
    · simp only [V, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]
      omega
    · exact PEqualNP.Outside.L_pcx_705.deg_bound t ht _
        (fun j => by simp only [V, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and])
        _ (fun i j => by simp only [decide_eq_true_iff])
    · exact PEqualNP.Outside.L_pcx_705.cfalse_card t ht _
        (fun j => by simp only [V, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and])
        _ (fun j => by simp only [decide_eq_false_iff_not, not_not])
    · exact PEqualNP.Outside.L_pcx_705.diff_card t ht _ (fun j => by
        simp only [ne_eq, decide_eq_decide, true_and]
        constructor
        · intro h hC
          apply h
          constructor
          · intro _ _
            omega
          · intro _
            omega
        · intro hnC hiff
          have := hiff.mpr (by omega)
          omega)
