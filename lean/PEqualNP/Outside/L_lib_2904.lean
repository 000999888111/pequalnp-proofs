import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace PEqualNP.Outside.L_lib_2904_aux

def pairOf : Fin 6 → Fin 3 × Fin 3
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (1, 0)
  | ⟨3, _⟩ => (1, 2)
  | ⟨4, _⟩ => (2, 0)
  | ⟨5, _⟩ => (2, 1)

def thirdOf (c1 c2 : Fin 3) : Fin 3 :=
  if c1 ≠ 0 ∧ c2 ≠ 0 then 0
  else if c1 ≠ 1 ∧ c2 ≠ 1 then 1
  else 2

lemma pairOf_ne (i : Fin 6) : (pairOf i).1 ≠ (pairOf i).2 := by
  fin_cases i <;> decide

lemma exists_pairOf (c1 c2 : Fin 3) (h : c1 ≠ c2) : ∃ i : Fin 6, pairOf i = (c1, c2) := by
  fin_cases c1 <;> fin_cases c2
  · exact absurd rfl h
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact absurd rfl h
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact absurd rfl h

lemma thirdOf_ne (c1 c2 : Fin 3) (h : c1 ≠ c2) : thirdOf c1 c2 ≠ c1 ∧ thirdOf c1 c2 ≠ c2 := by
  fin_cases c1 <;> fin_cases c2 <;> simp_all [thirdOf]

lemma fin3_eq_or_eq (c1 c2 x : Fin 3) (h12 : c1 ≠ c2) (hx : x ≠ c1) :
    x = c2 ∨ x = thirdOf c1 c2 := by
  fin_cases c1 <;> fin_cases c2 <;> fin_cases x <;> simp_all [thirdOf]

lemma thirdOf_symm (c1 c2 : Fin 3) (h12 : c1 ≠ c2) : thirdOf c2 c1 = thirdOf c1 c2 := by
  fin_cases c1 <;> fin_cases c2 <;> simp_all [thirdOf]

lemma thirdOf_left (c1 c2 : Fin 3) (h12 : c1 ≠ c2) : thirdOf c1 (thirdOf c1 c2) = c2 := by
  fin_cases c1 <;> fin_cases c2 <;> simp_all [thirdOf]

lemma thirdOf_right (c1 c2 : Fin 3) (h12 : c1 ≠ c2) : thirdOf (thirdOf c1 c2) c2 = c1 := by
  fin_cases c1 <;> fin_cases c2 <;> simp_all [thirdOf]

lemma pairOf_cases (c1 c2 : Fin 3) (h12 : c1 ≠ c2) (p : Fin 6) :
    pairOf p = (c1, c2) ∨ pairOf p = (c1, thirdOf c1 c2) ∨ pairOf p = (thirdOf c1 c2, c2) ∨
    pairOf p = (c2, thirdOf c1 c2) ∨ pairOf p = (thirdOf c1 c2, c1) ∨ pairOf p = (c2, c1) := by
  fin_cases c1 <;> fin_cases c2 <;> fin_cases p <;> simp_all [thirdOf, pairOf]

lemma box_hit_le_seven_aux (c1 c2 : Fin 3) (h12 : c1 ≠ c2)
    (mL mR : Fin 6 → Fin 3)
    (hL : ∀ j : Fin 6, mL j ≠ c1) (hR : ∀ j : Fin 6, mR j ≠ c2) :
    (Finset.univ.filter (fun pj : Fin 6 × Fin 6 =>
      let a := (pairOf pj.1).1
      let b := (pairOf pj.1).2
      let c := thirdOf a b
      ∀ i : Fin 6, (if i = pj.2 then c else a) ≠ mL i ∧ (if i = pj.2 then c else b) ≠ mR i)).card ≤ 7 := by
  classical
  let c3 := thirdOf c1 c2
  have hc3 : c3 ≠ c1 ∧ c3 ≠ c2 := thirdOf_ne c1 c2 h12
  have hL_cases : ∀ j : Fin 6, mL j = c2 ∨ mL j = c3 :=
    fun j => fin3_eq_or_eq c1 c2 (mL j) h12 (hL j)
  have hR_cases : ∀ j : Fin 6, mR j = c1 ∨ mR j = c3 := by
    intro j
    have h := fin3_eq_or_eq c2 c1 (mR j) h12.symm (hR j)
    rwa [thirdOf_symm c1 c2 h12] at h
  let A3 : Finset (Fin 6) := Finset.univ.filter (fun j => mL j = c3)
  let B3 : Finset (Fin 6) := Finset.univ.filter (fun j => mR j = c3)
  let hit : Fin 6 → Finset (Fin 6) := fun p =>
    Finset.univ.filter (fun j : Fin 6 =>
      let a := (pairOf p).1
      let b := (pairOf p).2
      let c := thirdOf a b
      ∀ i : Fin 6, (if i = j then c else a) ≠ mL i ∧ (if i = j then c else b) ≠ mR i)
  have htot : (Finset.univ.filter (fun pj : Fin 6 × Fin 6 =>
      let a := (pairOf pj.1).1
      let b := (pairOf pj.1).2
      let c := thirdOf a b
      ∀ i : Fin 6, (if i = pj.2 then c else a) ≠ mL i ∧ (if i = pj.2 then c else b) ≠ mR i)).card =
      ∑ p : Fin 6, (hit p).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    congr 1; ext p; rw [Finset.card_filter]
  rw [htot]
  obtain ⟨p12, hp12⟩ := exists_pairOf c1 c2 h12
  obtain ⟨p13, hp13⟩ := exists_pairOf c1 c3 hc3.1.symm
  obtain ⟨p32, hp32⟩ := exists_pairOf c3 c2 hc3.2
  obtain ⟨p23, hp23⟩ := exists_pairOf c2 c3 hc3.2.symm
  obtain ⟨p31, hp31⟩ := exists_pairOf c3 c1 hc3.1
  obtain ⟨p21, hp21⟩ := exists_pairOf c2 c1 h12.symm
  have hpair_inj : Function.Injective pairOf := by
    intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all [pairOf]
  have h6eq : (Finset.univ : Finset (Fin 6)) = {p12, p13, p32, p23, p31, p21} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hmem : pairOf p = (c1, c2) ∨ pairOf p = (c1, c3) ∨ pairOf p = (c3, c2) ∨
        pairOf p = (c2, c3) ∨ pairOf p = (c3, c1) ∨ pairOf p = (c2, c1) :=
      pairOf_cases c1 c2 h12 p
    rcases hmem with h | h | h | h | h | h
    · exact Or.inl (hpair_inj (h.trans hp12.symm))
    · exact Or.inr (Or.inl (hpair_inj (h.trans hp13.symm)))
    · exact Or.inr (Or.inr (Or.inl (hpair_inj (h.trans hp32.symm))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hpair_inj (h.trans hp23.symm)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpair_inj (h.trans hp31.symm))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hpair_inj (h.trans hp21.symm))))))
  have hsum_le : (∑ p : Fin 6, (hit p).card) ≤
      (hit p12).card + (hit p13).card + (hit p32).card +
      (hit p23).card + (hit p31).card + (hit p21).card := by
    rw [h6eq]
    have hstep : ∀ (a : Fin 6) (s : Finset (Fin 6)),
        (insert a s).sum (fun p => (hit p).card) ≤ (hit a).card + s.sum (fun p => (hit p).card) := by
      intro a s
      by_cases ha : a ∈ s
      · rw [Finset.insert_eq_of_mem ha]; omega
      · rw [Finset.sum_insert ha]
    have s1 := hstep p12 {p13, p32, p23, p31, p21}
    have s2 := hstep p13 {p32, p23, p31, p21}
    have s3 := hstep p32 {p23, p31, p21}
    have s4 := hstep p23 {p31, p21}
    have s5 := hstep p31 {p21}
    simp only [Finset.sum_singleton] at s5
    omega
  have ht13 : thirdOf c1 c3 = c2 := thirdOf_left c1 c2 h12
  have ht32 : thirdOf c3 c2 = c1 := thirdOf_right c1 c2 h12
  have ht23 : thirdOf c2 c3 = c1 := by dsimp [c3]; rw [← thirdOf_symm c1 c2 h12]; exact thirdOf_left c2 c1 h12.symm
  have ht31 : thirdOf c3 c1 = c2 := by dsimp [c3]; rw [← thirdOf_symm c1 c2 h12]; exact thirdOf_right c2 c1 h12.symm
  have ht21 : thirdOf c2 c1 = c3 := thirdOf_symm c1 c2 h12
  have h12_bound : (hit p12).card + A3.card ≤ 6 ∧ (hit p12).card + B3.card ≤ 6 := by
    have hdisjA : Disjoint (hit p12) A3 := by
      rw [Finset.disjoint_left]; intro j hj hA
      simp only [hit, hp12, A3, Finset.mem_filter, Finset.mem_univ, true_and] at hj hA
      have := (hj j).1; simp only [↓reduceIte] at this; exact this hA.symm
    have hdisjB : Disjoint (hit p12) B3 := by
      rw [Finset.disjoint_left]; intro j hj hB
      simp only [hit, hp12, B3, Finset.mem_filter, Finset.mem_univ, true_and] at hj hB
      have := (hj j).2; simp only [↓reduceIte] at this; exact this hB.symm
    constructor
    · rw [← Finset.card_union_of_disjoint hdisjA]
      exact le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
    · rw [← Finset.card_union_of_disjoint hdisjB]
      exact le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
  have h13_sub : hit p13 ⊆ A3 := by
    intro j hj
    simp only [hit, hp13, ht13, A3, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have := (hj j).1; simp only [↓reduceIte] at this
    rcases hL_cases j with h2 | h3
    · exact absurd h2.symm this
    · exact h3
  have h13_B : ∀ j ∈ hit p13, B3 ⊆ {j} := by
    intro j hj i hi
    simp only [hit, hp13, ht13, B3, Finset.mem_filter, Finset.mem_univ, true_and] at hj hi
    simp only [Finset.mem_singleton]
    by_contra hij
    have := (hj i).2; simp only [hij, ↓reduceIte] at this; exact this hi.symm
  have h13_bound : (hit p13).card ≤ A3.card ∧
      (1 ≤ B3.card → (hit p13).card ≤ 1) ∧ (2 ≤ B3.card → (hit p13).card = 0) := by
    refine ⟨Finset.card_le_card h13_sub, ?_, ?_⟩
    · intro hB1
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < B3.card by omega)
      have hsub : hit p13 ⊆ {b} := fun j hj => Finset.mem_singleton.mpr (Finset.mem_singleton.mp (h13_B j hj hb)).symm
      exact le_trans (Finset.card_le_card hsub) (by simp)
    · intro hB2
      by_contra hne
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      have := Finset.card_le_card (h13_B j hj)
      simp at this; omega
  have h32_sub : hit p32 ⊆ B3 := by
    intro j hj
    simp only [hit, hp32, ht32, B3, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have := (hj j).2; simp only [↓reduceIte] at this
    rcases hR_cases j with h1 | h3
    · exact absurd h1.symm this
    · exact h3
  have h32_A : ∀ j ∈ hit p32, A3 ⊆ {j} := by
    intro j hj i hi
    simp only [hit, hp32, ht32, A3, Finset.mem_filter, Finset.mem_univ, true_and] at hj hi
    simp only [Finset.mem_singleton]
    by_contra hij
    have := (hj i).1; simp only [hij, ↓reduceIte] at this; exact this hi.symm
  have h32_bound : (hit p32).card ≤ B3.card ∧
      (1 ≤ A3.card → (hit p32).card ≤ 1) ∧ (2 ≤ A3.card → (hit p32).card = 0) := by
    refine ⟨Finset.card_le_card h32_sub, ?_, ?_⟩
    · intro hA1
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < A3.card by omega)
      have hsub : hit p32 ⊆ {a} := fun j hj => Finset.mem_singleton.mpr (Finset.mem_singleton.mp (h32_A j hj ha)).symm
      exact le_trans (Finset.card_le_card hsub) (by simp)
    · intro hA2
      by_contra hne
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      have := Finset.card_le_card (h32_A j hj)
      simp at this; omega
  have h23_bound : (hit p23).card ≤ 1 ∧ ((hit p23).card = 1 → 5 ≤ A3.card ∧ B3.card = 1) := by
    have hspec : ∀ j ∈ hit p23, j ∈ B3 ∧ B3 ⊆ {j} ∧ Finset.univ.erase j ⊆ A3 := by
      intro j hj
      simp only [hit, hp23, ht23, A3, B3, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine ⟨?_, ?_, ?_⟩
      · have := (hj j).2; simp only [↓reduceIte] at this
        rcases hR_cases j with h1 | h3
        · exact absurd h1.symm this
        · exact h3
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_singleton]; by_contra hij
        have := (hj i).2; simp only [hij, ↓reduceIte] at this; exact this hi.symm
      · intro i hi; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := (hj i).1; simp only [hi, ↓reduceIte] at this
        rcases hL_cases i with h2 | h3
        · exact absurd h2.symm this
        · exact h3
    have hle1 : (hit p23).card ≤ 1 := by
      by_contra hgt
      obtain ⟨j1, hj1, j2, hj2, hne⟩ := Finset.one_lt_card.mp (show 1 < (hit p23).card by omega)
      have := Finset.mem_singleton.mp ((hspec j1 hj1).2.1 (hspec j2 hj2).1)
      exact hne this.symm
    refine ⟨hle1, fun heq => ?_⟩
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (hit p23).card by omega)
    obtain ⟨hjB, hBsub, hAsub⟩ := hspec j hj
    have hB1 : B3.card = 1 := le_antisymm (le_trans (Finset.card_le_card hBsub) (by simp))
      (Finset.card_pos.mpr ⟨j, hjB⟩)
    have hA5 : 5 ≤ A3.card := by
      have := Finset.card_le_card hAsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ j)] at this
      simp at this; exact this
    exact ⟨hA5, hB1⟩
  have h31_bound : (hit p31).card ≤ 1 ∧ ((hit p31).card = 1 → 5 ≤ B3.card ∧ A3.card = 1) := by
    have hspec : ∀ j ∈ hit p31, j ∈ A3 ∧ A3 ⊆ {j} ∧ Finset.univ.erase j ⊆ B3 := by
      intro j hj
      simp only [hit, hp31, ht31, A3, B3, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine ⟨?_, ?_, ?_⟩
      · have := (hj j).1; simp only [↓reduceIte] at this
        rcases hL_cases j with h2 | h3
        · exact absurd h2.symm this
        · exact h3
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_singleton]; by_contra hij
        have := (hj i).1; simp only [hij, ↓reduceIte] at this; exact this hi.symm
      · intro i hi; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := (hj i).2; simp only [hi, ↓reduceIte] at this
        rcases hR_cases i with h1 | h3
        · exact absurd h1.symm this
        · exact h3
    have hle1 : (hit p31).card ≤ 1 := by
      by_contra hgt
      obtain ⟨j1, hj1, j2, hj2, hne⟩ := Finset.one_lt_card.mp (show 1 < (hit p31).card by omega)
      have := Finset.mem_singleton.mp ((hspec j1 hj1).2.1 (hspec j2 hj2).1)
      exact hne this.symm
    refine ⟨hle1, fun heq => ?_⟩
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (hit p31).card by omega)
    obtain ⟨hjA, hAsub, hBsub⟩ := hspec j hj
    have hA1 : A3.card = 1 := le_antisymm (le_trans (Finset.card_le_card hAsub) (by simp))
      (Finset.card_pos.mpr ⟨j, hjA⟩)
    have hB5 : 5 ≤ B3.card := by
      have := Finset.card_le_card hBsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ j)] at this
      simp at this; exact this
    exact ⟨hB5, hA1⟩
  have h21_bound : (hit p21).card ≤ 1 ∧ ((hit p21).card = 1 → A3.card = 5 ∧ B3.card = 5) := by
    have hspec : ∀ j ∈ hit p21, j ∉ A3 ∧ j ∉ B3 ∧ Finset.univ.erase j ⊆ A3 ∧ Finset.univ.erase j ⊆ B3 := by
      intro j hj
      simp only [hit, hp21, ht21, A3, B3, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · have := (hj j).1; simp only [↓reduceIte] at this; exact fun h => this h.symm
      · have := (hj j).2; simp only [↓reduceIte] at this; exact fun h => this h.symm
      · intro i hi; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := (hj i).1; simp only [hi, ↓reduceIte] at this
        rcases hL_cases i with h2 | h3
        · exact absurd h2.symm this
        · exact h3
      · intro i hi; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := (hj i).2; simp only [hi, ↓reduceIte] at this
        rcases hR_cases i with h1 | h3
        · exact absurd h1.symm this
        · exact h3
    have hle1 : (hit p21).card ≤ 1 := by
      by_contra hgt
      obtain ⟨j1, hj1, j2, hj2, hne⟩ := Finset.one_lt_card.mp (show 1 < (hit p21).card by omega)
      have := (hspec j1 hj1).2.2.1 (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j2⟩)
      exact (hspec j2 hj2).1 this
    refine ⟨hle1, fun heq => ?_⟩
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (hit p21).card by omega)
    obtain ⟨hjA, hjB, hAsub, hBsub⟩ := hspec j hj
    have hAeq : A3 = Finset.univ.erase j := Finset.Subset.antisymm
      (fun i hi => Finset.mem_erase.mpr ⟨fun h => hjA (h ▸ hi), Finset.mem_univ i⟩) hAsub
    have hBeq : B3 = Finset.univ.erase j := Finset.Subset.antisymm
      (fun i hi => Finset.mem_erase.mpr ⟨fun h => hjB (h ▸ hi), Finset.mem_univ i⟩) hBsub
    rw [hAeq, hBeq, Finset.card_erase_of_mem (Finset.mem_univ j)]
    simp
  omega

lemma box_hit_le_seven (mL mR : Fin 6 → Fin 3) :
    (Finset.univ.filter (fun pj : Fin 6 × Fin 6 =>
      let a := (pairOf pj.1).1
      let b := (pairOf pj.1).2
      let c := thirdOf a b
      ∀ i : Fin 6, (if i = pj.2 then c else a) ≠ mL i ∧ (if i = pj.2 then c else b) ≠ mR i)).card ≤ 7 := by
  classical
  let hit : Fin 6 → Finset (Fin 6) := fun p =>
    Finset.univ.filter (fun j : Fin 6 =>
      let a := (pairOf p).1
      let b := (pairOf p).2
      let c := thirdOf a b
      ∀ i : Fin 6, (if i = j then c else a) ≠ mL i ∧ (if i = j then c else b) ≠ mR i)
  have htot : (Finset.univ.filter (fun pj : Fin 6 × Fin 6 =>
      let a := (pairOf pj.1).1
      let b := (pairOf pj.1).2
      let c := thirdOf a b
      ∀ i : Fin 6, (if i = pj.2 then c else a) ≠ mL i ∧ (if i = pj.2 then c else b) ≠ mR i)).card =
      ∑ p : Fin 6, (hit p).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    congr 1; ext p; rw [Finset.card_filter]
  by_cases hall : ∀ p : Fin 6, (hit p).card ≤ 1
  · rw [htot]
    calc (∑ p : Fin 6, (hit p).card) ≤ ∑ _p : Fin 6, 1 := Finset.sum_le_sum (fun p _ => hall p)
      _ = 6 := by simp
      _ ≤ 7 := by omega
  · push Not at hall
    obtain ⟨p, hp⟩ := hall
    obtain ⟨j1, hj1, j2, hj2, hne⟩ := Finset.one_lt_card.mp hp
    simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    have hL : ∀ i : Fin 6, mL i ≠ (pairOf p).1 := by
      intro i
      by_cases hi : i = j1
      · have := (hj2 i).1; simp only [show i ≠ j2 from hi ▸ hne, ↓reduceIte] at this; exact this.symm
      · have := (hj1 i).1; simp only [hi, ↓reduceIte] at this; exact this.symm
    have hR : ∀ i : Fin 6, mR i ≠ (pairOf p).2 := by
      intro i
      by_cases hi : i = j1
      · have := (hj2 i).2; simp only [show i ≠ j2 from hi ▸ hne, ↓reduceIte] at this; exact this.symm
      · have := (hj1 i).2; simp only [hi, ↓reduceIte] at this; exact this.symm
    exact box_hit_le_seven_aux (pairOf p).1 (pairOf p).2 (pairOf_ne p) mL mR hL hR

end PEqualNP.Outside.L_lib_2904_aux

theorem PEqualNP.Outside.L_lib_2904 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (l r d : Nat) (E : Fin l → Fin r → Prop),
  3*d < l → 3*d < r →
  (∀ u, (Finset.univ.filter (fun v => ¬ E u v)).card ≤ d) →
  (∀ v, (Finset.univ.filter (fun u => ¬ E u v)).card ≤ d) →
  let X := Fin l ⊕ Fin r
  let covers := fun k : Nat =>
    ∃ miss : Fin k → X → Fin 3, ∀ x : X → Fin 3,
      (∀ u v, E u v → x (.inl u) ≠ x (.inr v)) →
      ∃ i, ∀ t, x t ≠ miss i t
  covers 6 ∧
    ((∃ (a : Fin 6 → Fin l) (b : Fin 6 → Fin r),
        Function.Injective a ∧ Function.Injective b ∧ ∀ j, ¬ E (a j) (b j)) →
      ∀ k, covers k → 6 ≤ k)) := by
  classical
  intro l r d E hl hr hdu hdv X covers
  constructor
  · let miss : Fin 6 → X → Fin 3 := fun i t =>
      t.elim (fun _ => (PEqualNP.Outside.L_lib_2904_aux.pairOf i).1)
             (fun _ => (PEqualNP.Outside.L_lib_2904_aux.pairOf i).2)
    refine ⟨miss, fun x hprop => ?_⟩
    have hfreqL : ∃ cL : Fin 3, d < (Finset.univ.filter (fun u : Fin l => x (.inl u) = cL)).card := by
      by_contra hno
      push Not at hno
      have hsum : (∑ c : Fin 3, (Finset.univ.filter (fun u : Fin l => x (.inl u) = c)).card) = l := by
        rw [← Finset.card_biUnion]
        · have heq : (Finset.univ : Finset (Fin 3)).biUnion (fun c => Finset.univ.filter (fun u : Fin l => x (.inl u) = c)) = Finset.univ := by
            ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
            exact ⟨x (.inl u), rfl⟩
          rw [heq, Finset.card_univ, Fintype.card_fin]
        · intro c1 _ c2 _ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]; intro u h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact hne (h1.2.symm.trans h2.2)
      have hle : (∑ c : Fin 3, (Finset.univ.filter (fun u : Fin l => x (.inl u) = c)).card) ≤ ∑ _c : Fin 3, d :=
        Finset.sum_le_sum (fun c _ => hno c)
      have h3 : (∑ _c : Fin 3, d) = d + d + d := by
        have hu3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
        rw [hu3]; simp; omega
      omega
    have hfreqR : ∃ cR : Fin 3, d < (Finset.univ.filter (fun v : Fin r => x (.inr v) = cR)).card := by
      by_contra hno
      push Not at hno
      have hsum : (∑ c : Fin 3, (Finset.univ.filter (fun v : Fin r => x (.inr v) = c)).card) = r := by
        rw [← Finset.card_biUnion]
        · have heq : (Finset.univ : Finset (Fin 3)).biUnion (fun c => Finset.univ.filter (fun v : Fin r => x (.inr v) = c)) = Finset.univ := by
            ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
            exact ⟨x (.inr v), rfl⟩
          rw [heq, Finset.card_univ, Fintype.card_fin]
        · intro c1 _ c2 _ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]; intro v h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact hne (h1.2.symm.trans h2.2)
      have hle : (∑ c : Fin 3, (Finset.univ.filter (fun v : Fin r => x (.inr v) = c)).card) ≤ ∑ _c : Fin 3, d :=
        Finset.sum_le_sum (fun c _ => hno c)
      have h3 : (∑ _c : Fin 3, d) = d + d + d := by
        have hu3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
        rw [hu3]; simp; omega
      omega
    obtain ⟨cL, hcL⟩ := hfreqL
    obtain ⟨cR, hcR⟩ := hfreqR
    have hnoR : ∀ v : Fin r, x (.inr v) ≠ cL := by
      intro v hv
      have hsub : Finset.univ.filter (fun u : Fin l => x (.inl u) = cL) ⊆
          Finset.univ.filter (fun u : Fin l => ¬ E u v) := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        intro hE
        exact hprop u v hE (hu.trans hv.symm)
      have hle : (Finset.univ.filter (fun u : Fin l => x (.inl u) = cL)).card ≤ d :=
        le_trans (Finset.card_le_card hsub) (by convert hdv v)
      omega
    have hnoL : ∀ u : Fin l, x (.inl u) ≠ cR := by
      intro u hu
      have hsub : Finset.univ.filter (fun v : Fin r => x (.inr v) = cR) ⊆
          Finset.univ.filter (fun v : Fin r => ¬ E u v) := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        intro hE
        exact hprop u v hE (hu.trans hv.symm)
      have hle : (Finset.univ.filter (fun v : Fin r => x (.inr v) = cR)).card ≤ d :=
        le_trans (Finset.card_le_card hsub) (by convert hdu u)
      omega
    have hne : cR ≠ cL := by
      intro heq
      obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun v : Fin r => x (.inr v) = cR)).card)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv0
      exact hnoR v0 (hv0.trans heq)
    obtain ⟨i, hi⟩ := PEqualNP.Outside.L_lib_2904_aux.exists_pairOf cR cL hne
    refine ⟨i, fun t => ?_⟩
    cases t with
    | inl u => dsimp [miss]; rw [hi]; exact hnoL u
    | inr v => dsimp [miss]; rw [hi]; exact hnoR v
  · rintro ⟨a, b, ha_inj, hb_inj, hab_non⟩ k ⟨miss, hcov⟩
    let word : Fin 6 × Fin 6 → X → Fin 3 := fun pj t =>
      let c1 := (PEqualNP.Outside.L_lib_2904_aux.pairOf pj.1).1
      let c2 := (PEqualNP.Outside.L_lib_2904_aux.pairOf pj.1).2
      let c3 := PEqualNP.Outside.L_lib_2904_aux.thirdOf c1 c2
      match t with
      | .inl u => if u = a pj.2 then c3 else c1
      | .inr v => if v = b pj.2 then c3 else c2
    have hproper : ∀ pj : Fin 6 × Fin 6, ∀ u v, E u v → word pj (.inl u) ≠ word pj (.inr v) := by
      intro pj u v hE
      have h12 := PEqualNP.Outside.L_lib_2904_aux.pairOf_ne pj.1
      have hc3 := PEqualNP.Outside.L_lib_2904_aux.thirdOf_ne _ _ h12
      dsimp [word]
      split_ifs with hu hv
      · subst hu; subst hv; exact absurd hE (hab_non pj.2)
      · exact hc3.2
      · exact hc3.1.symm
      · exact h12
    have hcov_all : (Finset.univ : Finset (Fin 6 × Fin 6)) ⊆
        (Finset.univ : Finset (Fin k)).biUnion (fun i =>
          Finset.univ.filter (fun pj : Fin 6 × Fin 6 => ∀ t, word pj t ≠ miss i t)) := by
      intro pj _
      obtain ⟨i, hi⟩ := hcov (word pj) (hproper pj)
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ pj, hi⟩⟩
    have hbox_le : ∀ i : Fin k,
        (Finset.univ.filter (fun pj : Fin 6 × Fin 6 => ∀ t, word pj t ≠ miss i t)).card ≤ 7 := by
      intro i
      have hsub : Finset.univ.filter (fun pj : Fin 6 × Fin 6 => ∀ t, word pj t ≠ miss i t) ⊆
          Finset.univ.filter (fun pj : Fin 6 × Fin 6 =>
            let c1 := (PEqualNP.Outside.L_lib_2904_aux.pairOf pj.1).1
            let c2 := (PEqualNP.Outside.L_lib_2904_aux.pairOf pj.1).2
            let c3 := PEqualNP.Outside.L_lib_2904_aux.thirdOf c1 c2
            ∀ j : Fin 6, (if j = pj.2 then c3 else c1) ≠ miss i (.inl (a j)) ∧
              (if j = pj.2 then c3 else c2) ≠ miss i (.inr (b j))) := by
        intro pj hpj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpj ⊢
        intro j
        have h1 := hpj (.inl (a j))
        have h2 := hpj (.inr (b j))
        dsimp [word] at h1 h2
        simp only [ha_inj.eq_iff] at h1
        simp only [hb_inj.eq_iff] at h2
        exact ⟨h1, h2⟩
      exact le_trans (Finset.card_le_card hsub)
        (PEqualNP.Outside.L_lib_2904_aux.box_hit_le_seven (fun j => miss i (.inl (a j))) (fun j => miss i (.inr (b j))))
    have h36 : 36 ≤ 7 * k := by
      calc 36 = (Finset.univ : Finset (Fin 6 × Fin 6)).card := by simp
        _ ≤ ((Finset.univ : Finset (Fin k)).biUnion (fun i =>
              Finset.univ.filter (fun pj : Fin 6 × Fin 6 => ∀ t, word pj t ≠ miss i t))).card :=
            Finset.card_le_card hcov_all
        _ ≤ ∑ i : Fin k, (Finset.univ.filter (fun pj : Fin 6 × Fin 6 => ∀ t, word pj t ≠ miss i t)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin k, 7 := Finset.sum_le_sum (fun i _ => hbox_le i)
        _ = 7 * k := by simp [Nat.mul_comm]
    omega
