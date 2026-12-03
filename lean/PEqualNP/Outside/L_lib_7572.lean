import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Powerset

namespace PEqualNP.Outside.L_lib_7572

lemma rowSubsets : ∀ s : Finset (Fin 3),
    s = ∅ ∨ (∃ i : Fin 3, s = {i}) ∨ (∃ i : Fin 3, s = {i, i + 1}) ∨
      s = Finset.univ := by
  decide

lemma next_ne : ∀ i : Fin 3, i + 1 ≠ i := by decide

lemma cutsRows : ∀ i j : Fin 3, j ≠ i →
    decide (j = i + 2) ≠ decide (j + 1 = i + 2) := by
  decide

lemma cutsColors : ∀ m c1 c2 : Fin 3, c1 ≠ m → c2 ≠ m → c1 ≠ c2 →
    decide (c1 = m + 1) ≠ decide (c2 = m + 1) := by
  decide

end PEqualNP.Outside.L_lib_7572

open PEqualNP.Outside.L_lib_7572

theorem PEqualNP.Outside.L_lib_7572 :
    ∀ L : Fin 3 → Fin 3 → Bool,
      (∀ f : Fin 3 → Fin 3, (∀ i : Fin 3, L i (f i) = true) → ∃ i : Fin 3, f i = f (i + 1)) →
      ∃ g : Fin 3 → Fin 3 → Bool,
        ∀ (i : Fin 3) (c1 c2 : Fin 3),
          L i c1 = true → L (i + 1) c2 = true → c1 ≠ c2 → g i c1 ≠ g (i + 1) c2 := by
  intro L h
  suffices obstruction :
      (∃ i : Fin 3, ∀ c1 c2 : Fin 3,
        L i c1 = true → L (i + 1) c2 = true → c1 ≠ c2 → False) ∨
      (∃ m : Fin 3, ∀ i : Fin 3, L i m ≠ true) by
    rcases obstruction with ⟨i, hi⟩ | ⟨m, hm⟩
    · refine ⟨fun j _ => decide (j = i + 2), ?_⟩
      intro j c1 c2 h1 h2 hne
      apply cutsRows i j
      intro hj
      subst j
      exact hi c1 c2 h1 h2 hne
    · refine ⟨fun _ c => decide (c = m + 1), ?_⟩
      intro j c1 c2 h1 h2 hne
      refine cutsColors m c1 c2 ?_ ?_ hne
      · rintro rfl
        exact hm j h1
      · rintro rfl
        exact hm (j + 1) h2
  let t : Fin 3 → Finset (Fin 3) := fun i => Finset.univ.filter fun c => L i c = true
  have mem_t (i c : Fin 3) : c ∈ t i ↔ L i c = true := by simp [t]
  have deficient : ¬ ∀ s : Finset (Fin 3), s.card ≤ (s.biUnion t).card := by
    intro hHall
    obtain ⟨f, hf, hft⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
    obtain ⟨i, hi⟩ := h f (fun i => (mem_t i (f i)).mp (hft i))
    exact next_ne i ((hf hi).symm)
  obtain ⟨s, hs⟩ : ∃ s : Finset (Fin 3), (s.biUnion t).card < s.card := by
    simpa only [not_forall, not_le] using deficient
  rcases rowSubsets s with h0 | ⟨i, hi⟩ | ⟨i, hi⟩ | h3
  · subst s
    simp at hs
  · subst s
    left
    refine ⟨i, ?_⟩
    intro c1 _ h1 _ _
    have hpos : 0 < (({i} : Finset (Fin 3)).biUnion t).card :=
      Finset.card_pos.mpr ⟨c1, Finset.mem_biUnion.mpr ⟨i, by simp, (mem_t i c1).mpr h1⟩⟩
    rw [Finset.card_singleton] at hs
    omega
  · subst s
    left
    refine ⟨i, ?_⟩
    intro c1 c2 h1 h2 hne
    have hcard : ({i, i + 1} : Finset (Fin 3)).card = 2 :=
      Finset.card_pair_eq_two_iff.mpr (next_ne i).symm
    rw [hcard] at hs
    have hlarge : 1 < (({i, i + 1} : Finset (Fin 3)).biUnion t).card :=
      Finset.one_lt_card.mpr
        ⟨c1, Finset.mem_biUnion.mpr ⟨i, by simp, (mem_t i c1).mpr h1⟩,
         c2, Finset.mem_biUnion.mpr ⟨i + 1, by simp, (mem_t (i + 1) c2).mpr h2⟩, hne⟩
    omega
  · rw [h3] at hs
    obtain ⟨m, _, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hs
    exact Or.inr ⟨m, fun i hmi => hm (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, (mem_t i m).mpr hmi⟩)⟩
