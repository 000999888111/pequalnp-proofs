import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Basic
import Mathlib.Tactic

namespace PEqualNP.Outside.L_meta_61319

/-- Walking the program backwards: the needed sets are monotonically determined by few free sets. -/
lemma leaves {X : Type*} (S : Set (Set X))
    (gs : List ((Set X) × (Set X) × Bool)) :
    ∀ N : Finset (Set X),
      (∀ t ∈ N, t ∈ gs.foldl
        (fun (A : Set (Set X)) (g : (Set X) × (Set X) × Bool) =>
          A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}) S) →
      ∃ M : Finset (Set X), (∀ t ∈ M, t ∈ S) ∧ M.card ≤ N.card + gs.length ∧
        ∀ p q : X, (∀ t ∈ M, p ∈ t → q ∈ t) → ∀ t ∈ N, p ∈ t → q ∈ t := by
  classical
  induction gs using List.reverseRecOn with
  | nil =>
    intro N hN
    exact ⟨N, fun t ht => hN t ht, by simp, fun p q h => h⟩
  | append_singleton l g ih =>
    intro N hN
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at hN
    simp only [List.length_append, List.length_singleton]
    by_cases hall : ∀ t ∈ N, t ∈ l.foldl
        (fun (A : Set (Set X)) (g : (Set X) × (Set X) × Bool) =>
          A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}) S
    · obtain ⟨M, h1, h2, h3⟩ := ih N hall
      exact ⟨M, h1, by omega, h3⟩
    · push Not at hall
      obtain ⟨z, hzN, hzA⟩ := hall
      rcases hN z hzN with h | ⟨hg1, hg2, hz⟩
      · exact absurd h hzA
      have hN' : ∀ t ∈ insert g.1 (insert g.2.1 (N.erase z)), t ∈ l.foldl
          (fun (A : Set (Set X)) (g : (Set X) × (Set X) × Bool) =>
            A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}) S := by
        intro t ht
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_erase] at ht
        rcases ht with rfl | rfl | ⟨hne, htN⟩
        · exact hg1
        · exact hg2
        · rcases hN t htN with h | ⟨_, _, h⟩
          · exact h
          · exact absurd (h.trans hz.symm) hne
      obtain ⟨M, h1, h2, h3⟩ := ih _ hN'
      have hcard : (insert g.1 (insert g.2.1 (N.erase z))).card ≤ N.card + 1 := by
        have a := Finset.card_insert_le g.1 (insert g.2.1 (N.erase z))
        have b := Finset.card_insert_le g.2.1 (N.erase z)
        have c := Finset.card_erase_add_one hzN
        omega
      refine ⟨M, h1, by omega, ?_⟩
      intro p q hpq t ht hp
      by_cases htz : t = z
      · subst htz
        have m1 : p ∈ g.1 → q ∈ g.1 := h3 p q hpq g.1 (Finset.mem_insert_self _ _)
        have m2 : p ∈ g.2.1 → q ∈ g.2.1 :=
          h3 p q hpq g.2.1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        rw [hz] at hp ⊢
        split at hp
        · rename_i hb
          rw [if_pos hb]
          exact ⟨m1 hp.1, m2 hp.2⟩
        · rename_i hb
          rw [if_neg hb]
          exact hp.imp m1 m2
      · exact h3 p q hpq t (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨htz, ht⟩))) hp

/-- Four pairwise incomparable signatures need at least four coordinates. -/
lemma four {β : Type*} [DecidableEq β] (K : Finset β) (v : Fin 4 → Finset K)
    (h : ∀ a b : Fin 4, a ≠ b → ¬ v a ⊆ v b) : 4 ≤ K.card := by
  have inj : Function.Injective v := by
    intro a b hab
    by_contra hne
    exact h a b hne (by rw [hab])
  have anti : IsAntichain (· ⊆ ·) ((Finset.univ.image v : Finset (Finset K)) : Set (Finset K)) := by
    intro x hx y hy hxy hsub
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact h a b (fun e => hxy (by rw [e])) hsub
  have s := anti.sperner
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin,
    Fintype.card_coe] at s
  by_contra hlt
  have : K.card = 0 ∨ K.card = 1 ∨ K.card = 2 ∨ K.card = 3 := by omega
  rcases this with e | e | e | e <;> rw [e] at s <;> revert s <;> decide

abbrev bit (i j : Fin 5) : Prop := Nat.testBit 28977345 (5 * i.val + j.val) = true

lemma rowsep : ∀ a b : Fin 4, a ≠ b →
    ∃ j : Fin 5, bit (![0, 1, 2, 3] a) j ∧ ¬ bit (![0, 1, 2, 3] b) j := by
  decide +kernel

lemma colsep : ∀ a b : Fin 4, a ≠ b →
    ∃ i : Fin 5, bit i (![0, 2, 3, 4] a) ∧ ¬ bit i (![0, 2, 3, 4] b) := by
  decide +kernel

end PEqualNP.Outside.L_meta_61319

theorem PEqualNP.Outside.L_meta_61319 : ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 28977345 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  classical
  rintro ⟨gs, hlen, hT⟩
  obtain ⟨M, hfree, hcard, hmono⟩ := PEqualNP.Outside.L_meta_61319.leaves _ gs
    {{p : Fin 5 × Fin 5 | Nat.testBit 28977345 (5 * p.1.val + p.2.val) = true}}
    (fun t ht => by
      rw [Finset.mem_singleton] at ht
      rw [ht]
      exact hT)
  have key : ∀ p q : Fin 5 × Fin 5, (∀ t ∈ M, p ∈ t → q ∈ t) →
      PEqualNP.Outside.L_meta_61319.bit p.1 p.2 → PEqualNP.Outside.L_meta_61319.bit q.1 q.2 :=
    fun p q h hp => hmono p q h _ (Finset.mem_singleton_self _) hp
  rw [Finset.card_singleton] at hcard
  let P : Set (Fin 5 × Fin 5) → Prop := fun t => ∃ a : Set (Fin 5), t = {p | p.1 ∈ a}
  have hsplit := Finset.card_filter_add_card_filter_not (s := M) P
  have hR : 4 ≤ (M.filter P).card := by
    refine PEqualNP.Outside.L_meta_61319.four _
      (fun a => Finset.univ.filter (fun t => ((![0, 1, 2, 3] a : Fin 5), (0 : Fin 5)) ∈ t.1)) ?_
    intro a b hab hsub
    obtain ⟨j, h1, h2⟩ := PEqualNP.Outside.L_meta_61319.rowsep a b hab
    refine h2 (key (![0, 1, 2, 3] a, j) (![0, 1, 2, 3] b, j) ?_ h1)
    intro t ht hp
    by_cases hP : P t
    · have htR : t ∈ M.filter P := Finset.mem_filter.mpr ⟨ht, hP⟩
      obtain ⟨s, hs⟩ := hP
      have m : (⟨t, htR⟩ : M.filter P) ∈ Finset.univ.filter
          (fun t : M.filter P => ((![0, 1, 2, 3] a : Fin 5), (0 : Fin 5)) ∈ t.1) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        show (_, _) ∈ t
        rw [hs] at hp ⊢
        exact hp
      have m' := (Finset.mem_filter.mp (hsub m)).2
      change (_, _) ∈ t at m'
      rw [hs] at m' ⊢
      exact m'
    · rcases hfree t ht with h | ⟨s, hs⟩
      · exact absurd h hP
      · rw [hs] at hp ⊢
        exact hp
  have hC : 4 ≤ (M.filter (fun t => ¬ P t)).card := by
    refine PEqualNP.Outside.L_meta_61319.four _
      (fun a => Finset.univ.filter (fun t => ((0 : Fin 5), (![0, 2, 3, 4] a : Fin 5)) ∈ t.1)) ?_
    intro a b hab hsub
    obtain ⟨i, h1, h2⟩ := PEqualNP.Outside.L_meta_61319.colsep a b hab
    refine h2 (key (i, ![0, 2, 3, 4] a) (i, ![0, 2, 3, 4] b) ?_ h1)
    intro t ht hp
    by_cases hP : P t
    · obtain ⟨s, hs⟩ := hP
      rw [hs] at hp ⊢
      exact hp
    · have htC : t ∈ M.filter (fun t => ¬ P t) := Finset.mem_filter.mpr ⟨ht, hP⟩
      rcases hfree t ht with h | ⟨s, hs⟩
      · exact absurd h hP
      have m : (⟨t, htC⟩ : M.filter (fun t => ¬ P t)) ∈ Finset.univ.filter
          (fun t : M.filter (fun t => ¬ P t) => ((0 : Fin 5), (![0, 2, 3, 4] a : Fin 5)) ∈ t.1) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        show (_, _) ∈ t
        rw [hs] at hp ⊢
        exact hp
      have m' := (Finset.mem_filter.mp (hsub m)).2
      change (_, _) ∈ t at m'
      rw [hs] at m' ⊢
      exact m'
  omega
