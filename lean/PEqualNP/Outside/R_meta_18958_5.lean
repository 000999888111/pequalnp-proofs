import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import PEqualNP.Defs

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem PEqualNP.Outside.R_meta_18958_5
  (hBoth :
    have x1 : Set (Set (Fin (26 : ℕ) → Bool)) := {∅, Set.univ} ∪ Set.range fun (x1 : Fin (26 : ℕ)) => {x2 : Fin (26 : ℕ) → Bool | x2 x1 = Bool.true}; have x2 : Set (Fin (26 : ℕ) → Bool) := {x2 : Fin (26 : ℕ) → Bool | ∃ (x3 : Fin (13 : ℕ)) (x4 : Fin (13 : ℕ)), (↑x3 + ↑x4) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)] ∧ x2 (Fin.castAdd (13 : ℕ) x3) = Bool.true ∧ x2 (Fin.natAdd (13 : ℕ) x4) = Bool.true}; ∀ (x3 : List (Set (Fin (26 : ℕ) → Bool))), x3.length ≤ (62 : ℕ) → x3.Nodup → (∀ x6 ∈ x3, x6 ∉ x1) → x2 ∉ x3 → (∀ (x8 : ℕ) (x9 : Set (Fin (26 : ℕ) → Bool)), x3[x8]? = Option.some x9 → ∃ (x11 : Set (Fin (26 : ℕ) → Bool)), (x11 ∈ x1 ∨ x11 ∈ List.take x8 x3) ∧ ∃ (x12 : Set (Fin (26 : ℕ) → Bool)), (x12 ∈ x1 ∨ x12 ∈ List.take x8 x3) ∧ (x9 = x11 ∩ x12 ∨ x9 = x11 ∪ x12)) → ∀ x9 ∈ x3, ∀ x11 ∈ x3, x9 ≠ x11 → x2 ⊆ x9 → x9 ≠ x2 → x2 ⊆ x11 → x11 ≠ x2 → (∀ i : Fin 26, ¬ ∀ (u v : Fin 26 → Bool), (∀ j ≠ i, u j = v j) → (u ∈ x9 ↔ v ∈ x9)) → (∀ i : Fin 26, ¬ ∀ (u v : Fin 26 → Bool), (∀ j ≠ i, u j = v j) → (u ∈ x11 ↔ v ∈ x11)) → x9 ∩ x11 ≠ x2)
  (hOne :
    have x1 : Set (Set (Fin (26 : ℕ) → Bool)) := {∅, Set.univ} ∪ Set.range fun (x1 : Fin (26 : ℕ)) => {x2 : Fin (26 : ℕ) → Bool | x2 x1 = Bool.true}; have x2 : Set (Fin (26 : ℕ) → Bool) := {x2 : Fin (26 : ℕ) → Bool | ∃ (x3 : Fin (13 : ℕ)) (x4 : Fin (13 : ℕ)), (↑x3 + ↑x4) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)] ∧ x2 (Fin.castAdd (13 : ℕ) x3) = Bool.true ∧ x2 (Fin.natAdd (13 : ℕ) x4) = Bool.true}; ∀ (x3 : List (Set (Fin (26 : ℕ) → Bool))), x3.length ≤ (62 : ℕ) → x3.Nodup → (∀ x6 ∈ x3, x6 ∉ x1) → x2 ∉ x3 → (∀ (x8 : ℕ) (x9 : Set (Fin (26 : ℕ) → Bool)), x3[x8]? = Option.some x9 → ∃ (x11 : Set (Fin (26 : ℕ) → Bool)), (x11 ∈ x1 ∨ x11 ∈ List.take x8 x3) ∧ ∃ (x12 : Set (Fin (26 : ℕ) → Bool)), (x12 ∈ x1 ∨ x12 ∈ List.take x8 x3) ∧ (x9 = x11 ∩ x12 ∨ x9 = x11 ∪ x12)) → ∀ x9 ∈ x3, ∀ x11 ∈ x3, x9 ≠ x11 → x2 ⊆ x9 → x9 ≠ x2 → x2 ⊆ x11 → x11 ≠ x2 → (∀ i : Fin 26, ¬ ∀ (u v : Fin 26 → Bool), (∀ j ≠ i, u j = v j) → (u ∈ x9 ↔ v ∈ x9)) → (∃ i : Fin 26, ∀ (u v : Fin 26 → Bool), (∀ j ≠ i, u j = v j) → (u ∈ x11 ↔ v ∈ x11)) → x9 ∩ x11 ≠ x2) :
    (have x1 : Set (Set (Fin (26 : ℕ) → Bool)) := {∅, Set.univ} ∪ Set.range fun (x1 : Fin (26 : ℕ)) => {x2 : Fin (26 : ℕ) → Bool | x2 x1 = Bool.true}; have x2 : Set (Fin (26 : ℕ) → Bool) := {x2 : Fin (26 : ℕ) → Bool | ∃ (x3 : Fin (13 : ℕ)) (x4 : Fin (13 : ℕ)), (↑x3 + ↑x4) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)] ∧ x2 (Fin.castAdd (13 : ℕ) x3) = Bool.true ∧ x2 (Fin.natAdd (13 : ℕ) x4) = Bool.true}; ∀ (x3 : List (Set (Fin (26 : ℕ) → Bool))), x3.length ≤ (62 : ℕ) → x3.Nodup → (∀ x6 ∈ x3, x6 ∉ x1) → x2 ∉ x3 → (∀ (x8 : ℕ) (x9 : Set (Fin (26 : ℕ) → Bool)), x3[x8]? = Option.some x9 → ∃ (x11 : Set (Fin (26 : ℕ) → Bool)), (x11 ∈ x1 ∨ x11 ∈ List.take x8 x3) ∧ ∃ (x12 : Set (Fin (26 : ℕ) → Bool)), (x12 ∈ x1 ∨ x12 ∈ List.take x8 x3) ∧ (x9 = x11 ∩ x12 ∨ x9 = x11 ∪ x12)) → ∀ x9 ∈ x3, ∀ x11 ∈ x3, x9 ≠ x11 → x2 ⊆ x9 → x9 ≠ x2 → x2 ⊆ x11 → x11 ≠ x2 → x9 ∩ x11 ≠ x2) := by
  let adjacent (point line : Fin 13) : Bool :=
    decide ((point.val + line.val) % 13 ∈ ([0, 1, 3, 9] : List ℕ))

  let neighbors (point : Fin 13) : Finset (Fin 13) :=
    Finset.univ.filter (fun line => adjacent point line = true)

  have row_degree : ∀ point : Fin 13, (neighbors point).card = 4 := by
    decide +kernel

  have common_neighbor_count : ∀ p q : Fin 13, p ≠ q →
      (neighbors p ∩ neighbors q).card = 1 := by
    decide +kernel

  have adjacent_swap (p q : Fin 13) : adjacent p q = adjacent q p := by
    simp only [adjacent, Nat.add_comm]

  let Ignores {V : Type} (A : Set (V → Bool)) (i : V) : Prop :=
    ∀ u v, (∀ j ≠ i, u j = v j) → (u ∈ A ↔ v ∈ A)

  let Witness {V : Type} (F : Set (V → Bool)) (i j : V) : Prop :=
    ∃ b u v, b ∉ F ∧ u ∈ F ∧ v ∈ F ∧
      (∀ k ≠ i, u k = b k) ∧ (∀ k ≠ j, v k = b k)

  have conjunction_full_support {V : Type} {F A B : Set (V → Bool)}
      (h : A ∩ B = F) (hWitness : ∀ i j, Witness F i j) :
      (∀ i, ¬ Ignores A i) ∨ (∀ j, ¬ Ignores B j) := by
    by_cases ha : ∃ i, Ignores A i
    · obtain ⟨i, hi⟩ := ha
      right
      intro j hj
      obtain ⟨b, u, v, hb, hu, hv, hui, hvj⟩ := hWitness i j
      rw [← h] at hb hu hv
      exact hb ⟨(hi u b hui).mp hu.1, (hj v b hvj).mp hv.2⟩
    · exact Or.inl (fun i hi => ha ⟨i, hi⟩)

  let Vertex := Fin 13 ⊕ Fin 13

  let edgeSet : Set (Vertex → Bool) :=
    {f | ∃ p l : Fin 13, adjacent p l = true ∧ f (.inl p) = true ∧ f (.inr l) = true}

  let on (s : Finset Vertex) (v : Vertex) : Bool := decide (v ∈ s)

  have witness_of_insertions (s : Finset Vertex) (i j : Vertex)
      (h₀ : on s ∉ edgeSet) (h₁ : on (insert i s) ∈ edgeSet) (h₂ : on (insert j s) ∈ edgeSet) :
      Witness edgeSet i j := by
    refine ⟨on s, on (insert i s), on (insert j s), h₀, h₁, h₂, ?_, ?_⟩
    · intro k hk
      simp [on, hk]
    · intro k hk
      simp [on, hk]

  have shared_neighbor (p q : Fin 13) : ∃ l : Fin 13,
      adjacent p l = true ∧ adjacent q l = true := by
    by_cases heq : p = q
    · subst q
      obtain ⟨l, hl⟩ := Finset.card_pos.mp (show 0 < (neighbors p).card by rw [row_degree]; decide)
      have h : adjacent p l = true := (Finset.mem_filter.mp hl).2
      exact ⟨l, h, h⟩
    · obtain ⟨l, hl⟩ := Finset.card_pos.mp
        (show 0 < (neighbors p ∩ neighbors q).card by rw [common_neighbor_count p q heq]; decide)
      obtain ⟨hp, hq⟩ := Finset.mem_inter.mp hl
      exact ⟨l, (Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2⟩

  have independent_neighbors (p l : Fin 13) : ∃ a b : Fin 13,
      a ≠ l ∧ b ≠ p ∧ adjacent p a = true ∧ adjacent b l = true ∧ adjacent b a ≠ true := by
    have hline : ∃ a ∈ neighbors p, a ≠ l := by
      by_contra h
      have hs : neighbors p ⊆ {l} := by
        intro a ha
        by_contra hn
        exact h ⟨a, ha, fun hq => hn (by simp [hq])⟩
      have hc := Finset.card_le_card hs
      rw [row_degree, Finset.card_singleton] at hc
      omega
    obtain ⟨a, ha, hal⟩ := hline
    have hpoint : ∃ b ∈ neighbors l \ neighbors a, b ≠ p := by
      by_contra h
      have hs : neighbors l \ neighbors a ⊆ {p} := by
        intro b hb
        by_contra hn
        exact h ⟨b, hb, fun hq => hn (by simp [hq])⟩
      have hc := Finset.card_le_card hs
      have hd := Finset.card_sdiff_add_card_inter (neighbors l) (neighbors a)
      rw [Finset.card_singleton] at hc
      rw [row_degree, common_neighbor_count l a (Ne.symm hal)] at hd
      omega
    obtain ⟨b, hb, hbp⟩ := hpoint
    obtain ⟨hbl, hba⟩ := Finset.mem_sdiff.mp hb
    refine ⟨a, b, hal, hbp, (Finset.mem_filter.mp ha).2, ?_, ?_⟩
    · rw [adjacent_swap]
      exact (Finset.mem_filter.mp hbl).2
    · rw [adjacent_swap]
      intro ht
      exact hba (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)

  have left_right_witness (p l : Fin 13) : Witness edgeSet (.inl p) (.inr l) := by
    obtain ⟨a, b, _, _, hpa, hbl, hba⟩ := independent_neighbors p l
    apply witness_of_insertions {Sum.inl b, Sum.inr a}
    · rintro ⟨u, w, huw, hu, hw⟩
      simp only [on, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton] at hu hw
      rcases hu with hu | hu
      · rcases hw with hw | hw
        · cases hw
        · rw [Sum.inl.inj hu, Sum.inr.inj hw] at huw
          exact hba huw
      · cases hu
    · exact ⟨p, a, hpa, by simp [on], by simp [on]⟩
    · exact ⟨b, l, hbl, by simp [on], by simp [on]⟩

  have edgeSet_witness (i j : Vertex) : Witness edgeSet i j := by
    cases i with
    | inl p =>
      cases j with
      | inl q =>
        obtain ⟨l, hp, hq⟩ := shared_neighbor p q
        apply witness_of_insertions {Sum.inr l}
        · rintro ⟨u, _, _, hu, _⟩
          simp [on] at hu
        · exact ⟨p, l, hp, by simp [on], by simp [on]⟩
        · exact ⟨q, l, hq, by simp [on], by simp [on]⟩
      | inr l => exact left_right_witness p l
    | inr l =>
      cases j with
      | inl p =>
        obtain ⟨b, u, v, hb, hu, hv, hui, hvj⟩ := left_right_witness p l
        exact ⟨b, v, u, hb, hv, hu, hvj, hui⟩
      | inr m =>
        obtain ⟨p, hl, hm⟩ := shared_neighbor l m
        apply witness_of_insertions {Sum.inl p}
        · rintro ⟨_, w, _, _, hw⟩
          simp [on] at hw
        · exact ⟨p, l, adjacent_swap l p ▸ hl, by simp [on], by simp [on]⟩
        · exact ⟨p, m, adjacent_swap m p ▸ hm, by simp [on], by simp [on]⟩

  have edgeSet_conjunction_full_support {A B : Set (Vertex → Bool)} (h : A ∩ B = edgeSet) :
      (∀ i, ¬ Ignores A i) ∨ (∀ j, ¬ Ignores B j) :=
    conjunction_full_support h edgeSet_witness

  let postedTarget : Set (Fin 26 → Bool) :=
    {f | ∃ p l : Fin 13, (p.val + l.val) % 13 ∈ ([0, 1, 3, 9] : List ℕ) ∧
      f (Fin.castAdd 13 p) = true ∧ f (Fin.natAdd 13 l) = true}

  have postedTarget_witness (i j : Fin 26) : Witness postedTarget i j := by
    let e : Vertex ≃ Fin 26 := finSumFinEquiv
    let lift (f : Vertex → Bool) (k : Fin 26) := f (e.symm k)
    have hcast (p : Fin 13) : e.symm (Fin.castAdd 13 p) = Sum.inl p :=
      @finSumFinEquiv_symm_apply_castAdd 13 13 p
    have hnat (l : Fin 13) : e.symm (Fin.natAdd 13 l) = Sum.inr l :=
      @finSumFinEquiv_symm_apply_natAdd 13 13 l
    have hmem (f : Vertex → Bool) : lift f ∈ postedTarget ↔ f ∈ edgeSet := by
      simp only [lift, postedTarget, edgeSet, adjacent, Set.mem_ofPred_eq, decide_eq_true_eq, hcast, hnat]
    obtain ⟨b, u, v, hb, hu, hv, hui, hvj⟩ := edgeSet_witness (e.symm i) (e.symm j)
    refine ⟨lift b, lift u, lift v, fun h => hb ((hmem b).mp h), (hmem u).mpr hu,
      (hmem v).mpr hv, ?_, ?_⟩
    · intro k hk
      exact hui _ (fun h => hk (e.symm.injective h))
    · intro k hk
      exact hvj _ (fun h => hk (e.symm.injective h))

  have postedTarget_conjunction_full_support {A B : Set (Fin 26 → Bool)}
      (h : A ∩ B = postedTarget) : (∀ i, ¬ Ignores A i) ∨ (∀ j, ¬ Ignores B j) :=
    conjunction_full_support h postedTarget_witness

  intro x1 x2 x3 hlen hnodup hdisj htarget hsteps a ha b hb hab hsa hna hsb hnb heq
  have hbasis : a ∩ b = postedTarget := heq
  rcases postedTarget_conjunction_full_support hbasis with hfa | hfb
  · by_cases hmiss : ∃ i, Ignores b i
    · exact hOne x3 hlen hnodup hdisj htarget hsteps a ha b hb hab hsa hna hsb hnb hfa hmiss heq
    · exact hBoth x3 hlen hnodup hdisj htarget hsteps a ha b hb hab hsa hna hsb hnb hfa
        (fun i hi => hmiss ⟨i, hi⟩) heq
  · have hba : b ∩ a = x2 := (Set.inter_comm b a).trans heq
    by_cases hmiss : ∃ i, Ignores a i
    · exact hOne x3 hlen hnodup hdisj htarget hsteps b hb a ha (Ne.symm hab)
        hsb hnb hsa hna hfb hmiss hba
    · exact hBoth x3 hlen hnodup hdisj htarget hsteps b hb a ha (Ne.symm hab)
        hsb hnb hsa hna hfb (fun i hi => hmiss ⟨i, hi⟩) hba
