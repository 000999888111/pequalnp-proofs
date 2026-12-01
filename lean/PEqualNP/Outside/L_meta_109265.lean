import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_109265

private def incidence (u v : Fin 13) : Prop :=
  (u.val + v.val) % 13 ∈ ([0, 1, 3, 9] : List ℕ)

private def incidenceFunction (z : Fin 26 → Bool) : Prop :=
  ∃ u v : Fin 13, incidence u v ∧ z (Fin.castAdd 13 u) = true ∧ z (Fin.natAdd 13 v) = true

private def permutations : List (List ℕ) :=
    [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 25, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24],
     [0, 3, 6, 9, 12, 2, 5, 8, 11, 1, 4, 7, 10, 13, 16, 19, 22, 25, 15, 18, 21, 24, 14, 17, 20, 23],
     [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
     [0, 1, 2, 9, 10, 6, 5, 11, 8, 3, 4, 7, 12, 13, 14, 15, 22, 23, 19, 18, 24, 21, 16, 17, 20, 25]]

private def relabel (k : Fin 4) (i : Fin 26) : Fin 26 :=
  Fin.ofNat 26 ((permutations.getD k.val []).getD i.val 0)

private def edge (a b : Fin 26) : Prop :=
  ((a.val < 13 ∧ 13 ≤ b.val) ∨ (b.val < 13 ∧ 13 ≤ a.val)) ∧
    (a.val + b.val) % 13 ∈ ([0, 1, 3, 9] : List ℕ)

private lemma relabelInjective (k : Fin 4) : Function.Injective (relabel k) := by
  have finite : ∀ k : Fin 4, ∀ a b : Fin 26, relabel k a = relabel k b → a = b := by
    decide +kernel
  exact finite k

private lemma relabelBijective (k : Fin 4) : Function.Bijective (relabel k) :=
  ⟨relabelInjective k, Finite.injective_iff_surjective.mp (relabelInjective k)⟩

private lemma preservesEdge :
    ∀ k a b, edge (relabel k a) (relabel k b) ↔ edge a b := by
  unfold edge
  decide +kernel

private lemma pointLineEdge :
    ∀ u v : Fin 13, edge (Fin.castAdd 13 u) (Fin.natAdd 13 v) ↔ incidence u v := by
  unfold edge incidence
  decide +kernel

private lemma orientEdge : ∀ a b : Fin 26, edge a b →
    let u := Fin.ofNat 13 a.val
    let v := Fin.ofNat 13 b.val
    (a = Fin.castAdd 13 u ∧ b = Fin.natAdd 13 v ∧ incidence u v) ∨
    (b = Fin.castAdd 13 v ∧ a = Fin.natAdd 13 u ∧ incidence v u) := by
  unfold edge incidence
  decide +kernel

private lemma incidenceAsEdge (z : Fin 26 → Bool) :
    incidenceFunction z ↔ ∃ a b : Fin 26, edge a b ∧ z a = true ∧ z b = true := by
  constructor
  · rintro ⟨u, v, h, hu, hv⟩
    exact ⟨_, _, (pointLineEdge u v).mpr h, hu, hv⟩
  · rintro ⟨a, b, h, ha, hb⟩
    rcases orientEdge a b h with ⟨h₁, h₂, hit⟩ | ⟨h₁, h₂, hit⟩
    · exact ⟨_, _, hit, h₁ ▸ ha, h₂ ▸ hb⟩
    · exact ⟨_, _, hit, h₁ ▸ hb, h₂ ▸ ha⟩

private lemma preservesFunction (k : Fin 4) (z : Fin 26 → Bool) :
    incidenceFunction (z ∘ relabel k) ↔ incidenceFunction z := by
  rw [incidenceAsEdge, incidenceAsEdge]
  constructor
  · rintro ⟨a, b, h, ha, hb⟩
    exact ⟨relabel k a, relabel k b, (preservesEdge k a b).mpr h, ha, hb⟩
  · rintro ⟨a, b, h, ha, hb⟩
    obtain ⟨a', rfl⟩ := (relabelBijective k).2 a
    obtain ⟨b', rfl⟩ := (relabelBijective k).2 b
    exact ⟨a', b', (preservesEdge k a' b').mp h, ha, hb⟩

-- The entry for a < b is at b * (b - 1) / 2 + a.
-- Each entry is a word taking its pair to a representative.
private def words : List (List (Fin 4)) :=
  [
    [], [1, 1, 0, 0, 3, 0, 1], [2, 0, 2], [1, 1], [0, 0, 1, 1, 0, 3, 0, 0], [2, 0, 0, 2], [0, 1], [0, 1, 0, 1],
    [0, 0, 1, 1, 0, 3, 0], [0, 0, 0, 0, 3], [0, 1, 0, 0, 3, 0, 0], [0, 1, 2, 0, 2], [1, 0, 1, 0, 0], [0, 0, 1, 1, 0, 3], [1, 1, 0, 1], [1, 1, 0, 0, 3, 0],
    [0, 1, 0, 0, 3, 0], [0, 0, 1, 0, 0], [1, 0, 1, 0], [0, 0, 3, 0, 0, 3], [1, 0, 1, 0, 0, 1], [0, 0, 2, 3, 0, 1, 2], [1, 1, 0, 0, 3], [0, 1, 0, 0, 3],
    [0, 0, 1, 0], [1, 0, 1], [0, 0, 3, 0, 3], [0, 1, 0, 0, 1, 1], [0, 0, 2, 3, 0, 2], [2, 0, 0, 2, 3, 0], [0, 0, 3, 0, 1], [0, 0, 0, 0, 0, 3],
    [0, 0, 1], [0, 1, 0, 0, 1], [0, 0, 1, 3, 0, 0], [1, 0, 0, 1, 1], [1], [0, 0, 2, 3, 0, 0, 2], [2, 0, 0, 2, 3], [0, 0, 2, 3, 0, 0, 1, 2],
    [0, 0, 3, 0, 0, 0], [2, 0, 1, 2], [0, 0, 1, 1, 0], [0, 0, 1, 3, 0], [0, 0, 0, 0, 0], [0, 1, 1], [1, 2, 0, 2], [0, 0, 1, 3, 0, 1, 0],
    [0, 0, 3, 1, 0], [0, 1, 0, 0, 3, 1, 0], [0, 0, 3, 0, 0], [1, 0, 0, 0], [0, 0, 1, 1], [0, 0, 1, 3], [0, 0, 0, 0], [0, 0, 3, 1, 0, 1, 0],
    [1, 1, 0, 0], [0, 1, 0, 0], [0, 0, 1, 3, 0, 1], [0, 0, 3, 1], [0, 1, 0, 0, 3, 1], [0, 0, 3, 0], [1, 0, 0], [1, 0, 0, 1],
    [0, 0, 1, 0, 3], [0, 0, 0], [0], [0, 0, 3, 1, 0, 1], [1, 1, 0], [0, 1, 0], [0, 1, 0, 0, 3, 0, 0, 0], [0, 0, 2, 3, 1, 0, 2],
    [0, 0, 3, 0, 0, 1], [0, 0, 3], [1, 0], [0, 1, 0, 3], [0, 0, 1, 0, 2, 3, 0, 2], [0, 0], [], [0, 0, 2, 3, 1, 0, 0, 1],
    [2], [0, 0, 2, 3, 1, 0, 0], [1, 0, 2, 3, 0], [1, 2], [1, 1, 2], [0, 2, 3, 0, 1], [0, 2, 3, 0], [0, 0, 2, 3, 0, 0, 2],
    [0, 0, 3, 1, 0], [0, 1, 2, 3, 0, 2], [0, 0, 3, 1, 0, 1], [0, 0, 2, 3, 0, 0, 1, 1], [2, 0], [0, 0, 3, 0, 1], [1, 0, 1, 3, 0, 1], [0, 1],
    [1, 1, 2, 0], [1, 1, 2, 0, 3], [0, 2, 3, 0, 0], [0, 0, 2, 3, 0, 2], [0, 0, 3, 1, 0, 0], [0, 1, 3], [0, 2, 3, 0, 0, 3], [0],
    [2], [], [0, 0, 3, 0, 1, 0], [0, 0, 1, 3, 0, 0, 1], [0, 1, 0], [1, 0, 1], [0, 2, 3, 1, 0, 2], [0, 2, 3, 0, 0, 0],
    [0, 0, 3], [1, 0, 3, 0, 1], [0, 1, 0, 3], [1, 0, 1, 3], [0, 0], [0, 0, 3, 1, 0, 1], [2, 0, 0, 3, 0, 1, 0], [2, 0],
    [0, 0, 2, 3, 0, 0, 1], [0, 0, 1, 2, 3, 0, 1], [0, 1, 0, 0], [1, 0, 1, 0], [0, 3, 1], [0, 0, 0, 0, 2, 3], [0, 0, 3, 0], [0, 0, 0, 3, 0, 2],
    [0, 1, 0, 3, 0], [1, 0, 1, 3, 0], [0, 0, 0], [0, 0, 3, 1, 0, 1, 0], [0], [1, 1, 2], [0, 0, 2, 3, 0, 0, 3], [2, 0, 0],
    [1, 0, 2, 3, 0, 2], [0, 1, 2], [1, 0, 1, 2], [0, 2, 3, 1], [0, 0, 0, 0, 2, 3, 0], [0, 0, 3, 0, 0], [0, 0, 0, 2, 3], [0, 3, 0, 3],
    [0, 0, 1, 3], [0, 1, 2], [0, 0, 2, 3, 1, 0, 1], [0, 0], [0, 0, 2, 3, 1, 0, 2], [0, 1, 2], [1, 1, 2, 0], [0, 0, 1, 1, 0, 3, 0, 2],
    [2, 0, 0, 0], [1], [0, 1, 0, 1], [0, 2, 3, 1, 0], [0, 0, 0, 0, 3], [0, 0, 3, 0, 0, 0], [0, 0, 0, 2, 3, 0], [0, 3, 0, 3, 0],
    [0, 0, 1, 3, 0], [0, 0, 1], [0, 0, 3, 0, 2, 3], [0, 0, 0], [0, 0, 3, 1], [1, 0, 3], [0, 0, 2, 3, 1, 0, 0, 3], [0, 1, 2, 0],
    [1, 1, 2, 0, 0], [2, 0, 0, 3, 1], [1, 1, 0, 1, 2], [1, 1], [0, 1, 0, 1, 3], [0, 0, 0, 0, 3, 0], [0, 0, 3, 0, 2], [0, 0, 0, 3],
    [0, 2, 3, 1, 0, 1], [0, 0, 1, 3, 0, 0], [0, 0, 1, 0], [0, 0, 1, 3], [0, 0, 0, 0], [0, 0, 3, 1, 0], [1, 0, 3, 0], [1, 0],
    [0, 0, 2, 3, 1, 0, 0], [0, 1, 2, 0, 3], [0, 1, 2, 0, 0], [2, 0, 1, 1], [2, 0, 0, 3, 1, 0], [1, 1, 0, 1, 2, 0], [0, 1, 0, 1, 3, 0], [0, 2, 3, 0, 0, 2],
    [0, 0, 2, 3], [0, 0, 0, 3, 0], [0, 3, 0, 0, 3], [0, 0, 3, 0, 3], [0, 0, 1, 0, 0], [0, 0, 1, 3, 0], [0, 0, 0, 0, 0], [0, 0, 2, 3, 0, 1],
    [0, 0, 2, 3], [1, 0, 0], [1, 1, 0], [0, 0, 2, 3, 0, 1], [0, 1, 1, 2, 0, 3], [1, 2, 0, 0, 3], [0, 0, 1, 0, 2], [1, 0, 1, 2],
    [0, 0, 3, 0, 2, 3], [1, 0, 1, 2, 0, 1], [0, 2, 3, 0, 2], [0, 0, 2, 3, 0], [0, 0, 3, 0, 1], [0, 0, 2, 3, 0, 3], [0, 0, 1, 2, 3], [0, 0, 1, 2],
    [0, 0, 1, 2, 3], [1, 0, 0, 1, 1], [0, 0, 1, 3, 0, 1, 1], [0, 0, 2, 3, 0], [0, 0, 1, 2], [1, 1, 0, 0], [0, 3, 0, 0, 1], [0, 0, 2, 3, 0],
    [0, 0, 2, 3, 0, 1, 0], [0, 0, 3, 0, 1, 2], [1, 2, 0, 0, 3, 0], [0, 0, 1, 2], [1, 0, 1, 2, 0], [1, 0, 1, 2, 0, 3], [1, 0, 0, 1, 1, 2], [0, 0, 2, 3, 0, 0],
    [0, 0, 3, 0, 1, 0], [0, 1, 0, 0, 3], [0, 0, 1, 2, 3, 0], [0, 1], [0, 0, 3, 0, 3], [0, 0, 0, 0, 2], [0, 0, 2, 3, 0, 1, 2], [0, 0, 2, 3, 0, 0],
    [2, 0, 1], [0, 1, 1], [0, 2, 3, 0, 0, 1], [0, 3], [1, 2], [0, 0, 2, 3, 0, 0], [2, 0, 0, 3], [0, 0, 2, 3, 0, 0, 1],
    [2, 0, 0, 3, 0, 3], [2, 0, 1], [0, 1, 2, 0, 1], [0, 0, 1, 3, 0, 2], [0, 0, 0, 0, 0, 2], [0, 0, 3, 1, 0, 2], [0, 1, 2, 3], [1, 0, 1, 2, 3],
    [0, 1, 0], [0, 0, 3, 0, 3, 0], [0, 0, 0, 2], [0, 0, 3, 0, 0, 1], [0, 0, 3], [0, 0, 1], [0, 1, 1, 0], [0, 2, 3, 0, 0, 1, 0],
    [0, 3, 0], [0, 0, 2, 3, 0, 0, 0], [0, 1, 1, 2], [1, 2, 0], [0, 0, 2, 3, 0, 0, 0], [2, 0, 0, 3, 0], [0, 0, 2, 3, 0, 0, 1, 0], [0, 0, 3, 0, 0, 2],
    [2, 0, 1, 0], [0, 0, 1, 1, 2], [0, 0, 1, 2, 3], [0, 0, 0, 0, 2], [0, 1, 2, 3, 0], [0, 0, 0, 3, 0, 1], [0, 0, 2], [0, 0, 2, 3, 0, 1, 1],
    [0, 0, 2], [0, 0, 2, 3, 1], [0, 0, 3, 0], [0, 0, 1, 0], [1, 0, 0, 1], [0, 0, 0, 3, 0, 3], [0, 3, 0, 0], [0, 0, 1, 3, 0, 1],
    [1, 1, 0, 3], [0, 0, 2, 3, 0, 1, 1], [0, 1, 1, 2, 0], [1, 2, 0, 0], [0, 0, 1, 3, 0, 1, 2], [0, 0, 2, 3, 1], [1, 2, 0, 0, 3, 1], [0, 0, 3, 0, 2],
    [1, 0, 0, 2], [1, 0, 0, 1, 2], [0, 0, 1, 0, 2, 3], [0, 0, 0, 2], [0, 0, 0, 3, 0, 1, 0], [0, 2], [0, 0, 3, 0, 0, 1, 1], [0, 2],
    [0, 0, 2, 3, 1, 0], [1, 0, 2, 3], [1, 0, 2], [0, 0, 1, 1], [0, 3, 0, 1], [0, 2, 3], [0, 0, 1, 3, 0, 1, 0], [0, 0, 3, 1],
    [0, 1, 2, 3, 0, 0], [0, 2], [2, 0, 0, 3, 0, 1], [1, 1, 0, 2], [0, 1, 0, 2], [0, 0, 1, 0, 2, 3, 0, 1], [0, 0, 2, 3, 1, 0], [0, 0, 2, 3, 1, 0, 3],
    [0, 0, 2, 3], [1, 0, 2], [1, 2, 0, 1], [0, 0, 1, 0, 2, 3, 0], [0, 0, 2]
  ]

private def wordFor (a b : Fin 26) : List (Fin 4) :=
  let lo := min a.val b.val
  let hi := max a.val b.val
  words.getD (hi * (hi - 1) / 2 + lo) []

private def follow (w : List (Fin 4)) : Fin 26 → Fin 26 :=
  w.foldr (fun k acc => relabel k ∘ acc) id

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma wordsVerified : ∀ i j : Fin 26, i ≠ j →
    let g := follow (wordFor i j)
    ({g i, g j} : Finset (Fin 26)) = {0, 1} ∨
      ({g i, g j} : Finset (Fin 26)) = {0, 13} ∨
      ({g i, g j} : Finset (Fin 26)) = {0, 15} := by
  decide +kernel

end PEqualNP.Outside.L_meta_109265

theorem PEqualNP.Outside.L_meta_109265 :
  let I : Fin 13 → Fin 13 → Prop := fun u v => (u.val + v.val) % 13 ∈ [0, 1, 3, 9]
  let f : (Fin 26 → Bool) → Prop := fun z =>
    ∃ u v : Fin 13, I u v ∧ z (Fin.castAdd 13 u) = true ∧ z (Fin.natAdd 13 v) = true
  let P : List (List ℕ) :=
    [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 25, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24],
     [0, 3, 6, 9, 12, 2, 5, 8, 11, 1, 4, 7, 10, 13, 16, 19, 22, 25, 15, 18, 21, 24, 14, 17, 20, 23],
     [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
     [0, 1, 2, 9, 10, 6, 5, 11, 8, 3, 4, 7, 12, 13, 14, 15, 22, 23, 19, 18, 24, 21, 16, 17, 20, 25]]
  let σ : Fin 4 → Fin 26 → Fin 26 := fun k i => Fin.ofNat 26 ((P.getD k.val []).getD i.val 0)
  (∀ k : Fin 4, Function.Bijective (σ k)) ∧
    (∀ (k : Fin 4) (z : Fin 26 → Bool), f (z ∘ σ k) ↔ f z) ∧
    ∀ i j : Fin 26, i ≠ j → ∃ w : List (Fin 4),
      let g : Fin 26 → Fin 26 := w.foldr (fun k acc => σ k ∘ acc) id
      ({g i, g j} : Finset (Fin 26)) = {0, 1} ∨ ({g i, g j} : Finset (Fin 26)) = {0, 13} ∨
        ({g i, g j} : Finset (Fin 26)) = {0, 15} := by
  refine ⟨PEqualNP.Outside.L_meta_109265.relabelBijective,
    PEqualNP.Outside.L_meta_109265.preservesFunction, ?_⟩
  intro i j different
  exact ⟨PEqualNP.Outside.L_meta_109265.wordFor i j,
    PEqualNP.Outside.L_meta_109265.wordsVerified i j different⟩
