import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Push

namespace PEqualNP.Outside.L_meta_61383

abbrev Gate (α : Type) := Set α × Set α × Bool

def output {α : Type} (g : Gate α) : Set α :=
  if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1

def step {α : Type} (A : Set (Set α)) (g : Gate α) : Set (Set α) :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = output g}

theorem output_mono {α : Type} (g : Gate α) (a b : α)
    (left : a ∈ g.1 → b ∈ g.1) (right : a ∈ g.2.1 → b ∈ g.2.1) :
    a ∈ output g → b ∈ output g := by
  by_cases h : g.2.2
  · simpa [output, h] using (fun h' : a ∈ g.1 ∧ a ∈ g.2.1 => ⟨left h'.1, right h'.2⟩ :
      a ∈ g.1 ∧ a ∈ g.2.1 → b ∈ g.1 ∧ b ∈ g.2.1)
  · simpa [output, h] using (Or.imp left right)

theorem support_bound {α : Type} (B : Set (Set α)) (gs : List (Gate α))
    (S : Finset (Set α)) (hS : ∀ z ∈ S, z ∈ gs.foldl step B) :
    ∃ T : Finset (Set α), T.card ≤ S.card + gs.length ∧ (∀ z ∈ T, z ∈ B) ∧
      ∀ a b : α, (∀ z ∈ T, a ∈ z → b ∈ z) → ∀ z ∈ S, a ∈ z → b ∈ z := by
  classical
  induction gs using List.reverseRecOn generalizing S with
  | nil =>
    exact ⟨S, by simp, hS, fun _ _ h => h⟩
  | append_singleton gs g ih =>
    let A := gs.foldl step B
    have hout : ∀ z ∈ S, z ∈ step A g := by
      simpa [A] using hS
    by_cases hprev : ∀ z ∈ S, z ∈ A
    · obtain ⟨T, hTcard, hTbase, hTmono⟩ := ih S hprev
      refine ⟨T, ?_, hTbase, hTmono⟩
      simp only [List.length_append, List.length_singleton]
      omega
    · push Not at hprev
      obtain ⟨z, hz, hzA⟩ := hprev
      obtain ⟨hl, hr, rfl⟩ := (hout z hz).resolve_left hzA
      let U := insert g.1 (insert g.2.1 (S.erase (output g)))
      have hU : ∀ w ∈ U, w ∈ A := by
        intro w hw
        have hw' : w = g.1 ∨ w = g.2.1 ∨ w ∈ S.erase (output g) := by
          simpa [U] using hw
        rcases hw' with rfl | rfl | hw'
        · exact hl
        · exact hr
        · obtain ⟨hne, hS'⟩ := Finset.mem_erase.mp hw'
          exact (hout w hS').elim id (fun h => (hne h.2.2).elim)
      obtain ⟨T, hTcard, hTbase, hTmono⟩ := ih U hU
      have hUcard : U.card ≤ S.card + 1 := by
        have h₁ := Finset.card_insert_le g.1 (insert g.2.1 (S.erase (output g)))
        have h₂ := Finset.card_insert_le g.2.1 (S.erase (output g))
        have h₃ := Finset.card_erase_of_mem hz
        have h₄ := Finset.card_pos.mpr ⟨output g, hz⟩
        change U.card ≤ _ at h₁
        omega
      refine ⟨T, by simp only [List.length_append, List.length_singleton]; omega, hTbase, ?_⟩
      intro a b hpres w hw haw
      have hup := hTmono a b hpres
      by_cases heq : w = output g
      · subst w
        exact output_mono g a b (hup g.1 (by simp [U])) (hup g.2.1 (by simp [U])) haw
      · exact hup w (by simp [U, hw, heq]) haw

theorem four_coordinates {α : Type} (S : Finset α) (P : Fin 4 → α → Prop)
    (sep : ∀ i j : Fin 4, i ≠ j → ∃ z ∈ S, P i z ∧ ¬ P j z) :
    4 ≤ S.card := by
  classical
  let code (i : Fin 4) : Finset ↥S := Finset.univ.filter fun z => P i z
  have nsub (i j : Fin 4) (hne : i ≠ j) : ¬ code i ⊆ code j := by
    intro sub
    obtain ⟨z, hz, hi, hj⟩ := sep i j hne
    let z' : ↥S := ⟨z, hz⟩
    have hz' : z' ∈ code i := by simp [code, z', hi]
    exact hj (Finset.mem_filter.mp (sub hz')).2
  have injective : Function.Injective code := by
    intro i j heq
    by_contra hne
    exact nsub i j hne (heq ▸ Finset.Subset.rfl)
  let F : Finset (Finset ↥S) := Finset.univ.image code
  have card : F.card = 4 := by simp [F, Finset.card_image_of_injective _ injective]
  have anti : IsAntichain (· ⊆ ·) (F : Set (Finset ↥S)) := by
    intro x hx y hy hxy hsub
    change x ∈ F at hx
    change y ∈ F at hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact nsub i j (fun h => hxy (congrArg code h)) hsub
  have bound := anti.sperner
  rw [card, Fintype.card_coe] at bound
  by_contra h
  have small : ∀ n : Fin 4, n.val.choose (n.val / 2) < 4 := by decide
  exact (not_lt_of_ge bound) (small ⟨S.card, by omega⟩)

abbrev Cell := Fin 5 × Fin 5

def rowInput (z : Set Cell) : Prop := ∃ a : Set (Fin 5), z = {p | p.1 ∈ a}

def colInput (z : Set Cell) : Prop := ∃ a : Set (Fin 5), z = {p | p.2 ∈ a}

def target : Set Cell := {p | Nat.testBit 30092451 (5 * p.1.val + p.2.val) = true}

def rows : Fin 4 → Fin 5 := ![0, 1, 3, 4]

def cols : Fin 4 → Fin 5 := ![0, 1, 2, 3]

theorem row_separation : ∀ i j : Fin 4, i ≠ j →
    ∃ k : Fin 5, (rows i, k) ∈ target ∧ (rows j, k) ∉ target := by
  change ∀ i j : Fin 4, i ≠ j → ∃ k : Fin 5,
    Nat.testBit 30092451 (5 * (rows i).val + k.val) = true ∧
    Nat.testBit 30092451 (5 * (rows j).val + k.val) ≠ true
  decide

theorem col_separation : ∀ i j : Fin 4, i ≠ j →
    ∃ k : Fin 5, (k, cols i) ∈ target ∧ (k, cols j) ∉ target := by
  change ∀ i j : Fin 4, i ≠ j → ∃ k : Fin 5,
    Nat.testBit 30092451 (5 * k.val + (cols i).val) = true ∧
    Nat.testBit 30092451 (5 * k.val + (cols j).val) ≠ true
  decide

theorem target_support (T : Finset (Set Cell)) (hbase : ∀ z ∈ T, rowInput z ∨ colInput z)
    (hmono : ∀ a b : Cell, (∀ z ∈ T, a ∈ z → b ∈ z) → a ∈ target → b ∈ target) :
    8 ≤ T.card := by
  classical
  let R := T.filter rowInput
  let C := T.filter fun z => ¬ rowInput z
  have rowBound : 4 ≤ R.card := by
    apply four_coordinates R (fun i z => (rows i, 0) ∈ z)
    intro i j hij
    obtain ⟨k, hik, hjk⟩ := row_separation i j hij
    by_contra hn
    push Not at hn
    apply hjk (hmono (rows i, k) (rows j, k) ?_ hik)
    intro z hz hzi
    by_cases hr : rowInput z
    · have hzR : z ∈ R := Finset.mem_filter.mpr ⟨hz, hr⟩
      obtain ⟨a, rfl⟩ := hr
      exact hn _ hzR hzi
    · obtain ⟨a, rfl⟩ := (hbase z hz).resolve_left hr
      exact hzi
  have colBound : 4 ≤ C.card := by
    apply four_coordinates C (fun i z => (0, cols i) ∈ z)
    intro i j hij
    obtain ⟨k, hik, hjk⟩ := col_separation i j hij
    by_contra hn
    push Not at hn
    apply hjk (hmono (k, cols i) (k, cols j) ?_ hik)
    intro z hz hzi
    by_cases hr : rowInput z
    · obtain ⟨a, rfl⟩ := hr
      exact hzi
    · have hzC : z ∈ C := Finset.mem_filter.mpr ⟨hz, hr⟩
      obtain ⟨a, rfl⟩ := (hbase z hz).resolve_left hr
      exact hn _ hzC hzi
  have total : R.card + C.card = T.card := Finset.card_filter_add_card_filter_not rowInput
  omega

end PEqualNP.Outside.L_meta_61383

theorem PEqualNP.Outside.L_meta_61383 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 30092451 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  classical
  intro h
  obtain ⟨gs, hlen, hout⟩ := h
  let B : Set (Set L_meta_61383.Cell) := {z | L_meta_61383.rowInput z ∨ L_meta_61383.colInput z}
  have hS : ∀ z ∈ ({L_meta_61383.target} : Finset (Set L_meta_61383.Cell)),
      z ∈ gs.foldl L_meta_61383.step B := by
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst z
    exact hout
  obtain ⟨T, hcard, hbase, hmono⟩ := L_meta_61383.support_bound B gs _ hS
  have lower := L_meta_61383.target_support T hbase
    (fun a b hpres => hmono a b hpres _ (Finset.mem_singleton_self _))
  simp only [Finset.card_singleton] at hcard
  omega
