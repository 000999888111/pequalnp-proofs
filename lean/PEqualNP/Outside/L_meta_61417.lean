import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61417

open Classical

abbrev Pt := Fin 5 × Fin 5

def Sep (R C : List (Set (Fin 5))) (x : Set Pt) : Prop :=
  ∀ p q : Pt, p ∈ x → q ∉ x → (∃ a ∈ R, p.1 ∈ a ∧ q.1 ∉ a) ∨ (∃ b ∈ C, p.2 ∈ b ∧ q.2 ∉ b)

def stepF (A : Set (Set Pt)) (g : (Set Pt) × (Set Pt) × Bool) : Set (Set Pt) :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}

def F0 : Set (Set Pt) :=
  {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}

lemma Sep_mono {R C R' C' : List (Set (Fin 5))} {x : Set Pt}
    (hR : ∀ a ∈ R, a ∈ R') (hC : ∀ a ∈ C, a ∈ C') (h : Sep R C x) : Sep R' C' x := by
  intro p q hp hq
  rcases h p q hp hq with ⟨a, ha, h1⟩ | ⟨a, ha, h1⟩
  · exact Or.inl ⟨a, hR a ha, h1⟩
  · exact Or.inr ⟨a, hC a ha, h1⟩

lemma Sep_inter {R C : List (Set (Fin 5))} {x y : Set Pt} (hx : Sep R C x) (hy : Sep R C y) :
    Sep R C (x ∩ y) := by
  intro p q hp hq
  by_cases h : q ∈ x
  · have : q ∉ y := fun h' => hq ⟨h, h'⟩
    exact hy p q hp.2 this
  · exact hx p q hp.1 h

lemma Sep_union {R C : List (Set (Fin 5))} {x y : Set Pt} (hx : Sep R C x) (hy : Sep R C y) :
    Sep R C (x ∪ y) := by
  intro p q hp hq
  rcases hp with hp | hp
  · exact hx p q hp (fun h => hq (Or.inl h))
  · exact hy p q hp (fun h => hq (Or.inr h))

def Inv (m : ℕ) (A : Set (Set Pt)) : Prop :=
  ∀ xs : List (Set Pt), (∀ x ∈ xs, x ∈ A) →
    ∃ R C : List (Set (Fin 5)), R.length + C.length ≤ m + xs.length ∧ ∀ x ∈ xs, Sep R C x

lemma Inv_base : Inv 0 F0 := by
  intro xs
  induction xs with
  | nil => intro _; exact ⟨[], [], by simp, by simp⟩
  | cons x xs ih =>
    intro h
    obtain ⟨R, C, hl, hs⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rcases h x (List.mem_cons_self) with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · refine ⟨a :: R, C, by simp; omega, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · intro p q hp hq
        exact Or.inl ⟨a, List.mem_cons_self, hp, hq⟩
      · exact Sep_mono (fun b hb => List.mem_cons_of_mem _ hb) (fun b hb => hb) (hs y hy)
    · refine ⟨R, a :: C, by simp; omega, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · intro p q hp hq
        exact Or.inr ⟨a, List.mem_cons_self, hp, hq⟩
      · exact Sep_mono (fun b hb => hb) (fun b hb => List.mem_cons_of_mem _ hb) (hs y hy)

lemma Inv_step {m : ℕ} {A : Set (Set Pt)} (h : Inv m A) (g : (Set Pt) × (Set Pt) × Bool) :
    Inv (m + 1) (stepF A g) := by
  intro xs hxs
  by_cases hex : ∃ x ∈ xs, x ∉ A
  · obtain ⟨x0, hx0, hx0A⟩ := hex
    have hx0' := hxs x0 hx0
    rcases hx0' with h1 | ⟨hs, ht, hz⟩
    · exact absurd h1 hx0A
    set xs1 := xs.filter (fun x => decide (x ∈ A)) with hxs1
    set xs2 := xs.filter (fun x => ¬ decide (x ∈ A)) with hxs2
    have hlen : xs.length = xs1.length + xs2.length := by
      rw [hxs1, hxs2]
      simp only [decide_not]
      exact List.length_eq_length_filter_add _
    have hpos : 1 ≤ xs2.length := by
      apply List.length_pos_of_mem (a := x0)
      simp [hxs2, hx0, hx0A]
    obtain ⟨R, C, hl, hS⟩ := h (xs1 ++ [g.1, g.2.1]) (by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · simpa [hxs1] using (List.mem_filter.mp hy).2
      · simp at hy; rcases hy with rfl | rfl <;> assumption)
    refine ⟨R, C, by simp at hl; omega, ?_⟩
    have hS1 : Sep R C g.1 := hS _ (by simp)
    have hS2 : Sep R C g.2.1 := hS _ (by simp)
    have hz0 : Sep R C (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1) := by
      split
      · exact Sep_inter hS1 hS2
      · exact Sep_union hS1 hS2
    intro x hx
    by_cases hxA : x ∈ A
    · exact hS x (List.mem_append_left _ (by simp [hxs1, hx, hxA]))
    · rcases hxs x hx with h1 | ⟨_, _, hz'⟩
      · exact absurd h1 hxA
      · rw [hz']; exact hz0
  · simp only [not_exists, not_and, not_not] at hex
    obtain ⟨R, C, hl, hS⟩ := h xs hex
    exact ⟨R, C, by omega, hS⟩

lemma Inv_fold (gs : List ((Set Pt) × (Set Pt) × Bool)) :
    ∀ (A : Set (Set Pt)) (m : ℕ), Inv m A → Inv (m + gs.length) (gs.foldl stepF A) := by
  induction gs with
  | nil => intro A m h; simpa using h
  | cons g gs ih =>
    intro A m h
    have := ih _ (m + 1) (Inv_step h g)
    simpa [List.foldl_cons, Nat.add_assoc, Nat.add_comm 1] using this

lemma bool_comb : ∀ a0 a1 a2 b0 b1 b2 c0 c1 c2 d0 d1 d2 : Bool,
    ¬ ( ((a0 && !b0) || (a1 && !b1) || (a2 && !b2)) = true ∧
        ((a0 && !c0) || (a1 && !c1) || (a2 && !c2)) = true ∧
        ((a0 && !d0) || (a1 && !d1) || (a2 && !d2)) = true ∧
        ((b0 && !a0) || (b1 && !a1) || (b2 && !a2)) = true ∧
        ((b0 && !c0) || (b1 && !c1) || (b2 && !c2)) = true ∧
        ((b0 && !d0) || (b1 && !d1) || (b2 && !d2)) = true ∧
        ((c0 && !a0) || (c1 && !a1) || (c2 && !a2)) = true ∧
        ((c0 && !b0) || (c1 && !b1) || (c2 && !b2)) = true ∧
        ((c0 && !d0) || (c1 && !d1) || (c2 && !d2)) = true ∧
        ((d0 && !a0) || (d1 && !a1) || (d2 && !a2)) = true ∧
        ((d0 && !b0) || (d1 && !b1) || (d2 && !b2)) = true ∧
        ((d0 && !c0) || (d1 && !c1) || (d2 && !c2)) = true ) := by
  decide

lemma pad3 (R : List (Set (Fin 5))) (hR : R.length ≤ 3) :
    ∃ a0 a1 a2 : Set (Fin 5), ∀ u v : Fin 5, (∃ a ∈ R, u ∈ a ∧ v ∉ a) →
      (u ∈ a0 ∧ v ∉ a0) ∨ (u ∈ a1 ∧ v ∉ a1) ∨ (u ∈ a2 ∧ v ∉ a2) := by
  match R, hR with
  | [], _ => exact ⟨∅, ∅, ∅, by simp⟩
  | [a], _ => exact ⟨a, ∅, ∅, by simp⟩
  | [a, b], _ => exact ⟨a, b, ∅, by simp⟩
  | [a, b, c], _ => exact ⟨a, b, c, by simp⟩

lemma anti (R : List (Set (Fin 5))) (hR : R.length ≤ 3) (x : Fin 4 → Fin 5)
    (h : ∀ i j, i ≠ j → ∃ a ∈ R, x i ∈ a ∧ x j ∉ a) : False := by
  obtain ⟨a0, a1, a2, hp⟩ := pad3 R hR
  have key := bool_comb
    (decide (x 0 ∈ a0)) (decide (x 0 ∈ a1)) (decide (x 0 ∈ a2))
    (decide (x 1 ∈ a0)) (decide (x 1 ∈ a1)) (decide (x 1 ∈ a2))
    (decide (x 2 ∈ a0)) (decide (x 2 ∈ a1)) (decide (x 2 ∈ a2))
    (decide (x 3 ∈ a0)) (decide (x 3 ∈ a1)) (decide (x 3 ∈ a2))
  apply key
  have H : ∀ i j, i ≠ j → ((decide (x i ∈ a0) && !decide (x j ∈ a0)) ||
      (decide (x i ∈ a1) && !decide (x j ∈ a1)) || (decide (x i ∈ a2) && !decide (x j ∈ a2))) = true := by
    intro i j hij
    have := hp _ _ (h i j hij)
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not]
    tauto
  exact ⟨H 0 1 (by decide), H 0 2 (by decide), H 0 3 (by decide), H 1 0 (by decide),
    H 1 2 (by decide), H 1 3 (by decide), H 2 0 (by decide), H 2 1 (by decide),
    H 2 3 (by decide), H 3 0 (by decide), H 3 1 (by decide), H 3 2 (by decide)⟩

def T : Set Pt := {p | Nat.testBit 30267811 (5 * p.1.val + p.2.val) = true}

lemma rows_ok : ∀ i j : Fin 4, i ≠ j → ∃ k : Fin 5,
    Nat.testBit 30267811 (5 * (i.val + 1) + k.val) = true ∧
    ¬ Nat.testBit 30267811 (5 * (j.val + 1) + k.val) = true := by decide

lemma cols_ok : ∀ i j : Fin 4, i ≠ j → ∃ k : Fin 5,
    Nat.testBit 30267811 (5 * k.val + i.val) = true ∧
    ¬ Nat.testBit 30267811 (5 * k.val + j.val) = true := by decide

lemma rows_bound {R C : List (Set (Fin 5))} (h : Sep R C T) : 4 ≤ R.length := by
  by_contra hlt
  refine anti R (by omega) (fun i => ⟨i.val + 1, by omega⟩) ?_
  intro i j hij
  obtain ⟨k, h1, h2⟩ := rows_ok i j hij
  rcases h (⟨i.val + 1, by omega⟩, k) (⟨j.val + 1, by omega⟩, k) h1 h2 with ⟨a, ha, h3⟩ | ⟨b, _, h3, h4⟩
  · exact ⟨a, ha, h3⟩
  · exact absurd h3 h4

lemma cols_bound {R C : List (Set (Fin 5))} (h : Sep R C T) : 4 ≤ C.length := by
  by_contra hlt
  refine anti C (by omega) (fun i => ⟨i.val, by omega⟩) ?_
  intro i j hij
  obtain ⟨k, h1, h2⟩ := cols_ok i j hij
  rcases h (k, ⟨i.val, by omega⟩) (k, ⟨j.val, by omega⟩) h1 h2 with ⟨a, _, h3, h4⟩ | ⟨b, hb, h3⟩
  · exact absurd h3 h4
  · exact ⟨b, hb, h3⟩

end PEqualNP.Outside.L_meta_61417

theorem PEqualNP.Outside.L_meta_61417 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 30267811 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  rintro ⟨gs, hlen, hmem⟩
  have hI := PEqualNP.Outside.L_meta_61417.Inv_fold gs _ _ PEqualNP.Outside.L_meta_61417.Inv_base
  obtain ⟨R, C, hl, hS⟩ := hI [{p : Fin 5 × Fin 5 | Nat.testBit 30267811 (5 * p.1.val + p.2.val) = true}]
    (by intro y hy; rw [List.mem_singleton.mp hy]; exact hmem)
  have h := hS _ (List.mem_singleton_self _)
  have h1 := PEqualNP.Outside.L_meta_61417.rows_bound h
  have h2 := PEqualNP.Outside.L_meta_61417.cols_bound h
  simp at hl
  omega
