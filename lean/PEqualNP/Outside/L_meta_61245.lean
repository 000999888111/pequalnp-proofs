import PEqualNP.Defs

-- Side-five table 30839873, at most 6 gates: no program exists.
-- Frontier argument: the base sets feeding a program of at most k gates number at most k + 1 and separate
-- every true cell from every false cell. A pair in one column is split only by a row set, a pair in one
-- row only by a column set; three sets of either kind are too few here (checked by decide), so at least
-- eight base sets are needed.

namespace PEqualNP.Outside.L_meta_61245

abbrev U := Fin 5 × Fin 5

def base : Set (Set U) :=
  {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}

def step (A : Set (Set U)) (g : Set U × Set U × Bool) : Set (Set U) :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}

def Sep (s : List (Set U)) (X : Set U) : Prop :=
  ∀ t f : U, t ∈ X → f ∉ X → ∃ B ∈ s, t ∈ B ∧ f ∉ B

theorem op_sep (x y : Set U) (b : Bool) (t f : U)
    (ht : t ∈ (if b then x ∩ y else x ∪ y)) (hf : f ∉ (if b then x ∩ y else x ∪ y)) :
    (t ∈ x ∧ f ∉ x) ∨ (t ∈ y ∧ f ∉ y) := by
  cases b
  · simp only [Bool.false_eq_true, ite_false, Set.mem_union, not_or] at ht hf
    rcases ht with h | h
    · exact Or.inl ⟨h, hf.1⟩
    · exact Or.inr ⟨h, hf.2⟩
  · simp only [ite_true, Set.mem_inter_iff, not_and] at ht hf
    by_cases hx : f ∈ x
    · exact Or.inr ⟨ht.2, hf hx⟩
    · exact Or.inl ⟨ht.1, hx⟩

theorem len_split {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [h] <;> omega

open Classical in
theorem frontier : ∀ (gs : List (Set U × Set U × Bool)) (A : Set (Set U)) (X : Set U),
    X ∈ gs.foldl step A → ∃ s : List (Set U), (∀ B ∈ s, B ∈ A) ∧ s.length ≤ gs.length + 1 ∧ Sep s X := by
  intro gs
  induction gs with
  | nil =>
    intro A X h
    refine ⟨[X], ?_, by simp, ?_⟩
    · intro B hB
      rw [List.mem_singleton] at hB
      subst hB
      exact h
    · intro t f ht hf
      exact ⟨X, List.mem_singleton_self X, ht, hf⟩
  | cons g gs ih =>
    intro A X h
    obtain ⟨s, hsA, hlen, hsep⟩ := ih (step A g) X h
    have hcase : ∀ B ∈ s, B ∈ A ∨ (g.1 ∈ A ∧ g.2.1 ∈ A ∧
        B = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)) := fun B hB => hsA B hB
    by_cases hall : ∀ B ∈ s, B ∈ A
    · refine ⟨s, hall, ?_, hsep⟩
      simp only [List.length_cons]
      omega
    · push_neg at hall
      obtain ⟨w, hw, hwA⟩ := hall
      obtain ⟨h1, h2, _⟩ := (hcase w hw).resolve_left hwA
      refine ⟨s.filter (fun B => decide (B ∈ A)) ++ [g.1, g.2.1], ?_, ?_, ?_⟩
      · intro B hB
        rcases List.mem_append.mp hB with hB | hB
        · exact of_decide_eq_true (List.mem_filter.mp hB).2
        · rcases List.mem_cons.mp hB with rfl | hB
          · exact h1
          · rw [List.mem_singleton] at hB
            subst hB
            exact h2
      · have hlt : (s.filter (fun B => decide (B ∈ A))).length < s.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨w, hw, by simpa using hwA⟩
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · intro t f ht hf
        obtain ⟨B, hB, htB, hfB⟩ := hsep t f ht hf
        by_cases hBA : B ∈ A
        · exact ⟨B, List.mem_append_left _ (List.mem_filter.mpr ⟨hB, decide_eq_true hBA⟩), htB, hfB⟩
        · obtain ⟨_, _, hBe⟩ := (hcase B hB).resolve_left hBA
          rw [hBe] at htB hfB
          rcases op_sep g.1 g.2.1 g.2.2 t f htB hfB with ⟨a1, a2⟩ | ⟨a1, a2⟩
          · exact ⟨g.1, List.mem_append_right _ (by simp), a1, a2⟩
          · exact ⟨g.2.1, List.mem_append_right _ (by simp), a1, a2⟩

def Tm : Nat := 30839873

def T : Set U := {p | Nat.testBit Tm (5 * p.1.val + p.2.val) = true}

def isRow (B : Set U) : Prop := ∃ a : Set (Fin 5), B = {p | p.1 ∈ a}

-- (i, j, c): cell (i, c) is true and (j, c) false: only a row set holding row i and not row j splits them.
def RP : List (Fin 5 × Fin 5 × Fin 5) := [(0, 1, 0), (1, 0, 1), (1, 2, 1), (1, 3, 1), (1, 4, 1), (2, 0, 2), (2, 1, 0), (3, 0, 2), (3, 1, 0), (3, 2, 3), (4, 0, 2), (4, 1, 0), (4, 2, 3), (4, 3, 4)]
-- (i, j, r): cell (r, i) is true and (r, j) false: only a column set splits them.
def CP : List (Fin 5 × Fin 5 × Fin 5) := [(0, 1, 0), (0, 2, 0), (0, 3, 0), (0, 4, 0), (1, 0, 1), (1, 2, 1), (1, 3, 1), (1, 4, 1), (2, 1, 2), (2, 3, 2), (2, 4, 2), (3, 1, 3), (3, 4, 3), (4, 1, 4)]

theorem RP_ok : RP.all (fun e => Nat.testBit Tm (5 * e.1.val + e.2.2.val) &&
    !Nat.testBit Tm (5 * e.2.1.val + e.2.2.val)) = true := by decide

theorem CP_ok : CP.all (fun e => Nat.testBit Tm (5 * e.2.2.val + e.1.val) &&
    !Nat.testBit Tm (5 * e.2.2.val + e.2.1.val)) = true := by decide

def cv (f : Fin 5 → Bool) (i j : Fin 5) : Bool := f i && !f j

def P (L : List (Fin 5 × Fin 5 × Fin 5)) (f1 f2 f3 : Fin 5 → Bool) : Bool :=
  L.any (fun e => !(cv f1 e.1 e.2.1 || cv f2 e.1 e.2.1 || cv f3 e.1 e.2.1))

set_option maxRecDepth 100000 in
theorem chkR : ∀ x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 z0 z1 z2 z3 z4 : Bool,
    P RP ![x0, x1, x2, x3, x4] ![y0, y1, y2, y3, y4] ![z0, z1, z2, z3, z4] = true := by decide

set_option maxRecDepth 100000 in
theorem chkC : ∀ x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 z0 z1 z2 z3 z4 : Bool,
    P CP ![x0, x1, x2, x3, x4] ![y0, y1, y2, y3, y4] ![z0, z1, z2, z3, z4] = true := by decide

theorem fn5 (f : Fin 5 → Bool) : f = ![f 0, f 1, f 2, f 3, f 4] := by
  funext i
  fin_cases i <;> rfl

theorem P_all (L : List (Fin 5 × Fin 5 × Fin 5))
    (hc : ∀ x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 z0 z1 z2 z3 z4 : Bool,
      P L ![x0, x1, x2, x3, x4] ![y0, y1, y2, y3, y4] ![z0, z1, z2, z3, z4] = true)
    (f1 f2 f3 : Fin 5 → Bool) : P L f1 f2 f3 = true := by
  rw [fn5 f1, fn5 f2, fn5 f3]
  exact hc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

open Classical in
theorem fails (L : List (Fin 5 × Fin 5 × Fin 5))
    (hc : ∀ x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 z0 z1 z2 z3 z4 : Bool,
      P L ![x0, x1, x2, x3, x4] ![y0, y1, y2, y3, y4] ![z0, z1, z2, z3, z4] = true)
    (a1 a2 a3 : Set (Fin 5)) :
    ∃ e ∈ L, ¬ (e.1 ∈ a1 ∧ e.2.1 ∉ a1) ∧ ¬ (e.1 ∈ a2 ∧ e.2.1 ∉ a2) ∧ ¬ (e.1 ∈ a3 ∧ e.2.1 ∉ a3) := by
  have h := P_all L hc (fun i => decide (i ∈ a1)) (fun i => decide (i ∈ a2)) (fun i => decide (i ∈ a3))
  obtain ⟨e, he, hb⟩ := List.any_eq_true.mp h
  refine ⟨e, he, ?_⟩
  simp only [cv, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false',
    decide_eq_false_iff_not, decide_eq_true_eq] at hb
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u, v⟩
    rcases hb.1.1 with h' | h'
    · exact h' u
    · exact v h'
  · rintro ⟨u, v⟩
    rcases hb.1.2 with h' | h'
    · exact h' u
    · exact v h'
  · rintro ⟨u, v⟩
    rcases hb.2 with h' | h'
    · exact h' u
    · exact v h'

theorem three {Q : Set (Fin 5) → Set U} (R : List (Set U)) (hR : R.length ≤ 3)
    (hrow : ∀ B ∈ R, ∃ a, B = Q a) (hQ : ∃ a0, ∀ u, u ∉ Q a0) :
    ∃ a1 a2 a3 : Set (Fin 5), ∀ B ∈ R, B = Q a1 ∨ B = Q a2 ∨ B = Q a3 := by
  obtain ⟨a0, _⟩ := hQ
  match R, hR, hrow with
  | [], _, _ => exact ⟨a0, a0, a0, by simp⟩
  | [B1], _, hrow =>
    obtain ⟨a1, h1⟩ := hrow B1 (by simp)
    exact ⟨a1, a1, a1, by simp [h1]⟩
  | [B1, B2], _, hrow =>
    obtain ⟨a1, h1⟩ := hrow B1 (by simp)
    obtain ⟨a2, h2⟩ := hrow B2 (by simp)
    exact ⟨a1, a2, a2, by simp [h1, h2]⟩
  | [B1, B2, B3], _, hrow =>
    obtain ⟨a1, h1⟩ := hrow B1 (by simp)
    obtain ⟨a2, h2⟩ := hrow B2 (by simp)
    obtain ⟨a3, h3⟩ := hrow B3 (by simp)
    exact ⟨a1, a2, a3, by simp [h1, h2, h3]⟩
  | _ :: _ :: _ :: _ :: _, h, _ =>
    simp only [List.length_cons] at h
    omega

noncomputable def rowB (B : Set U) : Bool := @decide (isRow B) (Classical.propDecidable _)

theorem rowB_iff (B : Set U) : rowB B = true ↔ isRow B := by
  unfold rowB
  exact @decide_eq_true_iff (isRow B) (Classical.propDecidable _)

theorem refute (gs : List (Set U × Set U × Bool)) (hlen : gs.length ≤ 6) (hm : T ∈ gs.foldl step base) :
    False := by
  obtain ⟨s, hsA, hslen, hsep⟩ := frontier gs base T hm
  have hsum := len_split rowB s
  have hcov : ∀ t f : U, t ∈ T → f ∉ T → ∃ B ∈ s, t ∈ B ∧ f ∉ B := hsep
  rcases (by omega : (s.filter rowB).length ≤ 3 ∨
      (s.filter (fun B => !rowB B)).length ≤ 3) with hr | hc
  · obtain ⟨a1, a2, a3, hall⟩ := three (Q := fun a => {p : U | p.1 ∈ a}) _ hr
      (fun B hB => (rowB_iff B).mp (List.mem_filter.mp hB).2) ⟨∅, fun u h => h⟩
    obtain ⟨e, he, n1, n2, n3⟩ := fails RP chkR a1 a2 a3
    have hv := List.all_eq_true.mp RP_ok e he
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨B, hB, htB, hfB⟩ := hcov (e.1, e.2.2) (e.2.1, e.2.2) hv.1 (by simp [T, hv.2])
    have hBrow : isRow B := by
      rcases hsA B hB with hr' | ⟨b, hb⟩
      · exact hr'
      · exfalso
        rw [hb] at htB hfB
        exact hfB htB
    rcases hall B (List.mem_filter.mpr ⟨hB, (rowB_iff B).mpr hBrow⟩) with h | h | h <;> rw [h] at htB hfB
    · exact n1 ⟨htB, hfB⟩
    · exact n2 ⟨htB, hfB⟩
    · exact n3 ⟨htB, hfB⟩
  · obtain ⟨a1, a2, a3, hall⟩ := three (Q := fun a => {p : U | p.2 ∈ a}) _ hc
      (fun B hB => by
        have h' := (List.mem_filter.mp hB).2
        simp only [Bool.not_eq_true'] at h'
        rcases hsA B (List.mem_filter.mp hB).1 with hr' | hcol
        · have h'' := (rowB_iff B).mpr hr'
          rw [h'] at h''
          exact absurd h'' Bool.false_ne_true
        · exact hcol) ⟨∅, fun u h => h⟩
    obtain ⟨e, he, n1, n2, n3⟩ := fails CP chkC a1 a2 a3
    have hv := List.all_eq_true.mp CP_ok e he
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨B, hB, htB, hfB⟩ := hcov (e.2.2, e.1) (e.2.2, e.2.1) hv.1 (by simp [T, hv.2])
    have hBcol : ¬ isRow B := by
      rintro ⟨b, hb⟩
      rw [hb] at htB hfB
      exact hfB htB
    rcases hall B (List.mem_filter.mpr ⟨hB, by
        cases hq : rowB B with
        | false => rfl
        | true => exact absurd ((rowB_iff B).mp hq) hBcol⟩) with h | h | h <;> rw [h] at htB hfB
    · exact n1 ⟨htB, hfB⟩
    · exact n2 ⟨htB, hfB⟩
    · exact n3 ⟨htB, hfB⟩

end PEqualNP.Outside.L_meta_61245

theorem PEqualNP.Outside.L_meta_61245 :
¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 30839873 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  rintro ⟨gs, hlen, hm⟩
  exact PEqualNP.Outside.L_meta_61245.refute gs hlen hm
