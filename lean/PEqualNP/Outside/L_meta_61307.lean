import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Induction
import Mathlib.Tactic.ByContra

namespace PEqualNP.Outside.L_meta_61307_aux

abbrev V := Fin 5 × Fin 5
abbrev Gate := Set V × Set V × Bool

def row (A : Set (Fin 5)) : Set V := {p | p.1 ∈ A}
def col (A : Set (Fin 5)) : Set V := {p | p.2 ∈ A}
def free : Set (Set V) := {t | (∃ A, t = row A) ∨ (∃ A, t = col A)}

def result (g : Gate) : Set V :=
  if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1

def step (A : Set (Set V)) (g : Gate) : Set (Set V) :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = result g}

def bank (gs : List Gate) : Set (Set V) := gs.foldl step free

def respects (L : List (Set V)) (T : Set V) : Prop :=
  ∀ x y, (∀ A ∈ L, x ∈ A → y ∈ A) → x ∈ T → y ∈ T

theorem supports (gs : List Gate) (T : Finset (Set V))
    (hT : ∀ t ∈ T, t ∈ bank gs) :
    ∃ L : List (Set V), L.length ≤ gs.length + T.card ∧
      (∀ s ∈ L, s ∈ free) ∧ ∀ t ∈ T, respects L t := by
  classical
  induction gs using List.reverseRecOn generalizing T with
  | nil =>
      refine ⟨T.toList, by simp, ?_, ?_⟩
      · simpa [bank] using hT
      · intro t ht x y hxy
        exact hxy t (by simpa using ht)
  | append_singleton gs g ih =>
      have hlast : bank (gs ++ [g]) = step (bank gs) g := by
        simp [bank, List.foldl_append]
      by_cases huse : result g ∈ T ∧ g.1 ∈ bank gs ∧ g.2.1 ∈ bank gs
      · let U := insert g.1 (insert g.2.1 (T.erase (result g)))
        have hU : ∀ t ∈ U, t ∈ bank gs := by
          intro t ht
          simp only [U, Finset.mem_insert, Finset.mem_erase] at ht
          rcases ht with rfl | rfl | ⟨hne, ht⟩
          · exact huse.2.1
          · exact huse.2.2
          · rw [hlast] at hT
            rcases hT t ht with h | h
            · exact h
            · exact (hne h.2.2).elim
        obtain ⟨L, hlen, hfree, hmon⟩ := ih U hU
        refine ⟨L, ?_, hfree, ?_⟩
        · have h₁ := Finset.card_insert_le g.1 (insert g.2.1 (T.erase (result g)))
          have h₂ := Finset.card_insert_le g.2.1 (T.erase (result g))
          have h₃ := Finset.card_erase_add_one huse.1
          change L.length ≤ gs.length + (insert g.1 (insert g.2.1 (T.erase (result g)))).card at hlen
          simp only [List.length_append, List.length_singleton]
          omega
        · intro t ht
          by_cases he : t = result g
          · subst t
            intro x y hxy hx
            have ha := hmon g.1 (by simp [U]) x y hxy
            have hb := hmon g.2.1 (by simp [U]) x y hxy
            cases hgate : g.2.2
            · simp only [result, hgate, Bool.false_eq_true, ite_false, Set.mem_union] at hx ⊢
              exact hx.elim (fun h => Or.inl (ha h)) (fun h => Or.inr (hb h))
            · simp only [result, hgate, ite_true, Set.mem_inter_iff] at hx ⊢
              exact ⟨ha hx.1, hb hx.2⟩
          · exact hmon t (by simp [U, he, ht])
      · have hprior : ∀ t ∈ T, t ∈ bank gs := by
          intro t ht
          rw [hlast] at hT
          rcases hT t ht with h | h
          · exact h
          · exact (huse ⟨h.2.2 ▸ ht, h.1, h.2.1⟩).elim
        obtain ⟨L, hlen, hfree, hmon⟩ := ih T hprior
        refine ⟨L, ?_, hfree, hmon⟩
        simp only [List.length_append, List.length_singleton]
        omega

theorem splitFree (L : List (Set V)) (hfree : ∀ s ∈ L, s ∈ free) :
    ∃ R C : List (Set (Fin 5)), R.length + C.length = L.length ∧
      ∀ s ∈ L, (∃ a ∈ R, s = row a) ∨ (∃ a ∈ C, s = col a) := by
  induction L with
  | nil => exact ⟨[], [], by simp, by simp⟩
  | cons t L ih =>
      obtain ⟨R, C, hlen, hrest⟩ := ih (fun s hs => hfree s (List.mem_cons_of_mem _ hs))
      rcases hfree t (List.mem_cons_self) with ⟨a, ha⟩ | ⟨a, ha⟩
      · refine ⟨a :: R, C, by simp only [List.length_cons] at *; omega, ?_⟩
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact Or.inl ⟨a, List.mem_cons_self, ha⟩
        · rcases hrest s hs with ⟨b, hb, hs⟩ | h
          · exact Or.inl ⟨b, List.mem_cons_of_mem _ hb, hs⟩
          · exact Or.inr h
      · refine ⟨R, a :: C, by simp only [List.length_cons] at *; omega, ?_⟩
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact Or.inr ⟨a, List.mem_cons_self, ha⟩
        · rcases hrest s hs with h | ⟨b, hb, hs⟩
          · exact Or.inl h
          · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hs⟩

def listLE {α : Type} (L : List (Set α)) (x y : α) : Prop :=
  ∀ s ∈ L, x ∈ s → y ∈ s

def incomp {α : Type} (rel : α → α → Prop) (x y : α) : Prop :=
  ¬ rel x y ∧ ¬ rel y x

def four {α : Type} (rel : α → α → Prop) (a b c d : α) : Prop :=
  incomp rel a b ∧ incomp rel a c ∧ incomp rel a d ∧
    incomp rel b c ∧ incomp rel b d ∧ incomp rel c d

theorem four_pullback {α β : Type} {Q : α → α → Prop} {P : β → β → Prop}
    (f : α → β) (h : ∀ x y, P (f x) (f y) → Q x y) {a b c d : α}
    (hf : four Q a b c d) : four P (f a) (f b) (f c) (f d) := by
  rcases hf with ⟨hab, hac, had, hbc, hbd, hcd⟩
  have pull (x y) (hn : incomp Q x y) : incomp P (f x) (f y) :=
    ⟨fun hp => hn.1 (h x y hp), fun hp => hn.2 (h y x hp)⟩
  exact ⟨pull a b hab, pull a c hac, pull a d had, pull b c hbc, pull b d hbd, pull c d hcd⟩

abbrev Triple := Bool × Bool × Bool

def tripleLE (x y : Triple) : Prop :=
  (x.1 = true → y.1 = true) ∧ (x.2.1 = true → y.2.1 = true) ∧
    (x.2.2 = true → y.2.2 = true)

private def decTriple (x y : Triple) : Decidable (tripleLE x y) := by
  unfold tripleLE
  infer_instance

private def decIncomp (x y : Triple) : Decidable (incomp tripleLE x y) := by
  letI : ∀ u v : Triple, Decidable (tripleLE u v) := decTriple
  unfold incomp
  infer_instance

private def decFour (a b c d : Triple) : Decidable (four tripleLE a b c d) := by
  letI : ∀ u v : Triple, Decidable (incomp tripleLE u v) := decIncomp
  unfold four
  infer_instance

private def decNoFour : Decidable (∀ a b c d : Triple, ¬ four tripleLE a b c d) := by
  letI : ∀ a b c d : Triple, Decidable (four tripleLE a b c d) := decFour
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem noFourTriples : ∀ a b c d : Triple, ¬ four tripleLE a b c d :=
  @of_decide_eq_true _ decNoFour rfl

theorem padded {α : Type} (L : List (Set α)) (h : L.length ≤ 3) :
    ∃ a b c : Set α, ∀ s ∈ L, s ∈ [a,b,c] := by
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, L⟩⟩⟩⟩
  · exact ⟨∅, ∅, ∅, by simp⟩
  · exact ⟨a, ∅, ∅, by simp⟩
  · exact ⟨a, b, ∅, by simp⟩
  · exact ⟨a, b, c, fun _ hs => hs⟩
  · simp only [List.length_cons] at h
    omega

theorem atLeastFour {α : Type} (L : List (Set α)) {a b c d : α}
    (h : four (listLE L) a b c d) : 4 ≤ L.length := by
  classical
  by_contra hn
  obtain ⟨A, B, C, hpad⟩ := padded L (by omega)
  let f : α → Triple := fun x => (decide (x ∈ A), decide (x ∈ B), decide (x ∈ C))
  have hmono (x y : α) (hp : tripleLE (f x) (f y)) : listLE L x y := by
    simp only [f, tripleLE, decide_eq_true_eq] at hp
    intro s hs hx
    have hm := hpad s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact hp.1 hx
    · exact hp.2.1 hx
    · exact hp.2.2 hx
  exact noFourTriples (f a) (f b) (f c) (f d) (four_pullback f hmono h)

def rowLE (T : Set V) (a b : Fin 5) : Prop :=
  ∀ j : Fin 5, (a,j) ∈ T → (b,j) ∈ T

def colLE (T : Set V) (a b : Fin 5) : Prop :=
  ∀ i : Fin 5, (i,a) ∈ T → (i,b) ∈ T

theorem noSix (T : Set V) (a b c d e f g h : Fin 5)
    (hr : four (rowLE T) a b c d) (hc : four (colLE T) e f g h)
    (gs : List Gate) (hlen : gs.length ≤ 6) : T ∉ bank gs := by
  classical
  intro ht
  obtain ⟨L, hsize, hfree, hres⟩ := supports gs {T}
    (by intro t hm; simpa [Finset.mem_singleton.mp hm] using ht)
  obtain ⟨R, C, hRC, hsplit⟩ := splitFree L hfree
  have hmono := hres T (by simp)
  have hrmap (x y : Fin 5) (hp : listLE R x y) : rowLE T x y := by
    intro j
    apply hmono (x,j) (y,j)
    intro S hS hs
    rcases hsplit S hS with ⟨s, hm, rfl⟩ | ⟨s, hm, rfl⟩
    · exact hp s hm hs
    · exact hs
  have hcmap (x y : Fin 5) (hp : listLE C x y) : colLE T x y := by
    intro i
    apply hmono (i,x) (i,y)
    intro S hS hs
    rcases hsplit S hS with ⟨s, hm, rfl⟩ | ⟨s, hm, rfl⟩
    · exact hs
    · exact hp s hm hs
  have hR := atLeastFour R (four_pullback id hrmap hr)
  have hC := atLeastFour C (four_pullback id hcmap hc)
  rw [Finset.card_singleton] at hsize
  omega

private def target : Set V :=
  {p | Nat.testBit 27996257 (5 * p.1.val + p.2.val) = true}

private theorem rowsTarget : four (rowLE target) 0 2 3 4 := by
  unfold four incomp rowLE target
  decide +kernel

private theorem colsTarget : four (colLE target) 0 1 2 3 := by
  unfold four incomp colLE target
  decide +kernel

end PEqualNP.Outside.L_meta_61307_aux

open PEqualNP.Outside.L_meta_61307_aux in
theorem PEqualNP.Outside.L_meta_61307 : ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 27996257 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  rintro ⟨gs, hlen, hmem⟩
  exact noSix target 0 2 3 4 0 1 2 3 rowsTarget colsTarget gs hlen hmem
