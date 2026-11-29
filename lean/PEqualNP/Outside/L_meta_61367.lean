import Mathlib.Data.Set.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61367_aux

abbrev P := Fin 5 × Fin 5

def Good (Ra Cb : List (Set (Fin 5))) (S : Set P) : Prop :=
  ∀ i i' j j' : Fin 5, (∀ a ∈ Ra, i ∈ a → i' ∈ a) → (∀ b ∈ Cb, j ∈ b → j' ∈ b) →
    (i, j) ∈ S → (i', j') ∈ S

theorem good_union {Ra Cb : List (Set (Fin 5))} {X Y : Set P} (hX : Good Ra Cb X)
    (hY : Good Ra Cb Y) : Good Ra Cb (X ∪ Y) := by
  intro i i' j j' h1 h2 h
  rcases h with h | h
  · exact Or.inl (hX i i' j j' h1 h2 h)
  · exact Or.inr (hY i i' j j' h1 h2 h)

theorem good_inter {Ra Cb : List (Set (Fin 5))} {X Y : Set P} (hX : Good Ra Cb X)
    (hY : Good Ra Cb Y) : Good Ra Cb (X ∩ Y) := by
  intro i i' j j' h1 h2 h
  exact ⟨hX i i' j j' h1 h2 h.1, hY i i' j j' h1 h2 h.2⟩

theorem good_mono {Ra Cb Ra' Cb' : List (Set (Fin 5))} {S : Set P} (hR : ∀ a ∈ Ra, a ∈ Ra')
    (hC : ∀ b ∈ Cb, b ∈ Cb') (h : Good Ra Cb S) : Good Ra' Cb' S := by
  intro i i' j j' h1 h2 hs
  exact h i i' j j' (fun a ha => h1 a (hR a ha)) (fun b hb => h2 b (hC b hb)) hs

def stepf (A : Set (Set P)) (g : (Set P) × (Set P) × Bool) : Set (Set P) :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}

def init0 : Set (Set P) :=
  {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}

def Inv (A : Set (Set P)) (c : ℕ) : Prop :=
  ∀ F : List (Set P), (∀ S ∈ F, S ∈ A) →
    ∃ Ra Cb : List (Set (Fin 5)), (∀ S ∈ F, Good Ra Cb S) ∧ Ra.length + Cb.length ≤ F.length + c

theorem inv_init : Inv init0 0 := by
  intro F
  induction F with
  | nil => intro _; exact ⟨[], [], by simp, by simp⟩
  | cons S F ih =>
    intro hF
    obtain ⟨Ra, Cb, hg, hl⟩ := ih (fun T hT => hF T (List.mem_cons_of_mem _ hT))
    rcases hF S List.mem_cons_self with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · refine ⟨a :: Ra, Cb, ?_, ?_⟩
      · intro T hT
        rcases List.mem_cons.mp hT with rfl | hT
        · intro i i' j j' h1 _ h
          exact h1 a List.mem_cons_self h
        · exact good_mono (fun x hx => List.mem_cons_of_mem _ hx) (fun x hx => hx) (hg T hT)
      · simp; omega
    · refine ⟨Ra, a :: Cb, ?_, ?_⟩
      · intro T hT
        rcases List.mem_cons.mp hT with rfl | hT
        · intro i i' j j' _ h2 h
          exact h2 a List.mem_cons_self h
        · exact good_mono (fun x hx => hx) (fun x hx => List.mem_cons_of_mem _ hx) (hg T hT)
      · simp; omega

theorem inv_step (A : Set (Set P)) (c : ℕ) (g : (Set P) × (Set P) × Bool) (h : Inv A c) :
    Inv (stepf A g) (c + 1) := by
  classical
  intro F hF
  by_cases hall : ∀ S ∈ F, S ∈ A
  · obtain ⟨Ra, Cb, hg, hl⟩ := h F hall
    exact ⟨Ra, Cb, hg, by omega⟩
  · push_neg at hall
    obtain ⟨S0, hS0, hS0A⟩ := hall
    have hnew : g.1 ∈ A ∧ g.2.1 ∈ A := by
      rcases hF S0 hS0 with h' | h'
      · exact absurd h' hS0A
      · exact ⟨h'.1, h'.2.1⟩
    let F' := g.1 :: g.2.1 :: F.filter (fun S => decide (S ∈ A))
    have hF' : ∀ S ∈ F', S ∈ A := by
      intro S hS
      rcases List.mem_cons.mp hS with rfl | hS
      · exact hnew.1
      rcases List.mem_cons.mp hS with rfl | hS
      · exact hnew.2
      have := (List.mem_filter.mp hS).2
      simpa using this
    obtain ⟨Ra, Cb, hg, hl⟩ := h F' hF'
    have hlt : (F.filter (fun S => decide (S ∈ A))).length < F.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨S0, hS0, by simpa using hS0A⟩
    refine ⟨Ra, Cb, ?_, ?_⟩
    · intro S hS
      by_cases hSA : S ∈ A
      · exact hg S (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_filter.mpr ⟨hS, by simpa using hSA⟩)))
      · rcases hF S hS with h' | h'
        · exact absurd h' hSA
        · obtain ⟨_, _, hz⟩ := h'
          have g1 := hg g.1 List.mem_cons_self
          have g2 := hg g.2.1 (List.mem_cons_of_mem _ List.mem_cons_self)
          rw [hz]
          cases g.2.2
          · exact good_union g1 g2
          · exact good_inter g1 g2
    · simp only [F', List.length_cons] at hl
      omega

theorem inv_fold (gs : List ((Set P) × (Set P) × Bool)) :
    ∀ (A : Set (Set P)) (c : ℕ), Inv A c → Inv (gs.foldl stepf A) (c + gs.length) := by
  induction gs with
  | nil => intro A c h; simpa using h
  | cons g gs ih =>
    intro A c h
    have := ih (stepf A g) (c + 1) (inv_step A c g h)
    simp only [List.foldl_cons, List.length_cons]
    rwa [show c + (gs.length + 1) = c + 1 + gs.length by omega]

def T : Set P := {p : Fin 5 × Fin 5 | Nat.testBit 27993251 (5 * p.1.val + p.2.val) = true}

def rowB (f g h : Fin 5 → Bool) : Bool :=
  (List.finRange 5).any (fun i => (List.finRange 5).any (fun i' =>
    i != i' && (!f i || f i') && (!g i || g i') && (!h i || h i')))

def colB (f g h : Fin 5 → Bool) : Bool :=
  (List.finRange 5).any (fun i => (List.finRange 5).any (fun i' =>
    i != i' && !(i == 4 && i' == 1) && (!f i || f i') && (!g i || g i') && (!h i || h i')))

theorem rowB_all : ∀ a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 c0 c1 c2 c3 c4 : Bool,
    rowB ![a0, a1, a2, a3, a4] ![b0, b1, b2, b3, b4] ![c0, c1, c2, c3, c4] = true := by
  decide

theorem colB_all : ∀ a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 c0 c1 c2 c3 c4 : Bool,
    colB ![a0, a1, a2, a3, a4] ![b0, b1, b2, b3, b4] ![c0, c1, c2, c3, c4] = true := by
  decide

theorem vec_eta (f : Fin 5 → Bool) : f = ![f 0, f 1, f 2, f 3, f 4] := by
  funext i; fin_cases i <;> rfl

theorem rowB_true (f g h : Fin 5 → Bool) : rowB f g h = true := by
  rw [vec_eta f, vec_eta g, vec_eta h]; exact rowB_all _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem colB_true (f g h : Fin 5 → Bool) : colB f g h = true := by
  rw [vec_eta f, vec_eta g, vec_eta h]; exact colB_all _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem T_rows : ∀ i i' : Fin 5, i ≠ i' → ∃ j : Fin 5,
    Nat.testBit 27993251 (5 * i.val + j.val) = true ∧
    Nat.testBit 27993251 (5 * i'.val + j.val) = false := by
  decide

theorem T_cols : ∀ j j' : Fin 5, j ≠ j' → ¬ (j = 4 ∧ j' = 1) → ∃ i : Fin 5,
    Nat.testBit 27993251 (5 * i.val + j.val) = true ∧
    Nat.testBit 27993251 (5 * i.val + j'.val) = false := by
  decide

theorem pad3 (L : List (Set (Fin 5))) (hL : L.length ≤ 3) :
    ∃ a1 a2 a3 : Set (Fin 5), ∀ a ∈ L, a = a1 ∨ a = a2 ∨ a = a3 := by
  match L, hL with
  | [], _ => exact ⟨Set.univ, Set.univ, Set.univ, by simp⟩
  | [x], _ => exact ⟨x, x, x, by simp⟩
  | [x, y], _ => exact ⟨x, y, y, by simp⟩
  | [x, y, z], _ => exact ⟨x, y, z, by simp⟩

theorem not_rows (Ra Cb : List (Set (Fin 5))) (hR : Ra.length ≤ 3) : ¬ Good Ra Cb T := by
  classical
  intro hG
  obtain ⟨a1, a2, a3, ha⟩ := pad3 Ra hR
  have hb := rowB_true (fun i => decide (i ∈ a1)) (fun i => decide (i ∈ a2))
    (fun i => decide (i ∈ a3))
  simp only [rowB, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at hb
  obtain ⟨i, i', ⟨⟨⟨hne, h1⟩, h2⟩, h3⟩⟩ := hb
  obtain ⟨j, hj1, hj2⟩ := T_rows i i' hne
  have key := hG i i' j j (by
    intro a haR hia
    rcases ha a haR with rfl | rfl | rfl
    · rcases h1 with h | h
      · exact absurd hia h
      · exact h
    · rcases h2 with h | h
      · exact absurd hia h
      · exact h
    · rcases h3 with h | h
      · exact absurd hia h
      · exact h) (fun b _ h => h) hj1
  have : Nat.testBit 27993251 (5 * i'.val + j.val) = true := key
  rw [hj2] at this
  exact Bool.false_ne_true this

theorem not_cols (Ra Cb : List (Set (Fin 5))) (hC : Cb.length ≤ 3) : ¬ Good Ra Cb T := by
  classical
  intro hG
  obtain ⟨a1, a2, a3, ha⟩ := pad3 Cb hC
  have hb := colB_true (fun i => decide (i ∈ a1)) (fun i => decide (i ∈ a2))
    (fun i => decide (i ∈ a3))
  simp only [colB, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at hb
  obtain ⟨j, j', ⟨⟨⟨⟨hne, hx⟩, h1⟩, h2⟩, h3⟩⟩ := hb
  have hx' : ¬ (j = 4 ∧ j' = 1) := by
    rintro ⟨rfl, rfl⟩; exact Bool.false_ne_true (hx.symm.trans (by decide))
  obtain ⟨i, hi1, hi2⟩ := T_cols j j' hne hx'
  have key := hG i i j j' (fun a _ h => h) (by
    intro a haR hia
    rcases ha a haR with rfl | rfl | rfl
    · rcases h1 with h | h
      · exact absurd hia h
      · exact h
    · rcases h2 with h | h
      · exact absurd hia h
      · exact h
    · rcases h3 with h | h
      · exact absurd hia h
      · exact h) hi1
  have : Nat.testBit 27993251 (5 * i.val + j'.val) = true := key
  rw [hi2] at this
  exact Bool.false_ne_true this

end PEqualNP.Outside.L_meta_61367_aux

open PEqualNP.Outside.L_meta_61367_aux in
theorem PEqualNP.Outside.L_meta_61367 : ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 27993251 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  rintro ⟨gs, hlen, hmem⟩
  have hinv := inv_fold gs init0 0 inv_init
  obtain ⟨Ra, Cb, hg, hl⟩ := hinv [T] (by
    intro S hS
    rw [List.mem_singleton] at hS
    subst hS
    exact hmem)
  have hT := hg T List.mem_cons_self
  simp only [List.length_singleton] at hl
  by_cases hR : Ra.length ≤ 3
  · exact not_rows Ra Cb hR hT
  · exact not_cols Ra Cb (by omega) hT
