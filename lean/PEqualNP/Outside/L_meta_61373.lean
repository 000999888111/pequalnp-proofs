import Mathlib.Data.Set.Basic
import Mathlib.Data.List.Induction

namespace PEqualNP.Outside.L_meta_61373

abbrev U := Fin 5 × Fin 5

abbrev Gate := Set U × Set U × Bool

def Free : Set (Set U) :=
  {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}

def step (A : Set (Set U)) (g : Gate) : Set (Set U) :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}

def Mono (L : List (Set U)) (X : Set U) : Prop :=
  ∀ p q : U, (∀ t ∈ L, p ∈ t → q ∈ t) → p ∈ X → q ∈ X

theorem mono_inter {L : List (Set U)} {X Y : Set U} (hX : Mono L X) (hY : Mono L Y) :
    Mono L (X ∩ Y) :=
  fun p q h hp => ⟨hX p q h hp.1, hY p q h hp.2⟩

theorem mono_union {L : List (Set U)} {X Y : Set U} (hX : Mono L X) (hY : Mono L Y) :
    Mono L (X ∪ Y) :=
  fun p q h hp => hp.elim (fun h1 => Or.inl (hX p q h h1)) (fun h2 => Or.inr (hY p q h h2))

theorem key : ∀ (gs : List Gate) (Xs : List (Set U)),
    (∀ X ∈ Xs, X ∈ gs.foldl step Free) →
    ∃ L : List (Set U), (∀ t ∈ L, t ∈ Free) ∧ L.length ≤ gs.length + Xs.length ∧
      ∀ X ∈ Xs, Mono L X := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro Xs h
    exact ⟨Xs, fun t ht => h t ht, by simp, fun X hX p q hpq hp => hpq X hX hp⟩
  | append_singleton gs g ih =>
    intro Xs h
    rw [List.foldl_append] at h
    simp only [List.foldl_cons, List.foldl_nil] at h
    by_cases hall : ∀ X ∈ Xs, X ∈ gs.foldl step Free
    · obtain ⟨L, hL, hlen, hm⟩ := ih Xs hall
      refine ⟨L, hL, ?_, hm⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · classical
      obtain ⟨X0, hne⟩ := not_forall.mp hall
      obtain ⟨hX0, hX0A⟩ := Classical.not_imp.mp hne
      have h0 : X0 ∈ gs.foldl step Free ∨ (g.1 ∈ gs.foldl step Free ∧ g.2.1 ∈ gs.foldl step Free ∧
          X0 = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)) := h X0 hX0
      rcases h0 with h0 | ⟨h1, h2, _⟩
      · exact absurd h0 hX0A
      · have hYs : ∀ Y ∈ g.1 :: g.2.1 :: Xs.filter (fun X => decide (X ∈ gs.foldl step Free)),
            Y ∈ gs.foldl step Free := by
          intro Y hY
          rcases List.mem_cons.mp hY with rfl | hY
          · exact h1
          · rcases List.mem_cons.mp hY with rfl | hY
            · exact h2
            · exact of_decide_eq_true (List.mem_filter.mp hY).2
        obtain ⟨L, hL, hlen, hm⟩ := ih _ hYs
        have hlt : (Xs.filter (fun X => decide (X ∈ gs.foldl step Free))).length < Xs.length := by
          apply List.length_filter_lt_length_iff_exists.mpr
          exact ⟨X0, hX0, by simpa using hX0A⟩
        refine ⟨L, hL, ?_, ?_⟩
        · simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
          omega
        · intro X hX
          by_cases hXA : X ∈ gs.foldl step Free
          · apply hm X
            apply List.mem_cons_of_mem
            apply List.mem_cons_of_mem
            exact List.mem_filter.mpr ⟨hX, decide_eq_true hXA⟩
          · have hx : X ∈ gs.foldl step Free ∨ (g.1 ∈ gs.foldl step Free ∧
                g.2.1 ∈ gs.foldl step Free ∧
                X = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)) := h X hX
            rcases hx with hx | ⟨_, _, hz⟩
            · exact absurd hx hXA
            · have m1 := hm g.1 (List.mem_cons_self ..)
              have m2 := hm g.2.1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              rw [hz]
              split
              · exact mono_inter m1 m2
              · exact mono_union m1 m2

def tb (m : Nat) (i : Fin 5) : Bool := Nat.testBit m i.val

theorem mask5 : ∀ b0 b1 b2 b3 b4 : Bool, ∃ m : Fin 32,
    Nat.testBit m.val 0 = b0 ∧ Nat.testBit m.val 1 = b1 ∧ Nat.testBit m.val 2 = b2 ∧
    Nat.testBit m.val 3 = b3 ∧ Nat.testBit m.val 4 = b4 := by decide

theorem mask_surj (f : Fin 5 → Bool) : ∃ m : Fin 32, ∀ r : Fin 5, tb m.val r = f r := by
  obtain ⟨m, h0, h1, h2, h3, h4⟩ := mask5 (f 0) (f 1) (f 2) (f 3) (f 4)
  refine ⟨m, fun r => ?_⟩
  match r with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨4, _⟩ => exact h4
  | ⟨n + 5, h⟩ => exact absurd h (by omega)

def Rset (m : Fin 32) : Set U := {p | tb m.val p.1 = true}

def Cset (m : Fin 32) : Set U := {p | tb m.val p.2 = true}

theorem free_cases {t : Set U} (ht : t ∈ Free) :
    (∃ m : Fin 32, t = Rset m) ∨ (∃ m : Fin 32, t = Cset m) := by
  classical
  rcases ht with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · obtain ⟨m, hm⟩ := mask_surj (fun r => decide (r ∈ a))
    refine Or.inl ⟨m, ?_⟩
    ext p
    simp [Rset, hm]
  · obtain ⟨m, hm⟩ := mask_surj (fun r => decide (r ∈ a))
    refine Or.inr ⟨m, ?_⟩
    ext p
    simp [Cset, hm]

theorem split_masks : ∀ L : List (Set U), (∀ t ∈ L, t ∈ Free) →
    ∃ mr mc : List (Fin 32), mr.length + mc.length ≤ L.length ∧
      ∀ t ∈ L, (∃ m ∈ mr, t = Rset m) ∨ (∃ m ∈ mc, t = Cset m) := by
  intro L
  induction L with
  | nil =>
    intro _
    exact ⟨[], [], by simp, by simp⟩
  | cons t L ih =>
    intro h
    obtain ⟨mr, mc, hlen, hcov⟩ := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    rcases free_cases (h t (List.mem_cons_self ..)) with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨m :: mr, mc, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · intro s hs
        rcases List.mem_cons.mp hs with hs | hs
        · exact Or.inl ⟨m, List.mem_cons_self .., hs.trans hm⟩
        · rcases hcov s hs with ⟨m', hm', e⟩ | ⟨m', hm', e⟩
          · exact Or.inl ⟨m', List.mem_cons_of_mem _ hm', e⟩
          · exact Or.inr ⟨m', hm', e⟩
    · refine ⟨mr, m :: mc, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · intro s hs
        rcases List.mem_cons.mp hs with hs | hs
        · exact Or.inr ⟨m, List.mem_cons_self .., hs.trans hm⟩
        · rcases hcov s hs with ⟨m', hm', e⟩ | ⟨m', hm', e⟩
          · exact Or.inl ⟨m', hm', e⟩
          · exact Or.inr ⟨m', List.mem_cons_of_mem _ hm', e⟩

theorem three : ∀ ms : List (Fin 32), ms.length ≤ 3 →
    ∃ m1 m2 m3 : Fin 32, ∀ m ∈ ms, m = m1 ∨ m = m2 ∨ m = m3 := by
  intro ms h
  match ms, h with
  | [], _ => exact ⟨0, 0, 0, by simp⟩
  | [a], _ => exact ⟨a, a, a, by simp⟩
  | [a, b], _ => exact ⟨a, b, b, by simp⟩
  | [a, b, c], _ => exact ⟨a, b, c, by simp⟩
  | _ :: _ :: _ :: _ :: _, h =>
    simp only [List.length_cons] at h
    omega

def TS (N : Nat) : Set U := {p : U | Nat.testBit N (5 * p.1.val + p.2.val) = true}

theorem main (N : Nat) (niR niC : List (Fin 5 × Fin 5))
    (hR : ∀ x ∈ niR, ∃ c : Fin 5, Nat.testBit N (5 * x.1.val + c.val) = true ∧
      Nat.testBit N (5 * x.2.val + c.val) = false)
    (hC : ∀ x ∈ niC, ∃ r : Fin 5, Nat.testBit N (5 * r.val + x.1.val) = true ∧
      Nat.testBit N (5 * r.val + x.2.val) = false)
    (cR : ∀ m1 m2 m3 : Fin 32, ∃ x ∈ niR, (tb m1.val x.1 = true → tb m1.val x.2 = true) ∧
      (tb m2.val x.1 = true → tb m2.val x.2 = true) ∧ (tb m3.val x.1 = true → tb m3.val x.2 = true))
    (cC : ∀ m1 m2 m3 : Fin 32, ∃ x ∈ niC, (tb m1.val x.1 = true → tb m1.val x.2 = true) ∧
      (tb m2.val x.1 = true → tb m2.val x.2 = true) ∧ (tb m3.val x.1 = true → tb m3.val x.2 = true)) :
    ¬ ∃ gs : List Gate, gs.length ≤ 6 ∧ TS N ∈ gs.foldl step Free := by
  rintro ⟨gs, hlen, hT⟩
  obtain ⟨L, hL, hLlen, hm⟩ := key gs [TS N] (fun X hX => by
    rcases List.mem_singleton.mp hX with rfl
    exact hT)
  have hM : Mono L (TS N) := hm _ (List.mem_singleton.mpr rfl)
  obtain ⟨mr, mc, hlen2, hcov⟩ := split_masks L hL
  have h34 : mr.length ≤ 3 ∨ mc.length ≤ 3 := by
    simp only [List.length_cons, List.length_nil] at hLlen
    omega
  rcases h34 with h3 | h3
  · obtain ⟨m1, m2, m3, h123⟩ := three mr h3
    obtain ⟨x, hx, i1, i2, i3⟩ := cR m1 m2 m3
    obtain ⟨c, hc1, hc2⟩ := hR x hx
    have hq : (x.2, c) ∈ TS N := by
      refine hM (x.1, c) (x.2, c) ?_ hc1
      intro t ht hp
      rcases hcov t ht with ⟨m, hmm, rfl⟩ | ⟨m, hmm, rfl⟩
      · rcases h123 m hmm with rfl | rfl | rfl
        · exact i1 hp
        · exact i2 hp
        · exact i3 hp
      · exact hp
    have hq' : Nat.testBit N (5 * x.2.val + c.val) = true := hq
    rw [hc2] at hq'
    exact Bool.false_ne_true hq'
  · obtain ⟨m1, m2, m3, h123⟩ := three mc h3
    obtain ⟨x, hx, i1, i2, i3⟩ := cC m1 m2 m3
    obtain ⟨r, hr1, hr2⟩ := hC x hx
    have hq : (r, x.2) ∈ TS N := by
      refine hM (r, x.1) (r, x.2) ?_ hr1
      intro t ht hp
      rcases hcov t ht with ⟨m, hmm, rfl⟩ | ⟨m, hmm, rfl⟩
      · exact hp
      · rcases h123 m hmm with rfl | rfl | rfl
        · exact i1 hp
        · exact i2 hp
        · exact i3 hp
    have hq' : Nat.testBit N (5 * r.val + x.2.val) = true := hq
    rw [hr2] at hq'
    exact Bool.false_ne_true hq'

end PEqualNP.Outside.L_meta_61373

theorem PEqualNP.Outside.L_meta_61373 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 31107235 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) :=
  PEqualNP.Outside.L_meta_61373.main 31107235 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 2), (2, 0), (2, 1), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (4, 0), (4, 1), (4, 2), (4, 3)] [(0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 2), (1, 3), (1, 4), (2, 1), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 4), (4, 1), (4, 3)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
