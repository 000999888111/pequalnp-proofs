import Mathlib

namespace PEqualNP.Outside.L_meta_61381

-- The next three declarations adapt L_lib_3082 in lean/PEqualNP/Outside
-- at 8ba71e2266771d11ec36d0050ff0a775742a3d81.
private def stepOp {α : Type} (A : Set (Set α)) (g : Set α × Set α × Bool) : Set (Set α) :=
  A ∪ {u | g.1 ∈ A ∧ g.2.1 ∈ A ∧ u = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}

private lemma preserves_imp {α : Type} (p1 p2 : α) (gs : List (Set α × Set α × Bool)) :
    ∀ {A : Set (Set α)}, (∀ u ∈ A, p1 ∈ u → p2 ∈ u) →
      ∀ u ∈ gs.foldl stepOp A, p1 ∈ u → p2 ∈ u := by
  induction gs with
  | nil => intro A h; exact h
  | cons g gs ih =>
    intro A h
    apply ih
    intro u hu hp1
    rcases g with ⟨g1, g2, b⟩
    rcases hu with huA | ⟨h1, h2, rfl⟩
    · exact h u huA hp1
    · cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_union] at hp1 ⊢
        rcases hp1 with h1p | h2p
        · exact Or.inl (h g1 h1 h1p)
        · exact Or.inr (h g2 h2 h2p)
      · simp only [↓reduceIte, Set.mem_inter_iff] at hp1 ⊢
        exact ⟨h g1 h1 hp1.1, h g2 h2 hp1.2⟩

private lemma exists_leaves {α : Type} (A : Set (Set α)) (gs : List (Set α × Set α × Bool)) :
    ∀ Out : Finset (Set α), (∀ u ∈ Out, u ∈ gs.foldl stepOp A) →
      ∃ L : Finset (Set α),
        (∀ u ∈ L, u ∈ A) ∧ L.card ≤ Out.card + gs.length ∧
        (∀ u ∈ Out, u ∈ gs.foldl stepOp (L : Set (Set α))) := by
  classical
  induction gs using List.reverseRecOn with
  | nil =>
    intro Out hOut
    exact ⟨Out, hOut, by simp, fun u hu => hu⟩
  | append_singleton gs g ih =>
    intro Out hOut
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hOut
    let P := gs.foldl stepOp A
    let w : Set α := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1
    by_cases hcase : w ∈ Out ∧ g.1 ∈ P ∧ g.2.1 ∈ P ∧ w ∉ P
    · rcases hcase with ⟨hwOut, hg1P, hg2P, hwnP⟩
      let Out' : Finset (Set α) := insert g.1 (insert g.2.1 (Out.erase w))
      have hOut'_P : ∀ u ∈ Out', u ∈ P := by
        intro u hu
        simp only [Out', Finset.mem_insert, Finset.mem_erase] at hu
        rcases hu with rfl | rfl | ⟨hne, huOut⟩
        · exact hg1P
        · exact hg2P
        · rcases hOut u huOut with huP | ⟨_, _, heq⟩
          · exact huP
          · exact absurd heq hne
      obtain ⟨L, hLA, hLcard, hLcomp⟩ := ih Out' hOut'_P
      refine ⟨L, hLA, ?_, ?_⟩
      · have hc1 : Out'.card ≤ (Out.erase w).card + 2 := by
          dsimp [Out']
          have ha := Finset.card_insert_le g.1 (insert g.2.1 (Out.erase w))
          have hb := Finset.card_insert_le g.2.1 (Out.erase w)
          omega
        have hc2 : (Out.erase w).card + 1 = Out.card := Finset.card_erase_add_one hwOut
        rw [List.length_append, List.length_singleton]
        omega
      · intro u huOut
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        by_cases huw : u = w
        · subst huw
          have h1 : g.1 ∈ gs.foldl stepOp (L : Set (Set α)) :=
            hLcomp g.1 (Finset.mem_insert_self _ _)
          have h2 : g.2.1 ∈ gs.foldl stepOp (L : Set (Set α)) :=
            hLcomp g.2.1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          exact Or.inr ⟨h1, h2, rfl⟩
        · have hu' : u ∈ Out' :=
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huw, huOut⟩))
          exact Or.inl (hLcomp u hu')
    · have hOut_P : ∀ u ∈ Out, u ∈ P := by
        intro u hu
        rcases hOut u hu with huP | ⟨hg1, hg2, rfl⟩
        · exact huP
        · by_contra hwnP
          exact hcase ⟨hu, hg1, hg2, hwnP⟩
      obtain ⟨L, hLA, hLcard, hLcomp⟩ := ih Out hOut_P
      refine ⟨L, hLA, ?_, ?_⟩
      · rw [List.length_append, List.length_singleton]; omega
      · intro u hu
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact Or.inl (hLcomp u hu)

private def pack (a b c : Bool) : Nat :=
  (if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0)

private lemma pack_bound : ∀ a b c : Bool, pack a b c < 8 := by decide

private def code (f : Fin 3 → Bool) : Fin 8 :=
  ⟨pack (f 0) (f 1) (f 2), pack_bound ..⟩

private lemma code_bit (f : Fin 3 → Bool) (i : Fin 3) : (code f).val.testBit i.val = f i := by
  have h0 : ∀ a b c : Bool, (pack a b c).testBit 0 = a := by decide
  have h1 : ∀ a b c : Bool, (pack a b c).testBit 1 = b := by decide
  have h2 : ∀ a b c : Bool, (pack a b c).testBit 2 = c := by decide
  fin_cases i
  · exact h0 ..
  · exact h1 ..
  · exact h2 ..

private lemma code_imp {f g : Fin 3 → Bool} (h : (code f).val &&& (code g).val = (code f).val)
    (i : Fin 3) (hi : f i = true) : g i = true := by
  have hb := congrArg (fun n : Nat => n.testBit i.val) h
  simpa only [Nat.testBit_and, code_bit, hi, Bool.true_and] using hb

private def incomparable (a : Fin 8) : Finset (Fin 8) :=
  Finset.univ.filter (fun b => a.val &&& b.val ≠ a.val ∧ b.val &&& a.val ≠ b.val)

private lemma incomparable_bound : ∀ a : Fin 8, (incomparable a).card ≤ 3 := by decide

private lemma needs_four (M : Fin 5 → Fin 5 → Bool) (q : Fin 5)
    (different : ∀ i j, i ≠ j → ∃ k, M i k ≠ M j k)
    (isolated : ∀ i, i ≠ q → (∃ k, M q k = true ∧ M i k = false) ∧
      (∃ k, M i k = true ∧ M q k = false))
    {X : Type} [Fintype X] (S : Fin 5 → X → Prop)
    (mono : ∀ i j, (∀ x, S i x → S j x) → ∀ k, M i k = true → M j k = true) :
    4 ≤ Fintype.card X := by
  classical
  by_contra! hn
  let e : X ↪ Fin 3 := (Fintype.equivFin X).toEmbedding.trans (Fin.castLEEmb (by omega))
  let f (i : Fin 5) (k : Fin 3) : Bool := decide (∃ x, e x = k ∧ S i x)
  let c (i : Fin 5) : Fin 8 := code (f i)
  have bit_iff (i : Fin 5) (x : X) : f i (e x) = true ↔ S i x := by
    simp only [f, decide_eq_true_eq]
    exact ⟨fun ⟨y, hy, hs⟩ => e.injective hy ▸ hs, fun hs => ⟨x, rfl, hs⟩⟩
  have cm (i j : Fin 5) (h : (c i).val &&& (c j).val = (c i).val) :
      ∀ k, M i k = true → M j k = true := by
    apply mono i j
    intro x hx
    exact (bit_iff j x).mp (code_imp h (e x) ((bit_iff i x).mpr hx))
  have cinj : Function.Injective c := by
    intro i j he
    by_contra hne
    obtain ⟨k, hk⟩ := different i j hne
    have h₁ := cm i j (by rw [he]; simp) k
    have h₂ := cm j i (by rw [he]; simp) k
    cases hi : M i k <;> cases hj : M j k <;> simp_all
  let others := (Finset.univ : Finset (Fin 5)).erase q
  have hcard : others.card = 4 := by simp [others, Finset.card_erase_of_mem]
  have hsub : others.map ⟨c, cinj⟩ ⊆ incomparable (c q) := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hb
    have hne : i ≠ q := (Finset.mem_erase.mp hi).1
    obtain ⟨⟨k, hqk, hik⟩, ⟨l, hil, hql⟩⟩ := isolated i hne
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro he
      have := cm q i he k hqk
      simp_all
    · intro he
      have := cm i q he l hil
      simp_all
  have hc := Finset.card_le_card hsub
  rw [Finset.card_map, hcard] at hc
  have := incomparable_bound (c q)
  omega

private def mat (i j : Fin 5) : Bool := Nat.testBit 31172771 (5 * i.val + j.val)

private lemma row_different : ∀ i j : Fin 5, i ≠ j → ∃ k : Fin 5, mat i k ≠ mat j k := by
  decide

private lemma col_different : ∀ i j : Fin 5, i ≠ j → ∃ k : Fin 5, mat k i ≠ mat k j := by
  decide

private lemma row_isolated : ∀ i : Fin 5, i ≠ 2 →
    (∃ k : Fin 5, mat 2 k = true ∧ mat i k = false) ∧
    (∃ k : Fin 5, mat i k = true ∧ mat 2 k = false) := by decide

private lemma col_isolated : ∀ i : Fin 5, i ≠ 1 →
    (∃ k : Fin 5, mat k 1 = true ∧ mat k i = false) ∧
    (∃ k : Fin 5, mat k i = true ∧ mat k 1 = false) := by decide

private abbrev T := Set (Fin 5 × Fin 5)

private def row (u : T) : Prop := ∃ a : Set (Fin 5), u = {p | p.1 ∈ a}
private def col (u : T) : Prop := ∃ a : Set (Fin 5), u = {p | p.2 ∈ a}
private def target : T := {p | mat p.1 p.2 = true}

private lemma lower (gs : List (T × T × Bool))
    (ht : target ∈ gs.foldl stepOp {u | row u ∨ col u}) : 7 ≤ gs.length := by
  classical
  obtain ⟨L, hfree, hlen, hreach⟩ := exists_leaves {u | row u ∨ col u} gs {target} (by simpa using ht)
  have hr := hreach target (Finset.mem_singleton_self target)
  have hcol (u : T) (hu : u ∈ L) (hn : ¬ row u) : col u := (hfree u hu).resolve_left hn
  let R := L.filter row
  let C := L.filter (fun u => ¬ row u)
  have hsum : R.card + C.card = L.card := Finset.card_filter_add_card_filter_not (s := L) row
  have hR : 4 ≤ Fintype.card (↥R) := by
    apply needs_four mat 2 row_different row_isolated (fun i (u : R) => (i, 0) ∈ (u : T))
    intro i j himp k hk
    refine preserves_imp (i,k) (j,k) gs (A := (L : Set T)) ?_ target hr hk
    intro u hu hp
    by_cases h : row u
    · have hcoord := himp (⟨u, Finset.mem_filter.mpr ⟨hu, h⟩⟩ : R)
      obtain ⟨a, rfl⟩ := h
      exact hcoord hp
    · obtain ⟨a, rfl⟩ := hcol u hu h
      exact hp
  have hC : 4 ≤ Fintype.card (↥C) := by
    apply needs_four (fun i j => mat j i) 1 col_different col_isolated (fun i (u : C) => (0, i) ∈ (u : T))
    intro i j himp k hk
    refine preserves_imp (k,i) (k,j) gs (A := (L : Set T)) ?_ target hr hk
    intro u hu hp
    by_cases h : row u
    · obtain ⟨a, rfl⟩ := h
      exact hp
    · have hcoord := himp (⟨u, Finset.mem_filter.mpr ⟨hu, h⟩⟩ : C)
      obtain ⟨a, rfl⟩ := hcol u hu h
      exact hcoord hp
  rw [Fintype.card_coe] at hR hC
  rw [Finset.card_singleton] at hlen
  omega

end PEqualNP.Outside.L_meta_61381

theorem PEqualNP.Outside.L_meta_61381 :
    ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
      gs.length ≤ 6 ∧
      {p : Fin 5 × Fin 5 | Nat.testBit 31172771 (5 * p.1.val + p.2.val) = true} ∈
        gs.foldl
          (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
            A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
          {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  rintro ⟨gs, hs, ht⟩
  have hl := PEqualNP.Outside.L_meta_61381.lower gs ht
  omega
