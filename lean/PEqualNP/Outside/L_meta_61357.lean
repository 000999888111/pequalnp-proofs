import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61357

abbrev Table := Set (Fin 5 × Fin 5)
abbrev Gate := Table × Table × Bool

def step (A : Set Table) (g : Gate) : Set Table :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}

lemma foldl_step_preserves_imp (p1 p2 : Fin 5 × Fin 5) (gs : List Gate) :
    ∀ {A : Set (Table)}, (∀ u ∈ A, p1 ∈ u → p2 ∈ u) →
      ∀ u ∈ gs.foldl step A, p1 ∈ u → p2 ∈ u := by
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

lemma exists_leaf_finset (A : Set (Table)) (gs : List Gate) :
    ∀ Out : Finset (Table), (∀ u ∈ Out, u ∈ gs.foldl step A) →
      ∃ L : Finset (Table),
        (∀ u ∈ L, u ∈ A) ∧
        L.card ≤ Out.card + gs.length ∧
        (∀ u ∈ Out, u ∈ gs.foldl step (L : Set (Table))) := by
  classical
  induction gs using List.reverseRecOn with
  | nil =>
    intro Out hOut
    exact ⟨Out, hOut, by simp, fun u hu => hu⟩
  | append_singleton gs g ih =>
    intro Out hOut
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hOut
    let P := gs.foldl step A
    let w : Table := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1
    by_cases hcase : w ∈ Out ∧ g.1 ∈ P ∧ g.2.1 ∈ P ∧ w ∉ P
    · rcases hcase with ⟨hwOut, hg1P, hg2P, hwnP⟩
      let Out' : Finset (Table) := insert g.1 (insert g.2.1 (Out.erase w))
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
          have h1 : g.1 ∈ gs.foldl step (L : Set (Table)) :=
            hLcomp g.1 (Finset.mem_insert_self _ _)
          have h2 : g.2.1 ∈ gs.foldl step (L : Set (Table)) :=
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


lemma trace {A : Set Table} {gs : List Gate} {t : Table} (ht : t ∈ gs.foldl step A) :
    ∃ bs : Finset Table, (∀ b ∈ bs, b ∈ A) ∧ bs.card ≤ 1 + gs.length ∧
      ∀ p q : Fin 5 × Fin 5, (∀ b ∈ bs, p ∈ b → q ∈ b) → p ∈ t → q ∈ t := by
  classical
  obtain ⟨bs, hA, hc, hOut⟩ := exists_leaf_finset A gs {t} (by simpa using ht)
  refine ⟨bs, hA, by simpa only [Finset.card_singleton] using hc, ?_⟩
  intro p q hpq
  exact foldl_step_preserves_imp p q gs (A := (bs : Set Table)) hpq t
    (hOut t (Finset.mem_singleton_self t))

abbrev Bits := Bool × Bool × Bool

abbrev Below (a b : Bits) : Prop :=
  (a.1 = true → b.1 = true) ∧
  (a.2.1 = true → b.2.1 = true) ∧ (a.2.2 = true → b.2.2 = true)

def chainColor (a : Bits) : Fin 3 :=
  if a.1 = false ∧ a.2.1 = true then 1
  else if a.2.1 = false ∧ a.2.2 = true then 2 else 0

lemma sameChain : ∀ a b : Bits, chainColor a = chainColor b → Below a b ∨ Below b a := by
  intro ⟨a,b,c⟩ ⟨d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

lemma comparablePair (f : Fin 4 → Bits) :
    ∃ i j : Fin 4, i ≠ j ∧ Below (f i) (f j) := by
  by_contra hn
  have hinj : Function.Injective (fun i => chainColor (f i)) := by
    intro i j heq
    by_contra hne
    rcases sameChain (f i) (f j) heq with hle | hle
    · exact hn ⟨i, j, hne, hle⟩
    · exact hn ⟨j, i, Ne.symm hne, hle⟩
  have hle := Fintype.card_le_of_injective (fun i => chainColor (f i)) hinj
  simp at hle

lemma coverThree (d : Table) (l : List Table) (h : l.length ≤ 3) :
    ∃ x y z : Table, ∀ t ∈ l, t = x ∨ t = y ∨ t = z := by
  cases l with
  | nil => exact ⟨d, d, d, by simp⟩
  | cons x l =>
    cases l with
    | nil => exact ⟨x, d, d, by simp⟩
    | cons y l =>
      cases l with
      | nil => exact ⟨x, y, d, by simp⟩
      | cons z l =>
        cases l with
        | nil => exact ⟨x, y, z, by simp⟩
        | cons w l =>
          simp at h
          omega

lemma fourInputs (S : Finset Table) (f : Fin 4 → Table → Prop)
    (hapart : ∀ i j : Fin 4, i ≠ j → ∃ t ∈ S, f i t ∧ ¬ f j t) : 4 ≤ S.card := by
  classical
  by_contra hsmall
  have hlen : S.toList.length ≤ 3 := by
    simpa using (show S.card ≤ 3 by omega)
  obtain ⟨x, y, z, hcover⟩ := coverThree ∅ S.toList hlen
  let sig (i : Fin 4) : Bits := (decide (f i x), decide (f i y), decide (f i z))
  obtain ⟨i, j, hij, hle⟩ := comparablePair sig
  obtain ⟨t, ht, hi, hj⟩ := hapart i j hij
  rcases hcover t (by simpa using ht) with hx | hy | hz
  · subst t
    exact hj ((show f i x → f j x by simpa [sig] using hle.1) hi)
  · subst t
    exact hj ((show f i y → f j y by simpa [sig] using hle.2.1) hi)
  · subst t
    exact hj ((show f i z → f j z by simpa [sig] using hle.2.2) hi)

def target : Table :=
  {p | Nat.testBit 31275233 (5 * p.1.val + p.2.val) = true}

lemma rowsApart : ∀ i j : Fin 4, i ≠ j →
    ∃ k : Fin 5, (i.succ, k) ∈ target ∧ (j.succ, k) ∉ target := by
  unfold target
  decide

lemma colsApart : ∀ i j : Fin 4, i ≠ j →
    ∃ k : Fin 5, (k, i.castSucc) ∈ target ∧ (k, j.castSucc) ∉ target := by
  unfold target
  decide

def RowSet (t : Table) : Prop := ∃ a : Set (Fin 5), t = {p | p.1 ∈ a}

def ColSet (t : Table) : Prop := ∃ a : Set (Fin 5), t = {p | p.2 ∈ a}

lemma rowConst {t : Table} (h : RowSet t) (i j k : Fin 5) :
    (i,j) ∈ t ↔ (i,k) ∈ t := by
  obtain ⟨a, rfl⟩ := h
  rfl

lemma colConst {t : Table} (h : ColSet t) (i j k : Fin 5) :
    (i,k) ∈ t ↔ (j,k) ∈ t := by
  obtain ⟨a, rfl⟩ := h
  rfl

lemma axisFour (S : Finset Table) (keep : Table → Prop) [DecidablePred keep]
    (point : Fin 4 → Fin 5 → Fin 5 × Fin 5)
    (hkeep : ∀ t ∈ S, keep t → ∀ i j k, point i j ∈ t ↔ point i k ∈ t)
    (hdrop : ∀ t ∈ S, ¬ keep t → ∀ i j k, point i k ∈ t ↔ point j k ∈ t)
    (hapart : ∀ i j, i ≠ j → ∃ k, point i k ∈ target ∧ point j k ∉ target)
    (hmono : ∀ p q : Fin 5 × Fin 5, (∀ t ∈ S, p ∈ t → q ∈ t) →
      p ∈ target → q ∈ target) :
    4 ≤ (S.filter keep).card := by
  classical
  apply fourInputs _ (fun i t => point i 0 ∈ t)
  intro i j hne
  by_contra hn
  obtain ⟨k, hi, hj⟩ := hapart i j hne
  apply hj
  refine hmono _ _ ?_ hi
  intro t ht hti
  by_cases hkt : keep t
  · have h0 := (hkeep t ht hkt i k 0).mp hti
    have h1 : point j 0 ∈ t := by
      by_contra h
      exact hn ⟨t, Finset.mem_filter.mpr ⟨ht, hkt⟩, h0, h⟩
    exact (hkeep t ht hkt j 0 k).mp h1
  · exact (hdrop t ht hkt i j k).mp hti

lemma impossible (gs : List Gate) (hlen : gs.length ≤ 6)
    (ht : target ∈ gs.foldl step {t | RowSet t ∨ ColSet t}) : False := by
  classical
  obtain ⟨S, hS, hsize, hmono⟩ := trace ht
  have hrow : 4 ≤ (S.filter RowSet).card :=
    axisFour S RowSet (fun i k => (i.succ, k))
      (fun _ _ hr i j k => rowConst hr i.succ j k)
      (fun t h hn i j k => colConst ((hS t h : RowSet t ∨ ColSet t).resolve_left hn) i.succ j.succ k)
      rowsApart hmono
  have hcol : 4 ≤ (S.filter (fun t => ¬ RowSet t)).card :=
    axisFour S (fun t => ¬ RowSet t) (fun i k => (k, i.castSucc))
      (fun t h hn i j k => colConst ((hS t h : RowSet t ∨ ColSet t).resolve_left hn) j k i.castSucc)
      (fun _ _ hn i j k => rowConst (Classical.byContradiction hn) k i.castSucc j.castSucc)
      colsApart hmono
  have heq : (S.filter RowSet).card + (S.filter (fun t => ¬ RowSet t)).card = S.card :=
    Finset.card_filter_add_card_filter_not RowSet
  omega

end PEqualNP.Outside.L_meta_61357

theorem PEqualNP.Outside.L_meta_61357 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 31275233 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  rintro ⟨gs, hlen, ht⟩
  exact PEqualNP.Outside.L_meta_61357.impossible gs hlen ht
