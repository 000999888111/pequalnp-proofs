import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic

namespace PEqualNP.Outside.L_meta_61247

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

def forest (Q : Finset Table → Table → Prop) (L O : Finset Table) : Prop :=
  ∃ f : Table → Finset Table,
    (∀ u ∈ O, Q (f u) u) ∧ (O.biUnion f = L) ∧
    ∀ u ∈ O, ∀ v ∈ O, u ≠ v → Disjoint (f u) (f v)

lemma mergeForest (Q : Finset Table → Table → Prop) (L rest : Finset Table)
    (a b w : Table) (hab : a ≠ b) (ha : a ∉ rest) (hb : b ∉ rest) (hw : w ∉ rest)
    (hmerge : ∀ c d, Disjoint c d → Q c a → Q d b → Q (c ∪ d) w)
    (h : forest Q L (insert a (insert b rest))) : forest Q L (insert w rest) := by
  classical
  obtain ⟨f, hq, hcov, hd⟩ := h
  let old := insert a (insert b rest)
  have hA : a ∈ old := Finset.mem_insert_self _ _
  have hB : b ∈ old := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hR {u} (hu : u ∈ rest) : u ∈ old :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
  let merged (u : Table) := if u = w then f a ∪ f b else f u
  have hrest {u : Table} (hu : u ∈ rest) : merged u = f u := by
    have hne : u ≠ w := fun e => hw (e ▸ hu)
    simp only [merged, ite_eq_right hne]
  have hself : merged w = f a ∪ f b := ite_eq_left rfl
  have hother {u} (hu : u ∈ rest) : Disjoint (f a ∪ f b) (f u) := by
    have hau : a ≠ u := fun e => ha (e ▸ hu)
    have hbu : b ≠ u := fun e => hb (e ▸ hu)
    exact Finset.disjoint_union_left.mpr ⟨hd a hA u (hR hu) hau, hd b hB u (hR hu) hbu⟩
  refine ⟨merged, ?_, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · rw [hself]
      exact hmerge (f a) (f b) (hd a hA b hB hab) (hq a hA) (hq b hB)
    · rw [hrest hu]
      exact hq u (hR hu)
  · have hr : rest.biUnion merged = rest.biUnion f := by
      apply Finset.biUnion_congr rfl
      intro u hu
      exact hrest hu
    rw [Finset.biUnion_insert, hself, hr, ← hcov,
      Finset.biUnion_insert, Finset.biUnion_insert, Finset.union_assoc]
  · intro u hu v hv huv
    rcases Finset.mem_insert.mp hu with huw | hur
    · rcases Finset.mem_insert.mp hv with hvw | hvr
      · exact False.elim (huv (huw.trans hvw.symm))
      · rw [huw, hself, hrest hvr]
        exact hother hvr
    · rcases Finset.mem_insert.mp hv with hvw | hvr
      · rw [hvw, hrest hur, hself]
        exact (hother hur).symm
      · rw [hrest hur, hrest hvr]
        exact hd u (hR hur) v (hR hvr) huv

lemma tightForest (Q : Finset Table → Table → Prop) (L : Finset Table)
    (hleaf : ∀ t ∈ L, Q {t} t)
    (hjoin : ∀ (s t : Finset Table) (a b : Table) (op : Bool),
      Disjoint s t → Q s a → Q t b → Q (s ∪ t) (if op then a ∩ b else a ∪ b))
    (gs : List Gate) : ∀ Out : Finset Table,
      (∀ u ∈ Out, u ∈ gs.foldl step (L : Set Table)) →
      L.card = Out.card + gs.length →
      (∀ L' : Finset Table, L' ⊆ L →
        (∀ u ∈ Out, u ∈ gs.foldl step (L' : Set Table)) → L.card ≤ L'.card) →
      forest Q L Out := by
  classical
  induction gs using List.reverseRecOn with
  | nil =>
    intro Out hOut hTight _
    have hsub : Out ⊆ L := fun u hu => hOut u hu
    have heq : Out = L := Finset.eq_of_subset_of_card_le hsub (by simp at hTight; omega)
    subst Out
    refine ⟨fun u => {u}, hleaf, ?_, ?_⟩
    · ext u
      simp
    · intro u _ v _ huv
      simpa using huv
  | append_singleton gs g ih =>
    intro Out hOut hTight hMin
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hOut
    let P := gs.foldl step (L : Set Table)
    let w : Table := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1
    have hnot_all_P : ¬ (∀ u ∈ Out, u ∈ P) := by
      intro hall
      obtain ⟨L', hL'sub, hL'card, hL'comp⟩ := exists_leaf_finset (L : Set Table) gs Out hall
      have hsub : L' ⊆ L := fun u hu => hL'sub u hu
      have hcomp : ∀ u ∈ Out, u ∈ (gs ++ [g]).foldl step (L' : Set Table) := by
        intro u hu
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact Or.inl (hL'comp u hu)
      have hge := hMin L' hsub hcomp
      rw [List.length_append, List.length_singleton] at hTight
      omega
    have hcase : w ∈ Out ∧ g.1 ∈ P ∧ g.2.1 ∈ P ∧ w ∉ P := by
      by_contra hnc
      apply hnot_all_P
      intro u hu
      rcases hOut u hu with huP | ⟨hg1, hg2, rfl⟩
      · exact huP
      · by_contra hwnP
        exact hnc ⟨hu, hg1, hg2, hwnP⟩
    rcases hcase with ⟨hwOut, hg1P, hg2P, hwnP⟩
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
    have hMin' : ∀ L' : Finset (Table), L' ⊆ L →
        (∀ u ∈ Out', u ∈ gs.foldl step (L' : Set Table)) → L.card ≤ L'.card := by
      intro L' hL'sub hL'comp
      apply hMin L' hL'sub
      intro u huOut
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases huw : u = w
      · subst huw
        exact Or.inr ⟨hL'comp g.1 (Finset.mem_insert_self _ _),
          hL'comp g.2.1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), rfl⟩
      · exact Or.inl (hL'comp u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huw, huOut⟩))))
    have hOut'_card_ge : Out.card + 1 ≤ Out'.card := by
      obtain ⟨L', hL'sub, hL'card, hL'comp⟩ := exists_leaf_finset (L : Set Table) gs Out' hOut'_P
      have hge := hMin' L' (fun u hu => hL'sub u hu) hL'comp
      rw [List.length_append, List.length_singleton] at hTight
      omega
    have herase_card : (Out.erase w).card + 1 = Out.card := Finset.card_erase_add_one hwOut
    have hOut'_card_le : Out'.card ≤ (Out.erase w).card + 2 := by
      dsimp [Out']
      have ha := Finset.card_insert_le g.1 (insert g.2.1 (Out.erase w))
      have hb := Finset.card_insert_le g.2.1 (Out.erase w)
      omega
    have hOut'_card : Out'.card = Out.card + 1 := by omega
    have hTight' : L.card = Out'.card + gs.length := by
      rw [List.length_append, List.length_singleton] at hTight; omega
    have hg1_ne_g2 : g.1 ≠ g.2.1 := by
      intro heq
      have hle : Out'.card ≤ (Out.erase w).card + 1 := by
        dsimp [Out']; rw [heq, Finset.insert_idem]
        exact Finset.card_insert_le _ _
      omega
    have hg1_nmem : g.1 ∉ Out.erase w := by
      intro hmem
      have hle : Out'.card ≤ (Out.erase w).card + 1 := by
        dsimp [Out']
        have h1 : g.1 ∈ insert g.2.1 (Out.erase w) := Finset.mem_insert_of_mem hmem
        rw [Finset.insert_eq_of_mem h1]
        exact Finset.card_insert_le _ _
      omega
    have hg2_nmem : g.2.1 ∉ Out.erase w := by
      intro hmem
      have hle : Out'.card ≤ (Out.erase w).card + 1 := by
        dsimp [Out']
        rw [Finset.insert_eq_of_mem hmem]
        exact Finset.card_insert_le _ _
      omega
    have hForest := ih Out' hOut'_P hTight' hMin'
    have hNew : forest Q L (insert w (Out.erase w)) :=
      mergeForest Q L (Out.erase w) g.1 g.2.1 w hg1_ne_g2 hg1_nmem hg2_nmem
        (Finset.notMem_erase _ _)
        (fun s t => hjoin s t g.1 g.2.1 g.2.2) hForest
    simpa only [Finset.insert_erase hwOut] using hNew

lemma tightFormula {L : Finset Table} {gs : List Gate} {t : Table}
    (ht : t ∈ gs.foldl step (L : Set Table))
    (hsize : L.card = 1 + gs.length)
    (hmin : ∀ L' : Finset Table, L' ⊆ L → t ∈ gs.foldl step (L' : Set Table) →
      L.card ≤ L'.card)
    (Q : Finset Table → Table → Prop) (hleaf : ∀ u ∈ L, Q {u} u)
    (hjoin : ∀ (s r : Finset Table) (a b : Table) (op : Bool),
      Disjoint s r → Q s a → Q r b → Q (s ∪ r) (if op then a ∩ b else a ∪ b)) :
    Q L t := by
  classical
  obtain ⟨f, hq, hcov, _⟩ := tightForest Q L hleaf hjoin gs {t}
    (by simpa using ht) (by simpa using hsize) (by simpa using hmin)
  have hf : f t = L := by simpa using hcov
  rw [← hf]
  exact hq t (Finset.mem_singleton_self t)

def protocol (S : Finset Table) (t : Table) : Prop :=
  ∃ X Y : Table → Table, (∀ b ∈ S, X b ⊆ b ∧ Y b ⊆ bᶜ) ∧
    ∀ p ∈ t, ∀ q ∉ t, ∃! b : Table, b ∈ S ∧ p ∈ X b ∧ q ∈ Y b

lemma protocolLeaf (b : Table) : protocol {b} b := by
  refine ⟨fun _ => b, fun _ => bᶜ, ?_, ?_⟩
  · intro u hu
    obtain rfl := Finset.mem_singleton.mp hu
    exact ⟨Set.Subset.rfl, Set.Subset.rfl⟩
  · intro p hp q hq
    exact ⟨b, ⟨Finset.mem_singleton_self _, hp, hq⟩, fun u hu => Finset.mem_singleton.mp hu.1⟩

lemma protocolMerge (s r : Finset Table) (a b w lPos lNeg rPos rNeg : Table)
    (hd : Disjoint s r) (ha : protocol s a) (hb : protocol r b)
    (hBranches : ∀ p ∈ w, ∀ q ∉ w,
      (p ∈ a ∧ q ∉ a ∧ (p ∈ lPos ∧ q ∈ lNeg) ∧ ¬ (p ∈ rPos ∧ q ∈ rNeg)) ∨
      (p ∈ b ∧ q ∉ b ∧ (p ∈ rPos ∧ q ∈ rNeg) ∧ ¬ (p ∈ lPos ∧ q ∈ lNeg))) :
    protocol (s ∪ r) w := by
  classical
  obtain ⟨XL, YL, hLeafL, hpartL⟩ := ha
  obtain ⟨XR, YR, hLeafR, hpartR⟩ := hb
  let X (c : Table) := if c ∈ s then XL c ∩ lPos else XR c ∩ rPos
  let Y (c : Table) := if c ∈ s then YL c ∩ lNeg else YR c ∩ rNeg
  have hr {c : Table} (hc : c ∈ r) : c ∉ s := fun hcs => Finset.disjoint_left.mp hd hcs hc
  have leftBox {c : Table} (hc : c ∈ s) (p q : Fin 5 × Fin 5) :
      (p ∈ X c ∧ q ∈ Y c) ↔ (p ∈ XL c ∧ q ∈ YL c) ∧ (p ∈ lPos ∧ q ∈ lNeg) := by
    simp only [X, Y, ite_eq_left hc, Set.mem_inter_iff]
    tauto
  have rightBox {c : Table} (hc : c ∈ r) (p q : Fin 5 × Fin 5) :
      (p ∈ X c ∧ q ∈ Y c) ↔ (p ∈ XR c ∧ q ∈ YR c) ∧ (p ∈ rPos ∧ q ∈ rNeg) := by
    simp only [X, Y, ite_eq_right (hr hc), Set.mem_inter_iff]
    tauto
  refine ⟨X, Y, ?_, ?_⟩
  · intro c hc
    rcases Finset.mem_union.mp hc with hl | hh
    · simp only [X, Y, ite_eq_left hl]
      exact ⟨fun _ hx => (hLeafL c hl).1 hx.1, fun _ hy => (hLeafL c hl).2 hy.1⟩
    · simp only [X, Y, ite_eq_right (hr hh)]
      exact ⟨fun _ hx => (hLeafR c hh).1 hx.1, fun _ hy => (hLeafR c hh).2 hy.1⟩
  · intro p hp q hq
    rcases hBranches p hp q hq with ⟨hpa, hqa, hl, hnr⟩ | ⟨hpb, hqb, hh, hnl⟩
    · obtain ⟨c, hc, huniq⟩ := hpartL p hpa q hqa
      refine ⟨c, ⟨Finset.mem_union_left _ hc.1, (leftBox hc.1 p q).mpr ⟨hc.2, hl⟩⟩, ?_⟩
      intro u hu
      rcases Finset.mem_union.mp hu.1 with hus | hur
      · exact huniq u ⟨hus, ((leftBox hus p q).mp hu.2).1⟩
      · exact False.elim (hnr ((rightBox hur p q).mp hu.2).2)
    · obtain ⟨c, hc, huniq⟩ := hpartR p hpb q hqb
      refine ⟨c, ⟨Finset.mem_union_right _ hc.1, (rightBox hc.1 p q).mpr ⟨hc.2, hh⟩⟩, ?_⟩
      intro u hu
      rcases Finset.mem_union.mp hu.1 with hus | hur
      · exact False.elim (hnl ((leftBox hus p q).mp hu.2).2)
      · exact huniq u ⟨hur, ((rightBox hur p q).mp hu.2).1⟩

lemma protocolJoin (s r : Finset Table) (a b : Table) (op : Bool)
    (hd : Disjoint s r) (ha : protocol s a) (hb : protocol r b) :
    protocol (s ∪ r) (if op then a ∩ b else a ∪ b) := by
  cases op with
  | false =>
    apply protocolMerge s r a b (a ∪ b) a Set.univ aᶜ Set.univ hd ha hb
    intro p hp q hq
    by_cases hpa : p ∈ a
    · exact Or.inl ⟨hpa, fun h => hq (Or.inl h), ⟨hpa, trivial⟩, fun h => h.1 hpa⟩
    · exact Or.inr ⟨hp.resolve_left hpa, fun h => hq (Or.inr h), ⟨hpa, trivial⟩, fun h => hpa h.1⟩
  | true =>
    apply protocolMerge s r a b (a ∩ b) Set.univ aᶜ Set.univ a hd ha hb
    intro p hp q hq
    by_cases hqa : q ∈ a
    · exact Or.inr ⟨hp.2, fun h => hq ⟨hqa, h⟩, ⟨trivial, hqa⟩, fun h => h.2 hqa⟩
    · exact Or.inl ⟨hp.1, hqa, ⟨trivial, hqa⟩, fun h => hqa h.2⟩

abbrev RowSet (t : Table) : Prop := ∃ a : Set (Fin 5), t = {p | p.1 ∈ a}
abbrev ColSet (t : Table) : Prop := ∃ a : Set (Fin 5), t = {p | p.2 ∈ a}

noncomputable def rowGenerators (S : Finset Table) : Finset Table := by
  classical
  exact S.filter RowSet

noncomputable def colGenerators (S : Finset Table) : Finset Table := by
  classical
  exact S.filter (fun t => ¬ RowSet t)

lemma rowConst {t : Table} (h : RowSet t) (i j k : Fin 5) :
    (i,j) ∈ t ↔ (i,k) ∈ t := by
  obtain ⟨a, rfl⟩ := h
  rfl

lemma colConst {t : Table} (h : ColSet t) (i j k : Fin 5) :
    (i,k) ∈ t ↔ (j,k) ∈ t := by
  obtain ⟨a, rfl⟩ := h
  rfl

def free : Set Table := {t | RowSet t ∨ ColSet t}

def preserves (S : Finset Table) (t : Table) : Prop :=
  ∀ p q : Fin 5 × Fin 5, (∀ b ∈ S, p ∈ b → q ∈ b) → p ∈ t → q ∈ t

lemma memRowGenerators {S : Finset Table} {u : Table} :
    u ∈ rowGenerators S ↔ u ∈ S ∧ RowSet u := by
  classical
  exact Finset.mem_filter

lemma memColGenerators {S : Finset Table} {u : Table} :
    u ∈ colGenerators S ↔ u ∈ S ∧ ¬ RowSet u := by
  classical
  exact Finset.mem_filter

lemma bankCount (S : Finset Table) : (rowGenerators S).card + (colGenerators S).card = S.card := by
  classical
  have hd : Disjoint (rowGenerators S) (colGenerators S) := by
    apply Finset.disjoint_left.mpr
    intro b hr hc
    exact (memColGenerators.mp hc).2 (memRowGenerators.mp hr).2
  have hu : rowGenerators S ∪ colGenerators S = S := by
    ext b
    simp only [Finset.mem_union, memRowGenerators, memColGenerators]
    tauto
  calc
    _ = (rowGenerators S ∪ colGenerators S).card := (Finset.card_union_of_disjoint hd).symm
    _ = S.card := congrArg Finset.card hu

lemma axisInputsApart {tgt : Table} (S : Finset Table) (keep : Table → Prop)
    [DecidablePred keep] (point : Fin 5 → Fin 5 → Fin 5 × Fin 5)
    (hkeep : ∀ t ∈ S, keep t → ∀ i j k, point i j ∈ t ↔ point i k ∈ t)
    (hdrop : ∀ t ∈ S, ¬ keep t → ∀ i j k, point i k ∈ t ↔ point j k ∈ t)
    (hm : preserves S tgt) (i j : Fin 5)
    (hdiff : ∃ k, point i k ∈ tgt ∧ point j k ∉ tgt) :
    ∃ t ∈ S, keep t ∧ point i 0 ∈ t ∧ point j 0 ∉ t := by
  classical
  obtain ⟨k, hi, hj⟩ := hdiff
  by_contra hn
  apply hj
  refine hm _ _ ?_ hi
  intro t ht hti
  by_cases hkt : keep t
  · have h0 := (hkeep t ht hkt i k 0).mp hti
    have h1 : point j 0 ∈ t := by
      by_contra h
      exact hn ⟨t, ht, hkt, h0, h⟩
    exact (hkeep t ht hkt j 0 k).mp h1
  · exact (hdrop t ht hkt i j k).mp hti

lemma rowInputsApart (S : Finset Table) (hS : ∀ t ∈ S, t ∈ free) {tgt : Table}
    (hm : preserves S tgt) (i j : Fin 5)
    (hdiff : ∃ k : Fin 5, (i,k) ∈ tgt ∧ (j,k) ∉ tgt) :
    ∃ t ∈ S, RowSet t ∧ (i,0) ∈ t ∧ (j,0) ∉ t := by
  classical
  apply axisInputsApart S RowSet Prod.mk _ _ hm i j hdiff
  · exact fun _ _ hr => rowConst hr
  · exact fun t ht hn => colConst ((hS t ht : RowSet t ∨ ColSet t).resolve_left hn)

lemma colInputsApart (S : Finset Table) (hS : ∀ t ∈ S, t ∈ free) {tgt : Table}
    (hm : preserves S tgt) (i j : Fin 5)
    (hdiff : ∃ k : Fin 5, (k,i) ∈ tgt ∧ (k,j) ∉ tgt) :
    ∃ t ∈ S, ¬ RowSet t ∧ (0,i) ∈ t ∧ (0,j) ∉ t := by
  classical
  apply axisInputsApart S (fun t => ¬ RowSet t) (fun i k => (k,i)) _ _ hm i j hdiff
  · exact fun t ht hn i j k => colConst ((hS t ht : RowSet t ∨ ColSet t).resolve_left hn) j k i
  · exact fun _ _ hn i j k => rowConst (Classical.byContradiction hn) k i j

def target : Table := {p | Nat.testBit 24613953 (5 * p.1.val + p.2.val) = true}

def forcedBit (bits : Fin 5 → Fin 3 → Bool) (r s : Fin 5) (i : Fin 3) : Prop :=
  ∀ k, bits r k = true → bits s k = false → k = i

def posWitnessFor (tgt : Table) (point : Fin 5 → Fin 5 → Fin 5 × Fin 5)
    (bits : Fin 5 → Fin 3 → Bool) (a b : Fin 5) (i : Fin 3) : Prop :=
  ∃ r, point r b ∉ tgt ∧ forcedBit bits a r i

def negWitnessFor (tgt : Table) (point : Fin 5 → Fin 5 → Fin 5 × Fin 5)
    (bits : Fin 5 → Fin 3 → Bool) (a b : Fin 5) (i : Fin 3) : Prop :=
  ∃ r, point r b ∈ tgt ∧ forcedBit bits r a i

abbrev posWitness (bits : Fin 5 → Fin 3 → Bool) (p : Fin 5 × Fin 5) :=
  posWitnessFor target Prod.mk bits p.1 p.2

abbrev negWitness (bits : Fin 5 → Fin 3 → Bool) (q : Fin 5 × Fin 5) :=
  negWitnessFor target Prod.mk bits q.1 q.2

abbrev colPosWitness (bits : Fin 5 → Fin 3 → Bool) (p : Fin 5 × Fin 5) :=
  posWitnessFor target (fun i k => (k,i)) bits p.2 p.1

abbrev colNegWitness (bits : Fin 5 → Fin 3 → Bool) (q : Fin 5 × Fin 5) :=
  negWitnessFor target (fun i k => (k,i)) bits q.2 q.1

def rowClash (bits : Fin 5 → Fin 3 → Bool) : Prop :=
  ∃ i j : Fin 3, i ≠ j ∧ ∃ p q : Fin 5 × Fin 5, p ∈ target ∧ q ∉ target ∧
    posWitness bits p i ∧ posWitness bits p j ∧ negWitness bits q i ∧ negWitness bits q j

def colClash (bits : Fin 5 → Fin 3 → Bool) : Prop :=
  ∃ i j : Fin 3, i ≠ j ∧ ∃ p q : Fin 5 × Fin 5, p ∈ target ∧ q ∉ target ∧
    colPosWitness bits p i ∧ colPosWitness bits p j ∧ colNegWitness bits q i ∧ colNegWitness bits q j

lemma protocolAxis (S U : Finset Table) (hcard : U.card = 3)
    (point : Fin 5 → Fin 5 → Fin 5 × Fin 5) (X Y : Table → Table)
    (hsame : ∀ u ∈ U, ∀ r c d, point r c ∈ u ↔ point r d ∈ u)
    (hother : ∀ u ∈ S, u ∉ U → ∀ r s c, point r c ∈ u ↔ point s c ∈ u)
    (hleaf : ∀ b ∈ S, X b ⊆ b ∧ Y b ⊆ bᶜ)
    (hpart : ∀ p ∈ target, ∀ q ∉ target, ∃! b : Table, b ∈ S ∧ p ∈ X b ∧ q ∈ Y b) :
    ∃ (f : Fin 3 → Table) (bits : Fin 5 → Fin 3 → Bool),
      Function.Injective f ∧ (∀ k, f k ∈ U) ∧
      ∀ r s c, point r c ∈ target → point s c ∉ target →
        ∃ k : Fin 3, bits r k = true ∧ bits s k = false ∧
          point r c ∈ X (f k) ∧ point s c ∈ Y (f k) := by
  classical
  let es : Fin 3 ≃ ↥U :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hcard)).symm
  let f (k : Fin 3) : Table := (es k).1
  let bits (r : Fin 5) (k : Fin 3) := decide (point r 0 ∈ f k)
  refine ⟨f, bits, fun _ _ h => es.injective (Subtype.ext h), fun k => (es k).2, ?_⟩
  intro r s c hr hs
  obtain ⟨u, ⟨hu, hx, hy⟩, _⟩ := hpart (point r c) hr (point s c) hs
  have hp : point r c ∈ u := (hleaf u hu).1 hx
  have hn : point s c ∉ u := (hleaf u hu).2 hy
  have hU : u ∈ U := by
    by_contra hnU
    exact hn ((hother u hu hnU r s c).mp hp)
  let k : Fin 3 := es.symm ⟨u, hU⟩
  have hk : f k = u := by simp [f, k]
  have hpos : point r 0 ∈ u := (hsame u hU r c 0).mp hp
  have hneg : point s 0 ∉ u := fun h => hn ((hsame u hU s 0 c).mp h)
  refine ⟨k, ?_, ?_, ?_, ?_⟩
  · simpa [bits, hk] using hpos
  · simpa [bits, hk] using hneg
  · rwa [hk]
  · rwa [hk]

lemma forcedAxisCell (point : Fin 5 → Fin 5 → Fin 5 × Fin 5) (X Y : Table → Table)
    (f : Fin 3 → Table) (bits : Fin 5 → Fin 3 → Bool)
    (hcell : ∀ r s c, point r c ∈ target → point s c ∉ target →
      ∃ k : Fin 3, bits r k = true ∧ bits s k = false ∧
        point r c ∈ X (f k) ∧ point s c ∈ Y (f k))
    (r s c : Fin 5) (i : Fin 3) (hp : point r c ∈ target) (hn : point s c ∉ target)
    (hforce : forcedBit bits r s i) :
    point r c ∈ X (f i) ∧ point s c ∈ Y (f i) := by
  obtain ⟨k, hk, hl, hxy⟩ := hcell r s c hp hn
  exact hforce k hk hl ▸ hxy

lemma minimumReplay {B : Finset Table} {gs : List Gate} {t : Table}
    (ht : t ∈ gs.foldl step (B : Set Table)) :
    ∃ U : Finset Table, U ⊆ B ∧ t ∈ gs.foldl step (U : Set Table) ∧
      U.card ≤ 1 + gs.length ∧
      ∀ V : Finset Table, V ⊆ U → t ∈ gs.foldl step (V : Set Table) → U.card ≤ V.card := by
  classical
  let can (n : Nat) := ∃ W : Finset Table, W ⊆ B ∧
    t ∈ gs.foldl step (W : Set Table) ∧ W.card = n
  have hn : ∃ n, can n := ⟨B.card, B, Finset.Subset.rfl, ht, rfl⟩
  obtain ⟨U, hUB, hComp, hc⟩ := Nat.find_spec hn
  have hmin (V : Finset Table) (hv : V ⊆ B) (hcomp : t ∈ gs.foldl step (V : Set Table)) :
      U.card ≤ V.card := by
    rw [hc]
    exact Nat.find_min' hn ⟨V, hv, hcomp, rfl⟩
  obtain ⟨W, hwB, hwc, hW⟩ :=
    exists_leaf_finset (B : Set Table) gs {t} (by simpa using ht)
  have hW' : t ∈ gs.foldl step (W : Set Table) := hW t (Finset.mem_singleton_self t)
  have hle := hmin W (fun b hb => hwB b hb) hW'
  simp only [Finset.card_singleton] at hwc
  exact ⟨U, hUB, hComp, hle.trans hwc, fun V hv => hmin V (hv.trans hUB)⟩

lemma supportFrontierFresh (B : Finset Table) (k : Nat) (gs : List Gate) (t : Table)
    (hlen : gs.length ≤ k + 1) (ht : t ∈ gs.foldl step (B : Set Table)) :
    t ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ op : Bool,
      (if op then a ∩ b else a ∪ b) ∉ B ∧
      ∃ U : Finset Table, U ⊆ insert (if op then a ∩ b else a ∪ b) B ∧
        U.card ≤ k + 1 ∧ preserves U t ∧ (U.card = k + 1 → protocol U t) ∧
        ∃ rest : List Gate, rest.length ≤ k ∧ t ∈ rest.foldl step (U : Set Table) := by
  classical
  induction gs with
  | nil => exact Or.inl ht
  | cons g rest ih =>
    have hlen' : rest.length ≤ k := by simpa only [List.length_cons, Nat.succ_le_succ_iff] using hlen
    let v : Table := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1
    by_cases h : g.1 ∈ B ∧ g.2.1 ∈ B ∧ v ∉ B
    · obtain ⟨ha, hb, hv⟩ := h
      have heq : step (B : Set Table) g = (insert v B : Finset Table) := by
        ext x
        constructor
        · rintro (hx | ⟨_, _, rfl⟩)
          · exact Finset.mem_insert_of_mem hx
          · exact Finset.mem_insert_self _ _
        · intro hx
          rcases Finset.mem_insert.mp hx with he | hx
          · exact Or.inr ⟨ha, hb, he⟩
          · exact Or.inl hx
      have hrep : t ∈ rest.foldl step ((insert v B : Finset Table) : Set Table) := by
        simpa only [List.foldl_cons, heq] using ht
      obtain ⟨U, hU, hRebuild, hSize, hMin⟩ := minimumReplay hrep
      refine Or.inr ⟨g.1, ha, g.2.1, hb, g.2.2, hv, U, hU, by omega, ?_, ?_, rest, hlen', hRebuild⟩
      · intro p q hpq
        exact foldl_step_preserves_imp p q rest (A := (U : Set Table)) hpq t hRebuild
      · intro he
        exact tightFormula hRebuild (by omega) hMin protocol (fun b _ => protocolLeaf b) protocolJoin
    · have heq : step (B : Set Table) g = (B : Set Table) := by
        ext x
        constructor
        · rintro (hx | ⟨ha, hb, rfl⟩)
          · exact hx
          · by_contra hnew
            exact h ⟨ha, hb, hnew⟩
        · exact Or.inl
      exact ih (by omega) (by simpa only [List.foldl_cons, heq] using ht)

lemma supportFrontier (B : Finset Table) (k : Nat) (gs : List Gate) (t : Table)
    (hlen : gs.length ≤ k + 1) (ht : t ∈ gs.foldl step (B : Set Table)) :
    t ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ op : Bool,
      ∃ U : Finset Table, U ⊆ insert (if op then a ∩ b else a ∪ b) B ∧
        U.card ≤ k + 1 ∧ preserves U t ∧ (U.card = k + 1 → protocol U t) ∧
        ∃ rest : List Gate, rest.length ≤ k ∧ t ∈ rest.foldl step (U : Set Table) := by
  apply (supportFrontierFresh B k gs t hlen ht).imp_right
  rintro ⟨a, ha, b, hb, op, _, h⟩
  exact ⟨a, ha, b, hb, op, h⟩

lemma liftImageFinset {α β : Type} [DecidableEq β] {K : Finset α} {U : Finset β}
    {decode : α → β} (hsub : U ⊆ K.image decode) :
    ∃ V : Finset α, V ⊆ K ∧ V.image decode = U ∧ V.card = U.card := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨∅, Finset.empty_subset _, by simp, rfl⟩
  | @insert b U hb ih =>
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp (hsub (Finset.mem_insert_self _ _))
    obtain ⟨V, hV, hImage, hCard⟩ := ih (fun u hu => hsub (Finset.mem_insert_of_mem hu))
    have hnot : a ∉ V := by
      intro hv
      have hmem := Finset.mem_image_of_mem decode hv
      rw [hImage, he] at hmem
      exact hb hmem
    refine ⟨insert a V, Finset.insert_subset ha hV, ?_, ?_⟩
    · rw [Finset.image_insert, he, hImage]
    · rw [Finset.card_insert_of_notMem hnot, Finset.card_insert_of_notMem hb, hCard]

lemma targetRowsDiffer : ∀ r s : Fin 5, r ≠ s →
    (∃ c, (r,c) ∈ target ∧ (s,c) ∉ target) ∨ (∃ c, (s,c) ∈ target ∧ (r,c) ∉ target) := by
  unfold target
  decide +kernel

lemma targetColsDiffer : ∀ c d : Fin 5, c ≠ d →
    (∃ r, (r,c) ∈ target ∧ (r,d) ∉ target) ∨ (∃ r, (r,d) ∈ target ∧ (r,c) ∉ target) := by
  unfold target
  decide +kernel

lemma threeForDistinct (U : Finset Table) (bit : Fin 5 → Table → Prop)
    (sep : ∀ r s, r ≠ s → ∃ u ∈ U, (bit r u ∧ ¬ bit s u) ∨ (bit s u ∧ ¬ bit r u)) :
    3 ≤ U.card := by
  classical
  let sig (r : Fin 5) := U.filter (bit r)
  have inj : Function.Injective sig := by
    intro r s h
    by_contra hn
    obtain ⟨u, hu, hdiff⟩ := sep r s hn
    have hm : u ∈ sig r ↔ u ∈ sig s := by rw [h]
    have same : bit r u ↔ bit s u := by simpa [sig, hu] using hm
    rcases hdiff with h | h
    · exact h.2 (same.mp h.1)
    · exact h.2 (same.mpr h.1)
  have hcard : (Finset.univ.image sig).card = 5 := by
    rw [Finset.card_image_of_injective _ inj]
    decide
  have hsub : Finset.univ.image sig ⊆ U.powerset := by
    intro v hv
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have count : 5 ≤ 2 ^ U.card := by
    simpa only [hcard, Finset.card_powerset] using Finset.card_le_card hsub
  by_contra hn
  have small : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 := by omega
  rcases small with h | h | h <;> simp [h] at count

lemma rowApartBank (S : Finset Table) (hS : ∀ t ∈ S, t ∈ free) (hm : preserves S target)
    (r s : Fin 5) (h : ∃ c, (r,c) ∈ target ∧ (s,c) ∉ target) :
    ∃ u ∈ rowGenerators S, (r,0) ∈ u ∧ (s,0) ∉ u := by
  obtain ⟨u, hu, hr, hp, hn⟩ := rowInputsApart S hS hm r s h
  exact ⟨u, memRowGenerators.mpr ⟨hu, hr⟩, hp, hn⟩

lemma colApartBank (S : Finset Table) (hS : ∀ t ∈ S, t ∈ free) (hm : preserves S target)
    (c d : Fin 5) (h : ∃ r, (r,c) ∈ target ∧ (r,d) ∉ target) :
    ∃ u ∈ colGenerators S, (0,c) ∈ u ∧ (0,d) ∉ u := by
  obtain ⟨u, hu, hr, hp, hn⟩ := colInputsApart S hS hm c d h
  exact ⟨u, memColGenerators.mpr ⟨hu, hr⟩, hp, hn⟩

lemma threeEach (S : Finset Table) (hS : ∀ t ∈ S, t ∈ free) (hm : preserves S target) :
    3 ≤ (rowGenerators S).card ∧ 3 ≤ (colGenerators S).card := by
  constructor
  · apply threeForDistinct (rowGenerators S) (fun r u => (r,0) ∈ u)
    intro r s hn
    rcases targetRowsDiffer r s hn with d | d
    · obtain ⟨u, hu, hh⟩ := rowApartBank S hS hm r s d
      exact ⟨u, hu, Or.inl hh⟩
    · obtain ⟨u, hu, hh⟩ := rowApartBank S hS hm s r d
      exact ⟨u, hu, Or.inr hh⟩
  · apply threeForDistinct (colGenerators S) (fun c u => (0,c) ∈ u)
    intro c d hn
    rcases targetColsDiffer c d hn with h | h
    · obtain ⟨u, hu, hh⟩ := colApartBank S hS hm c d h
      exact ⟨u, hu, Or.inl hh⟩
    · obtain ⟨u, hu, hh⟩ := colApartBank S hS hm d c h
      exact ⟨u, hu, Or.inr hh⟩

abbrev AxisPoints := Fin 5 → Fin 5 → Fin 5 × Fin 5
abbrev ThreeBits := Fin 5 → Fin 3 → Bool
abbrev Triples := Fin 8 → Fin 3 → Nat

abbrev separates (point : AxisPoints) (bits : ThreeBits) : Prop :=
  ∀ r s : Fin 5, (∃ c : Fin 5, point r c ∈ target ∧ point s c ∉ target) →
    ∃ k : Fin 3, bits r k = true ∧ bits s k = false

abbrev bankClass (point : AxisPoints) (triples : Triples) : Prop :=
  ∀ bits : ThreeBits, separates point bits →
    ∃ b : Fin 8, ∀ k : Fin 3, ∃ j : Fin 3, ∀ r : Fin 5, bits r k = (triples b j).testBit r.val

def bankTablesOf (rows cols : Triples) (r c : Fin 8) : Set Table := {t |
  (∃ j : Fin 3, t = {p | (rows r j).testBit p.1.val = true}) ∨
  (∃ j : Fin 3, t = {p | (cols c j).testBit p.2.val = true})}

lemma coveredAxis (U : Finset Table) (hc : U.card = 3) (point : AxisPoints)
    (axis cross : Fin 5 × Fin 5 → Fin 5) (recover : ∀ p, point (axis p) (cross p) = p)
    (same : ∀ u ∈ U, ∀ r c d, point r c ∈ u ↔ point r d ∈ u)
    (sep : ∀ r s : Fin 5, (∃ c, point r c ∈ target ∧ point s c ∉ target) →
      ∃ u ∈ U, point r 0 ∈ u ∧ point s 0 ∉ u)
    (triples : Triples) (classify : bankClass point triples) :
    ∃ bank : Fin 8, ∀ u ∈ U, ∃ j : Fin 3, u = {p | (triples bank j).testBit (axis p).val = true} := by
  classical
  let es : Fin 3 ≃ ↥U :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hc)).symm
  let f (k : Fin 3) : Table := (es k).val
  let bits (r : Fin 5) (k : Fin 3) := decide (point r 0 ∈ f k)
  have apart : separates point bits := by
    intro r s d
    obtain ⟨u, hu, hp, hn⟩ := sep r s d
    let k := es.symm ⟨u, hu⟩
    have hk : f k = u := by simp [k, f]
    exact ⟨k, by simpa [bits, hk] using hp, by simpa [bits, hk] using hn⟩
  obtain ⟨b, perm⟩ := classify bits apart
  refine ⟨b, ?_⟩
  intro u hu
  let k := es.symm ⟨u, hu⟩
  have hk : f k = u := by simp [k, f]
  obtain ⟨j, hj⟩ := perm k
  refine ⟨j, ?_⟩
  ext p
  change p ∈ u ↔ (triples b j).testBit (axis p).val = true
  rw [← hj (axis p)]
  have hsame := same u hu (axis p) (cross p) 0
  simpa only [recover, bits, hk, decide_eq_true_eq] using hsame

lemma rowSame (S : Finset Table) : ∀ u ∈ rowGenerators S, ∀ r c d : Fin 5,
    (r,c) ∈ u ↔ (r,d) ∈ u :=
  fun _ hu => rowConst (memRowGenerators.mp hu).2

lemma colSame (S : Finset Table) (hS : ∀ t ∈ S, t ∈ free) :
    ∀ u ∈ colGenerators S, ∀ c r s : Fin 5, (r,c) ∈ u ↔ (s,c) ∈ u := by
  intro u hu c r s
  obtain ⟨hus, hnr⟩ := memColGenerators.mp hu
  exact colConst ((hS u hus : RowSet u ∨ ColSet u).resolve_left hnr) r s c

lemma rowOther (S : Finset Table) (hS : ∀ t ∈ S, t ∈ free) :
    ∀ u ∈ S, u ∉ rowGenerators S → ∀ r s c : Fin 5, (r,c) ∈ u ↔ (s,c) ∈ u := by
  intro u hu hnu r s c
  have hnr : ¬ RowSet u := fun h => hnu (memRowGenerators.mpr ⟨hu,h⟩)
  exact colConst ((hS u hu : RowSet u ∨ ColSet u).resolve_left hnr) r s c

lemma colOther (S : Finset Table) :
    ∀ u ∈ S, u ∉ colGenerators S → ∀ c d r : Fin 5, (r,c) ∈ u ↔ (r,d) ∈ u := by
  classical
  intro u hu hnu c d r
  have hr : RowSet u := by
    by_contra hnr
    exact hnu (memColGenerators.mpr ⟨hu,hnr⟩)
  exact rowConst hr r c d

lemma sixCovered (S : Finset Table) (hS : ∀ t ∈ S, t ∈ free) (hm : preserves S target)
    (hr : (rowGenerators S).card = 3) (hc : (colGenerators S).card = 3)
    (rows cols : Triples) (hrows : bankClass Prod.mk rows)
    (hcols : bankClass (fun c r => (r,c)) cols) :
    ∃ r c : Fin 8, (S : Set Table) ⊆ bankTablesOf rows cols r c := by
  obtain ⟨r, hrBank⟩ := coveredAxis (rowGenerators S) hr Prod.mk Prod.fst Prod.snd
    (fun _ => rfl) (rowSame S) (rowApartBank S hS hm) rows hrows
  obtain ⟨c, hcBank⟩ := coveredAxis (colGenerators S) hc (fun c r => (r,c)) Prod.snd Prod.fst
    (fun _ => rfl) (colSame S hS) (colApartBank S hS hm) cols hcols
  refine ⟨r, c, ?_⟩
  intro u hu
  by_cases h : RowSet u
  · exact Or.inl (hrBank u (memRowGenerators.mpr ⟨hu,h⟩))
  · exact Or.inr (hcBank u (memColGenerators.mpr ⟨hu,h⟩))

private lemma replayMono (gs : List Gate) {A B : Set Table} (h : A ⊆ B) :
    gs.foldl step A ⊆ gs.foldl step B := by
  induction gs generalizing A B with
  | nil => exact h
  | cons g gs ih =>
    apply ih
    intro u hu
    rcases hu with hu | ⟨ha,hb,he⟩
    · exact Or.inl (h hu)
    · exact Or.inr ⟨h ha, h hb, he⟩

lemma axisClashImpossible (S U : Finset Table) (hc : U.card = 3) (hsub : U ⊆ S)
    (point : AxisPoints) (axis cross : Fin 5 × Fin 5 → Fin 5)
    (recover : ∀ p, point (axis p) (cross p) = p)
    (same : ∀ u ∈ U, ∀ r c d, point r c ∈ u ↔ point r d ∈ u)
    (other : ∀ u ∈ S, u ∉ U → ∀ r s c, point r c ∈ u ↔ point s c ∈ u)
    (hpcl : protocol S target)
    (clash : ∀ bits : ThreeBits, separates point bits →
      ∃ i j : Fin 3, i ≠ j ∧ ∃ p q : Fin 5 × Fin 5, p ∈ target ∧ q ∉ target ∧
        posWitnessFor target point bits (axis p) (cross p) i ∧
        posWitnessFor target point bits (axis p) (cross p) j ∧
        negWitnessFor target point bits (axis q) (cross q) i ∧
        negWitnessFor target point bits (axis q) (cross q) j) : False := by
  obtain ⟨X,Y,hleaf,hpart⟩ := hpcl
  obtain ⟨f,bits,hinj,hf,hcell⟩ := protocolAxis S U hc point X Y same other hleaf hpart
  have apart : separates point bits := by
    intro r s d
    obtain ⟨c,hp,hn⟩ := d
    obtain ⟨k,hk,hl,_⟩ := hcell r s c hp hn
    exact ⟨k,hk,hl⟩
  have force := forcedAxisCell point X Y f bits hcell
  have positive (p : Fin 5 × Fin 5) (hp : p ∈ target) (i : Fin 3)
      (h : posWitnessFor target point bits (axis p) (cross p) i) : p ∈ X (f i) := by
    obtain ⟨s,hs,hw⟩ := h
    have hpos : point (axis p) (cross p) ∈ target := by simpa only [recover] using hp
    simpa only [recover] using (force (axis p) s (cross p) i hpos hs hw).1
  have negative (q : Fin 5 × Fin 5) (hq : q ∉ target) (i : Fin 3)
      (h : negWitnessFor target point bits (axis q) (cross q) i) : q ∈ Y (f i) := by
    obtain ⟨s,hs,hw⟩ := h
    have hneg : point (axis q) (cross q) ∉ target := by simpa only [recover] using hq
    simpa only [recover] using (force s (axis q) (cross q) i hs hneg hw).2
  obtain ⟨i,j,hij,p,q,hp,hq,piw,pjw,qiw,qjw⟩ := clash bits apart
  obtain ⟨u,_,unique⟩ := hpart p hp q hq
  have hi : f i = u := unique (f i) ⟨hsub (hf i), positive p hp i piw, negative q hq i qiw⟩
  have hj : f j = u := unique (f j) ⟨hsub (hf j), positive p hp j pjw, negative q hq j qjw⟩
  exact hij (hinj (hi.trans hj.symm))

lemma impossibleFromThreeData (rows cols : Triples)
    (rowClass : bankClass Prod.mk rows) (colClass : bankClass (fun c r => (r,c)) cols)
    (rowCl : ∀ bits : ThreeBits, separates Prod.mk bits → rowClash bits)
    (colCl : ∀ bits : ThreeBits, separates (fun c r => (r,c)) bits → colClash bits)
    (noSix : ∀ (r c : Fin 8) (gs : List Gate), gs.length ≤ 6 →
      target ∈ gs.foldl step (bankTablesOf rows cols r c) → False)
    (gs : List Gate) (hlen : gs.length ≤ 6) (ht : target ∈ gs.foldl step free) : False := by
  classical
  obtain ⟨B, hB, _, hrep⟩ := exists_leaf_finset free gs {target} (by simpa using ht)
  obtain ⟨S, hsub, hcomp, hlenS, hmin⟩ := minimumReplay (hrep target (Finset.mem_singleton_self target))
  have hS : ∀ u ∈ S, u ∈ free := fun u hu => hB u (hsub hu)
  have hm : preserves S target := fun p q h =>
    foldl_step_preserves_imp p q gs (A := (S : Set Table)) h target hcomp
  obtain ⟨hr, hc⟩ := threeEach S hS hm
  have hsum := bankCount S
  by_cases hboth : (rowGenerators S).card = 3 ∧ (colGenerators S).card = 3
  · obtain ⟨r,c,hbank⟩ := sixCovered S hS hm hboth.1 hboth.2 rows cols rowClass colClass
    exact noSix r c gs hlen (replayMono gs hbank hcomp)
  · have htight : S.card = 1 + gs.length := by omega
    have hprot : protocol S target :=
      tightFormula hcomp htight hmin protocol (fun b _ => protocolLeaf b) protocolJoin
    have axis3 : (rowGenerators S).card = 3 ∨ (colGenerators S).card = 3 := by omega
    rcases axis3 with hrow | hcol
    · exact axisClashImpossible S (rowGenerators S) hrow (fun _ hu => (memRowGenerators.mp hu).1)
        Prod.mk Prod.fst Prod.snd (fun _ => rfl) (rowSame S) (rowOther S hS) hprot rowCl
    · exact axisClashImpossible S (colGenerators S) hcol (fun _ hu => (memColGenerators.mp hu).1)
        (fun c r => (r,c)) Prod.snd Prod.fst (fun _ => rfl) (colSame S hS) (colOther S) hprot colCl

abbrev RowCode := Fin 8

def diffCode (a b : RowCode) : Nat := a.val &&& (7 ^^^ b.val)
def packBits (b c d : Bool) : RowCode :=
  ⟨b.toNat + 2*c.toNat + 4*d.toNat, by cases b <;> cases c <;> cases d <;> decide⟩
def encodeRow (f : Fin 3 → Bool) : RowCode := packBits (f 0) (f 1) (f 2)
lemma readPacked : ∀ (b c d : Bool) (i : Fin 3),
    (packBits b c d).val.testBit i.val = ![b,c,d] i := by decide
lemma bitAt (f : Fin 3 → Bool) (i : Fin 3) : (encodeRow f).val.testBit i.val = f i := by
  have hh := readPacked (f 0) (f 1) (f 2) i
  have he : ![f 0,f 1,f 2] i = f i := by fin_cases i <;> rfl
  exact hh.trans he
lemma diffNonzero : ∀ (a b : RowCode) (k : Fin 3), a.val.testBit k.val = true →
    b.val.testBit k.val = false → diffCode a b ≠ 0 := by decide
lemma onlyBit : ∀ (a b : RowCode) (i k : Fin 3), diffCode a b = 2^i.val →
    a.val.testBit k.val = true → b.val.testBit k.val = false → k = i := by decide

def rowTriple (r : Fin 8) (k : Fin 3) : Nat := ![![9,18,28],![9,20,26],![10,17,28],![10,20,25],![12,17,26],![12,18,25],![12,21,26],![13,20,26]] r k
def colTriple (r : Fin 8) (k : Fin 3) : Nat := ![![3,13,22],![3,14,21],![5,10,19],![5,11,18],![5,11,22],![5,14,19],![6,11,21],![6,13,19]] r k

def bankTables (r c : Fin 8) : Set Table :=
  {t | (∃ k, t = {p | (rowTriple r k).testBit p.1.val = true}) ∨
       (∃ k, t = {p | (colTriple c k).testBit p.2.val = true})}

def triple (columns : Bool) := if columns then colTriple else rowTriple

def generatorMask (f : Fin 5 → RowCode) (k : Fin 3) : Nat :=
  ((f 0).val.testBit k.val).toNat + 2*((f 1).val.testBit k.val).toNat +
  4*((f 2).val.testBit k.val).toNat + 8*((f 3).val.testBit k.val).toNat +
  16*((f 4).val.testBit k.val).toNat
def bankId (columns : Bool) (f : Fin 5 → RowCode) : Fin 8 :=
  let key := 2 ^ generatorMask f 0 + 2 ^ generatorMask f 1 + 2 ^ generatorMask f 2
  if columns then if key = 4202504 then 0 else if key = 2113544 then 1 else if key = 525344 then 2 else if key = 264224 then 3 else if key = 4196384 then 4 else if key = 540704 then 5 else if key = 2099264 then 6 else 7
  else if key = 268698112 then 0 else if key = 68157952 then 1 else if key = 268567552 then 2 else if key = 34604032 then 3 else if key = 67244032 then 4 else if key = 33820672 then 5 else if key = 69210112 then 6 else 7
def clashData (columns : Bool) (i : Fin 8) : Nat :=
  if columns then ![44181,41181,352975,274325,274325,352975,334237,255587] i
  else ![135149,274024,153893,271909,352768,350033,352768,274024] i

def digitFive (v : Nat) : Fin 5 := ⟨v % 5, Nat.mod_lt _ (by decide)⟩
def bitSlot (v : Nat) : Fin 3 := if v = 1 then 0 else if v = 2 then 1 else 2
def cellValue (p : Fin 5 × Fin 5) : Bool := Nat.testBit 24613953 (5*p.1.val + p.2.val)

def axisPoint (columns : Bool) (r k : Fin 5) : Fin 5 × Fin 5 :=
  if columns then (k,r) else (r,k)

def axisCoord (columns : Bool) (p : Fin 5 × Fin 5) : Fin 5 :=
  if columns then p.2 else p.1

def replaceCoord (columns : Bool) (p : Fin 5 × Fin 5) (r : Fin 5) : Fin 5 × Fin 5 :=
  if columns then (p.1,r) else (r,p.2)

def posCell (v : Nat) : Fin 5 × Fin 5 := (digitFive v, digitFive (v/5))
def negCell (v : Nat) : Fin 5 × Fin 5 := (digitFive (v/25), digitFive (v/125))

def chosenBit (columns : Bool) (f : Fin 5 → RowCode) (p : Fin 5 × Fin 5) (r : Fin 5) : Fin 3 :=
  bitSlot (diffCode (f (axisCoord columns p)) (f r))

abbrev HalfOK (columns : Bool) (f : Fin 5 → RowCode) (p q : Fin 5 × Fin 5) (a b : Fin 5) : Prop :=
  let i := chosenBit columns f p a
  cellValue p = true ∧ cellValue q = false ∧
    cellValue (replaceCoord columns p a) = false ∧ cellValue (replaceCoord columns q b) = true ∧
    diffCode (f (axisCoord columns p)) (f a) = 2^i.val ∧
    diffCode (f b) (f (axisCoord columns q)) = 2^i.val

abbrev WithinOK (columns : Bool) (f : Fin 5 → RowCode) (v : Nat) : Prop :=
  let p := posCell v
  let q := negCell v
  let a := digitFive (v/625)
  let b := digitFive (v/3125)
  chosenBit columns f p a ≠ chosenBit columns f p b ∧
    HalfOK columns f p q a (digitFive (v/15625)) ∧
    HalfOK columns f p q b (digitFive (v/78125))

abbrev NeedsSeparation (columns : Bool) (r s : Fin 5) : Prop :=
  ∃ k : Fin 5, cellValue (axisPoint columns r k) = true ∧ cellValue (axisPoint columns s k) = false

abbrev CompatiblePair (columns : Bool) (r s : Fin 5) (a b : RowCode) : Prop :=
  (NeedsSeparation columns r s → diffCode a b ≠ 0) ∧
  (NeedsSeparation columns s r → diffCode b a ≠ 0)

abbrev Matching (cy : Bool) (f : Fin 5 → RowCode) (b : Fin 8) : Prop :=
  ∀ i : Fin 3, ∃ j : Fin 3, ∀ r : Fin 5, (f r).val.testBit i.val = (triple cy b j).testBit r.val

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
lemma finiteThree : ∀ cy : Bool, ∀ a b : RowCode, CompatiblePair cy 0 1 a b →
    ∀ c : RowCode, CompatiblePair cy 0 2 a c ∧ CompatiblePair cy 1 2 b c →
    ∀ d : RowCode, CompatiblePair cy 0 3 a d ∧ CompatiblePair cy 1 3 b d ∧ CompatiblePair cy 2 3 c d →
    ∀ e : RowCode, CompatiblePair cy 0 4 a e ∧ CompatiblePair cy 1 4 b e ∧
      CompatiblePair cy 2 4 c e ∧ CompatiblePair cy 3 4 d e →
    let f := ![a,b,c,d,e]
    let bank := bankId cy f
    Matching cy f bank ∧ WithinOK cy f (clashData cy bank) := by
  intro cy
  cases cy <;> intro a <;> fin_cases a <;> decide

lemma cellNegative {p : Fin 5 × Fin 5} (h : cellValue p = false) : p ∉ target := by
  intro hpos
  have h' : cellValue p = true := hpos
  simp [h] at h'

abbrev AxisPositive (cy : Bool) (bits : Fin 5 → Fin 3 → Bool) (p : Fin 5 × Fin 5) (i : Fin 3) : Prop :=
  ∃ a, replaceCoord cy p a ∉ target ∧ forcedBit bits (axisCoord cy p) a i

abbrev AxisNegative (cy : Bool) (bits : Fin 5 → Fin 3 → Bool) (q : Fin 5 × Fin 5) (i : Fin 3) : Prop :=
  ∃ b, replaceCoord cy q b ∈ target ∧ forcedBit bits b (axisCoord cy q) i

abbrev AxisConflict (cy : Bool) (bits : Fin 5 → Fin 3 → Bool) : Prop :=
  ∃ i j : Fin 3, i ≠ j ∧ ∃ p q : Fin 5 × Fin 5, p ∈ target ∧ q ∉ target ∧
    AxisPositive cy bits p i ∧ AxisPositive cy bits p j ∧ AxisNegative cy bits q i ∧ AxisNegative cy bits q j

lemma halfSound (cy : Bool) (bits : Fin 5 → Fin 3 → Bool) (p q : Fin 5 × Fin 5) (a b : Fin 5)
    (hh : HalfOK cy (fun r => encodeRow (bits r)) p q a b) :
    let i := chosenBit cy (fun r => encodeRow (bits r)) p a
    p ∈ target ∧ q ∉ target ∧ AxisPositive cy bits p i ∧ AxisNegative cy bits q i := by
  have force (r s : Fin 5) (i : Fin 3)
      (hs : diffCode (encodeRow (bits r)) (encodeRow (bits s)) = 2^i.val) : forcedBit bits r s i := by
    intro k hp hq
    exact onlyBit _ _ _ _ hs ((bitAt (bits r) k).trans hp) ((bitAt (bits s) k).trans hq)
  rcases hh with ⟨hp,hq,ha,hb,hu,hv⟩
  exact ⟨hp,cellNegative hq,⟨a,cellNegative ha,force _ _ _ hu⟩,⟨b,hb,force _ _ _ hv⟩⟩

lemma classifyThree (cy : Bool) (bits : Fin 5 → Fin 3 → Bool)
    (hsep : ∀ r s : Fin 5, NeedsSeparation cy r s → ∃ k : Fin 3, bits r k = true ∧ bits s k = false) :
    (∃ b : Fin 8, ∀ i : Fin 3, ∃ j : Fin 3, ∀ r : Fin 5, bits r i = (triple cy b j).testBit r.val) ∧
    AxisConflict cy bits := by
  let f (r : Fin 5) := encodeRow (bits r)
  have hd (r s : Fin 5) (hn : NeedsSeparation cy r s) : diffCode (f r) (f s) ≠ 0 := by
    obtain ⟨k,hp,hq⟩ := hsep r s hn
    exact diffNonzero _ _ k ((bitAt (bits r) k).trans hp) ((bitAt (bits s) k).trans hq)
  have compatible (r s : Fin 5) : CompatiblePair cy r s (f r) (f s) := ⟨hd r s,hd s r⟩
  have h := finiteThree cy (f 0) (f 1) (compatible _ _)
    (f 2) ⟨compatible _ _,compatible _ _⟩
    (f 3) ⟨compatible _ _,compatible _ _,compatible _ _⟩
    (f 4) ⟨compatible _ _,compatible _ _,compatible _ _,compatible _ _⟩
  have he : ![f 0,f 1,f 2,f 3,f 4] = f := by funext r; fin_cases r <;> rfl
  rw [he] at h
  constructor
  · refine ⟨bankId cy f,fun i => ?_⟩
    obtain ⟨j,hj⟩ := h.1 i
    exact ⟨j,fun r => (bitAt (bits r) i).symm.trans (hj r)⟩
  · obtain ⟨hne,hi,hj⟩ := h.2
    obtain ⟨hp,hq,hpi,hni⟩ := halfSound cy bits _ _ _ _ hi
    obtain ⟨_,_,hpj,hnj⟩ := halfSound cy bits _ _ _ _ hj
    exact ⟨_,_,hne,_,_,hp,hq,hpi,hpj,hni,hnj⟩

lemma rowBankClass (bits : Fin 5 → Fin 3 → Bool)
    (hs : ∀ r s : Fin 5, (∃ c : Fin 5, (r,c) ∈ target ∧ (s,c) ∉ target) →
      ∃ i : Fin 3, bits r i = true ∧ bits s i = false) :
    ∃ b : Fin 8, ∀ i : Fin 3, ∃ j : Fin 3, ∀ r : Fin 5, bits r i = (rowTriple b j).testBit r.val := by
  exact (classifyThree false bits (by
    rintro x y ⟨k,hp,hn⟩
    exact hs x y ⟨k,hp,cellNegative hn⟩)).1

lemma threeRowClash (bits : Fin 5 → Fin 3 → Bool)
    (hs : ∀ r s : Fin 5, (∃ c : Fin 5, (r,c) ∈ target ∧ (s,c) ∉ target) →
      ∃ i : Fin 3, bits r i = true ∧ bits s i = false) : rowClash bits := by
  exact (classifyThree false bits (by
    rintro x y ⟨k,hp,hn⟩
    exact hs x y ⟨k,hp,cellNegative hn⟩)).2

lemma colBankClass (bits : Fin 5 → Fin 3 → Bool)
    (hs : ∀ c d : Fin 5, (∃ r : Fin 5, (r,c) ∈ target ∧ (r,d) ∉ target) →
      ∃ i : Fin 3, bits c i = true ∧ bits d i = false) :
    ∃ b : Fin 8, ∀ i : Fin 3, ∃ j : Fin 3, ∀ r : Fin 5, bits r i = (colTriple b j).testBit r.val := by
  exact (classifyThree true bits (by
    rintro x y ⟨k,hp,hn⟩
    exact hs x y ⟨k,hp,cellNegative hn⟩)).1

lemma threeColClash (bits : Fin 5 → Fin 3 → Bool)
    (hs : ∀ c d : Fin 5, (∃ r : Fin 5, (r,c) ∈ target ∧ (r,d) ∉ target) →
      ∃ i : Fin 3, bits c i = true ∧ bits d i = false) : colClash bits := by
  exact (classifyThree true bits (by
    rintro x y ⟨k,hp,hn⟩
    exact hs x y ⟨k,hp,cellNegative hn⟩)).2

theorem impossibleGivenBankFrontier
    (noSix : ∀ (r c : Fin 8) (gs : List Gate), gs.length ≤ 6 →
      target ∈ gs.foldl step (bankTables r c) → False) : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 24613953 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  rintro ⟨gs,hlen,hcomp⟩
  exact impossibleFromThreeData rowTriple colTriple rowBankClass colBankClass threeRowClash
    threeColClash noSix gs hlen hcomp

def essential (B : Finset Table) (t : Table) : Prop := by
  classical
  exact ∀ c ∈ B, ¬ preserves (B.erase c) t

lemma consumesBoth {a b : Table} {p q : Fin 5 × Fin 5} (op : Bool)
    (ha : p ∈ a → q ∈ a) (hb : p ∈ b → q ∈ b) :
    p ∈ (if op then a ∩ b else a ∪ b) → q ∈ (if op then a ∩ b else a ∪ b) := by
  cases op with
  | false => exact fun h => h.imp ha hb
  | true => exact fun h => ⟨ha h.1, hb h.2⟩

lemma essentialFrontier (B : Finset Table) (k : Nat) (gs : List Gate) (t : Table)
    (hcard : B.card = k + 1) (hess : essential B t) (hnT : t ∉ B) (hnP : ¬ protocol B t)
    (hlen : gs.length ≤ k + 1) (ht : t ∈ gs.foldl step (B : Set Table)) :
    ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ ∃ op : Bool,
      let v : Table := if op then a ∩ b else a ∪ b
      v ∉ B ∧
        (protocol (insert v (B.erase a)) t ∨ protocol (insert v (B.erase b)) t ∨
          (preserves (insert v ((B.erase a).erase b)) t ∧
            ∃ rest : List Gate, rest.length ≤ k ∧
              t ∈ rest.foldl step ((insert v ((B.erase a).erase b) : Finset Table) : Set Table))) := by
  classical
  obtain hh | ⟨a, ha, b, hb, op, hnew, U, hSub, hSize, hMono, hProt, hRest⟩ :=
    supportFrontierFresh B k gs t hlen ht
  · exact False.elim (hnT hh)
  let v : Table := if op then a ∩ b else a ∪ b
  change v ∉ B at hnew
  change U ⊆ insert v B at hSub
  have hab : a ≠ b := by
    intro e
    apply hnew
    cases op <;> simpa [v,e] using hb
  have keep (c : Table) (hc : c ∈ B) (hca : c ≠ a) (hcb : c ≠ b) : c ∈ U := by
    by_contra hcU
    apply hess c hc
    intro p q hErase
    apply hMono p q
    intro x hx hp
    rcases Finset.mem_insert.mp (hSub hx) with hvx | hB
    · rw [hvx] at hp ⊢
      apply consumesBoth op _ _ hp
      · exact hErase a (Finset.mem_erase.mpr ⟨Ne.symm hca,ha⟩)
      · exact hErase b (Finset.mem_erase.mpr ⟨Ne.symm hcb,hb⟩)
    · have hxc : x ≠ c := fun h => hcU (h ▸ hx)
      exact hErase x (Finset.mem_erase.mpr ⟨hxc,hB⟩) hp
  have hvU : v ∈ U := by
    by_contra hnv
    have us : U ⊆ B := by
      intro x hx
      exact (Finset.mem_insert.mp (hSub hx)).resolve_left (fun he => hnv (he ▸ hx))
    have bs : B ⊆ U := by
      intro x hx
      by_contra hxu
      apply hess x hx
      intro p q hErase
      exact hMono p q (fun z hz => hErase z (Finset.mem_erase.mpr ⟨fun e => hxu (e ▸ hz), us hz⟩))
    have hUB : U = B := Finset.Subset.antisymm us bs
    rw [hUB] at hProt
    exact hnP (hProt hcard)
  have notBoth : ¬ (a ∈ U ∧ b ∈ U) := by
    rintro ⟨haU,hbU⟩
    have all : B ⊆ U := by
      intro c hc
      by_cases hca : c = a
      · exact hca ▸ haU
      by_cases hcb : c = b
      · exact hcb ▸ hbU
      exact keep c hc hca hcb
    have hle := Finset.card_le_card (Finset.insert_subset hvU all)
    rw [Finset.card_insert_of_notMem hnew, hcard] at hle
    omega
  have replaceOne (o d : Table) (hok : o ∈ U) (hmiss : d ∉ U) (hdB : d ∈ B)
      (hkeep : ∀ c ∈ B, c ≠ o → c ≠ d → c ∈ U) : protocol (insert v (B.erase d)) t := by
    have hbank : U = insert v (B.erase d) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro hx
        rcases Finset.mem_insert.mp (hSub hx) with he | hB
        · exact Or.inl he
        · exact Or.inr ⟨fun e => hmiss (e ▸ hx),hB⟩
      · rintro (he | ⟨hxd,hx⟩)
        · exact he ▸ hvU
        · by_cases hxo : x = o
          · exact hxo ▸ hok
          · exact hkeep x hx hxo hxd
    have hv : v ∉ B.erase d := fun h => hnew (Finset.mem_of_mem_erase h)
    have hc : (insert v (B.erase d)).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hv, Finset.card_erase_add_one hdB, hcard]
    rw [← hbank] at hc ⊢
    exact hProt hc
  refine ⟨a, ha, b, hb, hab, op, hnew, ?_⟩
  by_cases haU : a ∈ U
  · exact Or.inr (Or.inl (replaceOne a b haU (fun h => notBoth ⟨haU,h⟩) hb keep))
  by_cases hbU : b ∈ U
  · exact Or.inl (replaceOne b a hbU haU ha (fun c hc hcb hca => keep c hc hca hcb))
  right
  right
  have hbank : U = insert v ((B.erase a).erase b) := by
    ext c
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hc
      rcases Finset.mem_insert.mp (hSub hc) with he | hcB
      · exact Or.inl he
      · exact Or.inr ⟨fun e => hbU (e ▸ hc), fun e => haU (e ▸ hc), hcB⟩
    · rintro (he | ⟨hcb,hca,hc⟩)
      · exact he ▸ hvU
      · exact keep c hc hca hcb
  rw [← hbank]
  exact ⟨hMono,hRest⟩

def gridTable (n : Nat) : Table :=
  {p | n.testBit (5 * p.1.val + p.2.val) = true}

noncomputable def tableBank (L : List Nat) : Finset Table := by
  classical
  exact (L.map gridTable).toFinset

@[simp] lemma memTableBank {L : List Nat} {t : Table} :
    t ∈ tableBank L ↔ ∃ n ∈ L, gridTable n = t := by
  classical
  simp [tableBank]

def certCell (k : Nat) : Fin 5 × Fin 5 :=
  (⟨k % 25 / 5, by omega⟩, ⟨k % 25 % 5, Nat.mod_lt _ (by decide)⟩)

def certBit (n k : Nat) : Bool := n.testBit (k % 25)

private lemma certIndex (k : Nat) :
    5 * (certCell k).1.val + (certCell k).2.val = k % 25 := by
  dsimp [certCell]
  omega

private lemma certMem (n k : Nat) : certCell k ∈ gridTable n ↔ certBit n k = true := by
  change n.testBit (5 * (certCell k).1.val + (certCell k).2.val) = true ↔ _
  rw [certIndex]
  rfl

def sepAt (n p q : Nat) : Bool := certBit n p && !certBit n q

private lemma sepAt_iff (n p q : Nat) :
    sepAt n p q = true ↔ certCell p ∈ gridTable n ∧ certCell q ∉ gridTable n := by
  rw [certMem, certMem]
  unfold sepAt
  cases certBit n p <;> cases certBit n q <;> decide

abbrev badMono (L : List Nat) (w : Nat) : Prop :=
  sepAt 24613953 w (w / 25) = true ∧ (L.all fun n => !(sepAt n w (w / 25))) = true

abbrev uniqueLeaf (L : List Nat) (i : Fin L.length) (w : Nat) : Prop :=
  badMono (L.eraseIdx i.val) w ∧ sepAt (L.get i) w (w / 25) = true

abbrev forceAt (L : List Nat) (a p q : Nat) : Prop :=
  (L.all fun n => !(sepAt n p q) || decide (n = a)) = true

abbrev badBox (L : List Nat) (a b p q nA nB pA pB different : Nat) : Prop :=
  certBit a different ≠ certBit b different ∧
  certBit 24613953 p = true ∧ certBit 24613953 q = false ∧
  certBit 24613953 nA = false ∧ certBit 24613953 nB = false ∧
  certBit 24613953 pA = true ∧ certBit 24613953 pB = true ∧
  forceAt L a p nA ∧ forceAt L a pA q ∧ forceAt L b p nB ∧ forceAt L b pB q

def badProtoCheck (L : List Nat) (w : Nat) : Bool :=
  if w < 625 then decide (badMono L w) else
    let z := w - 625
    let d := z / 36
    decide (badBox L (L.getD (z % 6) 0) (L.getD (z / 6 % 6) 0)
      d (d / 25) (d / 625) (d / 15625) (d / 390625) (d / 9765625) (d / 244140625))

abbrev badProto (L : List Nat) (w : Nat) : Prop := badProtoCheck L w = true

private lemma monoPair {L : List Nat} {w : Nat} (h : badMono L w) :
    certCell w ∈ target ∧ certCell (w / 25) ∉ target ∧
      ∀ t ∈ tableBank L, certCell w ∈ t → certCell (w / 25) ∈ t := by
  obtain ⟨htp,htn⟩ := (sepAt_iff _ _ _).mp h.1
  refine ⟨htp,htn,?_⟩
  intro t ht hp
  obtain ⟨n,hn,rfl⟩ := memTableBank.mp ht
  by_contra hq
  have sep := (sepAt_iff n w (w / 25)).mpr ⟨hp,hq⟩
  have hh := List.all_eq_true.mp h.2 n hn
  simp [sep] at hh

lemma monoReject {L : List Nat} {w : Nat} (h : badMono L w) : ¬ preserves (tableBank L) target := by
  obtain ⟨hp,hn,hpair⟩ := monoPair h
  exact fun hm => hn (hm _ _ hpair hp)

private lemma protocolPreservesOrder {S : Finset Table} {t : Table} (hp : protocol S t) :
    preserves S t := by
  obtain ⟨X,Y,hleaf,hpart⟩ := hp
  intro p q hall hpos
  by_contra hneg
  obtain ⟨b,⟨hb,hx,hy⟩,_⟩ := hpart p hpos q hneg
  exact (hleaf b hb).2 hy (hall b hb ((hleaf b hb).1 hx))

private lemma forcedBox {L : List Nat} {a p q : Nat} {X Y : Table → Table}
    (hl : ∀ t ∈ tableBank L, X t ⊆ t ∧ Y t ⊆ tᶜ)
    (hpart : ∀ u ∈ target, ∀ v ∉ target, ∃! t : Table, t ∈ tableBank L ∧ u ∈ X t ∧ v ∈ Y t)
    (hp : certCell p ∈ target) (hq : certCell q ∉ target) (hforce : forceAt L a p q) :
    gridTable a ∈ tableBank L ∧ certCell p ∈ X (gridTable a) ∧ certCell q ∈ Y (gridTable a) := by
  obtain ⟨t,⟨ht,hx,hy⟩,_⟩ := hpart (certCell p) hp (certCell q) hq
  obtain ⟨n,hn,rfl⟩ := memTableBank.mp ht
  have hs := (sepAt_iff n p q).mpr ⟨(hl _ ht).1 hx, (hl _ ht).2 hy⟩
  have equal : n = a := by
    have hh := List.all_eq_true.mp hforce n hn
    simpa [hs] using hh
  subst a
  exact ⟨ht,hx,hy⟩

private lemma targetPos {k : Nat} (h : certBit 24613953 k = true) : certCell k ∈ target :=
  (certMem 24613953 k).mpr h

private lemma targetNeg {k : Nat} (h : certBit 24613953 k = false) : certCell k ∉ target := by
  intro hm
  have hh := (certMem 24613953 k).mp hm
  simp [h] at hh

private lemma gridDiff {a b k : Nat} (h : certBit a k ≠ certBit b k) : gridTable a ≠ gridTable b := by
  intro e
  have hmem : certCell k ∈ gridTable a ↔ certCell k ∈ gridTable b := by rw [e]
  rw [certMem,certMem] at hmem
  apply h
  cases ea : certBit a k <;> cases eb : certBit b k <;> simp_all

private lemma boxReject {L : List Nat} {a b p q nA nB pA pB different : Nat}
    (hw : badBox L a b p q nA nB pA pB different) : ¬ protocol (tableBank L) target := by
  intro prot
  obtain ⟨X,Y,hl,hpart⟩ := prot
  obtain ⟨hd,hp,hq,hnA,hnB,hpA,hpB,ha1,ha2,hb1,hb2⟩ := hw
  obtain ⟨ha,hxa,_⟩ := forcedBox hl hpart (targetPos hp) (targetNeg hnA) ha1
  obtain ⟨_,_,hya⟩ := forcedBox hl hpart (targetPos hpA) (targetNeg hq) ha2
  obtain ⟨hb,hxb,_⟩ := forcedBox hl hpart (targetPos hp) (targetNeg hnB) hb1
  obtain ⟨_,_,hyb⟩ := forcedBox hl hpart (targetPos hpB) (targetNeg hq) hb2
  obtain ⟨t,_,unique⟩ := hpart (certCell p) (targetPos hp) (certCell q) (targetNeg hq)
  exact gridDiff hd ((unique _ ⟨ha,hxa,hya⟩).trans (unique _ ⟨hb,hxb,hyb⟩).symm)

lemma protocolReject {L : List Nat} {w : Nat} (h : badProto L w) :
    ¬ protocol (tableBank L) target := by
  by_cases hc : w < 625
  · have hb : badMono L w := of_decide_eq_true (by
      simpa only [badProto, badProtoCheck, if_pos hc] using h)
    exact fun hp => monoReject hb (protocolPreservesOrder hp)
  · let z := w - 625
    let d := z / 36
    have hb : badBox L (L.getD (z % 6) 0) (L.getD (z / 6 % 6) 0)
        d (d / 25) (d / 625) (d / 15625) (d / 390625) (d / 9765625) (d / 244140625) :=
      of_decide_eq_true (by simpa only [badProto, badProtoCheck, if_neg hc, z, d] using h)
    exact boxReject hb
private lemma getMemEraseOther (L : List Nat) (i j : Fin L.length) (hne : j ≠ i) :
    L.get j ∈ L.eraseIdx i.val := by
  have hh : j.val ≠ i.val := fun he => hne (Fin.ext he)
  rw [List.mem_eraseIdx_iff_getElem]
  exact ⟨j.val, j.isLt, hh, rfl⟩

lemma certifiedEssential {L : List Nat} {w : Fin L.length → Nat}
    (hcert : ∀ i : Fin L.length, uniqueLeaf L i (w i)) :
    essential (tableBank L) target ∧ (tableBank L).card = L.length := by
  classical
  let f (i : Fin L.length) := gridTable (L.get i)
  have indices (t : Table) : t ∈ tableBank L ↔ ∃ i : Fin L.length, f i = t := by
    rw [memTableBank]
    constructor
    · rintro ⟨n,hn,rfl⟩
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hn
      exact ⟨i, congrArg gridTable hi⟩
    · rintro ⟨i,rfl⟩
      exact ⟨L.get i, List.get_mem L i, rfl⟩
  have memberOther (i j : Fin L.length) (hne : j ≠ i) :
      f j ∈ tableBank (L.eraseIdx i.val) :=
    memTableBank.mpr ⟨L.get j, getMemEraseOther L i j hne, rfl⟩
  have injective : Function.Injective f := by
    intro i j eq
    by_contra hne
    obtain ⟨_,_,ord⟩ := monoPair (hcert i).1
    obtain ⟨hp,hn⟩ := (sepAt_iff _ _ _).mp (hcert i).2
    have hh := ord (f j) (memberOther i j (Ne.symm hne))
    rw [← eq] at hh
    exact hn (hh hp)
  constructor
  · intro u hu hm
    obtain ⟨i,rfl⟩ := (indices u).mp hu
    obtain ⟨hp,hn,ord⟩ := monoPair (hcert i).1
    apply hn
    refine hm _ _ ?_ hp
    intro t ht hpos
    obtain ⟨hne,hh⟩ := Finset.mem_erase.mp ht
    obtain ⟨j,rfl⟩ := (indices t).mp hh
    exact ord (f j) (memberOther i j (fun eq => hne (congrArg f eq))) hpos
  · have heq : tableBank L = Finset.univ.image f := by
      ext t
      rw [indices,Finset.mem_image]
      simp
    rw [heq, Finset.card_image_of_injective _ injective]
    simp

def rowGridMask (m : Nat) : Nat :=
  (if m.testBit 0 then 31 else 0) + (if m.testBit 1 then 992 else 0) +
  (if m.testBit 2 then 31744 else 0) + (if m.testBit 3 then 1015808 else 0) +
  (if m.testBit 4 then 32505856 else 0)

def colGridMask (m : Nat) : Nat := m + 32*m + 1024*m + 32768*m + 1048576*m

def rootBank (r c : Fin 8) : List Nat :=
  [rowGridMask (rowTriple r 0), rowGridMask (rowTriple r 1), rowGridMask (rowTriple r 2),
   colGridMask (colTriple c 0), colGridMask (colTriple c 1), colGridMask (colTriple c 2)]

lemma rowGridBit : ∀ (r : Fin 8) (i : Fin 3) (p : Fin 5 × Fin 5),
    (rowGridMask (rowTriple r i)).testBit (5*p.1.val+p.2.val) = (rowTriple r i).testBit p.1.val := by decide

lemma colGridBit : ∀ (c : Fin 8) (i : Fin 3) (p : Fin 5 × Fin 5),
    (colGridMask (colTriple c i)).testBit (5*p.1.val+p.2.val) = (colTriple c i).testBit p.2.val := by decide

lemma rootContains (r c : Fin 8) : bankTables r c ⊆ (tableBank (rootBank r c) : Set Table) := by
  rintro t (⟨k,rfl⟩ | ⟨k,rfl⟩)
  · apply memTableBank.mpr
    refine ⟨rowGridMask (rowTriple r k), ?_, ?_⟩
    · fin_cases k <;> simp [rootBank]
    · ext p
      change (rowGridMask (rowTriple r k)).testBit (5*p.1.val+p.2.val) = true ↔
        (rowTriple r k).testBit p.1.val = true
      rw [rowGridBit]
  · apply memTableBank.mpr
    refine ⟨colGridMask (colTriple c k), ?_, ?_⟩
    · fin_cases k <;> simp [rootBank]
    · ext p
      change (colGridMask (colTriple c k)).testBit (5*p.1.val+p.2.val) = true ↔
        (colTriple c k).testBit p.2.val = true
      rw [colGridBit]

def gateMask (a b : Nat) (op : Bool) : Nat := if op then a &&& b else a ||| b

lemma gridGate (a b : Nat) (op : Bool) :
    gridTable (gateMask a b op) = if op then gridTable a ∩ gridTable b else gridTable a ∪ gridTable b := by
  ext p
  cases op <;> simp [gateMask, gridTable, Nat.testBit_and, Nat.testBit_or]

def withOneRemoved (L : List Nat) (a v : Nat) : List Nat := v :: L.filter (fun x => x != a)
def withBothRemoved (L : List Nat) (a b v : Nat) : List Nat := v :: L.filter (fun x => x != a && x != b)

lemma oneBankSubset (L : List Nat) (a v : Nat) :
    insert (gridTable v) ((tableBank L).erase (gridTable a)) ⊆ tableBank (withOneRemoved L a v) := by
  classical
  intro t ht
  rcases Finset.mem_insert.mp ht with rfl | ht
  · exact memTableBank.mpr ⟨v,by simp [withOneRemoved],rfl⟩
  · obtain ⟨hne,ht⟩ := Finset.mem_erase.mp ht
    obtain ⟨x,hx,rfl⟩ := memTableBank.mp ht
    have hxa : x ≠ a := fun h => hne (congrArg gridTable h)
    exact memTableBank.mpr ⟨x,by simp [withOneRemoved,hxa,hx],rfl⟩

lemma twoBankSubset (L : List Nat) (a b v : Nat) :
    insert (gridTable v) (((tableBank L).erase (gridTable a)).erase (gridTable b)) ⊆
      tableBank (withBothRemoved L a b v) := by
  classical
  intro t ht
  rcases Finset.mem_insert.mp ht with rfl | ht
  · exact memTableBank.mpr ⟨v,by simp [withBothRemoved],rfl⟩
  · obtain ⟨hnb,ht⟩ := Finset.mem_erase.mp ht
    obtain ⟨hna,ht⟩ := Finset.mem_erase.mp ht
    obtain ⟨x,hx,rfl⟩ := memTableBank.mp ht
    have hxa : x ≠ a := fun h => hna (congrArg gridTable h)
    have hxb : x ≠ b := fun h => hnb (congrArg gridTable h)
    exact memTableBank.mpr ⟨x,by simp [withBothRemoved,hxa,hxb,hx],rfl⟩

lemma bankProtocolMono {s u : Finset Table} (hsub : s ⊆ u) {t : Table} (hp : protocol s t) :
    protocol u t := by
  classical
  obtain ⟨X,Y,hXY,hunique⟩ := hp
  refine ⟨fun b => if b ∈ s then X b else ∅, fun b => if b ∈ s then Y b else ∅, ?_, ?_⟩
  · intro b _
    by_cases h : b ∈ s
    · simpa only [h, ite_true] using hXY b h
    · simp [h]
  · intro p hp q hq
    obtain ⟨b,⟨hb,hpX,hqY⟩,hu⟩ := hunique p hp q hq
    refine ⟨b,⟨hsub hb,by simpa [hb] using hpX,by simpa [hb] using hqY⟩,?_⟩
    rintro c ⟨_,hcX,hcY⟩
    by_cases hc : c ∈ s
    · exact hu c ⟨hc,by simpa [hc] using hcX,by simpa [hc] using hcY⟩
    · simp [hc] at hcX

lemma dagFoldMono (gs : List Gate) : ∀ {A B : Set Table}, A ⊆ B → gs.foldl step A ⊆ gs.foldl step B := by
  induction gs with
  | nil => intro A B h; exact h
  | cons g gs ih =>
    intro A B h
    apply ih
    intro x hx
    rcases hx with hx | ⟨h1,h2,rfl⟩
    · exact Or.inl (h hx)
    · exact Or.inr ⟨h h1,h h2,rfl⟩

lemma bankPreservesMono {s u : Finset Table} (hsub : s ⊆ u) (h : preserves s target) :
    preserves u target := by
  intro p q hpq
  exact h p q (fun b hb => hpq b (hsub hb))

def dagRow (node : Nat) : Array Nat :=
  match node with
  | 0 => #[7032065713, 593, 499, 249, 595, 493, 599, 0, 0, 0, 0, 0,
      0, 125, 31, 125, 125, 31, 125, 291, 62, 62, 125, 135,
      125, 125, 50, 50, 343, 181, 181, 125, 25, 25, 291, 285,
      285, 291, 7120085575, 291, 125, 131, 125, 31, 125, 125, 31, 125,
      125, 0, 0, 0, 0, 0, 0, 281, 135, 281, 31, 135,
      31, 31, 181, 31, 299, 50, 50, 5714867401, 14585658031, 625, 31, 25,
      25, 31, 131, 31, 58449242401, 337, 337, 62, 291, 62, 135, 125,
      125, 135, 281, 281, 135, 31, 31, 0, 0, 0, 0, 0,
      0, 135, 335, 135, 62, 50, 50, 135, 285, 135, 41, 25,
      25, 62, 337, 62, 135, 131, 131, 50, 125, 50, 181, 343,
      181, 181, 31, 31, 50, 299, 50, 335, 135, 135, 50, 62,
      50, 0, 0, 0, 0, 0, 0, 50, 25, 25, 181, 287,
      181, 50, 131, 50, 50, 337, 50, 25, 125, 25, 285, 291,
      285, 14585658031, 5714867401, 625, 25, 31, 25, 285, 135, 135, 25, 41,
      25, 25, 50, 25, 287, 181, 181, 0, 0, 0, 0, 0,
      0, 25, 131, 25, 25, 131, 25, 7120085575, 291, 291, 131, 125,
      125, 131, 31, 31, 337, 58449242401, 337, 337, 62, 62, 131, 135,
      131, 131, 50, 50, 337, 50, 50, 131, 25, 25, 131, 25,
      25, 0, 0, 0, 0, 0, 0]
  | 1 => #[8438315713, 593, 499, 249, 596, 493, 599, 0, 0, 0, 0, 0,
      0, 125, 31, 125, 125, 31, 125, 291, 62, 62, 125, 135,
      125, 125, 50, 50, 293, 181, 181, 291, 487, 487, 125, 131,
      125, 125, 25, 25, 291, 285, 285, 31, 125, 125, 31, 125,
      125, 0, 0, 0, 0, 0, 0, 281, 135, 281, 31, 135,
      31, 31, 181, 31, 374, 50, 50, 31, 131, 31, 374, 362,
      362, 374, 587, 587, 31, 25, 25, 62, 291, 62, 135, 125,
      125, 135, 281, 281, 135, 31, 31, 0, 0, 0, 0, 0,
      0, 135, 475, 475, 62, 50, 50, 62, 362, 62, 135, 131,
      131, 135, 285, 135, 41, 25, 25, 50, 125, 50, 181, 293,
      181, 181, 31, 31, 50, 374, 50, 475, 135, 475, 50, 62,
      50, 0, 0, 0, 0, 0, 0, 50, 131, 50, 50, 362,
      50, 50, 25, 25, 181, 287, 181, 487, 291, 487, 131, 125,
      125, 131, 31, 31, 362, 374, 362, 362, 62, 62, 131, 135,
      131, 131, 50, 50, 362, 50, 50, 0, 0, 0, 0, 0,
      0, 131, 25, 25, 131, 25, 25, 25, 125, 25, 285, 291,
      285, 587, 374, 587, 25, 31, 25, 285, 135, 135, 25, 41,
      25, 25, 50, 25, 287, 181, 181, 25, 131, 25, 25, 131,
      25, 0, 0, 0, 0, 0, 0]
  | 2 => #[8438315713, 593, 499, 249, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 125, 31, 125, 125, 31, 125, 291, 62, 62, 125, 135,
      125, 125, 25, 25, 291, 285, 285, 291, 491, 291, 125, 131,
      125, 125, 50, 50, 293, 206, 206, 31, 125, 125, 31, 125,
      125, 0, 0, 0, 0, 0, 0, 281, 135, 281, 31, 135,
      31, 6417992401, 587, 587, 31, 25, 25, 31, 131, 31, 299, 491,
      491, 31, 206, 31, 50363304901, 50, 50, 62, 291, 62, 135, 125,
      125, 135, 281, 281, 135, 31, 31, 0, 0, 0, 0, 0,
      0, 135, 475, 475, 41, 25, 25, 41, 491, 41, 135, 131,
      131, 135, 581, 581, 62, 50, 50, 25, 125, 25, 285, 291,
      285, 587, 6417992401, 587, 25, 31, 25, 475, 135, 475, 25, 41,
      25, 0, 0, 0, 0, 0, 0, 25, 131, 25, 25, 131,
      25, 25, 50, 25, 287, 206, 206, 491, 291, 291, 131, 125,
      125, 131, 31, 31, 491, 299, 491, 491, 41, 41, 131, 135,
      131, 131, 25, 25, 131, 25, 25, 0, 0, 0, 0, 0,
      0, 131, 206, 131, 493, 50, 50, 50, 125, 50, 206, 293,
      206, 206, 31, 31, 50, 50363304901, 50, 581, 135, 581, 50, 62,
      50, 50, 25, 25, 206, 287, 206, 206, 131, 131, 50, 493,
      50, 0, 0, 0, 0, 0, 0]
  | 3 => #[7735190713, 593, 499, 249, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 125, 31, 125, 125, 31, 125, 291, 62, 62, 125, 135,
      125, 125, 25, 25, 291, 285, 285, 125, 50, 50, 7735190713, 231,
      231, 291, 7824336007, 291, 125, 131, 125, 31, 125, 125, 31, 125,
      125, 0, 0, 0, 0, 0, 0, 281, 135, 281, 31, 135,
      31, 6417992401, 585, 585, 31, 25, 25, 31, 231, 31, 299, 50,
      50, 31, 131, 31, 59152367401, 60558711007, 626, 62, 291, 62, 135, 125,
      125, 135, 281, 281, 135, 31, 31, 0, 0, 0, 0, 0,
      0, 135, 285, 135, 41, 25, 25, 135, 491, 135, 62, 50,
      50, 41, 581, 581, 135, 131, 131, 25, 125, 25, 285, 291,
      285, 585, 6417992401, 585, 25, 31, 25, 285, 135, 135, 25, 41,
      25, 0, 0, 0, 0, 0, 0, 25, 50, 25, 287, 231,
      231, 25, 131, 25, 25, 131, 25, 50, 125, 50, 231, 7735190713,
      231, 231, 31, 31, 50, 299, 50, 491, 135, 135, 50, 62,
      50, 50, 25, 25, 231, 287, 231, 0, 0, 0, 0, 0,
      0, 231, 131, 131, 50, 599, 50, 7824336007, 291, 291, 131, 125,
      125, 131, 31, 31, 60558711007, 59152367401, 626, 581, 41, 581, 131, 135,
      131, 131, 25, 25, 131, 25, 25, 131, 231, 131, 599, 50,
      50, 0, 0, 0, 0, 0, 0]
  | 4 => #[7032065713, 593, 499, 249, 595, 493, 599, 0, 0, 0, 0, 0,
      0, 125, 31, 125, 125, 31, 125, 291, 62, 62, 125, 135,
      125, 125, 25, 25, 291, 285, 285, 125, 50, 50, 7032065713, 181,
      181, 291, 7121211007, 291, 125, 131, 125, 31, 125, 125, 31, 125,
      125, 0, 0, 0, 0, 0, 0, 281, 135, 281, 31, 135,
      31, 6417992401, 585, 585, 31, 25, 25, 31, 181, 31, 299, 50,
      50, 31, 131, 31, 59152367401, 59855586007, 627, 62, 291, 62, 135, 125,
      125, 135, 281, 281, 135, 31, 31, 0, 0, 0, 0, 0,
      0, 135, 285, 135, 41, 25, 25, 135, 491, 135, 62, 50,
      50, 62, 581, 581, 135, 131, 131, 25, 125, 25, 285, 291,
      285, 585, 6417992401, 585, 25, 31, 25, 285, 135, 135, 25, 41,
      25, 0, 0, 0, 0, 0, 0, 25, 50, 25, 287, 181,
      181, 25, 131, 25, 25, 131, 25, 50, 125, 50, 181, 7032065713,
      181, 181, 31, 31, 50, 299, 50, 491, 135, 135, 50, 62,
      50, 50, 25, 25, 181, 287, 181, 0, 0, 0, 0, 0,
      0, 50, 131, 50, 50, 599, 50, 7121211007, 291, 291, 131, 125,
      125, 131, 31, 31, 59855586007, 59152367401, 627, 581, 62, 581, 131, 135,
      131, 131, 25, 25, 131, 25, 25, 131, 50, 50, 599, 50,
      50, 0, 0, 0, 0, 0, 0]
  | 5 => #[8438315713, 593, 499, 249, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 125, 31, 125, 125, 31, 125, 291, 62, 62, 125, 135,
      125, 125, 25, 25, 291, 285, 285, 291, 491, 291, 125, 131,
      125, 125, 50, 50, 293, 181, 181, 31, 125, 125, 31, 125,
      125, 0, 0, 0, 0, 0, 0, 281, 135, 281, 31, 135,
      31, 6417992401, 587, 587, 31, 25, 25, 31, 131, 31, 299, 491,
      491, 31, 181, 31, 50363304901, 50, 50, 62, 291, 62, 135, 125,
      125, 135, 281, 281, 135, 31, 31, 0, 0, 0, 0, 0,
      0, 135, 475, 475, 41, 25, 25, 62, 491, 62, 135, 131,
      131, 135, 581, 581, 62, 50, 50, 25, 125, 25, 285, 291,
      285, 587, 6417992401, 587, 25, 31, 25, 475, 135, 475, 25, 41,
      25, 0, 0, 0, 0, 0, 0, 25, 131, 25, 25, 131,
      25, 25, 50, 25, 287, 181, 181, 491, 291, 291, 131, 125,
      125, 131, 31, 31, 491, 299, 491, 491, 62, 62, 131, 135,
      131, 131, 25, 25, 131, 25, 25, 0, 0, 0, 0, 0,
      0, 131, 50, 50, 493, 50, 50, 50, 125, 50, 181, 293,
      181, 181, 31, 31, 50, 50363304901, 50, 581, 135, 581, 50, 62,
      50, 50, 25, 25, 181, 287, 181, 50, 131, 50, 50, 493,
      50, 0, 0, 0, 0, 0, 0]
  | 6 => #[8438315713, 593, 499, 249, 596, 493, 599, 0, 0, 0, 0, 0,
      0, 125, 31, 125, 125, 31, 125, 291, 62, 62, 125, 135,
      125, 291, 487, 487, 125, 131, 125, 125, 50, 50, 8438315713, 181,
      181, 125, 25, 25, 291, 285, 285, 31, 125, 125, 31, 125,
      125, 0, 0, 0, 0, 0, 0, 281, 135, 281, 31, 135,
      31, 31, 131, 31, 374, 362, 362, 31, 181, 31, 374, 50,
      50, 374, 585, 585, 31, 25, 25, 62, 291, 62, 135, 125,
      125, 135, 281, 281, 135, 31, 31, 0, 0, 0, 0, 0,
      0, 62, 581, 581, 135, 131, 131, 135, 475, 475, 62, 50,
      50, 135, 285, 135, 41, 25, 25, 487, 291, 487, 131, 125,
      125, 131, 31, 31, 362, 374, 362, 581, 62, 581, 131, 135,
      131, 0, 0, 0, 0, 0, 0, 131, 50, 50, 362, 50,
      50, 131, 25, 25, 131, 25, 25, 50, 125, 50, 181, 8438315713,
      181, 181, 31, 31, 50, 374, 50, 475, 135, 475, 50, 62,
      50, 50, 131, 50, 50, 362, 50, 0, 0, 0, 0, 0,
      0, 50, 25, 25, 181, 287, 181, 25, 125, 25, 285, 291,
      285, 585, 374, 585, 25, 31, 25, 285, 135, 135, 25, 41,
      25, 25, 131, 25, 25, 131, 25, 25, 50, 25, 287, 181,
      181, 0, 0, 0, 0, 0, 0]
  | 7 => #[8438315713, 593, 499, 249, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 125, 31, 125, 125, 31, 125, 291, 62, 62, 125, 135,
      125, 291, 491, 291, 125, 131, 125, 125, 25, 25, 291, 285,
      285, 125, 50, 50, 343, 181, 181, 31, 125, 125, 31, 125,
      125, 0, 0, 0, 0, 0, 0, 281, 135, 281, 31, 135,
      31, 31, 131, 31, 299, 337, 337, 5714867401, 14588313031, 628, 31, 25,
      25, 31, 181, 31, 49660179901, 50, 50, 62, 291, 62, 135, 125,
      125, 135, 281, 281, 135, 31, 31, 0, 0, 0, 0, 0,
      0, 62, 337, 62, 135, 131, 131, 135, 475, 475, 41, 25,
      25, 135, 335, 135, 62, 50, 50, 491, 291, 291, 131, 125,
      125, 131, 31, 31, 337, 299, 337, 337, 62, 62, 131, 135,
      131, 0, 0, 0, 0, 0, 0, 131, 25, 25, 131, 25,
      25, 131, 50, 50, 337, 50, 50, 25, 125, 25, 285, 291,
      285, 14588313031, 5714867401, 628, 25, 31, 25, 475, 135, 475, 25, 41,
      25, 25, 131, 25, 25, 131, 25, 0, 0, 0, 0, 0,
      0, 25, 50, 25, 287, 181, 181, 50, 125, 50, 181, 343,
      181, 181, 31, 31, 50, 49660179901, 50, 335, 135, 135, 50, 62,
      50, 50, 131, 50, 50, 337, 50, 50, 25, 25, 181, 287,
      181, 0, 0, 0, 0, 0, 0]
  | 8 => #[19942431943, 593, 499, 374, 595, 493, 599, 0, 0, 0, 0, 0,
      0, 593, 62, 62, 125, 135, 125, 125, 31, 125, 125, 31,
      125, 125, 50, 50, 192, 181, 181, 125, 25, 25, 14668994443, 285,
      285, 192, 7120085569, 192, 125, 131, 125, 62, 593, 62, 135, 125,
      125, 0, 0, 0, 0, 0, 0, 135, 281, 281, 135, 31,
      31, 135, 335, 135, 62, 50, 50, 135, 285, 135, 199, 25,
      25, 62, 337, 62, 135, 131, 131, 31, 125, 125, 31, 125,
      125, 281, 135, 281, 31, 135, 31, 0, 0, 0, 0, 0,
      0, 31, 181, 31, 67, 50, 50, 67, 492, 67, 31, 25,
      25, 31, 131, 31, 68, 337, 337, 50, 125, 50, 181, 192,
      181, 335, 135, 135, 50, 62, 50, 181, 31, 31, 50, 67,
      50, 0, 0, 0, 0, 0, 0, 50, 25, 25, 181, 287,
      181, 50, 131, 50, 50, 337, 50, 25, 125, 25, 285, 14668994443,
      285, 285, 135, 135, 25, 199, 25, 492, 67, 67, 25, 31,
      25, 25, 50, 25, 287, 181, 181, 0, 0, 0, 0, 0,
      0, 25, 131, 25, 25, 131, 25, 7120085569, 192, 192, 131, 125,
      125, 337, 62, 62, 131, 135, 131, 131, 31, 31, 337, 68,
      337, 131, 50, 50, 337, 50, 50, 131, 25, 25, 131, 25,
      25, 0, 0, 0, 0, 0, 0]
  | 9 => #[19951431943, 593, 499, 374, 596, 493, 599, 0, 0, 0, 0, 0,
      0, 593, 62, 62, 125, 135, 125, 125, 31, 125, 125, 31,
      125, 125, 50, 50, 192, 181, 181, 192, 492, 192, 125, 131,
      125, 125, 25, 25, 193, 285, 285, 62, 593, 62, 135, 125,
      125, 0, 0, 0, 0, 0, 0, 135, 281, 281, 135, 31,
      31, 135, 581, 581, 62, 50, 50, 62, 362, 62, 135, 131,
      131, 135, 285, 135, 50450493301, 25, 25, 31, 125, 125, 31, 125,
      125, 281, 135, 281, 31, 135, 31, 0, 0, 0, 0, 0,
      0, 31, 475, 475, 67, 50, 50, 31, 131, 31, 374, 362,
      362, 67, 587, 587, 31, 25, 25, 50, 125, 50, 181, 192,
      181, 581, 135, 581, 50, 62, 50, 475, 31, 475, 50, 67,
      50, 0, 0, 0, 0, 0, 0, 50, 131, 50, 50, 362,
      50, 50, 25, 25, 181, 287, 181, 492, 192, 192, 131, 125,
      125, 362, 62, 62, 131, 135, 131, 131, 31, 31, 362, 374,
      362, 131, 50, 50, 362, 50, 50, 0, 0, 0, 0, 0,
      0, 131, 25, 25, 131, 25, 25, 25, 125, 25, 285, 193,
      285, 285, 135, 135, 25, 50450493301, 25, 587, 67, 587, 25, 31,
      25, 25, 50, 25, 287, 181, 181, 25, 131, 25, 25, 131,
      25, 0, 0, 0, 0, 0, 0]
  | 10 => #[16787383843, 593, 499, 374, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 593, 62, 62, 125, 135, 125, 125, 31, 125, 125, 31,
      125, 125, 25, 25, 218, 285, 285, 218, 481, 481, 125, 131,
      125, 125, 50, 50, 142, 206, 206, 62, 593, 62, 135, 125,
      125, 0, 0, 0, 0, 0, 0, 135, 281, 281, 135, 31,
      31, 135, 285, 135, 149, 25, 25, 14942680801, 6074308279, 629, 135, 131,
      131, 135, 581, 581, 62, 50, 50, 31, 125, 125, 31, 125,
      125, 281, 135, 281, 31, 135, 31, 0, 0, 0, 0, 0,
      0, 67, 475, 475, 31, 25, 25, 31, 131, 31, 67, 6074308279,
      67, 31, 206, 31, 67, 50, 50, 25, 125, 25, 285, 218,
      285, 285, 135, 135, 25, 149, 25, 475, 67, 475, 25, 31,
      25, 0, 0, 0, 0, 0, 0, 25, 131, 25, 25, 131,
      25, 25, 50, 25, 287, 206, 206, 481, 218, 481, 131, 125,
      125, 6074308279, 14942680801, 629, 131, 135, 131, 131, 31, 31, 6074308279, 67,
      67, 131, 25, 25, 131, 25, 25, 0, 0, 0, 0, 0,
      0, 131, 206, 131, 493, 50, 50, 50, 125, 50, 206, 142,
      206, 581, 135, 581, 50, 62, 50, 206, 31, 31, 50, 67,
      50, 50, 25, 25, 206, 287, 206, 206, 131, 131, 50, 493,
      50, 0, 0, 0, 0, 0, 0]
  | 11 => #[16778383843, 593, 499, 374, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 593, 62, 62, 125, 135, 125, 125, 31, 125, 125, 31,
      125, 125, 25, 25, 143, 285, 285, 125, 50, 50, 142, 231,
      231, 16782883843, 7829961001, 630, 125, 131, 125, 62, 593, 62, 135, 125,
      125, 0, 0, 0, 0, 0, 0, 135, 281, 281, 135, 31,
      31, 135, 285, 135, 249, 25, 25, 135, 5984867659, 135, 62, 50,
      50, 249, 581, 581, 135, 131, 131, 31, 125, 125, 31, 125,
      125, 281, 135, 281, 31, 135, 31, 0, 0, 0, 0, 0,
      0, 67, 585, 585, 31, 25, 25, 31, 231, 31, 67, 50,
      50, 31, 131, 31, 67, 60564336001, 67, 25, 125, 25, 285, 143,
      285, 285, 135, 135, 25, 249, 25, 585, 67, 585, 25, 31,
      25, 0, 0, 0, 0, 0, 0, 25, 50, 25, 287, 231,
      231, 25, 131, 25, 25, 131, 25, 50, 125, 50, 231, 142,
      231, 5984867659, 135, 135, 50, 62, 50, 231, 31, 31, 50, 67,
      50, 50, 25, 25, 231, 287, 231, 0, 0, 0, 0, 0,
      0, 231, 131, 131, 50, 599, 50, 7829961001, 16782883843, 630, 131, 125,
      125, 581, 249, 581, 131, 135, 131, 131, 31, 31, 60564336001, 67,
      67, 131, 25, 25, 131, 25, 25, 131, 231, 131, 599, 50,
      50, 0, 0, 0, 0, 0, 0]
  | 12 => #[16075258843, 593, 499, 374, 595, 493, 599, 0, 0, 0, 0, 0,
      0, 593, 62, 62, 125, 135, 125, 125, 31, 125, 125, 31,
      125, 125, 25, 25, 143, 285, 285, 125, 50, 50, 192, 181,
      181, 192, 7126836001, 192, 125, 131, 125, 62, 593, 62, 135, 125,
      125, 0, 0, 0, 0, 0, 0, 135, 281, 281, 135, 31,
      31, 135, 285, 135, 199, 25, 25, 135, 23641926931, 135, 62, 50,
      50, 62, 581, 581, 135, 131, 131, 31, 125, 125, 31, 125,
      125, 281, 135, 281, 31, 135, 31, 0, 0, 0, 0, 0,
      0, 67, 585, 585, 31, 25, 25, 31, 181, 31, 67, 50,
      50, 31, 131, 31, 43, 59861211001, 43, 25, 125, 25, 285, 143,
      285, 285, 135, 135, 25, 199, 25, 585, 67, 585, 25, 31,
      25, 0, 0, 0, 0, 0, 0, 25, 50, 25, 287, 181,
      181, 25, 131, 25, 25, 131, 25, 50, 125, 50, 181, 192,
      181, 23641926931, 135, 135, 50, 62, 50, 181, 31, 31, 50, 67,
      50, 50, 25, 25, 181, 287, 181, 0, 0, 0, 0, 0,
      0, 50, 131, 50, 50, 599, 50, 7126836001, 192, 192, 131, 125,
      125, 581, 62, 581, 131, 135, 131, 131, 31, 31, 59861211001, 43,
      43, 131, 25, 25, 131, 25, 25, 131, 50, 50, 599, 50,
      50, 0, 0, 0, 0, 0, 0]
  | 13 => #[16787383843, 593, 499, 374, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 593, 62, 62, 125, 135, 125, 125, 31, 125, 125, 31,
      125, 125, 25, 25, 193, 285, 285, 192, 481, 481, 125, 131,
      125, 125, 50, 50, 192, 181, 181, 62, 593, 62, 135, 125,
      125, 0, 0, 0, 0, 0, 0, 135, 281, 281, 135, 31,
      31, 135, 285, 135, 149, 25, 25, 62, 5371183279, 62, 135, 131,
      131, 135, 581, 581, 62, 50, 50, 31, 125, 125, 31, 125,
      125, 281, 135, 281, 31, 135, 31, 0, 0, 0, 0, 0,
      0, 67, 475, 475, 31, 25, 25, 31, 131, 31, 299, 5371183279,
      299, 31, 181, 31, 67, 50, 50, 25, 125, 25, 285, 193,
      285, 285, 135, 135, 25, 149, 25, 475, 67, 475, 25, 31,
      25, 0, 0, 0, 0, 0, 0, 25, 131, 25, 25, 131,
      25, 25, 50, 25, 287, 181, 181, 481, 192, 481, 131, 125,
      125, 5371183279, 62, 62, 131, 135, 131, 131, 31, 31, 5371183279, 299,
      299, 131, 25, 25, 131, 25, 25, 0, 0, 0, 0, 0,
      0, 131, 50, 50, 493, 50, 50, 50, 125, 50, 181, 192,
      181, 581, 135, 581, 50, 62, 50, 181, 31, 31, 50, 67,
      50, 50, 25, 25, 181, 287, 181, 50, 131, 50, 50, 493,
      50, 0, 0, 0, 0, 0, 0]
  | 14 => #[2373350755, 593, 499, 374, 596, 493, 599, 0, 0, 0, 0, 0,
      0, 593, 62, 62, 125, 135, 125, 125, 31, 125, 125, 31,
      125, 192, 492, 192, 125, 131, 125, 125, 50, 50, 192, 181,
      181, 125, 25, 25, 143, 285, 285, 62, 593, 62, 135, 125,
      125, 0, 0, 0, 0, 0, 0, 135, 281, 281, 135, 31,
      31, 62, 581, 581, 135, 131, 131, 135, 360, 135, 62, 50,
      50, 135, 285, 135, 50098930801, 25, 25, 31, 125, 125, 31, 125,
      125, 281, 135, 281, 31, 135, 31, 0, 0, 0, 0, 0,
      0, 31, 131, 31, 43, 362, 362, 31, 475, 475, 67, 50,
      50, 67, 585, 585, 31, 25, 25, 492, 192, 192, 131, 125,
      125, 581, 62, 581, 131, 135, 131, 131, 31, 31, 362, 43,
      362, 0, 0, 0, 0, 0, 0, 131, 50, 50, 362, 50,
      50, 131, 25, 25, 131, 25, 25, 50, 125, 50, 181, 192,
      181, 360, 135, 135, 50, 62, 50, 475, 31, 475, 50, 67,
      50, 50, 131, 50, 50, 362, 50, 0, 0, 0, 0, 0,
      0, 50, 25, 25, 181, 287, 181, 25, 125, 25, 285, 143,
      285, 285, 135, 135, 25, 50098930801, 25, 585, 67, 585, 25, 31,
      25, 25, 131, 25, 25, 131, 25, 25, 50, 25, 287, 181,
      181, 0, 0, 0, 0, 0, 0]
  | 15 => #[19942431955, 593, 499, 374, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 593, 62, 62, 125, 135, 125, 125, 31, 125, 125, 31,
      125, 192, 481, 481, 125, 131, 125, 125, 25, 25, 14668994455, 285,
      285, 125, 50, 50, 192, 181, 181, 62, 593, 62, 135, 125,
      125, 0, 0, 0, 0, 0, 0, 135, 281, 281, 135, 31,
      31, 62, 337, 62, 135, 131, 131, 135, 285, 135, 149, 25,
      25, 135, 335, 135, 62, 50, 50, 31, 125, 125, 31, 125,
      125, 281, 135, 281, 31, 135, 31, 0, 0, 0, 0, 0,
      0, 31, 131, 31, 68, 337, 337, 67, 475, 475, 31, 25,
      25, 31, 181, 31, 67, 50, 50, 481, 192, 481, 131, 125,
      125, 337, 62, 62, 131, 135, 131, 131, 31, 31, 337, 68,
      337, 0, 0, 0, 0, 0, 0, 131, 25, 25, 131, 25,
      25, 131, 50, 50, 337, 50, 50, 25, 125, 25, 285, 14668994455,
      285, 285, 135, 135, 25, 149, 25, 475, 67, 475, 25, 31,
      25, 25, 131, 25, 25, 131, 25, 0, 0, 0, 0, 0,
      0, 25, 50, 25, 287, 181, 181, 50, 125, 50, 181, 192,
      181, 335, 135, 135, 50, 62, 50, 181, 31, 31, 50, 67,
      50, 50, 131, 50, 50, 337, 50, 50, 25, 25, 181, 287,
      181, 0, 0, 0, 0, 0, 0]
  | 16 => #[52472207185, 593, 499, 124, 595, 493, 599, 0, 0, 0, 0, 0,
      0, 31, 125, 125, 31, 125, 125, 281, 135, 281, 31, 135,
      31, 31, 181, 31, 343, 50, 50, 343, 487, 487, 31, 25,
      25, 31, 131, 31, 343, 337, 337, 125, 31, 125, 125, 31,
      125, 0, 0, 0, 0, 0, 0, 296, 62, 62, 125, 135,
      125, 125, 50, 50, 299, 181, 181, 125, 25, 25, 296, 285,
      285, 296, 587, 587, 125, 131, 125, 135, 281, 281, 135, 31,
      31, 62, 296, 62, 135, 125, 125, 0, 0, 0, 0, 0,
      0, 135, 575, 575, 62, 50, 50, 135, 285, 135, 46, 25,
      25, 62, 337, 62, 135, 131, 131, 181, 31, 31, 50, 343,
      50, 50, 125, 50, 181, 299, 181, 575, 135, 575, 50, 62,
      50, 0, 0, 0, 0, 0, 0, 50, 25, 25, 181, 287,
      181, 50, 131, 50, 50, 337, 50, 487, 343, 487, 25, 31,
      25, 25, 125, 25, 285, 296, 285, 285, 135, 135, 25, 46,
      25, 25, 50, 25, 287, 181, 181, 0, 0, 0, 0, 0,
      0, 25, 131, 25, 25, 131, 25, 131, 31, 31, 337, 343,
      337, 587, 296, 587, 131, 125, 125, 337, 62, 62, 131, 135,
      131, 131, 50, 50, 337, 50, 50, 131, 25, 25, 131, 25,
      25, 0, 0, 0, 0, 0, 0]
  | 17 => #[51417519685, 593, 499, 124, 596, 493, 599, 0, 0, 0, 0, 0,
      0, 31, 125, 125, 31, 125, 125, 281, 135, 281, 31, 135,
      31, 31, 181, 31, 293, 50, 50, 31, 131, 31, 60206582185, 362,
      362, 7472207185, 16343470537, 631, 31, 25, 25, 125, 31, 125, 125, 31,
      125, 0, 0, 0, 0, 0, 0, 296, 62, 62, 125, 135,
      125, 125, 50, 50, 374, 181, 181, 296, 5362183075, 296, 125, 131,
      125, 125, 25, 25, 296, 285, 285, 135, 281, 281, 135, 31,
      31, 62, 296, 62, 135, 125, 125, 0, 0, 0, 0, 0,
      0, 135, 360, 135, 62, 50, 50, 62, 362, 62, 135, 131,
      131, 135, 285, 135, 193, 25, 25, 181, 31, 31, 50, 293,
      50, 50, 125, 50, 181, 374, 181, 360, 135, 135, 50, 62,
      50, 0, 0, 0, 0, 0, 0, 50, 131, 50, 50, 362,
      50, 50, 25, 25, 181, 287, 181, 131, 31, 31, 362, 60206582185,
      362, 5362183075, 296, 296, 131, 125, 125, 362, 62, 62, 131, 135,
      131, 131, 50, 50, 362, 50, 50, 0, 0, 0, 0, 0,
      0, 131, 25, 25, 131, 25, 25, 16343470537, 7472207185, 631, 25, 31,
      25, 25, 125, 25, 285, 296, 285, 285, 135, 135, 25, 193,
      25, 25, 50, 25, 287, 181, 181, 25, 131, 25, 25, 131,
      25, 0, 0, 0, 0, 0, 0]
  | 18 => #[52472207185, 593, 499, 124, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 31, 125, 125, 31, 125, 125, 281, 135, 281, 31, 135,
      31, 8526894685, 485, 485, 31, 25, 25, 31, 131, 31, 61261269685, 58800245791,
      632, 31, 206, 31, 293, 50, 50, 125, 31, 125, 125, 31,
      125, 0, 0, 0, 0, 0, 0, 296, 62, 62, 125, 135,
      125, 125, 25, 25, 296, 285, 285, 296, 6065870791, 296, 125, 131,
      125, 125, 50, 50, 7735190893, 206, 206, 135, 281, 281, 135, 31,
      31, 62, 296, 62, 135, 125, 125, 0, 0, 0, 0, 0,
      0, 135, 285, 135, 218, 25, 25, 218, 481, 481, 135, 131,
      131, 135, 596, 135, 62, 50, 50, 485, 8526894685, 485, 25, 31,
      25, 25, 125, 25, 285, 296, 285, 285, 135, 135, 25, 218,
      25, 0, 0, 0, 0, 0, 0, 25, 131, 25, 25, 131,
      25, 25, 50, 25, 287, 206, 206, 131, 31, 31, 58800245791, 61261269685,
      632, 6065870791, 296, 296, 131, 125, 125, 481, 218, 481, 131, 135,
      131, 131, 25, 25, 131, 25, 25, 0, 0, 0, 0, 0,
      0, 131, 206, 131, 493, 50, 50, 206, 31, 31, 50, 293,
      50, 50, 125, 50, 206, 7735190893, 206, 596, 135, 135, 50, 62,
      50, 50, 25, 25, 206, 287, 206, 206, 131, 131, 50, 493,
      50, 0, 0, 0, 0, 0, 0]
  | 19 => #[52472207185, 593, 499, 124, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 31, 125, 125, 31, 125, 125, 281, 135, 281, 31, 135,
      31, 8526894685, 487, 487, 31, 25, 25, 31, 231, 31, 52472207185, 50,
      50, 31, 131, 31, 293, 596, 293, 125, 31, 125, 125, 31,
      125, 0, 0, 0, 0, 0, 0, 296, 62, 62, 125, 135,
      125, 125, 25, 25, 296, 285, 285, 125, 50, 50, 299, 231,
      231, 296, 596, 296, 125, 131, 125, 135, 281, 281, 135, 31,
      31, 62, 296, 62, 135, 125, 125, 0, 0, 0, 0, 0,
      0, 135, 575, 575, 143, 25, 25, 135, 481, 481, 62, 50,
      50, 46, 596, 46, 135, 131, 131, 487, 8526894685, 487, 25, 31,
      25, 25, 125, 25, 285, 296, 285, 575, 135, 575, 25, 143,
      25, 0, 0, 0, 0, 0, 0, 25, 50, 25, 287, 231,
      231, 25, 131, 25, 25, 131, 25, 231, 31, 31, 50, 52472207185,
      50, 50, 125, 50, 231, 299, 231, 481, 135, 481, 50, 62,
      50, 50, 25, 25, 231, 287, 231, 0, 0, 0, 0, 0,
      0, 231, 131, 131, 50, 599, 50, 131, 31, 31, 596, 293,
      293, 596, 296, 296, 131, 125, 125, 596, 46, 46, 131, 135,
      131, 131, 25, 25, 131, 25, 25, 131, 231, 131, 599, 50,
      50, 0, 0, 0, 0, 0, 0]
  | 20 => #[52472207185, 593, 499, 124, 595, 493, 599, 0, 0, 0, 0, 0,
      0, 31, 125, 125, 31, 125, 125, 281, 135, 281, 31, 135,
      31, 8526894685, 487, 487, 31, 25, 25, 31, 181, 31, 52472207185, 50,
      50, 31, 131, 31, 293, 596, 293, 125, 31, 125, 125, 31,
      125, 0, 0, 0, 0, 0, 0, 296, 62, 62, 125, 135,
      125, 125, 25, 25, 296, 285, 285, 125, 50, 50, 299, 181,
      181, 296, 596, 296, 125, 131, 125, 135, 281, 281, 135, 31,
      31, 62, 296, 62, 135, 125, 125, 0, 0, 0, 0, 0,
      0, 135, 575, 575, 143, 25, 25, 135, 481, 481, 62, 50,
      50, 62, 596, 62, 135, 131, 131, 487, 8526894685, 487, 25, 31,
      25, 25, 125, 25, 285, 296, 285, 575, 135, 575, 25, 143,
      25, 0, 0, 0, 0, 0, 0, 25, 50, 25, 287, 181,
      181, 25, 131, 25, 25, 131, 25, 181, 31, 31, 50, 52472207185,
      50, 50, 125, 50, 181, 299, 181, 481, 135, 481, 50, 62,
      50, 50, 25, 25, 181, 287, 181, 0, 0, 0, 0, 0,
      0, 50, 131, 50, 50, 599, 50, 131, 31, 31, 596, 293,
      293, 596, 296, 296, 131, 125, 125, 596, 62, 62, 131, 135,
      131, 131, 25, 25, 131, 25, 25, 131, 50, 50, 599, 50,
      50, 0, 0, 0, 0, 0, 0]
  | 21 => #[52472207185, 593, 499, 124, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 31, 125, 125, 31, 125, 125, 281, 135, 281, 31, 135,
      31, 8526894685, 485, 485, 31, 25, 25, 31, 131, 31, 61261269685, 58097120791,
      633, 31, 181, 31, 293, 50, 50, 125, 31, 125, 125, 31,
      125, 0, 0, 0, 0, 0, 0, 296, 62, 62, 125, 135,
      125, 125, 25, 25, 296, 285, 285, 296, 5362745791, 296, 125, 131,
      125, 125, 50, 50, 5274253393, 181, 181, 135, 281, 281, 135, 31,
      31, 62, 296, 62, 135, 125, 125, 0, 0, 0, 0, 0,
      0, 135, 285, 135, 193, 25, 25, 62, 481, 481, 135, 131,
      131, 135, 596, 135, 62, 50, 50, 485, 8526894685, 485, 25, 31,
      25, 25, 125, 25, 285, 296, 285, 285, 135, 135, 25, 193,
      25, 0, 0, 0, 0, 0, 0, 25, 131, 25, 25, 131,
      25, 25, 50, 25, 287, 181, 181, 131, 31, 31, 58097120791, 61261269685,
      633, 5362745791, 296, 296, 131, 125, 125, 481, 62, 481, 131, 135,
      131, 131, 25, 25, 131, 25, 25, 0, 0, 0, 0, 0,
      0, 131, 50, 50, 493, 50, 50, 181, 31, 31, 50, 293,
      50, 50, 125, 50, 181, 5274253393, 181, 596, 135, 135, 50, 62,
      50, 50, 25, 25, 181, 287, 181, 50, 131, 50, 50, 493,
      50, 0, 0, 0, 0, 0, 0]
  | 22 => #[51417519685, 593, 499, 124, 596, 493, 599, 0, 0, 0, 0, 0,
      0, 31, 125, 125, 31, 125, 125, 281, 135, 281, 31, 135,
      31, 31, 131, 31, 293, 362, 362, 31, 181, 31, 51417519685, 50,
      50, 7472207185, 16345653037, 634, 31, 25, 25, 125, 31, 125, 125, 31,
      125, 0, 0, 0, 0, 0, 0, 296, 62, 62, 125, 135,
      125, 296, 596, 296, 125, 131, 125, 125, 50, 50, 374, 181,
      181, 125, 25, 25, 296, 285, 285, 135, 281, 281, 135, 31,
      31, 62, 296, 62, 135, 125, 125, 0, 0, 0, 0, 0,
      0, 62, 362, 62, 135, 131, 131, 135, 360, 135, 62, 50,
      50, 135, 575, 575, 143, 25, 25, 131, 31, 31, 362, 293,
      362, 596, 296, 296, 131, 125, 125, 362, 62, 62, 131, 135,
      131, 0, 0, 0, 0, 0, 0, 131, 50, 50, 362, 50,
      50, 131, 25, 25, 131, 25, 25, 181, 31, 31, 50, 51417519685,
      50, 50, 125, 50, 181, 374, 181, 360, 135, 135, 50, 62,
      50, 50, 131, 50, 50, 362, 50, 0, 0, 0, 0, 0,
      0, 50, 25, 25, 181, 287, 181, 16345653037, 7472207185, 634, 25, 31,
      25, 25, 125, 25, 285, 296, 285, 575, 135, 575, 25, 143,
      25, 25, 131, 25, 25, 131, 25, 25, 50, 25, 287, 181,
      181, 0, 0, 0, 0, 0, 0]
  | 23 => #[52472207185, 593, 499, 124, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 31, 125, 125, 31, 125, 125, 281, 135, 281, 31, 135,
      31, 31, 131, 31, 343, 337, 337, 343, 485, 485, 31, 25,
      25, 31, 181, 31, 343, 50, 50, 125, 31, 125, 125, 31,
      125, 0, 0, 0, 0, 0, 0, 296, 62, 62, 125, 135,
      125, 296, 587, 587, 125, 131, 125, 125, 25, 25, 296, 285,
      285, 125, 50, 50, 6328940893, 181, 181, 135, 281, 281, 135, 31,
      31, 62, 296, 62, 135, 125, 125, 0, 0, 0, 0, 0,
      0, 62, 481, 481, 135, 131, 131, 135, 285, 135, 46, 25,
      25, 135, 575, 575, 62, 50, 50, 131, 31, 31, 337, 343,
      337, 587, 296, 587, 131, 125, 125, 481, 62, 481, 131, 135,
      131, 0, 0, 0, 0, 0, 0, 131, 25, 25, 131, 25,
      25, 131, 50, 50, 337, 50, 50, 485, 343, 485, 25, 31,
      25, 25, 125, 25, 285, 296, 285, 285, 135, 135, 25, 46,
      25, 25, 131, 25, 25, 131, 25, 0, 0, 0, 0, 0,
      0, 25, 50, 25, 287, 181, 181, 181, 31, 31, 50, 343,
      50, 50, 125, 50, 181, 6328940893, 181, 575, 135, 575, 50, 62,
      50, 50, 131, 50, 50, 337, 50, 50, 25, 25, 181, 287,
      181, 0, 0, 0, 0, 0, 0]
  | 24 => #[8525868649, 593, 499, 374, 595, 493, 599, 0, 0, 0, 0, 0,
      0, 281, 135, 281, 31, 135, 31, 31, 125, 125, 31, 125,
      125, 31, 181, 31, 67, 50, 50, 67, 492, 67, 31, 25,
      25, 31, 131, 31, 68, 337, 337, 135, 281, 281, 135, 31,
      31, 0, 0, 0, 0, 0, 0, 62, 296, 62, 135, 125,
      125, 135, 575, 575, 62, 50, 50, 135, 285, 135, 46, 25,
      25, 62, 337, 62, 135, 131, 131, 125, 31, 125, 125, 31,
      125, 296, 62, 62, 125, 135, 125, 0, 0, 0, 0, 0,
      0, 125, 50, 50, 192, 181, 181, 125, 25, 25, 296, 285,
      285, 192, 587, 587, 125, 131, 125, 181, 31, 31, 50, 67,
      50, 575, 135, 575, 50, 62, 50, 50, 125, 50, 181, 192,
      181, 0, 0, 0, 0, 0, 0, 50, 25, 25, 181, 287,
      181, 50, 131, 50, 50, 337, 50, 492, 67, 67, 25, 31,
      25, 285, 135, 135, 25, 46, 25, 25, 125, 25, 285, 296,
      285, 25, 50, 25, 287, 181, 181, 0, 0, 0, 0, 0,
      0, 25, 131, 25, 25, 131, 25, 131, 31, 31, 337, 68,
      337, 337, 62, 62, 131, 135, 131, 587, 192, 587, 131, 125,
      125, 131, 50, 50, 337, 50, 50, 131, 25, 25, 131, 25,
      25, 0, 0, 0, 0, 0, 0]
  | 25 => #[7471181149, 593, 499, 374, 596, 493, 599, 0, 0, 0, 0, 0,
      0, 281, 135, 281, 31, 135, 31, 31, 125, 125, 31, 125,
      125, 31, 475, 475, 67, 50, 50, 31, 131, 31, 7471181149, 362,
      362, 67, 7385874397, 67, 31, 25, 25, 135, 281, 281, 135, 31,
      31, 0, 0, 0, 0, 0, 0, 62, 296, 62, 135, 125,
      125, 135, 360, 135, 62, 50, 50, 62, 362, 62, 135, 131,
      131, 135, 285, 135, 46, 25, 25, 125, 31, 125, 125, 31,
      125, 296, 62, 62, 125, 135, 125, 0, 0, 0, 0, 0,
      0, 125, 50, 50, 192, 181, 181, 192, 492, 192, 125, 131,
      125, 125, 25, 25, 193, 285, 285, 475, 31, 475, 50, 67,
      50, 360, 135, 135, 50, 62, 50, 50, 125, 50, 181, 192,
      181, 0, 0, 0, 0, 0, 0, 50, 131, 50, 50, 362,
      50, 50, 25, 25, 181, 287, 181, 131, 31, 31, 362, 7471181149,
      362, 362, 62, 62, 131, 135, 131, 492, 192, 192, 131, 125,
      125, 131, 50, 50, 362, 50, 50, 0, 0, 0, 0, 0,
      0, 131, 25, 25, 131, 25, 25, 7385874397, 67, 67, 25, 31,
      25, 285, 135, 135, 25, 46, 25, 25, 125, 25, 285, 193,
      285, 25, 50, 25, 287, 181, 181, 25, 131, 25, 25, 131,
      25, 0, 0, 0, 0, 0, 0]
  | 26 => #[8525868649, 593, 499, 374, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 281, 135, 281, 31, 135, 31, 31, 125, 125, 31, 125,
      125, 67, 475, 475, 31, 25, 25, 31, 131, 31, 67, 6065870791,
      67, 31, 206, 31, 67, 50, 50, 135, 281, 281, 135, 31,
      31, 0, 0, 0, 0, 0, 0, 62, 296, 62, 135, 125,
      125, 135, 285, 135, 46, 25, 25, 46, 6065870791, 46, 135, 131,
      131, 135, 596, 135, 62, 50, 50, 125, 31, 125, 125, 31,
      125, 296, 62, 62, 125, 135, 125, 0, 0, 0, 0, 0,
      0, 125, 25, 25, 218, 285, 285, 218, 481, 481, 125, 131,
      125, 125, 50, 50, 142, 206, 206, 475, 67, 475, 25, 31,
      25, 285, 135, 135, 25, 46, 25, 25, 125, 25, 285, 218,
      285, 0, 0, 0, 0, 0, 0, 25, 131, 25, 25, 131,
      25, 25, 50, 25, 287, 206, 206, 131, 31, 31, 6065870791, 67,
      67, 6065870791, 46, 46, 131, 135, 131, 481, 218, 481, 131, 125,
      125, 131, 25, 25, 131, 25, 25, 0, 0, 0, 0, 0,
      0, 131, 206, 131, 493, 50, 50, 206, 31, 31, 50, 67,
      50, 596, 135, 135, 50, 62, 50, 50, 125, 50, 206, 142,
      206, 50, 25, 25, 206, 287, 206, 206, 131, 131, 50, 493,
      50, 0, 0, 0, 0, 0, 0]
  | 27 => #[8525868649, 593, 499, 374, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 281, 135, 281, 31, 135, 31, 31, 125, 125, 31, 125,
      125, 67, 492, 67, 31, 25, 25, 31, 231, 31, 67, 50,
      50, 31, 131, 31, 67, 596, 67, 135, 281, 281, 135, 31,
      31, 0, 0, 0, 0, 0, 0, 62, 296, 62, 135, 125,
      125, 135, 575, 575, 46, 25, 25, 135, 5984867647, 135, 62, 50,
      50, 46, 596, 46, 135, 131, 131, 125, 31, 125, 125, 31,
      125, 296, 62, 62, 125, 135, 125, 0, 0, 0, 0, 0,
      0, 125, 25, 25, 143, 285, 285, 125, 50, 50, 142, 231,
      231, 296, 596, 296, 125, 131, 125, 492, 67, 67, 25, 31,
      25, 575, 135, 575, 25, 46, 25, 25, 125, 25, 285, 143,
      285, 0, 0, 0, 0, 0, 0, 25, 50, 25, 287, 231,
      231, 25, 131, 25, 25, 131, 25, 231, 31, 31, 50, 67,
      50, 5984867647, 135, 135, 50, 62, 50, 50, 125, 50, 231, 142,
      231, 50, 25, 25, 231, 287, 231, 0, 0, 0, 0, 0,
      0, 231, 131, 131, 50, 599, 50, 131, 31, 31, 596, 67,
      67, 596, 46, 46, 131, 135, 131, 596, 296, 296, 131, 125,
      125, 131, 25, 25, 131, 25, 25, 131, 231, 131, 599, 50,
      50, 0, 0, 0, 0, 0, 0]
  | 28 => #[8525868649, 593, 499, 374, 595, 493, 599, 0, 0, 0, 0, 0,
      0, 281, 135, 281, 31, 135, 31, 31, 125, 125, 31, 125,
      125, 67, 492, 67, 31, 25, 25, 31, 181, 31, 67, 50,
      50, 31, 131, 31, 43, 596, 43, 135, 281, 281, 135, 31,
      31, 0, 0, 0, 0, 0, 0, 62, 296, 62, 135, 125,
      125, 135, 575, 575, 46, 25, 25, 135, 5984867647, 135, 62, 50,
      50, 62, 596, 62, 135, 131, 131, 125, 31, 125, 125, 31,
      125, 296, 62, 62, 125, 135, 125, 0, 0, 0, 0, 0,
      0, 125, 25, 25, 143, 285, 285, 125, 50, 50, 192, 181,
      181, 192, 596, 192, 125, 131, 125, 492, 67, 67, 25, 31,
      25, 575, 135, 575, 25, 46, 25, 25, 125, 25, 285, 143,
      285, 0, 0, 0, 0, 0, 0, 25, 50, 25, 287, 181,
      181, 25, 131, 25, 25, 131, 25, 181, 31, 31, 50, 67,
      50, 5984867647, 135, 135, 50, 62, 50, 50, 125, 50, 181, 192,
      181, 50, 25, 25, 181, 287, 181, 0, 0, 0, 0, 0,
      0, 50, 131, 50, 50, 599, 50, 131, 31, 31, 596, 43,
      43, 596, 62, 62, 131, 135, 131, 596, 192, 192, 131, 125,
      125, 131, 25, 25, 131, 25, 25, 131, 50, 50, 599, 50,
      50, 0, 0, 0, 0, 0, 0]
  | 29 => #[8525868649, 593, 499, 374, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 281, 135, 281, 31, 135, 31, 31, 125, 125, 31, 125,
      125, 67, 475, 475, 31, 25, 25, 31, 131, 31, 8525868649, 5362745791,
      635, 31, 181, 31, 67, 50, 50, 135, 281, 281, 135, 31,
      31, 0, 0, 0, 0, 0, 0, 62, 296, 62, 135, 125,
      125, 135, 285, 135, 46, 25, 25, 62, 5362745791, 62, 135, 131,
      131, 135, 596, 135, 62, 50, 50, 125, 31, 125, 125, 31,
      125, 296, 62, 62, 125, 135, 125, 0, 0, 0, 0, 0,
      0, 125, 25, 25, 193, 285, 285, 192, 481, 481, 125, 131,
      125, 125, 50, 50, 192, 181, 181, 475, 67, 475, 25, 31,
      25, 285, 135, 135, 25, 46, 25, 25, 125, 25, 285, 193,
      285, 0, 0, 0, 0, 0, 0, 25, 131, 25, 25, 131,
      25, 25, 50, 25, 287, 181, 181, 131, 31, 31, 5362745791, 8525868649,
      635, 5362745791, 62, 62, 131, 135, 131, 481, 192, 481, 131, 125,
      125, 131, 25, 25, 131, 25, 25, 0, 0, 0, 0, 0,
      0, 131, 50, 50, 493, 50, 50, 181, 31, 31, 50, 67,
      50, 596, 135, 135, 50, 62, 50, 50, 125, 50, 181, 192,
      181, 50, 25, 25, 181, 287, 181, 50, 131, 50, 50, 493,
      50, 0, 0, 0, 0, 0, 0]
  | 30 => #[7471181149, 593, 499, 374, 596, 493, 599, 0, 0, 0, 0, 0,
      0, 281, 135, 281, 31, 135, 31, 31, 125, 125, 31, 125,
      125, 31, 131, 31, 43, 362, 362, 31, 475, 475, 67, 50,
      50, 67, 7387831897, 67, 31, 25, 25, 135, 281, 281, 135, 31,
      31, 0, 0, 0, 0, 0, 0, 62, 296, 62, 135, 125,
      125, 62, 362, 62, 135, 131, 131, 135, 360, 135, 62, 50,
      50, 135, 575, 575, 46, 25, 25, 125, 31, 125, 125, 31,
      125, 296, 62, 62, 125, 135, 125, 0, 0, 0, 0, 0,
      0, 192, 492, 192, 125, 131, 125, 125, 50, 50, 192, 181,
      181, 125, 25, 25, 143, 285, 285, 131, 31, 31, 362, 43,
      362, 362, 62, 62, 131, 135, 131, 492, 192, 192, 131, 125,
      125, 0, 0, 0, 0, 0, 0, 131, 50, 50, 362, 50,
      50, 131, 25, 25, 131, 25, 25, 475, 31, 475, 50, 67,
      50, 360, 135, 135, 50, 62, 50, 50, 125, 50, 181, 192,
      181, 50, 131, 50, 50, 362, 50, 0, 0, 0, 0, 0,
      0, 50, 25, 25, 181, 287, 181, 7387831897, 67, 67, 25, 31,
      25, 575, 135, 575, 25, 46, 25, 25, 125, 25, 285, 143,
      285, 25, 131, 25, 25, 131, 25, 25, 50, 25, 287, 181,
      181, 0, 0, 0, 0, 0, 0]
  | 31 => #[8525868649, 593, 499, 374, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 281, 135, 281, 31, 135, 31, 31, 125, 125, 31, 125,
      125, 31, 131, 31, 68, 337, 337, 67, 475, 475, 31, 25,
      25, 31, 181, 31, 67, 50, 50, 135, 281, 281, 135, 31,
      31, 0, 0, 0, 0, 0, 0, 62, 296, 62, 135, 125,
      125, 62, 337, 62, 135, 131, 131, 135, 285, 135, 46, 25,
      25, 135, 575, 575, 62, 50, 50, 125, 31, 125, 125, 31,
      125, 296, 62, 62, 125, 135, 125, 0, 0, 0, 0, 0,
      0, 192, 481, 481, 125, 131, 125, 125, 25, 25, 296, 285,
      285, 125, 50, 50, 192, 181, 181, 131, 31, 31, 337, 68,
      337, 337, 62, 62, 131, 135, 131, 481, 192, 481, 131, 125,
      125, 0, 0, 0, 0, 0, 0, 131, 25, 25, 131, 25,
      25, 131, 50, 50, 337, 50, 50, 475, 67, 475, 25, 31,
      25, 285, 135, 135, 25, 46, 25, 25, 125, 25, 285, 296,
      285, 25, 131, 25, 25, 131, 25, 0, 0, 0, 0, 0,
      0, 25, 50, 25, 287, 181, 181, 181, 31, 31, 50, 67,
      50, 575, 135, 575, 50, 62, 50, 50, 125, 50, 181, 192,
      181, 50, 131, 50, 50, 337, 50, 50, 25, 25, 181, 287,
      181, 0, 0, 0, 0, 0, 0]
  | 32 => #[52559395585, 593, 499, 124, 595, 493, 599, 0, 0, 0, 0, 0,
      0, 62, 499, 62, 135, 125, 125, 135, 281, 281, 135, 31,
      31, 135, 481, 481, 62, 50, 50, 135, 285, 135, 52559395585, 25,
      25, 62, 337, 62, 135, 131, 131, 499, 62, 62, 125, 135,
      125, 0, 0, 0, 0, 0, 0, 125, 31, 125, 125, 31,
      125, 125, 50, 50, 197, 181, 181, 125, 25, 25, 199, 285,
      285, 197, 597, 197, 125, 131, 125, 281, 135, 281, 31, 135,
      31, 31, 125, 125, 31, 125, 125, 0, 0, 0, 0, 0,
      0, 31, 575, 575, 343, 50, 50, 343, 487, 487, 31, 25,
      25, 31, 131, 31, 343, 337, 337, 481, 135, 481, 50, 62,
      50, 50, 125, 50, 181, 197, 181, 575, 31, 575, 50, 343,
      50, 0, 0, 0, 0, 0, 0, 50, 25, 25, 181, 287,
      181, 50, 131, 50, 50, 337, 50, 285, 135, 135, 25, 52559395585,
      25, 25, 125, 25, 285, 199, 285, 487, 343, 487, 25, 31,
      25, 25, 50, 25, 287, 181, 181, 0, 0, 0, 0, 0,
      0, 25, 131, 25, 25, 131, 25, 337, 62, 62, 131, 135,
      131, 597, 197, 197, 131, 125, 125, 131, 31, 31, 337, 343,
      337, 131, 50, 50, 337, 50, 50, 131, 25, 25, 131, 25,
      25, 0, 0, 0, 0, 0, 0]
  | 33 => #[52559395585, 593, 499, 124, 596, 493, 599, 0, 0, 0, 0, 0,
      0, 62, 499, 62, 135, 125, 125, 135, 281, 281, 135, 31,
      31, 135, 360, 135, 62, 50, 50, 62, 362, 62, 135, 131,
      131, 135, 285, 135, 193, 25, 25, 499, 62, 62, 125, 135,
      125, 0, 0, 0, 0, 0, 0, 125, 31, 125, 125, 31,
      125, 125, 50, 50, 197, 181, 181, 197, 5362183063, 197, 125, 131,
      125, 125, 25, 25, 16511744443, 285, 285, 281, 135, 281, 31, 135,
      31, 31, 125, 125, 31, 125, 125, 0, 0, 0, 0, 0,
      0, 31, 181, 31, 293, 50, 50, 31, 131, 31, 74, 362,
      362, 72, 597, 72, 31, 25, 25, 360, 135, 135, 50, 62,
      50, 50, 125, 50, 181, 197, 181, 181, 31, 31, 50, 293,
      50, 0, 0, 0, 0, 0, 0, 50, 131, 50, 50, 362,
      50, 50, 25, 25, 181, 287, 181, 362, 62, 62, 131, 135,
      131, 5362183063, 197, 197, 131, 125, 125, 131, 31, 31, 362, 74,
      362, 131, 50, 50, 362, 50, 50, 0, 0, 0, 0, 0,
      0, 131, 25, 25, 131, 25, 25, 285, 135, 135, 25, 193,
      25, 25, 125, 25, 285, 16511744443, 285, 597, 72, 72, 25, 31,
      25, 25, 50, 25, 287, 181, 181, 25, 131, 25, 25, 131,
      25, 0, 0, 0, 0, 0, 0]
  | 34 => #[51856270585, 593, 499, 124, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 62, 499, 62, 135, 125, 125, 135, 281, 281, 135, 31,
      31, 135, 285, 135, 218, 25, 25, 218, 481, 481, 135, 131,
      131, 135, 7742207659, 135, 62, 50, 50, 499, 62, 62, 125, 135,
      125, 0, 0, 0, 0, 0, 0, 125, 31, 125, 125, 31,
      125, 125, 25, 25, 149, 285, 285, 15109442743, 6074308279, 636, 125, 131,
      125, 125, 50, 50, 147, 206, 206, 281, 135, 281, 31, 135,
      31, 31, 125, 125, 31, 125, 125, 0, 0, 0, 0, 0,
      0, 72, 485, 485, 31, 25, 25, 31, 131, 31, 72, 58808683279,
      72, 31, 206, 31, 293, 50, 50, 285, 135, 135, 25, 218,
      25, 25, 125, 25, 285, 149, 285, 485, 72, 485, 25, 31,
      25, 0, 0, 0, 0, 0, 0, 25, 131, 25, 25, 131,
      25, 25, 50, 25, 287, 206, 206, 481, 218, 481, 131, 135,
      131, 6074308279, 15109442743, 636, 131, 125, 125, 131, 31, 31, 58808683279, 72,
      72, 131, 25, 25, 131, 25, 25, 0, 0, 0, 0, 0,
      0, 131, 206, 131, 493, 50, 50, 7742207659, 135, 135, 50, 62,
      50, 50, 125, 50, 206, 147, 206, 206, 31, 31, 50, 293,
      50, 50, 25, 25, 206, 287, 206, 206, 131, 131, 50, 493,
      50, 0, 0, 0, 0, 0, 0]
  | 35 => #[51856270585, 593, 499, 124, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 62, 499, 62, 135, 125, 125, 135, 281, 281, 135, 31,
      31, 135, 285, 135, 143, 25, 25, 135, 481, 481, 62, 50,
      50, 16700020585, 7829961001, 637, 135, 131, 131, 499, 62, 62, 125, 135,
      125, 0, 0, 0, 0, 0, 0, 125, 31, 125, 125, 31,
      125, 125, 25, 25, 249, 285, 285, 125, 50, 50, 147, 231,
      231, 249, 581, 581, 125, 131, 125, 281, 135, 281, 31, 135,
      31, 31, 125, 125, 31, 125, 125, 0, 0, 0, 0, 0,
      0, 72, 575, 575, 31, 25, 25, 31, 231, 31, 72, 50,
      50, 31, 131, 31, 293, 7829961001, 293, 285, 135, 135, 25, 143,
      25, 25, 125, 25, 285, 249, 285, 575, 72, 575, 25, 31,
      25, 0, 0, 0, 0, 0, 0, 25, 50, 25, 287, 231,
      231, 25, 131, 25, 25, 131, 25, 481, 135, 481, 50, 62,
      50, 50, 125, 50, 231, 147, 231, 231, 31, 31, 50, 72,
      50, 50, 25, 25, 231, 287, 231, 0, 0, 0, 0, 0,
      0, 231, 131, 131, 50, 599, 50, 7829961001, 16700020585, 637, 131, 135,
      131, 581, 249, 581, 131, 125, 125, 131, 31, 31, 7829961001, 293,
      293, 131, 25, 25, 131, 25, 25, 131, 231, 131, 599, 50,
      50, 0, 0, 0, 0, 0, 0]
  | 36 => #[52559395585, 593, 499, 124, 595, 493, 599, 0, 0, 0, 0, 0,
      0, 62, 499, 62, 135, 125, 125, 135, 281, 281, 135, 31,
      31, 135, 285, 135, 143, 25, 25, 135, 481, 481, 62, 50,
      50, 62, 7126836001, 62, 135, 131, 131, 499, 62, 62, 125, 135,
      125, 0, 0, 0, 0, 0, 0, 125, 31, 125, 125, 31,
      125, 125, 25, 25, 199, 285, 285, 125, 50, 50, 197, 181,
      181, 197, 581, 581, 125, 131, 125, 281, 135, 281, 31, 135,
      31, 31, 125, 125, 31, 125, 125, 0, 0, 0, 0, 0,
      0, 72, 575, 575, 31, 25, 25, 31, 181, 31, 72, 50,
      50, 31, 131, 31, 293, 7126836001, 293, 285, 135, 135, 25, 143,
      25, 25, 125, 25, 285, 199, 285, 575, 72, 575, 25, 31,
      25, 0, 0, 0, 0, 0, 0, 25, 50, 25, 287, 181,
      181, 25, 131, 25, 25, 131, 25, 481, 135, 481, 50, 62,
      50, 50, 125, 50, 181, 197, 181, 181, 31, 31, 50, 72,
      50, 50, 25, 25, 181, 287, 181, 0, 0, 0, 0, 0,
      0, 50, 131, 50, 50, 599, 50, 7126836001, 62, 62, 131, 135,
      131, 581, 197, 581, 131, 125, 125, 131, 31, 31, 7126836001, 293,
      293, 131, 25, 25, 131, 25, 25, 131, 50, 50, 599, 50,
      50, 0, 0, 0, 0, 0, 0]
  | 37 => #[51856270585, 593, 499, 124, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 62, 499, 62, 135, 125, 125, 135, 281, 281, 135, 31,
      31, 135, 285, 135, 193, 25, 25, 62, 481, 481, 135, 131,
      131, 135, 25399739437, 135, 62, 50, 50, 499, 62, 62, 125, 135,
      125, 0, 0, 0, 0, 0, 0, 125, 31, 125, 125, 31,
      125, 125, 25, 25, 149, 285, 285, 197, 5371183279, 197, 125, 131,
      125, 125, 50, 50, 197, 181, 181, 281, 135, 281, 31, 135,
      31, 31, 125, 125, 31, 125, 125, 0, 0, 0, 0, 0,
      0, 72, 485, 485, 31, 25, 25, 31, 131, 31, 49, 58105558279,
      49, 31, 181, 31, 293, 50, 50, 285, 135, 135, 25, 193,
      25, 25, 125, 25, 285, 149, 285, 485, 72, 485, 25, 31,
      25, 0, 0, 0, 0, 0, 0, 25, 131, 25, 25, 131,
      25, 25, 50, 25, 287, 181, 181, 481, 62, 481, 131, 135,
      131, 5371183279, 197, 197, 131, 125, 125, 131, 31, 31, 58105558279, 49,
      49, 131, 25, 25, 131, 25, 25, 0, 0, 0, 0, 0,
      0, 131, 50, 50, 493, 50, 50, 25399739437, 135, 135, 50, 62,
      50, 50, 125, 50, 181, 197, 181, 181, 31, 31, 50, 293,
      50, 50, 25, 25, 181, 287, 181, 50, 131, 50, 50, 493,
      50, 0, 0, 0, 0, 0, 0]
  | 38 => #[52559395585, 593, 499, 124, 596, 493, 599, 0, 0, 0, 0, 0,
      0, 62, 499, 62, 135, 125, 125, 135, 281, 281, 135, 31,
      31, 62, 362, 62, 135, 131, 131, 135, 360, 135, 62, 50,
      50, 135, 285, 135, 143, 25, 25, 499, 62, 62, 125, 135,
      125, 0, 0, 0, 0, 0, 0, 125, 31, 125, 125, 31,
      125, 197, 581, 581, 125, 131, 125, 125, 50, 50, 197, 181,
      181, 125, 25, 25, 16511744449, 285, 285, 281, 135, 281, 31, 135,
      31, 31, 125, 125, 31, 125, 125, 0, 0, 0, 0, 0,
      0, 31, 131, 31, 293, 362, 362, 31, 181, 31, 72, 50,
      50, 72, 575, 575, 31, 25, 25, 362, 62, 62, 131, 135,
      131, 581, 197, 581, 131, 125, 125, 131, 31, 31, 362, 293,
      362, 0, 0, 0, 0, 0, 0, 131, 50, 50, 362, 50,
      50, 131, 25, 25, 131, 25, 25, 360, 135, 135, 50, 62,
      50, 50, 125, 50, 181, 197, 181, 181, 31, 31, 50, 72,
      50, 50, 131, 50, 50, 362, 50, 0, 0, 0, 0, 0,
      0, 50, 25, 25, 181, 287, 181, 285, 135, 135, 25, 143,
      25, 25, 125, 25, 285, 16511744449, 285, 575, 72, 575, 25, 31,
      25, 25, 131, 25, 25, 131, 25, 25, 50, 25, 287, 181,
      181, 0, 0, 0, 0, 0, 0]
  | 39 => #[51856270585, 593, 499, 124, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 62, 499, 62, 135, 125, 125, 135, 281, 281, 135, 31,
      31, 62, 481, 481, 135, 131, 131, 135, 285, 135, 51856270585, 25,
      25, 135, 335, 135, 62, 50, 50, 499, 62, 62, 125, 135,
      125, 0, 0, 0, 0, 0, 0, 125, 31, 125, 125, 31,
      125, 197, 597, 197, 125, 131, 125, 125, 25, 25, 149, 285,
      285, 125, 50, 50, 197, 181, 181, 281, 135, 281, 31, 135,
      31, 31, 125, 125, 31, 125, 125, 0, 0, 0, 0, 0,
      0, 31, 131, 31, 343, 337, 337, 343, 485, 485, 31, 25,
      25, 31, 575, 575, 343, 50, 50, 481, 62, 481, 131, 135,
      131, 597, 197, 197, 131, 125, 125, 131, 31, 31, 337, 343,
      337, 0, 0, 0, 0, 0, 0, 131, 25, 25, 131, 25,
      25, 131, 50, 50, 337, 50, 50, 285, 135, 135, 25, 51856270585,
      25, 25, 125, 25, 285, 149, 285, 485, 343, 485, 25, 31,
      25, 25, 131, 25, 25, 131, 25, 0, 0, 0, 0, 0,
      0, 25, 50, 25, 287, 181, 181, 335, 135, 135, 50, 62,
      50, 50, 125, 50, 181, 197, 181, 575, 31, 575, 50, 343,
      50, 50, 131, 50, 50, 337, 50, 50, 25, 25, 181, 287,
      181, 0, 0, 0, 0, 0, 0]
  | 40 => #[7178090713, 593, 499, 249, 595, 493, 599, 0, 0, 0, 0, 0,
      0, 135, 281, 281, 135, 31, 31, 62, 291, 62, 135, 125,
      125, 135, 335, 135, 62, 50, 50, 135, 285, 135, 41, 25,
      25, 62, 337, 62, 135, 131, 131, 281, 135, 281, 31, 135,
      31, 0, 0, 0, 0, 0, 0, 31, 125, 125, 31, 125,
      125, 31, 575, 575, 72, 50, 50, 72, 5628061891, 72, 31, 25,
      25, 31, 131, 31, 5713368829, 337, 337, 291, 62, 62, 125, 135,
      125, 125, 31, 125, 125, 31, 125, 0, 0, 0, 0, 0,
      0, 125, 50, 50, 343, 181, 181, 125, 25, 25, 291, 285,
      285, 291, 597, 291, 125, 131, 125, 335, 135, 135, 50, 62,
      50, 575, 31, 575, 50, 72, 50, 50, 125, 50, 181, 343,
      181, 0, 0, 0, 0, 0, 0, 50, 25, 25, 181, 287,
      181, 50, 131, 50, 50, 337, 50, 285, 135, 135, 25, 41,
      25, 5628061891, 72, 72, 25, 31, 25, 25, 125, 25, 285, 291,
      285, 25, 50, 25, 287, 181, 181, 0, 0, 0, 0, 0,
      0, 25, 131, 25, 25, 131, 25, 337, 62, 62, 131, 135,
      131, 131, 31, 31, 337, 5713368829, 337, 597, 291, 291, 131, 125,
      125, 131, 50, 50, 337, 50, 50, 131, 25, 25, 131, 25,
      25, 0, 0, 0, 0, 0, 0]
  | 41 => #[8584340713, 593, 499, 249, 596, 493, 599, 0, 0, 0, 0, 0,
      0, 135, 281, 281, 135, 31, 31, 62, 291, 62, 135, 125,
      125, 135, 475, 475, 62, 50, 50, 62, 362, 62, 135, 131,
      131, 135, 285, 135, 41, 25, 25, 281, 135, 281, 31, 135,
      31, 0, 0, 0, 0, 0, 0, 31, 125, 125, 31, 125,
      125, 31, 181, 31, 72, 50, 50, 31, 131, 31, 74, 362,
      362, 72, 597, 72, 31, 25, 25, 291, 62, 62, 125, 135,
      125, 125, 31, 125, 125, 31, 125, 0, 0, 0, 0, 0,
      0, 125, 50, 50, 293, 181, 181, 291, 487, 487, 125, 131,
      125, 125, 25, 25, 291, 285, 285, 475, 135, 475, 50, 62,
      50, 181, 31, 31, 50, 72, 50, 50, 125, 50, 181, 293,
      181, 0, 0, 0, 0, 0, 0, 50, 131, 50, 50, 362,
      50, 50, 25, 25, 181, 287, 181, 362, 62, 62, 131, 135,
      131, 131, 31, 31, 362, 74, 362, 487, 291, 487, 131, 125,
      125, 131, 50, 50, 362, 50, 50, 0, 0, 0, 0, 0,
      0, 131, 25, 25, 131, 25, 25, 285, 135, 135, 25, 41,
      25, 597, 72, 72, 25, 31, 25, 25, 125, 25, 285, 291,
      285, 25, 50, 25, 287, 181, 181, 25, 131, 25, 25, 131,
      25, 0, 0, 0, 0, 0, 0]
  | 42 => #[8612465713, 593, 499, 249, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 135, 281, 281, 135, 31, 31, 62, 291, 62, 135, 125,
      125, 135, 475, 475, 41, 25, 25, 41, 491, 41, 135, 131,
      131, 135, 7742207653, 135, 62, 50, 50, 281, 135, 281, 31, 135,
      31, 0, 0, 0, 0, 0, 0, 31, 125, 125, 31, 125,
      125, 72, 597, 72, 31, 25, 25, 31, 131, 31, 72, 491,
      491, 31, 206, 31, 72, 50, 50, 291, 62, 62, 125, 135,
      125, 125, 31, 125, 125, 31, 125, 0, 0, 0, 0, 0,
      0, 125, 25, 25, 291, 285, 285, 291, 491, 291, 125, 131,
      125, 125, 50, 50, 293, 206, 206, 475, 135, 475, 25, 41,
      25, 597, 72, 72, 25, 31, 25, 25, 125, 25, 285, 291,
      285, 0, 0, 0, 0, 0, 0, 25, 131, 25, 25, 131,
      25, 25, 50, 25, 287, 206, 206, 491, 41, 41, 131, 135,
      131, 131, 31, 31, 491, 72, 491, 491, 291, 291, 131, 125,
      125, 131, 25, 25, 131, 25, 25, 0, 0, 0, 0, 0,
      0, 131, 206, 131, 493, 50, 50, 7742207653, 135, 135, 50, 62,
      50, 206, 31, 31, 50, 72, 50, 50, 125, 50, 206, 293,
      206, 50, 25, 25, 206, 287, 206, 206, 131, 131, 50, 493,
      50, 0, 0, 0, 0, 0, 0]
  | 43 => #[7909340713, 593, 499, 249, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 135, 281, 281, 135, 31, 31, 62, 291, 62, 135, 125,
      125, 135, 285, 135, 41, 25, 25, 135, 491, 135, 62, 50,
      50, 41, 7824336007, 41, 135, 131, 131, 281, 135, 281, 31, 135,
      31, 0, 0, 0, 0, 0, 0, 31, 125, 125, 31, 125,
      125, 72, 575, 575, 31, 25, 25, 31, 231, 31, 72, 50,
      50, 31, 131, 31, 72, 7824336007, 72, 291, 62, 62, 125, 135,
      125, 125, 31, 125, 125, 31, 125, 0, 0, 0, 0, 0,
      0, 125, 25, 25, 291, 285, 285, 125, 50, 50, 147, 231,
      231, 291, 581, 581, 125, 131, 125, 285, 135, 135, 25, 41,
      25, 575, 72, 575, 25, 31, 25, 25, 125, 25, 285, 291,
      285, 0, 0, 0, 0, 0, 0, 25, 50, 25, 287, 231,
      231, 25, 131, 25, 25, 131, 25, 491, 135, 135, 50, 62,
      50, 231, 31, 31, 50, 72, 50, 50, 125, 50, 231, 147,
      231, 50, 25, 25, 231, 287, 231, 0, 0, 0, 0, 0,
      0, 231, 131, 131, 50, 599, 50, 7824336007, 41, 41, 131, 135,
      131, 131, 31, 31, 7824336007, 72, 72, 581, 291, 581, 131, 125,
      125, 131, 25, 25, 131, 25, 25, 131, 231, 131, 599, 50,
      50, 0, 0, 0, 0, 0, 0]
  | 44 => #[7178090713, 593, 499, 249, 595, 493, 599, 0, 0, 0, 0, 0,
      0, 135, 281, 281, 135, 31, 31, 62, 291, 62, 135, 125,
      125, 135, 285, 135, 41, 25, 25, 135, 491, 135, 62, 50,
      50, 62, 7121211007, 62, 135, 131, 131, 281, 135, 281, 31, 135,
      31, 0, 0, 0, 0, 0, 0, 31, 125, 125, 31, 125,
      125, 72, 575, 575, 31, 25, 25, 31, 181, 31, 72, 50,
      50, 31, 131, 31, 6416493829, 7121211007, 638, 291, 62, 62, 125, 135,
      125, 125, 31, 125, 125, 31, 125, 0, 0, 0, 0, 0,
      0, 125, 25, 25, 291, 285, 285, 125, 50, 50, 197, 181,
      181, 291, 581, 581, 125, 131, 125, 285, 135, 135, 25, 41,
      25, 575, 72, 575, 25, 31, 25, 25, 125, 25, 285, 291,
      285, 0, 0, 0, 0, 0, 0, 25, 50, 25, 287, 181,
      181, 25, 131, 25, 25, 131, 25, 491, 135, 135, 50, 62,
      50, 181, 31, 31, 50, 72, 50, 50, 125, 50, 181, 197,
      181, 50, 25, 25, 181, 287, 181, 0, 0, 0, 0, 0,
      0, 50, 131, 50, 50, 599, 50, 7121211007, 62, 62, 131, 135,
      131, 131, 31, 31, 7121211007, 6416493829, 638, 581, 291, 581, 131, 125,
      125, 131, 25, 25, 131, 25, 25, 131, 50, 50, 599, 50,
      50, 0, 0, 0, 0, 0, 0]
  | 45 => #[8584340713, 593, 499, 249, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 135, 281, 281, 135, 31, 31, 62, 291, 62, 135, 125,
      125, 135, 475, 475, 41, 25, 25, 62, 491, 62, 135, 131,
      131, 135, 7742207653, 135, 62, 50, 50, 281, 135, 281, 31, 135,
      31, 0, 0, 0, 0, 0, 0, 31, 125, 125, 31, 125,
      125, 72, 597, 72, 31, 25, 25, 31, 131, 31, 49, 491,
      491, 31, 181, 31, 72, 50, 50, 291, 62, 62, 125, 135,
      125, 125, 31, 125, 125, 31, 125, 0, 0, 0, 0, 0,
      0, 125, 25, 25, 291, 285, 285, 291, 491, 291, 125, 131,
      125, 125, 50, 50, 293, 181, 181, 475, 135, 475, 25, 41,
      25, 597, 72, 72, 25, 31, 25, 25, 125, 25, 285, 291,
      285, 0, 0, 0, 0, 0, 0, 25, 131, 25, 25, 131,
      25, 25, 50, 25, 287, 181, 181, 491, 62, 62, 131, 135,
      131, 131, 31, 31, 491, 49, 491, 491, 291, 291, 131, 125,
      125, 131, 25, 25, 131, 25, 25, 0, 0, 0, 0, 0,
      0, 131, 50, 50, 493, 50, 50, 7742207653, 135, 135, 50, 62,
      50, 181, 31, 31, 50, 72, 50, 50, 125, 50, 181, 293,
      181, 50, 25, 25, 181, 287, 181, 50, 131, 50, 50, 493,
      50, 0, 0, 0, 0, 0, 0]
  | 46 => #[8584340713, 593, 499, 249, 596, 493, 599, 0, 0, 0, 0, 0,
      0, 135, 281, 281, 135, 31, 31, 62, 291, 62, 135, 125,
      125, 62, 362, 62, 135, 131, 131, 135, 475, 475, 62, 50,
      50, 135, 285, 135, 41, 25, 25, 281, 135, 281, 31, 135,
      31, 0, 0, 0, 0, 0, 0, 31, 125, 125, 31, 125,
      125, 31, 131, 31, 74, 362, 362, 31, 181, 31, 72, 50,
      50, 72, 575, 575, 31, 25, 25, 291, 62, 62, 125, 135,
      125, 125, 31, 125, 125, 31, 125, 0, 0, 0, 0, 0,
      0, 291, 581, 581, 125, 131, 125, 125, 50, 50, 197, 181,
      181, 125, 25, 25, 291, 285, 285, 362, 62, 62, 131, 135,
      131, 131, 31, 31, 362, 74, 362, 581, 291, 581, 131, 125,
      125, 0, 0, 0, 0, 0, 0, 131, 50, 50, 362, 50,
      50, 131, 25, 25, 131, 25, 25, 475, 135, 475, 50, 62,
      50, 181, 31, 31, 50, 72, 50, 50, 125, 50, 181, 197,
      181, 50, 131, 50, 50, 362, 50, 0, 0, 0, 0, 0,
      0, 50, 25, 25, 181, 287, 181, 285, 135, 135, 25, 41,
      25, 575, 72, 575, 25, 31, 25, 25, 125, 25, 285, 291,
      285, 25, 131, 25, 25, 131, 25, 25, 50, 25, 287, 181,
      181, 0, 0, 0, 0, 0, 0]
  | 47 => #[8584340713, 593, 499, 249, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 135, 281, 281, 135, 31, 31, 62, 291, 62, 135, 125,
      125, 62, 337, 62, 135, 131, 131, 135, 475, 475, 41, 25,
      25, 135, 335, 135, 62, 50, 50, 281, 135, 281, 31, 135,
      31, 0, 0, 0, 0, 0, 0, 31, 125, 125, 31, 125,
      125, 31, 131, 31, 49, 337, 337, 72, 5630491891, 72, 31, 25,
      25, 31, 575, 575, 72, 50, 50, 291, 62, 62, 125, 135,
      125, 125, 31, 125, 125, 31, 125, 0, 0, 0, 0, 0,
      0, 291, 491, 291, 125, 131, 125, 125, 25, 25, 291, 285,
      285, 125, 50, 50, 343, 181, 181, 337, 62, 62, 131, 135,
      131, 131, 31, 31, 337, 49, 337, 491, 291, 291, 131, 125,
      125, 0, 0, 0, 0, 0, 0, 131, 25, 25, 131, 25,
      25, 131, 50, 50, 337, 50, 50, 475, 135, 475, 25, 41,
      25, 5630491891, 72, 72, 25, 31, 25, 25, 125, 25, 285, 291,
      285, 25, 131, 25, 25, 131, 25, 0, 0, 0, 0, 0,
      0, 25, 50, 25, 287, 181, 181, 335, 135, 135, 50, 62,
      50, 575, 31, 575, 50, 72, 50, 50, 125, 50, 181, 343,
      181, 50, 131, 50, 50, 337, 50, 50, 25, 25, 181, 287,
      181, 0, 0, 0, 0, 0, 0]
  | 48 => #[52559395585, 593, 499, 374, 595, 493, 599, 0, 0, 0, 0, 0,
      0, 62, 499, 62, 140, 125, 125, 140, 281, 281, 62, 31,
      31, 140, 325, 325, 62, 50, 50, 62, 275, 275, 52559395585, 25,
      25, 62, 337, 62, 140, 131, 131, 499, 62, 62, 125, 140,
      125, 0, 0, 0, 0, 0, 0, 125, 31, 125, 125, 31,
      125, 125, 50, 50, 197, 181, 181, 125, 25, 25, 199, 492,
      492, 197, 337, 337, 125, 131, 125, 281, 140, 281, 31, 62,
      31, 31, 125, 125, 31, 125, 125, 0, 0, 0, 0, 0,
      0, 31, 575, 575, 343, 50, 50, 343, 492, 492, 31, 25,
      25, 31, 131, 31, 343, 337, 337, 325, 140, 325, 50, 62,
      50, 50, 125, 50, 181, 197, 181, 575, 31, 575, 50, 343,
      50, 0, 0, 0, 0, 0, 0, 50, 25, 25, 181, 287,
      181, 50, 131, 50, 50, 337, 50, 275, 62, 275, 25, 52559395585,
      25, 25, 125, 25, 492, 199, 492, 492, 343, 492, 25, 31,
      25, 25, 50, 25, 287, 181, 181, 0, 0, 0, 0, 0,
      0, 25, 131, 25, 25, 131, 25, 337, 62, 62, 131, 140,
      131, 337, 197, 337, 131, 125, 125, 131, 31, 31, 337, 343,
      337, 131, 50, 50, 337, 50, 50, 131, 25, 25, 131, 25,
      25, 0, 0, 0, 0, 0, 0]
  | 49 => #[52559395585, 593, 499, 374, 596, 493, 599, 0, 0, 0, 0, 0,
      0, 62, 499, 62, 140, 125, 125, 140, 281, 281, 62, 31,
      31, 140, 350, 350, 62, 50, 50, 62, 362, 62, 140, 131,
      131, 62, 275, 275, 193, 25, 25, 499, 62, 62, 125, 140,
      125, 0, 0, 0, 0, 0, 0, 125, 31, 125, 125, 31,
      125, 125, 50, 50, 197, 181, 181, 197, 362, 362, 125, 131,
      125, 125, 25, 25, 16517369443, 6667064263, 639, 281, 140, 281, 31, 62,
      31, 31, 125, 125, 31, 125, 125, 0, 0, 0, 0, 0,
      0, 31, 181, 31, 293, 50, 50, 31, 131, 31, 74, 362,
      362, 72, 597, 72, 31, 25, 25, 350, 140, 350, 50, 62,
      50, 50, 125, 50, 181, 197, 181, 181, 31, 31, 50, 293,
      50, 0, 0, 0, 0, 0, 0, 50, 131, 50, 50, 362,
      50, 50, 25, 25, 181, 287, 181, 362, 62, 62, 131, 140,
      131, 362, 197, 362, 131, 125, 125, 131, 31, 31, 362, 74,
      362, 131, 50, 50, 362, 50, 50, 0, 0, 0, 0, 0,
      0, 131, 25, 25, 131, 25, 25, 275, 62, 275, 25, 193,
      25, 25, 125, 25, 6667064263, 16517369443, 639, 597, 72, 72, 25, 31,
      25, 25, 50, 25, 287, 181, 181, 25, 131, 25, 25, 131,
      25, 0, 0, 0, 0, 0, 0]
  | 50 => #[51856270585, 593, 499, 374, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 62, 499, 62, 140, 125, 125, 140, 281, 281, 62, 31,
      31, 62, 275, 275, 218, 25, 25, 218, 481, 481, 62, 131,
      131, 140, 7742207659, 140, 62, 50, 50, 499, 62, 62, 125, 140,
      125, 0, 0, 0, 0, 0, 0, 125, 31, 125, 125, 31,
      125, 125, 25, 25, 149, 490, 490, 15111130243, 6074308279, 640, 125, 131,
      125, 125, 50, 50, 147, 206, 206, 281, 140, 281, 31, 62,
      31, 31, 125, 125, 31, 125, 125, 0, 0, 0, 0, 0,
      0, 72, 490, 490, 31, 25, 25, 31, 131, 31, 72, 58808683279,
      72, 31, 206, 31, 293, 50, 50, 275, 62, 275, 25, 218,
      25, 25, 125, 25, 490, 149, 490, 490, 72, 490, 25, 31,
      25, 0, 0, 0, 0, 0, 0, 25, 131, 25, 25, 131,
      25, 25, 50, 25, 287, 206, 206, 481, 218, 481, 131, 62,
      131, 6074308279, 15111130243, 640, 131, 125, 125, 131, 31, 31, 58808683279, 72,
      72, 131, 25, 25, 131, 25, 25, 0, 0, 0, 0, 0,
      0, 131, 206, 131, 493, 50, 50, 7742207659, 140, 140, 50, 62,
      50, 50, 125, 50, 206, 147, 206, 206, 31, 31, 50, 293,
      50, 50, 25, 25, 206, 287, 206, 206, 131, 131, 50, 493,
      50, 0, 0, 0, 0, 0, 0]
  | 51 => #[51856270585, 593, 499, 374, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 62, 499, 62, 140, 125, 125, 140, 281, 281, 62, 31,
      31, 62, 275, 275, 143, 25, 25, 140, 481, 481, 62, 50,
      50, 16700020585, 7829961001, 641, 62, 131, 131, 499, 62, 62, 125, 140,
      125, 0, 0, 0, 0, 0, 0, 125, 31, 125, 125, 31,
      125, 125, 25, 25, 249, 492, 492, 125, 50, 50, 147, 231,
      231, 249, 581, 581, 125, 131, 125, 281, 140, 281, 31, 62,
      31, 31, 125, 125, 31, 125, 125, 0, 0, 0, 0, 0,
      0, 72, 575, 575, 31, 25, 25, 31, 231, 31, 72, 50,
      50, 31, 131, 31, 293, 7829961001, 293, 275, 62, 275, 25, 143,
      25, 25, 125, 25, 492, 249, 492, 575, 72, 575, 25, 31,
      25, 0, 0, 0, 0, 0, 0, 25, 50, 25, 287, 231,
      231, 25, 131, 25, 25, 131, 25, 481, 140, 481, 50, 62,
      50, 50, 125, 50, 231, 147, 231, 231, 31, 31, 50, 72,
      50, 50, 25, 25, 231, 287, 231, 0, 0, 0, 0, 0,
      0, 231, 131, 131, 50, 599, 50, 7829961001, 16700020585, 641, 131, 62,
      131, 581, 249, 581, 131, 125, 125, 131, 31, 31, 7829961001, 293,
      293, 131, 25, 25, 131, 25, 25, 131, 231, 131, 599, 50,
      50, 0, 0, 0, 0, 0, 0]
  | 52 => #[52559395585, 593, 499, 374, 595, 493, 599, 0, 0, 0, 0, 0,
      0, 62, 499, 62, 140, 125, 125, 140, 281, 281, 62, 31,
      31, 62, 275, 275, 143, 25, 25, 140, 481, 481, 62, 50,
      50, 62, 7126836001, 62, 140, 131, 131, 499, 62, 62, 125, 140,
      125, 0, 0, 0, 0, 0, 0, 125, 31, 125, 125, 31,
      125, 125, 25, 25, 199, 492, 492, 125, 50, 50, 197, 181,
      181, 197, 581, 581, 125, 131, 125, 281, 140, 281, 31, 62,
      31, 31, 125, 125, 31, 125, 125, 0, 0, 0, 0, 0,
      0, 72, 575, 575, 31, 25, 25, 31, 181, 31, 72, 50,
      50, 31, 131, 31, 293, 7126836001, 293, 275, 62, 275, 25, 143,
      25, 25, 125, 25, 492, 199, 492, 575, 72, 575, 25, 31,
      25, 0, 0, 0, 0, 0, 0, 25, 50, 25, 287, 181,
      181, 25, 131, 25, 25, 131, 25, 481, 140, 481, 50, 62,
      50, 50, 125, 50, 181, 197, 181, 181, 31, 31, 50, 72,
      50, 50, 25, 25, 181, 287, 181, 0, 0, 0, 0, 0,
      0, 50, 131, 50, 50, 599, 50, 7126836001, 62, 62, 131, 140,
      131, 581, 197, 581, 131, 125, 125, 131, 31, 31, 7126836001, 293,
      293, 131, 25, 25, 131, 25, 25, 131, 50, 50, 599, 50,
      50, 0, 0, 0, 0, 0, 0]
  | 53 => #[51856270585, 593, 499, 374, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 62, 499, 62, 140, 125, 125, 140, 281, 281, 62, 31,
      31, 62, 275, 275, 193, 25, 25, 62, 481, 481, 140, 131,
      131, 140, 25399739437, 140, 62, 50, 50, 499, 62, 62, 125, 140,
      125, 0, 0, 0, 0, 0, 0, 125, 31, 125, 125, 31,
      125, 125, 25, 25, 149, 490, 490, 197, 5371183279, 197, 125, 131,
      125, 125, 50, 50, 197, 181, 181, 281, 140, 281, 31, 62,
      31, 31, 125, 125, 31, 125, 125, 0, 0, 0, 0, 0,
      0, 72, 490, 490, 31, 25, 25, 31, 131, 31, 49, 58105558279,
      49, 31, 181, 31, 293, 50, 50, 275, 62, 275, 25, 193,
      25, 25, 125, 25, 490, 149, 490, 490, 72, 490, 25, 31,
      25, 0, 0, 0, 0, 0, 0, 25, 131, 25, 25, 131,
      25, 25, 50, 25, 287, 181, 181, 481, 62, 481, 131, 140,
      131, 5371183279, 197, 197, 131, 125, 125, 131, 31, 31, 58105558279, 49,
      49, 131, 25, 25, 131, 25, 25, 0, 0, 0, 0, 0,
      0, 131, 50, 50, 493, 50, 50, 25399739437, 140, 140, 50, 62,
      50, 50, 125, 50, 181, 197, 181, 181, 31, 31, 50, 293,
      50, 50, 25, 25, 181, 287, 181, 50, 131, 50, 50, 493,
      50, 0, 0, 0, 0, 0, 0]
  | 54 => #[52559395585, 593, 499, 374, 596, 493, 599, 0, 0, 0, 0, 0,
      0, 62, 499, 62, 140, 125, 125, 140, 281, 281, 62, 31,
      31, 62, 362, 62, 140, 131, 131, 140, 350, 350, 62, 50,
      50, 62, 275, 275, 143, 25, 25, 499, 62, 62, 125, 140,
      125, 0, 0, 0, 0, 0, 0, 125, 31, 125, 125, 31,
      125, 197, 581, 581, 125, 131, 125, 125, 50, 50, 197, 181,
      181, 125, 25, 25, 16517369449, 6667019263, 642, 281, 140, 281, 31, 62,
      31, 31, 125, 125, 31, 125, 125, 0, 0, 0, 0, 0,
      0, 31, 131, 31, 293, 362, 362, 31, 181, 31, 72, 50,
      50, 72, 575, 575, 31, 25, 25, 362, 62, 62, 131, 140,
      131, 581, 197, 581, 131, 125, 125, 131, 31, 31, 362, 293,
      362, 0, 0, 0, 0, 0, 0, 131, 50, 50, 362, 50,
      50, 131, 25, 25, 131, 25, 25, 350, 140, 350, 50, 62,
      50, 50, 125, 50, 181, 197, 181, 181, 31, 31, 50, 72,
      50, 50, 131, 50, 50, 362, 50, 0, 0, 0, 0, 0,
      0, 50, 25, 25, 181, 287, 181, 275, 62, 275, 25, 143,
      25, 25, 125, 25, 6667019263, 16517369449, 642, 575, 72, 575, 25, 31,
      25, 25, 131, 25, 25, 131, 25, 25, 50, 25, 287, 181,
      181, 0, 0, 0, 0, 0, 0]
  | 55 => #[51856270585, 593, 499, 374, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 62, 499, 62, 140, 125, 125, 140, 281, 281, 62, 31,
      31, 62, 481, 481, 140, 131, 131, 62, 275, 275, 51856270585, 25,
      25, 140, 325, 325, 62, 50, 50, 499, 62, 62, 125, 140,
      125, 0, 0, 0, 0, 0, 0, 125, 31, 125, 125, 31,
      125, 197, 337, 337, 125, 131, 125, 125, 25, 25, 149, 490,
      490, 125, 50, 50, 197, 181, 181, 281, 140, 281, 31, 62,
      31, 31, 125, 125, 31, 125, 125, 0, 0, 0, 0, 0,
      0, 31, 131, 31, 343, 337, 337, 343, 490, 490, 31, 25,
      25, 31, 575, 575, 343, 50, 50, 481, 62, 481, 131, 140,
      131, 337, 197, 337, 131, 125, 125, 131, 31, 31, 337, 343,
      337, 0, 0, 0, 0, 0, 0, 131, 25, 25, 131, 25,
      25, 131, 50, 50, 337, 50, 50, 275, 62, 275, 25, 51856270585,
      25, 25, 125, 25, 490, 149, 490, 490, 343, 490, 25, 31,
      25, 25, 131, 25, 25, 131, 25, 0, 0, 0, 0, 0,
      0, 25, 50, 25, 287, 181, 181, 325, 140, 325, 50, 62,
      50, 50, 125, 50, 181, 197, 181, 575, 31, 575, 50, 343,
      50, 50, 131, 50, 50, 337, 50, 50, 25, 25, 181, 287,
      181, 0, 0, 0, 0, 0, 0]
  | 56 => #[19948056943, 593, 499, 374, 595, 493, 599, 0, 0, 0, 0, 0,
      0, 593, 62, 62, 125, 145, 125, 125, 31, 125, 125, 31,
      125, 125, 50, 50, 192, 181, 181, 125, 25, 25, 14674619443, 8692083169,
      643, 192, 337, 337, 125, 131, 125, 62, 593, 62, 145, 125,
      125, 0, 0, 0, 0, 0, 0, 145, 281, 281, 62, 31,
      31, 145, 325, 325, 62, 50, 50, 62, 275, 275, 199, 25,
      25, 62, 337, 62, 145, 131, 131, 31, 125, 125, 31, 125,
      125, 281, 145, 281, 31, 62, 31, 0, 0, 0, 0, 0,
      0, 31, 181, 31, 67, 50, 50, 67, 492, 67, 31, 25,
      25, 31, 131, 31, 68, 337, 337, 50, 125, 50, 181, 192,
      181, 325, 145, 325, 50, 62, 50, 181, 31, 31, 50, 67,
      50, 0, 0, 0, 0, 0, 0, 50, 25, 25, 181, 287,
      181, 50, 131, 50, 50, 337, 50, 25, 125, 25, 8692083169, 14674619443,
      643, 275, 62, 275, 25, 199, 25, 492, 67, 67, 25, 31,
      25, 25, 50, 25, 287, 181, 181, 0, 0, 0, 0, 0,
      0, 25, 131, 25, 25, 131, 25, 337, 192, 337, 131, 125,
      125, 337, 62, 62, 131, 145, 131, 131, 31, 31, 337, 68,
      337, 131, 50, 50, 337, 50, 50, 131, 25, 25, 131, 25,
      25, 0, 0, 0, 0, 0, 0]
  | 57 => #[19951431943, 593, 499, 374, 596, 493, 599, 0, 0, 0, 0, 0,
      0, 593, 62, 62, 125, 145, 125, 125, 31, 125, 125, 31,
      125, 125, 50, 50, 192, 181, 181, 192, 362, 362, 125, 131,
      125, 125, 25, 25, 193, 597, 193, 62, 593, 62, 145, 125,
      125, 0, 0, 0, 0, 0, 0, 145, 281, 281, 62, 31,
      31, 145, 350, 350, 62, 50, 50, 62, 362, 62, 145, 131,
      131, 62, 275, 275, 50450493301, 25, 25, 31, 125, 125, 31, 125,
      125, 281, 145, 281, 31, 62, 31, 0, 0, 0, 0, 0,
      0, 31, 475, 475, 67, 50, 50, 31, 131, 31, 374, 362,
      362, 67, 597, 67, 31, 25, 25, 50, 125, 50, 181, 192,
      181, 350, 145, 350, 50, 62, 50, 475, 31, 475, 50, 67,
      50, 0, 0, 0, 0, 0, 0, 50, 131, 50, 50, 362,
      50, 50, 25, 25, 181, 287, 181, 362, 192, 362, 131, 125,
      125, 362, 62, 62, 131, 145, 131, 131, 31, 31, 362, 374,
      362, 131, 50, 50, 362, 50, 50, 0, 0, 0, 0, 0,
      0, 131, 25, 25, 131, 25, 25, 25, 125, 25, 597, 193,
      193, 275, 62, 275, 25, 50450493301, 25, 597, 67, 67, 25, 31,
      25, 25, 50, 25, 287, 181, 181, 25, 131, 25, 25, 131,
      25, 0, 0, 0, 0, 0, 0]
  | 58 => #[16787383843, 593, 499, 374, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 593, 62, 62, 125, 145, 125, 125, 31, 125, 125, 31,
      125, 125, 25, 25, 218, 597, 218, 218, 481, 481, 125, 131,
      125, 125, 50, 50, 142, 206, 206, 62, 593, 62, 145, 125,
      125, 0, 0, 0, 0, 0, 0, 145, 281, 281, 62, 31,
      31, 62, 275, 275, 149, 25, 25, 14942680801, 6074308279, 644, 62, 131,
      131, 145, 581, 581, 62, 50, 50, 31, 125, 125, 31, 125,
      125, 281, 145, 281, 31, 62, 31, 0, 0, 0, 0, 0,
      0, 67, 475, 475, 31, 25, 25, 31, 131, 31, 67, 6074308279,
      67, 31, 206, 31, 67, 50, 50, 25, 125, 25, 597, 218,
      218, 275, 62, 275, 25, 149, 25, 475, 67, 475, 25, 31,
      25, 0, 0, 0, 0, 0, 0, 25, 131, 25, 25, 131,
      25, 25, 50, 25, 287, 206, 206, 481, 218, 481, 131, 125,
      125, 6074308279, 14942680801, 644, 131, 62, 131, 131, 31, 31, 6074308279, 67,
      67, 131, 25, 25, 131, 25, 25, 0, 0, 0, 0, 0,
      0, 131, 206, 131, 493, 50, 50, 50, 125, 50, 206, 142,
      206, 581, 145, 581, 50, 62, 50, 206, 31, 31, 50, 67,
      50, 50, 25, 25, 206, 287, 206, 206, 131, 131, 50, 493,
      50, 0, 0, 0, 0, 0, 0]
  | 59 => #[16784008843, 593, 499, 374, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 593, 62, 62, 125, 145, 125, 125, 31, 125, 125, 31,
      125, 125, 25, 25, 143, 595, 143, 125, 50, 50, 142, 231,
      231, 16784008843, 7829961001, 645, 125, 131, 125, 62, 593, 62, 145, 125,
      125, 0, 0, 0, 0, 0, 0, 145, 281, 281, 62, 31,
      31, 62, 275, 275, 249, 25, 25, 145, 5984867659, 145, 62, 50,
      50, 249, 581, 581, 62, 131, 131, 31, 125, 125, 31, 125,
      125, 281, 145, 281, 31, 62, 31, 0, 0, 0, 0, 0,
      0, 67, 492, 67, 31, 25, 25, 31, 231, 31, 67, 50,
      50, 31, 131, 31, 67, 60564336001, 67, 25, 125, 25, 595, 143,
      143, 275, 62, 275, 25, 249, 25, 492, 67, 67, 25, 31,
      25, 0, 0, 0, 0, 0, 0, 25, 50, 25, 287, 231,
      231, 25, 131, 25, 25, 131, 25, 50, 125, 50, 231, 142,
      231, 5984867659, 145, 145, 50, 62, 50, 231, 31, 31, 50, 67,
      50, 50, 25, 25, 231, 287, 231, 0, 0, 0, 0, 0,
      0, 231, 131, 131, 50, 599, 50, 7829961001, 16784008843, 645, 131, 125,
      125, 581, 249, 581, 131, 62, 131, 131, 31, 31, 60564336001, 67,
      67, 131, 25, 25, 131, 25, 25, 131, 231, 131, 599, 50,
      50, 0, 0, 0, 0, 0, 0]
  | 60 => #[16080883843, 593, 499, 374, 595, 493, 599, 0, 0, 0, 0, 0,
      0, 593, 62, 62, 125, 145, 125, 125, 31, 125, 125, 31,
      125, 125, 25, 25, 143, 595, 143, 125, 50, 50, 192, 181,
      181, 192, 7126836001, 192, 125, 131, 125, 62, 593, 62, 145, 125,
      125, 0, 0, 0, 0, 0, 0, 145, 281, 281, 62, 31,
      31, 62, 275, 275, 199, 25, 25, 145, 23641926931, 145, 62, 50,
      50, 62, 581, 581, 145, 131, 131, 31, 125, 125, 31, 125,
      125, 281, 145, 281, 31, 62, 31, 0, 0, 0, 0, 0,
      0, 67, 492, 67, 31, 25, 25, 31, 181, 31, 67, 50,
      50, 31, 131, 31, 43, 59861211001, 43, 25, 125, 25, 595, 143,
      143, 275, 62, 275, 25, 199, 25, 492, 67, 67, 25, 31,
      25, 0, 0, 0, 0, 0, 0, 25, 50, 25, 287, 181,
      181, 25, 131, 25, 25, 131, 25, 50, 125, 50, 181, 192,
      181, 23641926931, 145, 145, 50, 62, 50, 181, 31, 31, 50, 67,
      50, 50, 25, 25, 181, 287, 181, 0, 0, 0, 0, 0,
      0, 50, 131, 50, 50, 599, 50, 7126836001, 192, 192, 131, 125,
      125, 581, 62, 581, 131, 145, 131, 131, 31, 31, 59861211001, 43,
      43, 131, 25, 25, 131, 25, 25, 131, 50, 50, 599, 50,
      50, 0, 0, 0, 0, 0, 0]
  | 61 => #[16787383843, 593, 499, 374, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 593, 62, 62, 125, 145, 125, 125, 31, 125, 125, 31,
      125, 125, 25, 25, 193, 597, 193, 192, 481, 481, 125, 131,
      125, 125, 50, 50, 192, 181, 181, 62, 593, 62, 145, 125,
      125, 0, 0, 0, 0, 0, 0, 145, 281, 281, 62, 31,
      31, 62, 275, 275, 149, 25, 25, 62, 5371183279, 62, 145, 131,
      131, 145, 581, 581, 62, 50, 50, 31, 125, 125, 31, 125,
      125, 281, 145, 281, 31, 62, 31, 0, 0, 0, 0, 0,
      0, 67, 475, 475, 31, 25, 25, 31, 131, 31, 299, 5371183279,
      299, 31, 181, 31, 67, 50, 50, 25, 125, 25, 597, 193,
      193, 275, 62, 275, 25, 149, 25, 475, 67, 475, 25, 31,
      25, 0, 0, 0, 0, 0, 0, 25, 131, 25, 25, 131,
      25, 25, 50, 25, 287, 181, 181, 481, 192, 481, 131, 125,
      125, 5371183279, 62, 62, 131, 145, 131, 131, 31, 31, 5371183279, 299,
      299, 131, 25, 25, 131, 25, 25, 0, 0, 0, 0, 0,
      0, 131, 50, 50, 493, 50, 50, 50, 125, 50, 181, 192,
      181, 581, 145, 581, 50, 62, 50, 181, 31, 31, 50, 67,
      50, 50, 25, 25, 181, 287, 181, 50, 131, 50, 50, 493,
      50, 0, 0, 0, 0, 0, 0]
  | 62 => #[2373350755, 593, 499, 374, 596, 493, 599, 0, 0, 0, 0, 0,
      0, 593, 62, 62, 125, 145, 125, 125, 31, 125, 125, 31,
      125, 192, 362, 362, 125, 131, 125, 125, 50, 50, 192, 181,
      181, 125, 25, 25, 143, 595, 143, 62, 593, 62, 145, 125,
      125, 0, 0, 0, 0, 0, 0, 145, 281, 281, 62, 31,
      31, 62, 581, 581, 145, 131, 131, 145, 350, 350, 62, 50,
      50, 62, 275, 275, 50098930801, 25, 25, 31, 125, 125, 31, 125,
      125, 281, 145, 281, 31, 62, 31, 0, 0, 0, 0, 0,
      0, 31, 131, 31, 43, 362, 362, 31, 475, 475, 67, 50,
      50, 67, 595, 67, 31, 25, 25, 362, 192, 362, 131, 125,
      125, 581, 62, 581, 131, 145, 131, 131, 31, 31, 362, 43,
      362, 0, 0, 0, 0, 0, 0, 131, 50, 50, 362, 50,
      50, 131, 25, 25, 131, 25, 25, 50, 125, 50, 181, 192,
      181, 350, 145, 350, 50, 62, 50, 475, 31, 475, 50, 67,
      50, 50, 131, 50, 50, 362, 50, 0, 0, 0, 0, 0,
      0, 50, 25, 25, 181, 287, 181, 25, 125, 25, 595, 143,
      143, 275, 62, 275, 25, 50098930801, 25, 595, 67, 67, 25, 31,
      25, 25, 131, 25, 25, 131, 25, 25, 50, 25, 287, 181,
      181, 0, 0, 0, 0, 0, 0]
  | 63 => #[19948056955, 593, 499, 374, 597, 493, 599, 0, 0, 0, 0, 0,
      0, 593, 62, 62, 125, 145, 125, 125, 31, 125, 125, 31,
      125, 192, 481, 481, 125, 131, 125, 125, 25, 25, 14674619455, 8692015669,
      646, 125, 50, 50, 192, 181, 181, 62, 593, 62, 145, 125,
      125, 0, 0, 0, 0, 0, 0, 145, 281, 281, 62, 31,
      31, 62, 337, 62, 145, 131, 131, 62, 275, 275, 149, 25,
      25, 145, 325, 325, 62, 50, 50, 31, 125, 125, 31, 125,
      125, 281, 145, 281, 31, 62, 31, 0, 0, 0, 0, 0,
      0, 31, 131, 31, 68, 337, 337, 67, 475, 475, 31, 25,
      25, 31, 181, 31, 67, 50, 50, 481, 192, 481, 131, 125,
      125, 337, 62, 62, 131, 145, 131, 131, 31, 31, 337, 68,
      337, 0, 0, 0, 0, 0, 0, 131, 25, 25, 131, 25,
      25, 131, 50, 50, 337, 50, 50, 25, 125, 25, 8692015669, 14674619455,
      646, 275, 62, 275, 25, 149, 25, 475, 67, 475, 25, 31,
      25, 25, 131, 25, 25, 131, 25, 0, 0, 0, 0, 0,
      0, 25, 50, 25, 287, 181, 181, 50, 125, 50, 181, 192,
      181, 325, 145, 325, 50, 62, 50, 181, 31, 31, 50, 67,
      50, 50, 131, 50, 50, 337, 50, 50, 25, 25, 181, 287,
      181, 0, 0, 0, 0, 0, 0]
  | 64 => #[14754408031, 499, 593, 249, 595, 599, 0, 0, 0, 0, 0, 0,
      0, 25, 125, 25, 31, 291, 31, 281, 135, 281, 25, 41,
      25, 25, 50, 25, 287, 491, 287, 25, 131, 25, 25, 24699335575,
      25, 125, 25, 25, 291, 31, 31, 0, 0, 0, 0, 0,
      0, 291, 62, 62, 125, 135, 125, 125, 50, 50, 343, 56,
      56, 291, 7121210575, 291, 125, 131, 125, 135, 281, 281, 41, 25,
      25, 62, 291, 62, 135, 125, 125, 0, 0, 0, 0, 0,
      0, 135, 335, 135, 62, 50, 50, 62, 337, 62, 135, 131,
      131, 50, 25, 25, 491, 287, 287, 50, 125, 50, 56, 343,
      56, 335, 135, 135, 50, 62, 50, 0, 0, 0, 0, 0,
      0, 50, 131, 50, 50, 337, 50, 131, 25, 25, 24699335575, 25,
      25, 7121210575, 291, 291, 131, 125, 125, 337, 62, 62, 131, 135,
      131, 131, 50, 50, 337, 50, 50, 0, 0, 0, 0, 0,
      0]
  | 65 => #[59152457401, 599, 593, 249, 597, 493, 0, 0, 0, 0, 0, 0,
      0, 31, 7736585713, 31, 31, 125, 125, 281, 249, 281, 31, 135,
      31, 131, 15429453037, 131, 31, 25, 25, 31, 231, 31, 299, 50,
      50, 7736585713, 31, 31, 125, 31, 125, 0, 0, 0, 0, 0,
      0, 291, 62, 62, 125, 135, 125, 125, 25, 25, 291, 285,
      285, 125, 50, 50, 7736585713, 231, 231, 249, 281, 281, 135, 31,
      31, 62, 291, 62, 135, 125, 125, 0, 0, 0, 0, 0,
      0, 135, 285, 135, 41, 25, 25, 135, 491, 135, 62, 50,
      50, 15429453037, 131, 131, 25, 31, 25, 25, 125, 25, 285, 291,
      285, 285, 135, 135, 25, 41, 25, 0, 0, 0, 0, 0,
      0, 25, 50, 25, 287, 231, 231, 231, 31, 31, 50, 299,
      50, 50, 125, 50, 231, 7736585713, 231, 491, 135, 135, 50, 62,
      50, 50, 25, 25, 231, 287, 231, 0, 0, 0, 0, 0,
      0]
  | 66 => #[59152457401, 599, 593, 249, 595, 493, 0, 0, 0, 0, 0, 0,
      0, 31, 7033460713, 31, 31, 125, 125, 281, 187, 281, 31, 135,
      31, 131, 15401328037, 131, 31, 25, 25, 31, 181, 31, 299, 50,
      50, 7033460713, 31, 31, 125, 31, 125, 0, 0, 0, 0, 0,
      0, 291, 62, 62, 125, 135, 125, 125, 25, 25, 291, 285,
      285, 125, 50, 50, 7033460713, 181, 181, 187, 281, 281, 135, 31,
      31, 62, 291, 62, 135, 125, 125, 0, 0, 0, 0, 0,
      0, 135, 285, 135, 41, 25, 25, 135, 491, 135, 62, 50,
      50, 15401328037, 131, 131, 25, 31, 25, 25, 125, 25, 285, 291,
      285, 285, 135, 135, 25, 41, 25, 0, 0, 0, 0, 0,
      0, 25, 50, 25, 287, 181, 181, 181, 31, 31, 50, 299,
      50, 50, 125, 50, 181, 7033460713, 181, 491, 135, 135, 50, 62,
      50, 50, 25, 25, 181, 287, 181, 0, 0, 0, 0, 0,
      0]
  | 67 => #[14757063031, 499, 593, 249, 597, 599, 0, 0, 0, 0, 0, 0,
      0, 25, 125, 25, 31, 291, 31, 475, 135, 475, 25, 41,
      25, 25, 131, 25, 25, 491, 25, 25, 50, 25, 287, 15459829837,
      287, 125, 25, 25, 291, 31, 31, 0, 0, 0, 0, 0,
      0, 291, 62, 62, 125, 135, 125, 291, 491, 291, 125, 131,
      125, 125, 50, 50, 343, 56, 56, 135, 475, 475, 41, 25,
      25, 62, 291, 62, 135, 125, 125, 0, 0, 0, 0, 0,
      0, 62, 337, 62, 135, 131, 131, 135, 335, 135, 62, 50,
      50, 131, 25, 25, 491, 25, 25, 491, 291, 291, 131, 125,
      125, 337, 62, 62, 131, 135, 131, 0, 0, 0, 0, 0,
      0, 131, 50, 50, 337, 50, 50, 50, 25, 25, 15459829837, 287,
      287, 50, 125, 50, 56, 343, 56, 335, 135, 135, 50, 62,
      50, 50, 131, 50, 50, 337, 50, 0, 0, 0, 0, 0,
      0]
  | 68 => #[6327433279, 499, 593, 374, 597, 599, 0, 0, 0, 0, 0, 0,
      0, 481, 218, 481, 131, 125, 125, 131, 31, 31, 135, 67,
      135, 131, 25, 25, 131, 25, 25, 131, 206, 131, 62, 50,
      50, 218, 481, 481, 125, 131, 125, 0, 0, 0, 0, 0,
      0, 125, 31, 125, 125, 31, 125, 125, 25, 25, 218, 35,
      35, 125, 50, 50, 142, 206, 206, 31, 131, 31, 67, 135,
      135, 31, 125, 125, 31, 125, 125, 0, 0, 0, 0, 0,
      0, 67, 475, 475, 31, 25, 25, 31, 206, 31, 67, 50,
      50, 25, 131, 25, 25, 131, 25, 25, 125, 25, 35, 218,
      35, 475, 67, 475, 25, 31, 25, 0, 0, 0, 0, 0,
      0, 25, 50, 25, 37, 206, 206, 206, 131, 131, 50, 62,
      50, 50, 125, 50, 206, 142, 206, 206, 31, 31, 50, 67,
      50, 50, 25, 25, 206, 37, 206, 0, 0, 0, 0, 0,
      0]
  | 69 => #[7998710995, 599, 499, 374, 597, 493, 0, 0, 0, 0, 0, 0,
      0, 581, 62, 581, 125, 135, 125, 125, 31, 125, 125, 60718818301,
      125, 125, 25, 25, 131, 285, 131, 125, 50, 50, 142, 5983180159,
      142, 62, 581, 581, 135, 125, 125, 0, 0, 0, 0, 0,
      0, 135, 281, 281, 135, 31, 31, 135, 275, 275, 249, 25,
      25, 135, 5984867659, 135, 62, 50, 50, 31, 125, 125, 60718818301, 125,
      125, 281, 135, 281, 31, 135, 31, 0, 0, 0, 0, 0,
      0, 67, 585, 585, 31, 25, 25, 31, 231, 31, 67, 50,
      50, 25, 125, 25, 285, 131, 131, 275, 135, 275, 25, 249,
      25, 585, 67, 585, 25, 31, 25, 0, 0, 0, 0, 0,
      0, 25, 50, 25, 287, 231, 231, 50, 125, 50, 5983180159, 142,
      142, 5984867659, 135, 135, 50, 62, 50, 231, 31, 31, 50, 67,
      50, 50, 25, 25, 231, 287, 231, 0, 0, 0, 0, 0,
      0]
  | 70 => #[16427845531, 599, 499, 124, 596, 493, 0, 0, 0, 0, 0, 0,
      0, 25, 125, 25, 31, 296, 31, 281, 135, 281, 25, 46,
      25, 25, 50, 25, 287, 596, 287, 25, 131, 25, 25, 22940870575,
      25, 125, 25, 25, 296, 31, 31, 0, 0, 0, 0, 0,
      0, 296, 62, 62, 125, 135, 125, 125, 50, 50, 374, 56,
      56, 296, 5362745575, 296, 125, 131, 125, 135, 281, 281, 46, 25,
      25, 62, 296, 62, 135, 125, 125, 0, 0, 0, 0, 0,
      0, 135, 360, 135, 62, 50, 50, 62, 362, 62, 135, 131,
      131, 50, 25, 25, 596, 287, 287, 50, 125, 50, 56, 374,
      56, 360, 135, 135, 50, 62, 50, 0, 0, 0, 0, 0,
      0, 50, 131, 50, 50, 362, 50, 131, 25, 25, 22940870575, 25,
      25, 5362745575, 296, 296, 131, 125, 125, 362, 62, 62, 131, 135,
      131, 131, 50, 50, 362, 50, 50, 0, 0, 0, 0, 0,
      0]
  | 71 => #[61261269685, 593, 499, 124, 597, 599, 0, 0, 0, 0, 0, 0,
      0, 31, 5979245893, 31, 31, 125, 125, 281, 218, 281, 31, 135,
      31, 131, 17468538037, 131, 31, 25, 25, 31, 206, 31, 293, 50,
      50, 5979245893, 31, 31, 125, 31, 125, 0, 0, 0, 0, 0,
      0, 296, 62, 62, 125, 135, 125, 125, 25, 25, 296, 285,
      285, 125, 50, 50, 7737058393, 206, 206, 218, 281, 281, 135, 31,
      31, 62, 296, 62, 135, 125, 125, 0, 0, 0, 0, 0,
      0, 135, 285, 135, 218, 25, 25, 135, 596, 135, 62, 50,
      50, 17468538037, 131, 131, 25, 31, 25, 25, 125, 25, 285, 296,
      285, 285, 135, 135, 25, 218, 25, 0, 0, 0, 0, 0,
      0, 25, 50, 25, 287, 206, 206, 206, 31, 31, 50, 293,
      50, 50, 125, 50, 206, 7737058393, 206, 596, 135, 135, 50, 62,
      50, 50, 25, 25, 206, 287, 206, 0, 0, 0, 0, 0,
      0]
  | 72 => #[61261269685, 593, 499, 124, 597, 599, 0, 0, 0, 0, 0, 0,
      0, 31, 5276120893, 31, 31, 125, 125, 281, 187, 281, 31, 135,
      31, 131, 17440413037, 131, 31, 25, 25, 31, 181, 31, 293, 50,
      50, 5276120893, 31, 31, 125, 31, 125, 0, 0, 0, 0, 0,
      0, 296, 62, 62, 125, 135, 125, 125, 25, 25, 296, 285,
      285, 125, 50, 50, 7737058393, 181, 181, 187, 281, 281, 135, 31,
      31, 62, 296, 62, 135, 125, 125, 0, 0, 0, 0, 0,
      0, 135, 285, 135, 193, 25, 25, 135, 596, 135, 62, 50,
      50, 17440413037, 131, 131, 25, 31, 25, 25, 125, 25, 285, 296,
      285, 285, 135, 135, 25, 193, 25, 0, 0, 0, 0, 0,
      0, 25, 50, 25, 287, 181, 181, 181, 31, 31, 50, 293,
      50, 50, 125, 50, 181, 7737058393, 181, 596, 135, 135, 50, 62,
      50, 50, 25, 25, 181, 287, 181, 0, 0, 0, 0, 0,
      0]
  | 73 => #[16430028031, 599, 499, 124, 596, 493, 0, 0, 0, 0, 0, 0,
      0, 25, 125, 25, 31, 296, 31, 575, 135, 575, 25, 46,
      25, 25, 131, 25, 25, 596, 25, 25, 50, 25, 287, 17484290737,
      287, 125, 25, 25, 296, 31, 31, 0, 0, 0, 0, 0,
      0, 296, 62, 62, 125, 135, 125, 296, 596, 296, 125, 131,
      125, 125, 50, 50, 374, 56, 56, 135, 575, 575, 46, 25,
      25, 62, 296, 62, 135, 125, 125, 0, 0, 0, 0, 0,
      0, 62, 362, 62, 135, 131, 131, 135, 360, 135, 62, 50,
      50, 131, 25, 25, 596, 25, 25, 596, 296, 296, 131, 125,
      125, 362, 62, 62, 131, 135, 131, 0, 0, 0, 0, 0,
      0, 131, 50, 50, 362, 50, 50, 50, 25, 25, 17484290737, 287,
      287, 50, 125, 50, 56, 374, 56, 360, 135, 135, 50, 62,
      50, 50, 131, 50, 50, 362, 50, 0, 0, 0, 0, 0,
      0]
  | 74 => #[5361800749, 593, 499, 374, 597, 599, 0, 0, 0, 0, 0, 0,
      0, 281, 187, 281, 31, 135, 31, 31, 192, 31, 31, 125,
      125, 131, 8651566897, 131, 31, 25, 25, 31, 181, 31, 67, 50,
      50, 187, 281, 281, 135, 31, 31, 0, 0, 0, 0, 0,
      0, 62, 296, 62, 135, 125, 125, 135, 285, 135, 46, 25,
      25, 135, 596, 135, 62, 50, 50, 192, 31, 31, 125, 31,
      125, 296, 62, 62, 125, 135, 125, 0, 0, 0, 0, 0,
      0, 125, 25, 25, 193, 285, 285, 125, 50, 50, 192, 181,
      181, 8651566897, 131, 131, 25, 31, 25, 285, 135, 135, 25, 46,
      25, 25, 125, 25, 285, 193, 285, 0, 0, 0, 0, 0,
      0, 25, 50, 25, 287, 181, 181, 181, 31, 31, 50, 67,
      50, 596, 135, 135, 50, 62, 50, 50, 125, 50, 181, 192,
      181, 50, 25, 25, 181, 287, 181, 0, 0, 0, 0, 0,
      0]
  | 75 => #[6327433279, 499, 593, 299, 597, 599, 0, 0, 0, 0, 0, 0,
      0, 481, 62, 481, 125, 135, 125, 125, 31, 125, 125, 59033545585,
      125, 125, 25, 25, 131, 285, 131, 125, 50, 50, 493, 7741082659,
      493, 62, 481, 481, 135, 125, 125, 0, 0, 0, 0, 0,
      0, 135, 281, 281, 135, 31, 31, 135, 275, 275, 218, 25,
      25, 135, 7742207659, 135, 62, 50, 50, 31, 125, 125, 59033545585, 125,
      125, 281, 135, 281, 31, 135, 31, 0, 0, 0, 0, 0,
      0, 72, 485, 485, 31, 25, 25, 31, 206, 31, 293, 50,
      50, 25, 125, 25, 285, 131, 131, 275, 135, 275, 25, 218,
      25, 485, 72, 485, 25, 31, 25, 0, 0, 0, 0, 0,
      0, 25, 50, 25, 287, 206, 206, 50, 125, 50, 7741082659, 493,
      493, 7742207659, 135, 135, 50, 62, 50, 206, 31, 31, 50, 293,
      50, 50, 25, 25, 206, 287, 206, 0, 0, 0, 0, 0,
      0]
  | 76 => #[7998710995, 599, 499, 124, 597, 493, 0, 0, 0, 0, 0, 0,
      0, 581, 249, 581, 131, 125, 125, 131, 31, 31, 135, 72,
      135, 131, 25, 25, 131, 25, 25, 131, 231, 131, 62, 50,
      50, 249, 581, 581, 125, 131, 125, 0, 0, 0, 0, 0,
      0, 125, 31, 125, 125, 31, 125, 125, 25, 25, 249, 35,
      35, 125, 50, 50, 147, 231, 231, 31, 131, 31, 72, 135,
      135, 31, 125, 125, 31, 125, 125, 0, 0, 0, 0, 0,
      0, 72, 575, 575, 31, 25, 25, 31, 231, 31, 72, 50,
      50, 25, 131, 25, 25, 131, 25, 25, 125, 25, 35, 249,
      35, 575, 72, 575, 25, 31, 25, 0, 0, 0, 0, 0,
      0, 25, 50, 25, 37, 231, 231, 231, 131, 131, 50, 62,
      50, 50, 125, 50, 231, 147, 231, 231, 31, 31, 50, 72,
      50, 50, 25, 25, 231, 37, 231, 0, 0, 0, 0, 0,
      0]
  | 77 => #[7119613429, 599, 593, 249, 595, 70, 0, 0, 0, 0, 0, 0,
      0, 281, 187, 281, 31, 135, 31, 31, 197, 31, 31, 125,
      125, 131, 6612481897, 131, 31, 25, 25, 31, 181, 31, 72, 50,
      50, 187, 281, 281, 135, 31, 31, 0, 0, 0, 0, 0,
      0, 62, 291, 62, 135, 125, 125, 135, 285, 135, 41, 25,
      25, 135, 491, 135, 62, 50, 50, 197, 31, 31, 125, 31,
      125, 291, 62, 62, 125, 135, 125, 0, 0, 0, 0, 0,
      0, 125, 25, 25, 291, 285, 285, 125, 50, 50, 197, 181,
      181, 6612481897, 131, 131, 25, 31, 25, 285, 135, 135, 25, 41,
      25, 25, 125, 25, 285, 291, 285, 0, 0, 0, 0, 0,
      0, 25, 50, 25, 287, 181, 181, 181, 31, 31, 50, 72,
      50, 491, 135, 135, 50, 62, 50, 50, 125, 50, 181, 197,
      181, 50, 25, 25, 181, 287, 181, 0, 0, 0, 0, 0,
      0]
  | 78 => #[5612360563, 599, 593, 374, 596, 146, 0, 0, 0, 0, 0, 0,
      0, 275, 62, 275, 25, 140, 25, 125, 72, 125, 25, 31,
      25, 25, 50, 25, 287, 181, 181, 25, 362, 25, 25, 131,
      25, 62, 275, 275, 140, 25, 25, 0, 0, 0, 0, 0,
      0, 140, 281, 281, 62, 31, 31, 140, 350, 350, 62, 50,
      50, 62, 362, 62, 140, 131, 131, 72, 125, 125, 31, 25,
      25, 281, 140, 281, 31, 62, 31, 0, 0, 0, 0, 0,
      0, 31, 181, 31, 292, 50, 50, 31, 131, 31, 290, 362,
      362, 50, 25, 25, 181, 287, 181, 350, 140, 350, 50, 62,
      50, 181, 31, 31, 50, 292, 50, 0, 0, 0, 0, 0,
      0, 50, 131, 50, 50, 362, 50, 362, 25, 25, 131, 25,
      25, 362, 62, 62, 131, 140, 131, 131, 31, 31, 362, 290,
      362, 131, 50, 50, 362, 50, 50, 0, 0, 0, 0, 0,
      0]
  | 79 => #[6327433279, 499, 593, 374, 597, 599, 0, 0, 0, 0, 0, 0,
      0, 481, 62, 481, 125, 140, 125, 125, 31, 125, 125, 59033568085,
      125, 125, 25, 25, 131, 490, 131, 125, 50, 50, 493, 7742770159,
      493, 62, 481, 481, 140, 125, 125, 0, 0, 0, 0, 0,
      0, 140, 281, 281, 62, 31, 31, 62, 275, 275, 218, 25,
      25, 140, 7742770159, 140, 62, 50, 50, 31, 125, 125, 59033568085, 125,
      125, 281, 140, 281, 31, 62, 31, 0, 0, 0, 0, 0,
      0, 72, 490, 490, 31, 25, 25, 31, 206, 31, 293, 50,
      50, 25, 125, 25, 490, 131, 131, 275, 62, 275, 25, 218,
      25, 490, 72, 490, 25, 31, 25, 0, 0, 0, 0, 0,
      0, 25, 50, 25, 287, 206, 206, 50, 125, 50, 7742770159, 493,
      493, 7742770159, 140, 140, 50, 62, 50, 206, 31, 31, 50, 293,
      50, 50, 25, 25, 206, 287, 206, 0, 0, 0, 0, 0,
      0]
  | 80 => #[7998710995, 599, 499, 374, 597, 493, 0, 0, 0, 0, 0, 0,
      0, 581, 249, 581, 131, 125, 125, 131, 31, 31, 62, 72,
      62, 131, 25, 25, 131, 25, 25, 131, 231, 131, 62, 50,
      50, 249, 581, 581, 125, 131, 125, 0, 0, 0, 0, 0,
      0, 125, 31, 125, 125, 31, 125, 125, 25, 25, 249, 242,
      242, 125, 50, 50, 147, 231, 231, 31, 131, 31, 72, 62,
      62, 31, 125, 125, 31, 125, 125, 0, 0, 0, 0, 0,
      0, 72, 575, 575, 31, 25, 25, 31, 231, 31, 72, 50,
      50, 25, 131, 25, 25, 131, 25, 25, 125, 25, 242, 249,
      242, 575, 72, 575, 25, 31, 25, 0, 0, 0, 0, 0,
      0, 25, 50, 25, 37, 231, 231, 231, 131, 131, 50, 62,
      50, 50, 125, 50, 231, 147, 231, 231, 31, 31, 50, 72,
      50, 50, 25, 25, 231, 37, 231, 0, 0, 0, 0, 0,
      0]
  | 81 => #[6667003063, 599, 593, 374, 596, 196, 0, 0, 0, 0, 0, 0,
      0, 275, 62, 275, 25, 140, 25, 125, 72, 125, 25, 31,
      25, 25, 362, 25, 25, 131, 25, 25, 50, 25, 287, 181,
      181, 62, 275, 275, 140, 25, 25, 0, 0, 0, 0, 0,
      0, 140, 281, 281, 62, 31, 31, 62, 362, 62, 140, 131,
      131, 140, 350, 350, 62, 50, 50, 72, 125, 125, 31, 25,
      25, 281, 140, 281, 31, 62, 31, 0, 0, 0, 0, 0,
      0, 31, 131, 31, 290, 362, 362, 31, 181, 31, 292, 50,
      50, 362, 25, 25, 131, 25, 25, 362, 62, 62, 131, 140,
      131, 131, 31, 31, 362, 290, 362, 0, 0, 0, 0, 0,
      0, 131, 50, 50, 362, 50, 50, 50, 25, 25, 181, 287,
      181, 350, 140, 350, 50, 62, 50, 181, 31, 31, 50, 292,
      50, 50, 131, 50, 50, 362, 50, 0, 0, 0, 0, 0,
      0]
  | 82 => #[7285820563, 593, 499, 374, 595, 599, 0, 0, 0, 0, 0, 0,
      0, 275, 62, 275, 25, 145, 25, 125, 67, 125, 25, 31,
      25, 25, 50, 25, 287, 181, 181, 25, 337, 25, 25, 131,
      25, 62, 275, 275, 145, 25, 25, 0, 0, 0, 0, 0,
      0, 145, 281, 281, 62, 31, 31, 145, 325, 325, 62, 50,
      50, 62, 337, 62, 145, 131, 131, 67, 125, 125, 31, 25,
      25, 281, 145, 281, 31, 62, 31, 0, 0, 0, 0, 0,
      0, 31, 181, 31, 67, 50, 50, 31, 131, 31, 68, 337,
      337, 50, 25, 25, 181, 287, 181, 325, 145, 325, 50, 62,
      50, 181, 31, 31, 50, 67, 50, 0, 0, 0, 0, 0,
      0, 50, 131, 50, 50, 337, 50, 337, 25, 25, 131, 25,
      25, 337, 62, 62, 131, 145, 131, 131, 31, 31, 337, 68,
      337, 131, 50, 50, 337, 50, 50, 0, 0, 0, 0, 0,
      0]
  | 83 => #[6327433279, 499, 593, 374, 597, 599, 0, 0, 0, 0, 0, 0,
      0, 481, 218, 481, 131, 125, 125, 131, 31, 31, 62, 67,
      62, 131, 25, 25, 131, 25, 25, 131, 206, 131, 62, 50,
      50, 218, 481, 481, 125, 131, 125, 0, 0, 0, 0, 0,
      0, 125, 31, 125, 125, 31, 125, 125, 25, 25, 218, 222,
      218, 125, 50, 50, 142, 206, 206, 31, 131, 31, 67, 62,
      62, 31, 125, 125, 31, 125, 125, 0, 0, 0, 0, 0,
      0, 67, 475, 475, 31, 25, 25, 31, 206, 31, 67, 50,
      50, 25, 131, 25, 25, 131, 25, 25, 125, 25, 222, 218,
      218, 475, 67, 475, 25, 31, 25, 0, 0, 0, 0, 0,
      0, 25, 50, 25, 37, 206, 206, 206, 131, 131, 50, 62,
      50, 50, 125, 50, 206, 142, 206, 206, 31, 31, 50, 67,
      50, 50, 25, 25, 206, 37, 206, 0, 0, 0, 0, 0,
      0]
  | 84 => #[7998710995, 599, 499, 374, 597, 493, 0, 0, 0, 0, 0, 0,
      0, 581, 62, 581, 125, 145, 125, 125, 31, 125, 125, 60718818301,
      125, 125, 25, 25, 131, 595, 131, 125, 50, 50, 142, 5984305159,
      142, 62, 581, 581, 145, 125, 125, 0, 0, 0, 0, 0,
      0, 145, 281, 281, 62, 31, 31, 62, 275, 275, 249, 25,
      25, 145, 5984867659, 145, 62, 50, 50, 31, 125, 125, 60718818301, 125,
      125, 281, 145, 281, 31, 62, 31, 0, 0, 0, 0, 0,
      0, 67, 242, 67, 31, 25, 25, 31, 231, 31, 67, 50,
      50, 25, 125, 25, 595, 131, 131, 275, 62, 275, 25, 249,
      25, 242, 67, 67, 25, 31, 25, 0, 0, 0, 0, 0,
      0, 25, 50, 25, 287, 231, 231, 50, 125, 50, 5984305159, 142,
      142, 5984867659, 145, 145, 50, 62, 50, 231, 31, 31, 50, 67,
      50, 50, 25, 25, 231, 287, 231, 0, 0, 0, 0, 0,
      0]
  | 85 => #[8692003063, 593, 499, 374, 597, 599, 0, 0, 0, 0, 0, 0,
      0, 275, 62, 275, 25, 145, 25, 125, 67, 125, 25, 31,
      25, 25, 337, 25, 25, 131, 25, 25, 50, 25, 287, 181,
      181, 62, 275, 275, 145, 25, 25, 0, 0, 0, 0, 0,
      0, 145, 281, 281, 62, 31, 31, 62, 337, 62, 145, 131,
      131, 145, 325, 325, 62, 50, 50, 67, 125, 125, 31, 25,
      25, 281, 145, 281, 31, 62, 31, 0, 0, 0, 0, 0,
      0, 31, 131, 31, 68, 337, 337, 31, 181, 31, 67, 50,
      50, 337, 25, 25, 131, 25, 25, 337, 62, 62, 131, 145,
      131, 131, 31, 31, 337, 68, 337, 0, 0, 0, 0, 0,
      0, 131, 50, 50, 337, 50, 50, 50, 25, 25, 181, 287,
      181, 325, 145, 325, 50, 62, 50, 181, 31, 31, 50, 67,
      50, 50, 131, 50, 50, 337, 50, 0, 0, 0, 0, 0,
      0]
  | _ => #[]

def childBank (c : Fin 22) : List Nat :=
  ![[32946157, 1015839, 33553408, 3247203, 23812822],
    [18874944, 1015839, 33553408, 5412005, 11906411],
    [23069376, 1015839, 33553408, 5412005, 11906411],
    [32946157, 1015839, 33553408, 6494406, 20565619],
    [32865610, 1015839, 33522656, 5412005, 20565619],
    [19909215, 32537600, 33522656, 5412005, 11906411],
    [23058421, 32505887, 33553408, 3247203, 15153614],
    [328000, 32505887, 33553408, 5412005, 20565619],
    [459200, 32505887, 33553408, 5412005, 20565619],
    [23058421, 32505887, 33553408, 6494406, 11906411],
    [459200, 32537600, 33521695, 5412005, 20565619],
    [32844127, 1047552, 33522656, 5412005, 20565619],
    [19922514, 32505887, 33522656, 5412005, 11906411],
    [23069376, 1047552, 33521695, 5412005, 11906411],
    [22041621, 1047552, 33522656, 3247203, 15153614],
    [32865631, 1047552, 33522656, 5412005, 20565619],
    [19922514, 32537631, 33522656, 5412005, 11906411],
    [22041621, 1047552, 33522656, 6494406, 11906411],
    [439309, 32537600, 33522656, 3247203, 23812822],
    [32865610, 1047583, 33522656, 5412005, 20565619],
    [19922527, 32537600, 33522656, 5412005, 11906411],
    [439309, 32537600, 33522656, 6494406, 20565619]] c

def dagEntry (node slot : Nat) : Nat := ((dagRow node)[slot]?).getD 0

def childId (v : Nat) : Fin 22 := ⟨(v-625)%22,Nat.mod_lt _ (by decide)⟩

def gateSlot (n i j : Nat) (op : Bool) : Nat := 7 + 3 * ((i*n + j)*2 + op.toNat)

abbrev GateCheck (isRoot : Bool) (node : Nat) (L : List Nat) (i j : Fin L.length) (op : Bool) : Prop :=
  let a := L.get i
  let b := L.get j
  let v := gateMask a b op
  let pos := gateSlot L.length i.val j.val op
  let next := dagEntry node (pos+2)
  v ∉ L →
    badProto (withOneRemoved L a v) (dagEntry node pos) ∧
    badProto (withOneRemoved L b v) (dagEntry node (pos+1)) ∧
    (next < 625 → badMono (withBothRemoved L a b v) next) ∧
    (625 ≤ next → isRoot = true ∧ withBothRemoved L a b v = childBank (childId next))

abbrev StateCheck (isRoot : Bool) (node : Nat) (L : List Nat) (n : Nat) : Prop :=
  L.length = n ∧ (∀ i : Fin L.length, uniqueLeaf L i (dagEntry node (1+i.val))) ∧
    badProto L (dagEntry node 0) ∧ ∀ i j : Fin L.length, ∀ op : Bool, GateCheck isRoot node L i j op

lemma nodeReject (isRoot : Bool) (node : Nat) (L : List Nat) (k : Nat)
    (hcheck : StateCheck isRoot node L (k+1))
    (hchild : isRoot = true → ∀ c : Fin 22, ∀ gs : List Gate, gs.length ≤ k →
      target ∈ gs.foldl step (tableBank (childBank c) : Set Table) → False)
    (gs : List Gate) (hlen : gs.length ≤ k+1) (ht : target ∈ gs.foldl step (tableBank L : Set Table)) : False := by
  classical
  obtain ⟨hlength,hunique,hbad,hgate⟩ := hcheck
  obtain ⟨hess,hcard⟩ := certifiedEssential hunique
  have hnP := protocolReject hbad
  have hnT : target ∉ tableBank L := by
    intro hin
    exact hnP (bankProtocolMono (Finset.singleton_subset_iff.mpr hin) (protocolLeaf target))
  obtain ⟨x,hx,y,hy,_,op,hfresh,hcases⟩ :=
    essentialFrontier (tableBank L) k gs target (hcard.trans hlength) hess hnT hnP hlen ht
  obtain ⟨a,ha,rfl⟩ := memTableBank.mp hx
  obtain ⟨b,hb,rfl⟩ := memTableBank.mp hy
  let v := gateMask a b op
  have hv : gridTable v = if op then gridTable a ∩ gridTable b else gridTable a ∪ gridTable b :=
    gridGate a b op
  rw [← hv] at hfresh hcases
  have hnew : v ∉ L := fun hw => hfresh (memTableBank.mpr ⟨v,hw,rfl⟩)
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp ha
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hb
  let pos := gateSlot L.length i.val j.val op
  let next := dagEntry node (pos+2)
  have hc := hgate i j op
  change gateMask (L.get i) (L.get j) op ∉ L → _ at hc
  simp only [hi,hj] at hc
  obtain ⟨hA,hB,hM,hC⟩ := hc hnew
  rcases hcases with one | two | ⟨hm,rest,hrest,hrt⟩
  · exact protocolReject hA (bankProtocolMono (oneBankSubset L a v) one)
  · exact protocolReject hB (bankProtocolMono (oneBankSubset L b v) two)
  · by_cases small : next < 625
    · exact monoReject (hM small) (bankPreservesMono (twoBankSubset L a b v) hm)
    · obtain ⟨hr,heq⟩ := hC (Nat.le_of_not_gt small)
      apply hchild hr (childId next) rest hrest
      rw [← heq]
      exact dagFoldMono rest (twoBankSubset L a b v) hrt

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot0 : StateCheck true 0 (rootBank 0 0) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot1 : StateCheck true 1 (rootBank 0 1) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot2 : StateCheck true 2 (rootBank 0 2) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot3 : StateCheck true 3 (rootBank 0 3) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot4 : StateCheck true 4 (rootBank 0 4) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot5 : StateCheck true 5 (rootBank 0 5) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot6 : StateCheck true 6 (rootBank 0 6) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot7 : StateCheck true 7 (rootBank 0 7) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot8 : StateCheck true 8 (rootBank 1 0) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot9 : StateCheck true 9 (rootBank 1 1) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot10 : StateCheck true 10 (rootBank 1 2) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot11 : StateCheck true 11 (rootBank 1 3) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot12 : StateCheck true 12 (rootBank 1 4) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot13 : StateCheck true 13 (rootBank 1 5) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot14 : StateCheck true 14 (rootBank 1 6) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot15 : StateCheck true 15 (rootBank 1 7) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot16 : StateCheck true 16 (rootBank 2 0) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot17 : StateCheck true 17 (rootBank 2 1) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot18 : StateCheck true 18 (rootBank 2 2) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot19 : StateCheck true 19 (rootBank 2 3) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot20 : StateCheck true 20 (rootBank 2 4) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot21 : StateCheck true 21 (rootBank 2 5) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot22 : StateCheck true 22 (rootBank 2 6) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot23 : StateCheck true 23 (rootBank 2 7) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot24 : StateCheck true 24 (rootBank 3 0) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot25 : StateCheck true 25 (rootBank 3 1) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot26 : StateCheck true 26 (rootBank 3 2) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot27 : StateCheck true 27 (rootBank 3 3) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot28 : StateCheck true 28 (rootBank 3 4) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot29 : StateCheck true 29 (rootBank 3 5) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot30 : StateCheck true 30 (rootBank 3 6) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot31 : StateCheck true 31 (rootBank 3 7) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot32 : StateCheck true 32 (rootBank 4 0) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot33 : StateCheck true 33 (rootBank 4 1) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot34 : StateCheck true 34 (rootBank 4 2) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot35 : StateCheck true 35 (rootBank 4 3) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot36 : StateCheck true 36 (rootBank 4 4) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot37 : StateCheck true 37 (rootBank 4 5) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot38 : StateCheck true 38 (rootBank 4 6) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot39 : StateCheck true 39 (rootBank 4 7) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot40 : StateCheck true 40 (rootBank 5 0) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot41 : StateCheck true 41 (rootBank 5 1) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot42 : StateCheck true 42 (rootBank 5 2) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot43 : StateCheck true 43 (rootBank 5 3) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot44 : StateCheck true 44 (rootBank 5 4) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot45 : StateCheck true 45 (rootBank 5 5) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot46 : StateCheck true 46 (rootBank 5 6) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot47 : StateCheck true 47 (rootBank 5 7) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot48 : StateCheck true 48 (rootBank 6 0) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot49 : StateCheck true 49 (rootBank 6 1) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot50 : StateCheck true 50 (rootBank 6 2) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot51 : StateCheck true 51 (rootBank 6 3) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot52 : StateCheck true 52 (rootBank 6 4) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot53 : StateCheck true 53 (rootBank 6 5) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot54 : StateCheck true 54 (rootBank 6 6) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot55 : StateCheck true 55 (rootBank 6 7) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot56 : StateCheck true 56 (rootBank 7 0) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot57 : StateCheck true 57 (rootBank 7 1) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot58 : StateCheck true 58 (rootBank 7 2) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot59 : StateCheck true 59 (rootBank 7 3) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot60 : StateCheck true 60 (rootBank 7 4) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot61 : StateCheck true 61 (rootBank 7 5) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot62 : StateCheck true 62 (rootBank 7 6) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagRoot63 : StateCheck true 63 (rootBank 7 7) 6 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagChild0 : StateCheck false 64 (childBank 0) 5 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagChild1 : StateCheck false 65 (childBank 1) 5 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagChild2 : StateCheck false 66 (childBank 2) 5 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagChild3 : StateCheck false 67 (childBank 3) 5 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagChild4 : StateCheck false 68 (childBank 4) 5 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagChild5 : StateCheck false 69 (childBank 5) 5 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagChild6 : StateCheck false 70 (childBank 6) 5 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagChild7 : StateCheck false 71 (childBank 7) 5 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagChild8 : StateCheck false 72 (childBank 8) 5 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagChild9 : StateCheck false 73 (childBank 9) 5 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagChild10 : StateCheck false 74 (childBank 10) 5 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagChild11 : StateCheck false 75 (childBank 11) 5 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagChild12 : StateCheck false 76 (childBank 12) 5 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagChild13 : StateCheck false 77 (childBank 13) 5 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagChild14 : StateCheck false 78 (childBank 14) 5 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagChild15 : StateCheck false 79 (childBank 15) 5 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagChild16 : StateCheck false 80 (childBank 16) 5 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagChild17 : StateCheck false 81 (childBank 17) 5 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagChild18 : StateCheck false 82 (childBank 18) 5 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagChild19 : StateCheck false 83 (childBank 19) 5 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagChild20 : StateCheck false 84 (childBank 20) 5 := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma dagChild21 : StateCheck false 85 (childBank 21) 5 := by decide +kernel

lemma checkedDagRoots : ∀ r c : Fin 8, StateCheck true (8*r.val+c.val) (rootBank r c) 6 := by
  intro r c
  fin_cases r <;> fin_cases c
  · exact dagRoot0
  · exact dagRoot1
  · exact dagRoot2
  · exact dagRoot3
  · exact dagRoot4
  · exact dagRoot5
  · exact dagRoot6
  · exact dagRoot7
  · exact dagRoot8
  · exact dagRoot9
  · exact dagRoot10
  · exact dagRoot11
  · exact dagRoot12
  · exact dagRoot13
  · exact dagRoot14
  · exact dagRoot15
  · exact dagRoot16
  · exact dagRoot17
  · exact dagRoot18
  · exact dagRoot19
  · exact dagRoot20
  · exact dagRoot21
  · exact dagRoot22
  · exact dagRoot23
  · exact dagRoot24
  · exact dagRoot25
  · exact dagRoot26
  · exact dagRoot27
  · exact dagRoot28
  · exact dagRoot29
  · exact dagRoot30
  · exact dagRoot31
  · exact dagRoot32
  · exact dagRoot33
  · exact dagRoot34
  · exact dagRoot35
  · exact dagRoot36
  · exact dagRoot37
  · exact dagRoot38
  · exact dagRoot39
  · exact dagRoot40
  · exact dagRoot41
  · exact dagRoot42
  · exact dagRoot43
  · exact dagRoot44
  · exact dagRoot45
  · exact dagRoot46
  · exact dagRoot47
  · exact dagRoot48
  · exact dagRoot49
  · exact dagRoot50
  · exact dagRoot51
  · exact dagRoot52
  · exact dagRoot53
  · exact dagRoot54
  · exact dagRoot55
  · exact dagRoot56
  · exact dagRoot57
  · exact dagRoot58
  · exact dagRoot59
  · exact dagRoot60
  · exact dagRoot61
  · exact dagRoot62
  · exact dagRoot63

lemma checkedDagChildren : ∀ c : Fin 22, StateCheck false (64+c.val) (childBank c) 5 := by
  intro c
  fin_cases c
  · exact dagChild0
  · exact dagChild1
  · exact dagChild2
  · exact dagChild3
  · exact dagChild4
  · exact dagChild5
  · exact dagChild6
  · exact dagChild7
  · exact dagChild8
  · exact dagChild9
  · exact dagChild10
  · exact dagChild11
  · exact dagChild12
  · exact dagChild13
  · exact dagChild14
  · exact dagChild15
  · exact dagChild16
  · exact dagChild17
  · exact dagChild18
  · exact dagChild19
  · exact dagChild20
  · exact dagChild21

lemma rejectDagChild (c : Fin 22) (gs : List Gate) (h : gs.length ≤ 5)
    (ht : target ∈ gs.foldl step (tableBank (childBank c) : Set Table)) : False := by
  exact nodeReject false (64+c.val) (childBank c) 4 (checkedDagChildren c) (by simp) gs h ht

lemma sixBankImpossible (r c : Fin 8) (gs : List Gate) (h : gs.length ≤ 6)
    (ht : target ∈ gs.foldl step (bankTables r c)) : False := by
  apply nodeReject true (8*r.val+c.val) (rootBank r c) 5 (checkedDagRoots r c)
    (fun _ => rejectDagChild) gs h
  exact dagFoldMono gs (rootContains r c) ht

end PEqualNP.Outside.L_meta_61247

theorem PEqualNP.Outside.L_meta_61247 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 24613953 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  exact PEqualNP.Outside.L_meta_61247.impossibleGivenBankFrontier PEqualNP.Outside.L_meta_61247.sixBankImpossible
