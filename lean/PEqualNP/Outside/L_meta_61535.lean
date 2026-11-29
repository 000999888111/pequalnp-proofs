import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.L_meta_61535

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


lemma tightLeaves {A : Set Table} {gs : List Gate} {t : Table}
    (hlen : gs.length ≤ 7) (ht : t ∈ gs.foldl step A)
    (hLower : ∀ S : Finset Table, (∀ b ∈ S, b ∈ A) →
      (∀ p q : Fin 5 × Fin 5, (∀ b ∈ S, p ∈ b → q ∈ b) → p ∈ t → q ∈ t) →
      8 ≤ S.card) :
    ∃ S : Finset Table, (∀ b ∈ S, b ∈ A) ∧ S.card = 8 ∧
      (∀ p q : Fin 5 × Fin 5, (∀ b ∈ S, p ∈ b → q ∈ b) → p ∈ t → q ∈ t) ∧
      ∀ Q : Finset Table → Table → Prop, (∀ u ∈ S, Q {u} u) →
        (∀ (s r : Finset Table) (a b : Table) (op : Bool),
          Disjoint s r → Q s a → Q r b → Q (s ∪ r) (if op then a ∩ b else a ∪ b)) →
        Q S t := by
  classical
  obtain ⟨S, hSA, hSize, hRebuild⟩ := exists_leaf_finset A gs {t} (by simpa using ht)
  have hS : t ∈ gs.foldl step (S : Set Table) := hRebuild t (Finset.mem_singleton_self t)
  have hTransfer (U : Finset Table) (hu : t ∈ gs.foldl step (U : Set Table)) :
      ∀ p q : Fin 5 × Fin 5, (∀ b ∈ U, p ∈ b → q ∈ b) → p ∈ t → q ∈ t :=
    fun p q hpq => foldl_step_preserves_imp p q gs (A := (U : Set Table)) hpq t hu
  have hEight := hLower S hSA (hTransfer S hS)
  simp only [Finset.card_singleton] at hSize
  have hExact : S.card = 8 := by omega
  have hMin (U : Finset Table) (hU : U ⊆ S) (hu : t ∈ gs.foldl step (U : Set Table)) :
      S.card ≤ U.card := by
    rw [hExact]
    exact hLower U (fun b hb => hSA b (hU hb)) (hTransfer U hu)
  refine ⟨S, hSA, hExact, hTransfer S hS, ?_⟩
  intro Q hleaf hjoin
  exact tightFormula hS (by omega) hMin Q hleaf hjoin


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

lemma protocolLeaves {A : Set Table} {gs : List Gate} {t : Table}
    (hlen : gs.length ≤ 7) (ht : t ∈ gs.foldl step A)
    (hLower : ∀ S : Finset Table, (∀ b ∈ S, b ∈ A) →
      (∀ p q : Fin 5 × Fin 5, (∀ b ∈ S, p ∈ b → q ∈ b) → p ∈ t → q ∈ t) →
      8 ≤ S.card) :
    ∃ S : Finset Table, (∀ b ∈ S, b ∈ A) ∧ S.card = 8 ∧
      (∀ p q : Fin 5 × Fin 5, (∀ b ∈ S, p ∈ b → q ∈ b) → p ∈ t → q ∈ t) ∧
      protocol S t := by
  obtain ⟨S, hSA, hc, hm, hf⟩ := tightLeaves hlen ht hLower
  exact ⟨S, hSA, hc, hm, hf protocol (fun b _ => protocolLeaf b) protocolJoin⟩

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
          simp only [List.length_cons] at h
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
  {p | Nat.testBit 25901219 (5 * p.1.val + p.2.val) = true}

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


def free : Set Table := {t | RowSet t ∨ ColSet t}

def preserves (S : Finset Table) (t : Table) : Prop :=
  ∀ p q : Fin 5 × Fin 5, (∀ b ∈ S, p ∈ b → q ∈ b) → p ∈ t → q ∈ t

lemma rowsFive : ∀ i j : Fin 5, i ≠ j →
    ∃ k : Fin 5, (i,k) ∈ target ∧ (j,k) ∉ target := by
  unfold target
  decide

lemma colsFive : ∀ i j : Fin 5, i ≠ j →
    ∃ k : Fin 5, (k,i) ∈ target ∧ (k,j) ∉ target := by
  unfold target
  decide

lemma axisApart (S : Finset Table) (keep : Table → Prop) [DecidablePred keep]
    (point : Fin 5 → Fin 5 → Fin 5 × Fin 5)
    (hkeep : ∀ t ∈ S, keep t → ∀ i j k, point i j ∈ t ↔ point i k ∈ t)
    (hdrop : ∀ t ∈ S, ¬ keep t → ∀ i j k, point i k ∈ t ↔ point j k ∈ t)
    (hapart : ∀ i j, i ≠ j → ∃ k, point i k ∈ target ∧ point j k ∉ target)
    (hmono : preserves S target) (i j : Fin 5) (hne : i ≠ j) :
    ∃ t ∈ S.filter keep, point i 0 ∈ t ∧ point j 0 ∉ t := by
  classical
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


lemma rowInputsApart (S : Finset Table) (hS : ∀ t ∈ S, t ∈ free)
    (hm : preserves S target) (i j : Fin 5) (hij : i ≠ j) :
    ∃ t ∈ S, RowSet t ∧ (i,0) ∈ t ∧ (j,0) ∉ t := by
  classical
  obtain ⟨t, ht, hi, hj⟩ :=
    axisApart S RowSet Prod.mk (fun _ _ hr i j k => rowConst hr i j k)
      (fun t h hn i j k => colConst ((hS t h : RowSet t ∨ ColSet t).resolve_left hn) i j k)
      rowsFive hm i j hij
  exact ⟨t, (Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2, hi, hj⟩

lemma colInputsApart (S : Finset Table) (hS : ∀ t ∈ S, t ∈ free)
    (hm : preserves S target) (i j : Fin 5) (hij : i ≠ j) :
    ∃ t ∈ S, ¬ RowSet t ∧ (0,i) ∈ t ∧ (0,j) ∉ t := by
  classical
  obtain ⟨t, ht, hi, hj⟩ :=
    axisApart S (fun t => ¬ RowSet t) (fun i k => (k,i))
      (fun t h hn i j k => colConst ((hS t h : RowSet t ∨ ColSet t).resolve_left hn) j k i)
      (fun _ _ hn i j k => rowConst (Classical.byContradiction hn) k i j)
      colsFive hm i j hij
  exact ⟨t, (Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2, hi, hj⟩

lemma axisCardFour (S : Finset Table) (keep : Table → Prop) [DecidablePred keep]
    (sig : Fin 5 → Table → Prop)
    (hapart : ∀ i j : Fin 5, i ≠ j → ∃ t ∈ S, keep t ∧ sig i t ∧ ¬ sig j t) :
    4 ≤ (S.filter keep).card := by
  classical
  apply fourInputs _ (fun i t => sig i.castSucc t)
  intro i j hij
  have hdiff : i.castSucc ≠ j.castSucc := fun h => hij (Fin.ext (congrArg (fun u : Fin 5 => u.val) h))
  obtain ⟨t, ht, hk, hi, hj⟩ := hapart i.castSucc j.castSucc hdiff
  exact ⟨t, Finset.mem_filter.mpr ⟨ht, hk⟩, hi, hj⟩

lemma eightInputs (S : Finset Table) (hS : ∀ t ∈ S, t ∈ free)
    (hm : preserves S target) : 8 ≤ S.card := by
  classical
  have hRow := axisCardFour S RowSet (fun i t => (i,0) ∈ t) (rowInputsApart S hS hm)
  have hCol := axisCardFour S (fun t => ¬ RowSet t) (fun i t => (0,i) ∈ t) (colInputsApart S hS hm)
  have hSum := Finset.card_filter_add_card_filter_not (s := S) RowSet
  omega

lemma targetProtocol {gs : List Gate} (hlen : gs.length ≤ 7)
    (ht : target ∈ gs.foldl step free) :
    ∃ S : Finset Table, (∀ b ∈ S, b ∈ free) ∧ S.card = 8 ∧
      preserves S target ∧ protocol S target := by
  exact protocolLeaves hlen ht eightInputs


noncomputable def rowGenerators (S : Finset Table) : Finset Table := by
  classical
  exact S.filter RowSet

noncomputable def colGenerators (S : Finset Table) : Finset Table := by
  classical
  exact S.filter (fun t => ¬ RowSet t)

lemma memRowGenerators {S : Finset Table} {u : Table} :
    u ∈ rowGenerators S ↔ u ∈ S ∧ RowSet u := by
  classical
  exact Finset.mem_filter

lemma fourEach (S : Finset Table) (hS : ∀ t ∈ S, t ∈ free)
    (hm : preserves S target) (hc : S.card = 8) :
    (rowGenerators S).card = 4 ∧ (colGenerators S).card = 4 := by
  classical
  change (S.filter RowSet).card = 4 ∧ (S.filter (fun t => ¬ RowSet t)).card = 4
  have hRow := axisCardFour S RowSet (fun i t => (i,0) ∈ t) (rowInputsApart S hS hm)
  have hCol := axisCardFour S (fun t => ¬ RowSet t) (fun i t => (0,i) ∈ t) (colInputsApart S hS hm)
  have hSum := Finset.card_filter_add_card_filter_not (s := S) RowSet
  omega

def forcedBit (bits : Fin 5 → Fin 4 → Bool) (r s : Fin 5) (i : Fin 4) : Prop :=
  ∀ k, bits r k = true → bits s k = false → k = i

def posWitness (bits : Fin 5 → Fin 4 → Bool) (p : Fin 5 × Fin 5) (i : Fin 4) : Prop :=
  ∃ r, (r,p.2) ∉ target ∧ forcedBit bits p.1 r i

def negWitness (bits : Fin 5 → Fin 4 → Bool) (q : Fin 5 × Fin 5) (i : Fin 4) : Prop :=
  ∃ r, (r,q.2) ∈ target ∧ forcedBit bits r q.1 i

def rowClash (bits : Fin 5 → Fin 4 → Bool) : Prop :=
  ∃ i j : Fin 4, i ≠ j ∧ ∃ p q : Fin 5 × Fin 5, p ∈ target ∧ q ∉ target ∧
    posWitness bits p i ∧ posWitness bits p j ∧ negWitness bits q i ∧ negWitness bits q j

lemma impossibleOfRowClash
    (hClash : ∀ bits : Fin 5 → Fin 4 → Bool,
      (∀ r s : Fin 5, r ≠ s → ∃ k : Fin 4, bits r k = true ∧ bits s k = false) →
      rowClash bits)
    (gs : List Gate) (hLen : gs.length ≤ 7) (ht : target ∈ gs.foldl step free) : False := by
  classical
  obtain ⟨S, hS, hc, hm, X, Y, hLeaf, hPart⟩ := targetProtocol hLen ht
  have hRow := (fourEach S hS hm hc).1
  let es : Fin 4 ≃ ↥(rowGenerators S) :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hRow)).symm
  let f (k : Fin 4) : Table := (es k).1
  have hfMem (k : Fin 4) : f k ∈ S := (memRowGenerators.mp (es k).2).1
  have hfInj : Function.Injective f := fun _ _ h => es.injective (Subtype.ext h)
  have hfOnto (u : Table) (hu : u ∈ S) (hr : RowSet u) : ∃ k, f k = u := by
    let x : ↥(rowGenerators S) := ⟨u, memRowGenerators.mpr ⟨hu,hr⟩⟩
    refine ⟨es.symm x, ?_⟩
    simp [f, x]
  let bits (r : Fin 5) (k : Fin 4) := decide ((r,0) ∈ f k)
  have bitOn (r : Fin 5) (k : Fin 4) : bits r k = true ↔ (r,0) ∈ f k := by simp [bits]
  have bitOff (r : Fin 5) (k : Fin 4) : bits r k = false ↔ (r,0) ∉ f k := by simp [bits]
  have hAntichain (r s : Fin 5) (hrs : r ≠ s) :
      ∃ k : Fin 4, bits r k = true ∧ bits s k = false := by
    obtain ⟨u, hu, hr, hi, hj⟩ := rowInputsApart S hS hm r s hrs
    obtain ⟨k, hk⟩ := hfOnto u hu hr
    exact ⟨k, (bitOn _ _).mpr (hk ▸ hi), (bitOff _ _).mpr (hk ▸ hj)⟩
  have forcedCell (r s c : Fin 5) (i : Fin 4) (hpos : (r,c) ∈ target)
      (hneg : (s,c) ∉ target) (hforce : forcedBit bits r s i) :
      (r,c) ∈ X (f i) ∧ (s,c) ∈ Y (f i) := by
    obtain ⟨u, ⟨hu, hx, hy⟩, _⟩ := hPart (r,c) hpos (s,c) hneg
    have hpu : (r,c) ∈ u := (hLeaf u hu).1 hx
    have hnu : (s,c) ∉ u := (hLeaf u hu).2 hy
    have hru : RowSet u := by
      rcases (hS u hu : RowSet u ∨ ColSet u) with hh | hh
      · exact hh
      · exact False.elim (hnu ((colConst hh r s c).mp hpu))
    obtain ⟨k, hk⟩ := hfOnto u hu hru
    have hr : bits r k = true := by
      apply (bitOn r k).mpr
      rw [hk]
      exact (rowConst hru r c 0).mp hpu
    have hs : bits s k = false := by
      apply (bitOff s k).mpr
      rw [hk]
      exact fun h => hnu ((rowConst hru s 0 c).mp h)
    have hk' : k = i := hforce k hr hs
    rw [← hk', hk]
    exact ⟨hx,hy⟩
  obtain ⟨i, j, hij, p, q, hp, hq, hpi, hpj, hqi, hqj⟩ := hClash bits hAntichain
  have pos (k : Fin 4) (h : posWitness bits p k) : p ∈ X (f k) := by
    obtain ⟨r, hr, hw⟩ := h
    exact (forcedCell p.1 r p.2 k hp hr hw).1
  have neg (k : Fin 4) (h : negWitness bits q k) : q ∈ Y (f k) := by
    obtain ⟨r, hr, hw⟩ := h
    exact (forcedCell r q.1 q.2 k hr hq hw).2
  obtain ⟨u, _, hUnique⟩ := hPart p hp q hq
  have hi : f i = u := hUnique (f i) ⟨hfMem i, pos i hpi, neg i hqi⟩
  have hj : f j = u := hUnique (f j) ⟨hfMem j, pos j hpj, neg j hqj⟩
  exact hij (hfInj (hi.trans hj.symm))

abbrev RowCode := Fin 16

def diffCode (a b : RowCode) : Nat := a.val &&& (15 ^^^ b.val)

abbrev ApartCode (a b : RowCode) : Prop := diffCode a b ≠ 0 ∧ diffCode b a ≠ 0

def packBits (b c d e : Bool) : RowCode :=
  ⟨b.toNat + 2*c.toNat + 4*d.toNat + 8*e.toNat, by
    cases b <;> cases c <;> cases d <;> cases e <;> decide⟩

def encodeRow (f : Fin 4 → Bool) : RowCode := packBits (f 0) (f 1) (f 2) (f 3)

lemma readPacked : ∀ (b c d e : Bool) (i : Fin 4),
    (packBits b c d e).val.testBit i.val = ![b,c,d,e] i := by decide

lemma bitAt (f : Fin 4 → Bool) (i : Fin 4) : (encodeRow f).val.testBit i.val = f i := by
  have hh := readPacked (f 0) (f 1) (f 2) (f 3) i
  have he : ![f 0, f 1, f 2, f 3] i = f i := by fin_cases i <;> rfl
  exact hh.trans he

lemma diffNonzero : ∀ (a b : RowCode) (k : Fin 4), a.val.testBit k.val = true →
    b.val.testBit k.val = false → diffCode a b ≠ 0 := by decide

lemma onlyBit : ∀ (a b : RowCode) (i k : Fin 4), diffCode a b = 2^i.val →
    a.val.testBit k.val = true → b.val.testBit k.val = false → k = i := by decide

def generatorMask (f : Fin 5 → RowCode) (k : Fin 4) : Nat :=
  ((f 0).val.testBit k.val).toNat + 2*((f 1).val.testBit k.val).toNat +
  4*((f 2).val.testBit k.val).toNat + 8*((f 3).val.testBit k.val).toNat +
  16*((f 4).val.testBit k.val).toNat

def generatorKey (f : Fin 5 → RowCode) : Nat :=
  2^(generatorMask f 0) + 2^(generatorMask f 1) + 2^(generatorMask f 2) + 2^(generatorMask f 3)

def clashCertificates : List (Nat × Nat) :=
  [(1582080, 311801), (1589760, 311800), (2365440, 371801),
    (2376192, 280150), (4331520, 371800), (4334592, 356025),
    (17309760, 232951), (17317920, 232950), (18876480, 213976),
    (18890760, 349758), (20973600, 213975), (20979720, 346663),
    (33820800, 352951), (33832992, 274525), (34604160, 273976),
    (34619400, 365507), (37749792, 274525), (37752840, 255267),
    (67244160, 352950), (67248192, 356025), (68158080, 273975),
    (68165640, 362412), (69206592, 280150), (69210120, 236417),
    (268567680, 352950), (268568640, 371800), (268698240, 273975),
    (268699680, 213975), (268960320, 311800), (268960800, 232950)]

def findWitness (code : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (a,b) :: rest => if a = code then b else findWitness code rest

def digitFive (v : Nat) : Fin 5 := ⟨v % 5, Nat.mod_lt _ (by decide)⟩

def bitSlot (v : Nat) : Fin 4 := if v = 1 then 0 else if v = 2 then 1 else if v = 4 then 2 else 3

abbrev ClashData := Fin 4 × Fin 4 × (Fin 5 × Fin 5) × (Fin 5 × Fin 5) × Fin 5 × Fin 5 × Fin 5 × Fin 5

def selectedWitness (f : Fin 5 → RowCode) : ClashData :=
  let v := findWitness (generatorKey f) clashCertificates
  let p := (digitFive v, digitFive (v/5))
  let q := (digitFive (v/25), digitFive (v/125))
  let a := digitFive (v/625)
  let b := digitFive (v/3125)
  let c := digitFive (v/15625)
  let d := digitFive (v/78125)
  (bitSlot (diffCode (f p.1) (f a)), bitSlot (diffCode (f p.1) (f b)), p, q, a, b, c, d)

def cellValue (p : Fin 5 × Fin 5) : Bool := Nat.testBit 25901219 (5*p.1.val + p.2.val)

abbrev ValidWitness (f : Fin 5 → RowCode) (w : ClashData) : Prop :=
  let (i,j,p,q,a,b,c,d) := w
  i ≠ j ∧ cellValue p = true ∧ cellValue q = false ∧
    cellValue (a,p.2) = false ∧ cellValue (b,p.2) = false ∧
    cellValue (c,q.2) = true ∧ cellValue (d,q.2) = true ∧
    diffCode (f p.1) (f a) = 2^i.val ∧ diffCode (f p.1) (f b) = 2^j.val ∧
    diffCode (f c) (f q.1) = 2^i.val ∧ diffCode (f d) (f q.1) = 2^j.val

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma finiteRows :
    ∀ a b : RowCode, ApartCode a b →
    ∀ c : RowCode, ApartCode a c ∧ ApartCode b c →
    ∀ d : RowCode, ApartCode a d ∧ ApartCode b d ∧ ApartCode c d →
    ∀ e : RowCode, ApartCode a e ∧ ApartCode b e ∧ ApartCode c e ∧ ApartCode d e →
    ValidWitness ![a,b,c,d,e] (selectedWitness ![a,b,c,d,e]) := by
  intro a
  fin_cases a <;> decide

lemma cellNegative {p : Fin 5 × Fin 5} (h : cellValue p = false) : p ∉ target := by
  intro hpos
  have h' : cellValue p = true := hpos
  simp [h] at h'

lemma finiteRowClash (bits : Fin 5 → Fin 4 → Bool)
    (hsep : ∀ i j : Fin 5, i ≠ j → ∃ k : Fin 4, bits i k = true ∧ bits j k = false) :
    rowClash bits := by
  let f (r : Fin 5) := encodeRow (bits r)
  have hd (r s : Fin 5) (hn : r ≠ s) : diffCode (f r) (f s) ≠ 0 := by
    obtain ⟨k, hp, hq⟩ := hsep r s hn
    exact diffNonzero _ _ k ((bitAt (bits r) k).trans hp) ((bitAt (bits s) k).trans hq)
  have ha (r s : Fin 5) (hn : r ≠ s) : ApartCode (f r) (f s) :=
    ⟨hd r s hn, hd s r (Ne.symm hn)⟩
  have result := finiteRows (f 0) (f 1) (ha _ _ (by decide))
    (f 2) ⟨ha _ _ (by decide), ha _ _ (by decide)⟩
    (f 3) ⟨ha _ _ (by decide), ha _ _ (by decide), ha _ _ (by decide)⟩
    (f 4) ⟨ha _ _ (by decide), ha _ _ (by decide), ha _ _ (by decide), ha _ _ (by decide)⟩
  have he : ![f 0, f 1, f 2, f 3, f 4] = f := by funext r; fin_cases r <;> rfl
  rw [he] at result
  have force (r s : Fin 5) (i : Fin 4) (hs : diffCode (f r) (f s) = 2^i.val) :
      forcedBit bits r s i := by
    intro k hk hl
    exact onlyBit _ _ _ _ hs ((bitAt (bits r) k).trans hk) ((bitAt (bits s) k).trans hl)
  generalize hh : selectedWitness f = w at result
  rcases w with ⟨i,j,p,q,a,b,c,d⟩
  rcases result with ⟨hne, hp, hq, ha, hb, hc, hd, hua, hub, huc, hud⟩
  exact ⟨i,j,hne,p,q,hp,cellNegative hq,⟨a,cellNegative ha,force _ _ _ hua⟩,
    ⟨b,cellNegative hb,force _ _ _ hub⟩,⟨c,hc,force _ _ _ huc⟩,⟨d,hd,force _ _ _ hud⟩⟩

end PEqualNP.Outside.L_meta_61535

theorem PEqualNP.Outside.L_meta_61535 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 7 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 25901219 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  rintro ⟨gs, hlen, ht⟩
  exact PEqualNP.Outside.L_meta_61535.impossibleOfRowClash PEqualNP.Outside.L_meta_61535.finiteRowClash gs hlen ht
