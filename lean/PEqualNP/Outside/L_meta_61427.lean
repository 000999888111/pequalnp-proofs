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

namespace PEqualNP.Outside.L_meta_61427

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

namespace GeneratorBound

abbrev Cube := Bool × Bool × Bool

abbrev Below (a b : Cube) : Prop :=
  (a.1 = true → b.1 = true) ∧
  (a.2.1 = true → b.2.1 = true) ∧ (a.2.2 = true → b.2.2 = true)

def properPairs {α : Type*} [Fintype α] [DecidableEq α]
    (r : α → α → Prop) [DecidableRel r] : Finset (α × α) :=
  Finset.univ.filter (fun p : α × α => p.1 ≠ p.2 ∧ r p.1 p.2)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem cubeFive :
    ∀ s ∈ (Finset.univ : Finset Cube).powersetCard 5,
      4 ≤ ((s ×ˢ s).filter (fun p : Cube × Cube => p.1 ≠ p.2 ∧ Below p.1 p.2)).card := by
  decide +kernel

theorem fourRelations (r : Fin 5 → Fin 5 → Prop) [DecidableRel r] (f : Fin 5 → Cube)
    (hf : Function.Injective f) (hmap : ∀ i j, Below (f i) (f j) → r i j) :
    4 ≤ (properPairs r).card := by
  let s := Finset.univ.image f
  have hs : s.card = 5 := by
    rw [show s = Finset.univ.image f from rfl, Finset.card_image_of_injective _ hf]
    decide
  have hm : s ∈ (Finset.univ : Finset Cube).powersetCard 5 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩
  let liftPair := fun p : Fin 5 × Fin 5 => (f p.1, f p.2)
  have hsub : (s ×ˢ s).filter (fun p : Cube × Cube => p.1 ≠ p.2 ∧ Below p.1 p.2) ⊆
      (properPairs r).image liftPair := by
    rintro ⟨a,b⟩ hp
    obtain ⟨hab, hne, hle⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨(i,j), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun h => hne (congrArg f h), hmap i j hle⟩, rfl⟩
  exact (cubeFive s hm).trans ((Finset.card_le_card hsub).trans Finset.card_image_le)

private theorem coverThree {α : Type*} (d : α) (l : List α) (h : l.length ≤ 3) :
    ∃ x y z : α, ∀ t ∈ l, t = x ∨ t = y ∨ t = z := by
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

theorem fourGenerators {α : Type*} (d : α) (S : Finset α) (bit : Fin 5 → α → Prop)
    (r : Fin 5 → Fin 5 → Prop) [DecidableRel r]
    (antisymm : ∀ i j, r i j → r j i → i = j)
    (few : (properPairs r).card ≤ 3)
    (preserves : ∀ i j, (∀ t ∈ S, bit i t → bit j t) → r i j) :
    4 ≤ S.card := by
  classical
  by_contra h
  have hlen : S.toList.length ≤ 3 := by simpa using (show S.card ≤ 3 by omega)
  obtain ⟨x, y, z, covers⟩ := coverThree d S.toList hlen
  let f (i : Fin 5) : Cube := (decide (bit i x), decide (bit i y), decide (bit i z))
  have hmap : ∀ i j, Below (f i) (f j) → r i j := by
    intro i j hle
    apply preserves
    intro t ht
    rcases covers t (by simpa using ht) with eq | eq | eq
    · subst t
      simpa [f] using hle.1
    · subst t
      simpa [f] using hle.2.1
    · subst t
      simpa [f] using hle.2.2
  have hf : Function.Injective f := by
    intro i j eq
    apply antisymm
    · apply hmap
      rw [eq]
      exact ⟨id, id, id⟩
    · apply hmap
      rw [eq]
      exact ⟨id, id, id⟩
  have h4 := fourRelations r f hf hmap
  omega

abbrev Table := Set (Fin 5 × Fin 5)

theorem axisCardFour (S : Finset Table) (keep : Table → Prop) [DecidablePred keep]
    (point : Fin 5 → Fin 5 → Fin 5 × Fin 5) (target : Table)
    (r : Fin 5 → Fin 5 → Prop) [DecidableRel r]
    (hkeep : ∀ t ∈ S, keep t → ∀ i j k, point i j ∈ t ↔ point i k ∈ t)
    (hdrop : ∀ t ∈ S, ¬ keep t → ∀ i j k, point i k ∈ t ↔ point j k ∈ t)
    (hmono : ∀ p q : Fin 5 × Fin 5, (∀ b ∈ S, p ∈ b → q ∈ b) → p ∈ target → q ∈ target)
    (reflects : ∀ i j, (∀ k, point i k ∈ target → point j k ∈ target) → r i j)
    (antisymm : ∀ i j, r i j → r j i → i = j)
    (few : (properPairs r).card ≤ 3) :
    4 ≤ (S.filter keep).card := by
  apply fourGenerators (∅ : Table) (S.filter keep) (fun i t => point i 0 ∈ t) r antisymm few
  intro i j hij
  apply reflects
  intro k h
  refine hmono _ _ ?_ h
  intro b hb hmem
  by_cases hkb : keep b
  · exact (hkeep b hb hkb j 0 k).mp
      (hij b (Finset.mem_filter.mpr ⟨hb, hkb⟩) ((hkeep b hb hkb i k 0).mp hmem))
  · exact (hdrop b hb hkb i j k).mp hmem

end GeneratorBound

namespace GeneratorBound

def rowInclusion (m : Fin 5 → Fin 5 → Bool) (i j : Fin 5) : Prop :=
  ∀ k, m i k = true → m j k = true

instance (m : Fin 5 → Fin 5 → Bool) : DecidableRel (rowInclusion m) :=
  fun _ _ => by unfold rowInclusion; infer_instance

abbrev RowStrip (t : Table) : Prop := ∃ a : Set (Fin 5), t = {p | p.1 ∈ a}
abbrev ColStrip (t : Table) : Prop := ∃ a : Set (Fin 5), t = {p | p.2 ∈ a}

noncomputable def rowBank (S : Finset Table) : Finset Table := by
  classical
  exact S.filter RowStrip

noncomputable def colBank (S : Finset Table) : Finset Table := by
  classical
  exact S.filter (fun t => ¬ RowStrip t)

private theorem row_fixed {t : Table} (ht : RowStrip t) (i j k : Fin 5) :
    (i,j) ∈ t ↔ (i,k) ∈ t := by
  obtain ⟨_, rfl⟩ := ht
  rfl

private theorem col_fixed {t : Table} (ht : ColStrip t) (i j k : Fin 5) :
    (i,k) ∈ t ↔ (j,k) ∈ t := by
  obtain ⟨_, rfl⟩ := ht
  rfl

theorem fourOnBothAxes (S : Finset Table) (m : Fin 5 → Fin 5 → Bool)
    (hfree : ∀ t ∈ S, RowStrip t ∨ ColStrip t)
    (hmono : ∀ p q : Fin 5 × Fin 5, (∀ b ∈ S, p ∈ b → q ∈ b) →
      m p.1 p.2 = true → m q.1 q.2 = true)
    (rows_distinct : ∀ i j, rowInclusion m i j → rowInclusion m j i → i = j)
    (rows_few : (properPairs (rowInclusion m)).card ≤ 3)
    (cols_distinct : ∀ i j,
      rowInclusion (fun x y => m y x) i j → rowInclusion (fun x y => m y x) j i → i = j)
    (cols_few : (properPairs (rowInclusion (fun x y => m y x))).card ≤ 3) :
    4 ≤ (rowBank S).card ∧ 4 ≤ (colBank S).card := by
  classical
  let target : Table := {p | m p.1 p.2 = true}
  constructor
  · apply axisCardFour S RowStrip Prod.mk target (rowInclusion m)
    · exact fun _ _ ht => row_fixed ht
    · exact fun t ht hn => col_fixed ((hfree t ht).resolve_left hn)
    · exact hmono
    · exact fun _ _ h => h
    · exact rows_distinct
    · exact rows_few
  · apply axisCardFour S (fun t => ¬ RowStrip t) (fun i k => (k,i)) target
        (rowInclusion (fun x y => m y x))
    · exact fun t ht hn i j k => col_fixed ((hfree t ht).resolve_left hn) j k i
    · exact fun _ _ hn i j k => row_fixed (Classical.byContradiction hn) k i j
    · exact hmono
    · exact fun _ _ h => h
    · exact cols_distinct
    · exact cols_few

end GeneratorBound

abbrev RowSet := GeneratorBound.RowStrip
abbrev ColSet := GeneratorBound.ColStrip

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

noncomputable abbrev rowGenerators := GeneratorBound.rowBank
noncomputable abbrev colGenerators := GeneratorBound.colBank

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

abbrev Matrix := Fin 5 → Fin 5 → Bool
abbrev matrixTable (m : Matrix) : Table := {p | m p.1 p.2 = true}

structure SparseInclusions (m : Matrix) : Prop where
  rows_distinct : ∀ i j, GeneratorBound.rowInclusion m i j → GeneratorBound.rowInclusion m j i → i = j
  rows_few : (GeneratorBound.properPairs (GeneratorBound.rowInclusion m)).card ≤ 3
  cols_distinct : ∀ i j, GeneratorBound.rowInclusion (fun a b => m b a) i j →
    GeneratorBound.rowInclusion (fun a b => m b a) j i → i = j
  cols_few : (GeneratorBound.properPairs (GeneratorBound.rowInclusion (fun a b => m b a))).card ≤ 3

lemma axisBoundsFor (m : Matrix) (data : SparseInclusions m) (S : Finset Table)
    (hS : ∀ t ∈ S, t ∈ free) (hm : preserves S (matrixTable m)) :
    4 ≤ (rowGenerators S).card ∧ 4 ≤ (colGenerators S).card :=
  GeneratorBound.fourOnBothAxes S m hS hm data.rows_distinct data.rows_few
    data.cols_distinct data.cols_few

lemma eightInputsFor (m : Matrix) (data : SparseInclusions m) (S : Finset Table)
    (hS : ∀ t ∈ S, t ∈ free) (hm : preserves S (matrixTable m)) : 8 ≤ S.card := by
  classical
  obtain ⟨hr, hc⟩ := axisBoundsFor m data S hS hm
  have hsum := bankCount S
  omega

lemma fourEachFor (m : Matrix) (data : SparseInclusions m) (S : Finset Table)
    (hS : ∀ t ∈ S, t ∈ free) (hm : preserves S (matrixTable m)) (hc : S.card = 8) :
    (rowGenerators S).card = 4 ∧ (colGenerators S).card = 4 := by
  classical
  obtain ⟨hr, hl⟩ := axisBoundsFor m data S hS hm
  have hsum := bankCount S
  omega

lemma targetProtocolFor (m : Matrix) (data : SparseInclusions m) {gs : List Gate}
    (hlen : gs.length ≤ 7) (ht : matrixTable m ∈ gs.foldl step free) :
    ∃ S : Finset Table, (∀ b ∈ S, b ∈ free) ∧ S.card = 8 ∧
      preserves S (matrixTable m) ∧ protocol S (matrixTable m) :=
  protocolLeaves hlen ht (eightInputsFor m data)

def targetMatrix (r c : Fin 5) : Bool := Nat.testBit 29791297 (5*r.val + c.val)
abbrev target : Table := matrixTable targetMatrix

private theorem targetData : SparseInclusions targetMatrix := by
  constructor <;> decide +kernel

lemma targetProtocol {gs : List Gate} (hlen : gs.length ≤ 7) (ht : target ∈ gs.foldl step free) :
    ∃ S : Finset Table, (∀ b ∈ S, b ∈ free) ∧ S.card = 8 ∧
      preserves S target ∧ protocol S target :=
  targetProtocolFor targetMatrix targetData hlen ht

lemma fourEach (S : Finset Table) (hS : ∀ t ∈ S, t ∈ free)
    (hm : preserves S target) (hc : S.card = 8) :
    (rowGenerators S).card = 4 ∧ (colGenerators S).card = 4 :=
  fourEachFor targetMatrix targetData S hS hm hc

def forcedBit (bits : Fin 5 → Fin 4 → Bool) (r s : Fin 5) (i : Fin 4) : Prop :=
  ∀ k, bits r k = true → bits s k = false → k = i

def posWitnessFor (tgt : Table) (point : Fin 5 → Fin 5 → Fin 5 × Fin 5)
    (bits : Fin 5 → Fin 4 → Bool) (a b : Fin 5) (i : Fin 4) : Prop :=
  ∃ r, point r b ∉ tgt ∧ forcedBit bits a r i

def negWitnessFor (tgt : Table) (point : Fin 5 → Fin 5 → Fin 5 × Fin 5)
    (bits : Fin 5 → Fin 4 → Bool) (a b : Fin 5) (i : Fin 4) : Prop :=
  ∃ r, point r b ∈ tgt ∧ forcedBit bits r a i

abbrev posWitness (bits : Fin 5 → Fin 4 → Bool) (p : Fin 5 × Fin 5) :=
  posWitnessFor target Prod.mk bits p.1 p.2

abbrev negWitness (bits : Fin 5 → Fin 4 → Bool) (q : Fin 5 × Fin 5) :=
  negWitnessFor target Prod.mk bits q.1 q.2

abbrev colPosWitness (bits : Fin 5 → Fin 4 → Bool) (p : Fin 5 × Fin 5) :=
  posWitnessFor target (fun i k => (k,i)) bits p.2 p.1

abbrev colNegWitness (bits : Fin 5 → Fin 4 → Bool) (q : Fin 5 × Fin 5) :=
  negWitnessFor target (fun i k => (k,i)) bits q.2 q.1

def rowClash (bits : Fin 5 → Fin 4 → Bool) : Prop :=
  ∃ i j : Fin 4, i ≠ j ∧ ∃ p q : Fin 5 × Fin 5, p ∈ target ∧ q ∉ target ∧
    posWitness bits p i ∧ posWitness bits p j ∧ negWitness bits q i ∧ negWitness bits q j

def colClash (bits : Fin 5 → Fin 4 → Bool) : Prop :=
  ∃ i j : Fin 4, i ≠ j ∧ ∃ p q : Fin 5 × Fin 5, p ∈ target ∧ q ∉ target ∧
    colPosWitness bits p i ∧ colPosWitness bits p j ∧ colNegWitness bits q i ∧ colNegWitness bits q j

def mixedClash (rb cb : Fin 5 → Fin 4 → Bool) : Prop :=
  ∃ i j : Fin 4, ∃ p q : Fin 5 × Fin 5, p ∈ target ∧ q ∉ target ∧
    posWitness rb p i ∧ colPosWitness cb p j ∧ negWitness rb q i ∧ colNegWitness cb q j

lemma protocolAxis (S U : Finset Table) (hcard : U.card = 4)
    (point : Fin 5 → Fin 5 → Fin 5 × Fin 5) (X Y : Table → Table)
    (hsame : ∀ u ∈ U, ∀ r c d, point r c ∈ u ↔ point r d ∈ u)
    (hother : ∀ u ∈ S, u ∉ U → ∀ r s c, point r c ∈ u ↔ point s c ∈ u)
    (hleaf : ∀ b ∈ S, X b ⊆ b ∧ Y b ⊆ bᶜ)
    (hpart : ∀ p ∈ target, ∀ q ∉ target, ∃! b : Table, b ∈ S ∧ p ∈ X b ∧ q ∈ Y b) :
    ∃ (f : Fin 4 → Table) (bits : Fin 5 → Fin 4 → Bool),
      Function.Injective f ∧ (∀ k, f k ∈ U) ∧
      ∀ r s c, point r c ∈ target → point s c ∉ target →
        ∃ k : Fin 4, bits r k = true ∧ bits s k = false ∧
          point r c ∈ X (f k) ∧ point s c ∈ Y (f k) := by
  classical
  let es : Fin 4 ≃ ↥U :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hcard)).symm
  let f (k : Fin 4) : Table := (es k).1
  let bits (r : Fin 5) (k : Fin 4) := decide (point r 0 ∈ f k)
  refine ⟨f, bits, fun _ _ h => es.injective (Subtype.ext h), fun k => (es k).2, ?_⟩
  intro r s c hr hs
  obtain ⟨u, ⟨hu, hx, hy⟩, _⟩ := hpart (point r c) hr (point s c) hs
  have hp : point r c ∈ u := (hleaf u hu).1 hx
  have hn : point s c ∉ u := (hleaf u hu).2 hy
  have hU : u ∈ U := by
    by_contra hnU
    exact hn ((hother u hu hnU r s c).mp hp)
  let k : Fin 4 := es.symm ⟨u, hU⟩
  have hk : f k = u := by simp [f, k]
  have hpos : point r 0 ∈ u := (hsame u hU r c 0).mp hp
  have hneg : point s 0 ∉ u := fun h => hn ((hsame u hU s 0 c).mp h)
  refine ⟨k, ?_, ?_, ?_, ?_⟩
  · simpa [bits, hk] using hpos
  · simpa [bits, hk] using hneg
  · rwa [hk]
  · rwa [hk]

lemma forcedAxisCell (point : Fin 5 → Fin 5 → Fin 5 × Fin 5) (X Y : Table → Table)
    (f : Fin 4 → Table) (bits : Fin 5 → Fin 4 → Bool)
    (hcell : ∀ r s c, point r c ∈ target → point s c ∉ target →
      ∃ k : Fin 4, bits r k = true ∧ bits s k = false ∧
        point r c ∈ X (f k) ∧ point s c ∈ Y (f k))
    (r s c : Fin 5) (i : Fin 4) (hp : point r c ∈ target) (hn : point s c ∉ target)
    (hforce : forcedBit bits r s i) :
    point r c ∈ X (f i) ∧ point s c ∈ Y (f i) := by
  obtain ⟨k, hk, hl, hxy⟩ := hcell r s c hp hn
  exact hforce k hk hl ▸ hxy

lemma impossibleOfClash
    (hClash : ∀ rb cb : Fin 5 → Fin 4 → Bool,
      (∀ r s : Fin 5, (∃ c : Fin 5, (r,c) ∈ target ∧ (s,c) ∉ target) →
        ∃ k : Fin 4, rb r k = true ∧ rb s k = false) →
      (∀ c d : Fin 5, (∃ r : Fin 5, (r,c) ∈ target ∧ (r,d) ∉ target) →
        ∃ k : Fin 4, cb c k = true ∧ cb d k = false) →
      rowClash rb ∨ colClash cb ∨ mixedClash rb cb)
    (gs : List Gate) (hLen : gs.length ≤ 7) (ht : target ∈ gs.foldl step free) : False := by
  classical
  obtain ⟨S, hS, hc, hm, X, Y, hLeaf, hPart⟩ := targetProtocol hLen ht
  obtain ⟨hRows, hCols⟩ := fourEach S hS hm hc
  obtain ⟨fr, rb, hir, hfr, cellR⟩ :=
    protocolAxis S (rowGenerators S) hRows Prod.mk X Y
      (fun u hu r c d => rowConst (memRowGenerators.mp hu).2 r c d)
      (fun u hu hnu r s c => by
        have hnr : ¬ RowSet u := fun h => hnu (memRowGenerators.mpr ⟨hu, h⟩)
        exact colConst ((hS u hu : RowSet u ∨ ColSet u).resolve_left hnr) r s c)
      hLeaf hPart
  obtain ⟨fc, cb, hic, hfc, cellC⟩ :=
    protocolAxis S (colGenerators S) hCols (fun c r => (r,c)) X Y
      (fun u hu c r s => by
        obtain ⟨hus, hnr⟩ := memColGenerators.mp hu
        exact colConst ((hS u hus : RowSet u ∨ ColSet u).resolve_left hnr) r s c)
      (fun u hu hnu c d r => by
        have hr : RowSet u := by
          by_contra hnr
          exact hnu (memColGenerators.mpr ⟨hu, hnr⟩)
        exact rowConst hr r c d)
      hLeaf hPart
  have rowsOK (r s : Fin 5) (h : ∃ c : Fin 5, (r,c) ∈ target ∧ (s,c) ∉ target) :
      ∃ k : Fin 4, rb r k = true ∧ rb s k = false := by
    obtain ⟨c, hp, hn⟩ := h
    obtain ⟨k, hi, hj, _⟩ := cellR r s c hp hn
    exact ⟨k, hi, hj⟩
  have colsOK (c d : Fin 5) (h : ∃ r : Fin 5, (r,c) ∈ target ∧ (r,d) ∉ target) :
      ∃ k : Fin 4, cb c k = true ∧ cb d k = false := by
    obtain ⟨r, hp, hn⟩ := h
    obtain ⟨k, hi, hj, _⟩ := cellC c d r hp hn
    exact ⟨k, hi, hj⟩
  have forceR := forcedAxisCell Prod.mk X Y fr rb cellR
  have forceC := forcedAxisCell (fun c r : Fin 5 => (r,c)) X Y fc cb cellC
  have rowPos (p : Fin 5 × Fin 5) (hp : p ∈ target) (i : Fin 4)
      (h : posWitness rb p i) : p ∈ X (fr i) := by
    obtain ⟨r, hn, hw⟩ := h
    exact (forceR p.1 r p.2 i hp hn hw).1
  have rowNeg (q : Fin 5 × Fin 5) (hq : q ∉ target) (i : Fin 4)
      (h : negWitness rb q i) : q ∈ Y (fr i) := by
    obtain ⟨r, hp, hw⟩ := h
    exact (forceR r q.1 q.2 i hp hq hw).2
  have colPos (p : Fin 5 × Fin 5) (hp : p ∈ target) (j : Fin 4)
      (h : colPosWitness cb p j) : p ∈ X (fc j) := by
    obtain ⟨c, hn, hw⟩ := h
    exact (forceC p.2 c p.1 j hp hn hw).1
  have colNeg (q : Fin 5 × Fin 5) (hq : q ∉ target) (j : Fin 4)
      (h : colNegWitness cb q j) : q ∈ Y (fc j) := by
    obtain ⟨c, hp, hw⟩ := h
    exact (forceC c q.2 q.1 j hp hq hw).2
  have single {p q : Fin 5 × Fin 5} (hp : p ∈ target) (hq : q ∉ target)
      {a b : Table} (ha : a ∈ S) (hb : b ∈ S)
      (hpa : p ∈ X a) (hpb : p ∈ X b) (hqa : q ∈ Y a) (hqb : q ∈ Y b) : a = b := by
    obtain ⟨u, _, huniq⟩ := hPart p hp q hq
    exact (huniq a ⟨ha, hpa, hqa⟩).trans (huniq b ⟨hb, hpb, hqb⟩).symm
  have hrS (i : Fin 4) : fr i ∈ S := (memRowGenerators.mp (hfr i)).1
  have hcS (j : Fin 4) : fc j ∈ S := (memColGenerators.mp (hfc j)).1
  rcases hClash rb cb rowsOK colsOK with h | h | h
  · obtain ⟨i, j, hij, p, q, hp, hq, piw, pjw, qiw, qjw⟩ := h
    exact hij (hir (single hp hq (hrS i) (hrS j) (rowPos p hp i piw) (rowPos p hp j pjw)
      (rowNeg q hq i qiw) (rowNeg q hq j qjw)))
  · obtain ⟨i, j, hij, p, q, hp, hq, piw, pjw, qiw, qjw⟩ := h
    exact hij (hic (single hp hq (hcS i) (hcS j) (colPos p hp i piw) (colPos p hp j pjw)
      (colNeg q hq i qiw) (colNeg q hq j qjw)))
  · obtain ⟨i, j, p, q, hp, hq, piw, pjw, qiw, qjw⟩ := h
    have heq := single hp hq (hrS i) (hcS j) (rowPos p hp i piw) (colPos p hp j pjw)
      (rowNeg q hq i qiw) (colNeg q hq j qjw)
    exact (memColGenerators.mp (hfc j)).2 (heq ▸ (memRowGenerators.mp (hfr i)).2)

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

def findWitness (code : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (a,b) :: rest => if a = code then b else findWitness code rest

def digitFive (v : Nat) : Fin 5 := ⟨v % 5, Nat.mod_lt _ (by decide)⟩

def bitSlot (v : Nat) : Fin 4 := if v = 1 then 0 else if v = 2 then 1 else if v = 4 then 2 else 3

abbrev ExceptionId := Fin 12

def rowCertificates : List (Nat × Nat) :=
  [(70148, 157543), (74816, 274006), (399360, 160743),
    (1319936, 371681), (1327616, 156988), (1582080, 311681),
    (1589760, 156988), (2365440, 371681), (2376192, 156988),
    (4269056, 280256), (4331520, 365425), (4334592, 311506),
    (17055776, 235112), (17317920, 235112), (17833988, 274024),
    (18876480, 213856), (18890760, 236356), (20973600, 274024),
    (20979716, 274024), (20979720, 274024), (20981760, 274024),
    (33820680, 157543), (33820800, 157543), (33832992, 235112),
    (33841152, 371506), (33853440, 157543), (34604160, 273856),
    (34619400, 236356), (37749792, 311506), (37752840, 157543),
    (37757952, 311506), (67182656, 274631), (67244040, 223393),
    (67244160, 223393), (67248192, 352756), (68158080, 207769),
    (68165636, 207769), (68165640, 207769), (68165760, 207769),
    (69206592, 352756), (69210120, 223393), (69210240, 223393),
    (69214272, 352756), (268567680, 273856), (268568640, 365425),
    (268698176, 157543), (268698240, 157543), (268698656, 371681),
    (268699680, 371681), (268706816, 371681), (268707840, 371681),
    (268730880, 157543), (268960320, 157543), (268960800, 311681),
    (268968960, 311681), (302284800, 157543), (537139200, 371681),
    (537149952, 157618), (537151488, 157618), (608206848, 274006)]

def colCertificates : List (Nat × Nat) :=
  [(397440, 239962), (1052678, 371362), (1057800, 371487),
    (1065480, 371362), (1582080, 371487), (1589760, 157444),
    (2363400, 248962), (2365440, 248962), (2376192, 280200),
    (4329480, 311362), (4331520, 157324), (4334592, 371475),
    (16785480, 157931), (16793640, 349493), (17309760, 170431),
    (17317920, 235589), (18876480, 167431), (18890760, 158681),
    (20973600, 214325), (20979720, 159181), (33820800, 239962),
    (33832992, 274575), (34604160, 274331), (34619400, 158681),
    (37749792, 274575), (37752840, 159181), (67244160, 239962),
    (67248192, 371475), (68158080, 274325), (68165640, 371487),
    (69206592, 280200), (69210120, 248962), (100667520, 239962),
    (268436004, 274325), (268436040, 157931), (268436100, 274325),
    (268436546, 274331), (268436610, 274331), (268437540, 214325),
    (268437570, 214331), (268443720, 157931), (268567680, 274331),
    (268568640, 167431), (268698240, 274325), (268699680, 214325),
    (268960320, 170431), (268968000, 170431), (270534720, 167431),
    (270549000, 158681), (272631840, 214325), (272637960, 159181),
    (301991040, 274331), (335544960, 274325), (537935880, 158681),
    (541069320, 159181), (541081608, 371362), (1074798600, 371487),
    (1075843080, 248962), (1075847176, 371487), (1610614912, 274325)]

def exceptionId (columns : Bool) (key : Nat) : Option ExceptionId :=
  if columns then
    if key = 1050240 then some 0 else if key = 1073160 then some 1 else if key = 1597440 then some 2 else if key = 6295560 then some 3 else if key = 6297600 then some 4 else if key = 16779360 then some 5 else if key = 268436520 then some 6 else if key = 268437120 then some 7 else if key = 268437600 then some 8 else if key = 268451880 then some 9 else if key = 268960800 then some 10 else if key = 268976160 then some 11 else none
  else
    if key = 17047616 then some 0 else if key = 17063936 then some 1 else if key = 17309760 then some 2 else if key = 17326080 then some 3 else if key = 20972576 then some 4 else if key = 20980736 then some 5 else if key = 33822720 then some 6 else if key = 37754880 then some 7 else if key = 68158016 then some 8 else if key = 68165696 then some 9 else if key = 268714496 then some 10 else if key = 268976640 then some 11 else none

def pairWitness (r c : ExceptionId) : Nat :=
  ![![338237, 134025, 134025, 149650, 149650, 118400, 55881, 338237, 118400, 118400, 55881, 118400],
    ![328862, 134025, 134025, 149650, 149650, 118400, 55881, 328862, 118400, 118400, 55881, 118400],
    ![217456, 134025, 134025, 76831, 76831, 279956, 248706, 217456, 279956, 248706, 311206, 311206],
    ![218081, 134025, 134025, 77456, 77456, 280581, 249331, 218081, 280581, 249331, 311831, 311831],
    ![335112, 134025, 134025, 149650, 149650, 118400, 55256, 335112, 118400, 118400, 55256, 118400],
    ![335112, 134025, 134025, 149650, 149650, 118400, 55256, 335112, 118400, 118400, 55256, 118400],
    ![271475, 255850, 302725, 333975, 365225, 208975, 122900, 138525, 122775, 122775, 122900, 122775],
    ![37050, 21425, 68300, 21425, 52675, 208925, 21425, 37050, 52675, 21425, 68300, 68300],
    ![137275, 137150, 137150, 152775, 152775, 121525, 121650, 137275, 121525, 121525, 121650, 121525],
    ![137275, 137150, 137150, 152775, 152775, 121525, 121650, 137275, 121525, 121525, 121650, 121525],
    ![59175, 59175, 59175, 298243, 59175, 59175, 184175, 215425, 59175, 184175, 231050, 231050],
    ![61681, 61681, 61681, 77431, 77431, 280581, 249331, 217931, 280581, 249331, 311831, 311831]] r c

def cellValue (p : Fin 5 × Fin 5) : Bool := Nat.testBit 29791297 (5*p.1.val + p.2.val)

def axisPoint (columns : Bool) (r k : Fin 5) : Fin 5 × Fin 5 :=
  if columns then (k,r) else (r,k)

def axisCoord (columns : Bool) (p : Fin 5 × Fin 5) : Fin 5 :=
  if columns then p.2 else p.1

def replaceCoord (columns : Bool) (p : Fin 5 × Fin 5) (r : Fin 5) : Fin 5 × Fin 5 :=
  if columns then (p.1,r) else (r,p.2)

def posCell (v : Nat) : Fin 5 × Fin 5 := (digitFive v, digitFive (v/5))
def negCell (v : Nat) : Fin 5 × Fin 5 := (digitFive (v/25), digitFive (v/125))

def chosenBit (columns : Bool) (f : Fin 5 → RowCode) (p : Fin 5 × Fin 5) (r : Fin 5) : Fin 4 :=
  bitSlot (diffCode (f (axisCoord columns p)) (f r))

abbrev HalfOK (columns : Bool) (f : Fin 5 → RowCode) (p q : Fin 5 × Fin 5) (a b : Fin 5) : Prop :=
  let i := chosenBit columns f p a
  cellValue p = true ∧ cellValue q = false ∧
    cellValue (replaceCoord columns p a) = false ∧ cellValue (replaceCoord columns q b) = true ∧
    diffCode (f (axisCoord columns p)) (f a) = 2^i.val ∧
    diffCode (f b) (f (axisCoord columns q)) = 2^i.val

def withinCode (columns : Bool) (f : Fin 5 → RowCode) : Nat :=
  findWitness (generatorKey f) (if columns then colCertificates else rowCertificates)

abbrev WithinOK (columns : Bool) (f : Fin 5 → RowCode) (v : Nat) : Prop :=
  let p := posCell v
  let q := negCell v
  let a := digitFive (v/625)
  let b := digitFive (v/3125)
  chosenBit columns f p a ≠ chosenBit columns f p b ∧
    HalfOK columns f p q a (digitFive (v/15625)) ∧
    HalfOK columns f p q b (digitFive (v/78125))

def mixedCode (columns : Bool) (t u : ExceptionId) : Nat :=
  if columns then pairWitness u t else pairWitness t u

def positivePartner (columns : Bool) (v : Nat) : Fin 5 :=
  if columns then digitFive (v/15625) else digitFive (v/625)

def negativePartner (columns : Bool) (v : Nat) : Fin 5 :=
  if columns then digitFive (v/78125) else digitFive (v/3125)

abbrev AcrossOK (columns : Bool) (f : Fin 5 → RowCode) (v : Nat) : Prop :=
  HalfOK columns f (posCell v) (negCell v) (positivePartner columns v) (negativePartner columns v)

abbrev AxisOK (columns : Bool) (f : Fin 5 → RowCode) : Prop :=
  let tag := exceptionId columns (generatorKey f)
  (tag = none → WithinOK columns f (withinCode columns f)) ∧
  ∀ t : ExceptionId, tag = some t → ∀ u : ExceptionId, AcrossOK columns f (mixedCode columns t u)

abbrev NeedsSeparation (columns : Bool) (r s : Fin 5) : Prop :=
  ∃ k : Fin 5, cellValue (axisPoint columns r k) = true ∧ cellValue (axisPoint columns s k) = false

abbrev CompatiblePair (columns : Bool) (r s : Fin 5) (a b : RowCode) : Prop :=
  (NeedsSeparation columns r s → diffCode a b ≠ 0) ∧
  (NeedsSeparation columns s r → diffCode b a ≠ 0)

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
lemma finiteAxes : ∀ cy : Bool, ∀ a b : RowCode, CompatiblePair cy 0 1 a b →
    ∀ c : RowCode, CompatiblePair cy 0 2 a c ∧ CompatiblePair cy 1 2 b c →
    ∀ d : RowCode, CompatiblePair cy 0 3 a d ∧ CompatiblePair cy 1 3 b d ∧ CompatiblePair cy 2 3 c d →
    ∀ e : RowCode, CompatiblePair cy 0 4 a e ∧ CompatiblePair cy 1 4 b e ∧
      CompatiblePair cy 2 4 c e ∧ CompatiblePair cy 3 4 d e →
    AxisOK cy ![a,b,c,d,e] := by
  intro cy
  cases cy <;> intro a <;> fin_cases a <;> decide

lemma cellNegative {p : Fin 5 × Fin 5} (h : cellValue p = false) : p ∉ target := by
  intro hpos
  have h' : cellValue p = true := hpos
  simp [h] at h'

abbrev AxisPositive (cy : Bool) (bits : Fin 5 → Fin 4 → Bool) (p : Fin 5 × Fin 5) (i : Fin 4) : Prop :=
  ∃ a, replaceCoord cy p a ∉ target ∧ forcedBit bits (axisCoord cy p) a i

abbrev AxisNegative (cy : Bool) (bits : Fin 5 → Fin 4 → Bool) (q : Fin 5 × Fin 5) (i : Fin 4) : Prop :=
  ∃ b, replaceCoord cy q b ∈ target ∧ forcedBit bits b (axisCoord cy q) i

abbrev AxisConflict (cy : Bool) (bits : Fin 5 → Fin 4 → Bool) : Prop :=
  ∃ i j : Fin 4, i ≠ j ∧ ∃ p q : Fin 5 × Fin 5, p ∈ target ∧ q ∉ target ∧
    AxisPositive cy bits p i ∧ AxisPositive cy bits p j ∧ AxisNegative cy bits q i ∧ AxisNegative cy bits q j

abbrev MixedSide (cy : Bool) (bits : Fin 5 → Fin 4 → Bool) (v : Nat) : Prop :=
  ∃ i : Fin 4, posCell v ∈ target ∧ negCell v ∉ target ∧
    AxisPositive cy bits (posCell v) i ∧ AxisNegative cy bits (negCell v) i

lemma halfSound (cy : Bool) (bits : Fin 5 → Fin 4 → Bool) (p q : Fin 5 × Fin 5) (a b : Fin 5)
    (hh : HalfOK cy (fun r => encodeRow (bits r)) p q a b) :
    let i := chosenBit cy (fun r => encodeRow (bits r)) p a
    p ∈ target ∧ q ∉ target ∧ AxisPositive cy bits p i ∧ AxisNegative cy bits q i := by
  have force (r s : Fin 5) (i : Fin 4)
      (hs : diffCode (encodeRow (bits r)) (encodeRow (bits s)) = 2^i.val) : forcedBit bits r s i := by
    intro k hp hq
    exact onlyBit _ _ _ _ hs ((bitAt (bits r) k).trans hp) ((bitAt (bits s) k).trans hq)
  rcases hh with ⟨hp,hq,ha,hb,hu,hv⟩
  exact ⟨hp,cellNegative hq,⟨a,cellNegative ha,force _ _ _ hu⟩,⟨b,hb,force _ _ _ hv⟩⟩

lemma classifyAxis (cy : Bool) (bits : Fin 5 → Fin 4 → Bool)
    (hsep : ∀ r s, NeedsSeparation cy r s → ∃ k, bits r k = true ∧ bits s k = false) :
    AxisConflict cy bits ∨ ∃ t : ExceptionId, ∀ u : ExceptionId, MixedSide cy bits (mixedCode cy t u) := by
  let f (r : Fin 5) := encodeRow (bits r)
  have hd (r s : Fin 5) (hn : NeedsSeparation cy r s) : diffCode (f r) (f s) ≠ 0 := by
    obtain ⟨k,hp,hq⟩ := hsep r s hn
    exact diffNonzero _ _ k ((bitAt (bits r) k).trans hp) ((bitAt (bits s) k).trans hq)
  have compatible (r s : Fin 5) : CompatiblePair cy r s (f r) (f s) := ⟨hd r s,hd s r⟩
  have result := finiteAxes cy (f 0) (f 1) (compatible _ _)
    (f 2) ⟨compatible _ _,compatible _ _⟩
    (f 3) ⟨compatible _ _,compatible _ _,compatible _ _⟩
    (f 4) ⟨compatible _ _,compatible _ _,compatible _ _,compatible _ _⟩
  have he : ![f 0, f 1, f 2, f 3, f 4] = f := by funext r; fin_cases r <;> rfl
  rw [he] at result
  cases ht : exceptionId cy (generatorKey f) with
  | none =>
    left
    have hw := result.1 ht
    rcases hw with ⟨hne, hw1, hw2⟩
    obtain ⟨hp,hq,hpi,hni⟩ := halfSound cy bits _ _ _ _ hw1
    obtain ⟨_,_,hpj,hnj⟩ := halfSound cy bits _ _ _ _ hw2
    exact ⟨_,_,hne,_,_,hp,hq,hpi,hpj,hni,hnj⟩
  | some t =>
    right
    refine ⟨t,fun u => ?_⟩
    have hh := result.2 t ht u
    exact ⟨_, halfSound cy bits _ _ _ _ hh⟩

lemma finiteClash (rb cb : Fin 5 → Fin 4 → Bool)
    (hr : ∀ r s : Fin 5, (∃ c : Fin 5, (r,c) ∈ target ∧ (s,c) ∉ target) →
      ∃ k : Fin 4, rb r k = true ∧ rb s k = false)
    (hc : ∀ c d : Fin 5, (∃ r : Fin 5, (r,c) ∈ target ∧ (r,d) ∉ target) →
      ∃ k : Fin 4, cb c k = true ∧ cb d k = false) :
    rowClash rb ∨ colClash cb ∨ mixedClash rb cb := by
  obtain hrow | ⟨r,hr⟩ := classifyAxis false rb (by
    rintro r s ⟨k,hp,hn⟩
    exact hr r s ⟨k,hp,cellNegative hn⟩)
  · exact Or.inl hrow
  obtain hcol | ⟨c,hc⟩ := classifyAxis true cb (by
    rintro r s ⟨k,hp,hn⟩
    exact hc r s ⟨k,hp,cellNegative hn⟩)
  · exact Or.inr (Or.inl hcol)
  obtain ⟨i,hp,hq,hri,hrn⟩ := hr c
  obtain ⟨j,_,_,hcj,hcn⟩ := hc r
  exact Or.inr (Or.inr ⟨i,j,_,_,hp,hq,hri,hcj,hrn,hcn⟩)

end PEqualNP.Outside.L_meta_61427

theorem PEqualNP.Outside.L_meta_61427 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 7 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 29791297 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  rintro ⟨gs, hlen, ht⟩
  exact PEqualNP.Outside.L_meta_61427.impossibleOfClash PEqualNP.Outside.L_meta_61427.finiteClash gs hlen ht
