import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61411

abbrev Cell := Fin 5 × Fin 5
abbrev Gate := Set Cell × Set Cell × Bool

def output (g : Gate) : Set Cell :=
  if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1

def step (A : Set (Set Cell)) (g : Gate) : Set (Set Cell) :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = output g}

def oneSide (row : Bool) (s : Set Cell) : Prop :=
  ∃ a : Set (Fin 5), s = {p | (if row then p.1 else p.2) ∈ a}

def initial : Set (Set Cell) := {s | oneSide true s ∨ oneSide false s}

def target : Set Cell := {p | Nat.testBit 27965859 (5 * p.1.val + p.2.val) = true}

lemma output_preserves (g : Gate) (a b : Cell)
    (left : a ∈ g.1 → b ∈ g.1) (right : a ∈ g.2.1 → b ∈ g.2.1) :
    a ∈ output g → b ∈ output g := by
  unfold output
  cases g.2.2 <;> simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_inter_iff,
    Set.mem_union]
  · exact Or.imp left right
  · exact And.imp left right

lemma priorFrontier (A : Set (Set Cell)) (g : Gate) (Q : Finset (Set Cell))
    (members : ∀ s ∈ Q, s ∈ step A g) :
    ∃ P : Finset (Set Cell), (∀ s ∈ P, s ∈ A) ∧ P.card ≤ Q.card + 1 ∧
      ∀ (a b : Cell), (∀ s ∈ P, a ∈ s → b ∈ s) → ∀ s ∈ Q, a ∈ s → b ∈ s := by
  classical
  by_cases h : output g ∈ Q ∧ g.1 ∈ A ∧ g.2.1 ∈ A
  · obtain ⟨ho, hl, hr⟩ := h
    let P := insert g.1 (insert g.2.1 (Q.erase (output g)))
    refine ⟨P, ?_, ?_, ?_⟩
    · intro s hs
      simp only [P, Finset.mem_insert, Finset.mem_erase] at hs
      rcases hs with rfl | rfl | ⟨hd, hq⟩
      · exact hl
      · exact hr
      · rcases members s hq with ha | ⟨_, _, eq⟩
        · exact ha
        · exact (hd eq).elim
    · have h1 := Finset.card_insert_le g.1 (insert g.2.1 (Q.erase (output g)))
      have h2 := Finset.card_insert_le g.2.1 (Q.erase (output g))
      have h3 := Finset.card_erase_of_mem ho
      have h4 := Finset.card_pos.mpr ⟨output g, ho⟩
      dsimp only [P]
      omega
    · intro a b respects s hs
      by_cases he : s = output g
      · subst s
        exact output_preserves g a b
          (respects _ (Finset.mem_insert_self ..))
          (respects _ (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)))
      · exact respects s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨he, hs⟩)))
  · refine ⟨Q, ?_, by omega, fun _ _ hh => hh⟩
    intro s hs
    rcases members s hs with ha | ⟨hl, hr, he⟩
    · exact ha
    · exact (h ⟨he ▸ hs, hl, hr⟩).elim

lemma frontier (gs : List Gate) (A : Set (Set Cell)) (Q : Finset (Set Cell))
    (members : ∀ s ∈ Q, s ∈ gs.foldl step A) :
    ∃ P : Finset (Set Cell), (∀ s ∈ P, s ∈ A) ∧ P.card ≤ Q.card + gs.length ∧
      ∀ (a b : Cell), (∀ s ∈ P, a ∈ s → b ∈ s) → ∀ s ∈ Q, a ∈ s → b ∈ s := by
  induction gs generalizing A Q with
  | nil =>
      exact ⟨Q, members, by simp, fun _ _ hh => hh⟩
  | cons g gs ih =>
      obtain ⟨R, hR, nR, rKeep⟩ := ih (step A g) Q members
      obtain ⟨P, hP, nP, pKeep⟩ := priorFrontier A g R hR
      refine ⟨P, hP, ?_, fun a b hh => rKeep a b (pKeep a b hh)⟩
      simp only [List.length_cons]
      omega

def along (row : Bool) (i j : Fin 5) : Cell :=
  if row then (i, j) else (j, i)

lemma along_same {row : Bool} {s : Set Cell} (h : oneSide row s)
    (i j : Fin 5) : along row i 0 ∈ s ↔ along row i j ∈ s := by
  obtain ⟨a, rfl⟩ := h
  cases row <;> rfl

lemma along_other {row : Bool} {s : Set Cell} (h : oneSide (!row) s)
    (i k j : Fin 5) : along row i j ∈ s ↔ along row k j ∈ s := by
  obtain ⟨a, rfl⟩ := h
  cases row <;> rfl

lemma threeSets (Q : Finset (Set Cell)) (h : Q.card ≤ 3) :
    ∃ U V W : Set Cell, ∀ s ∈ Q, s = U ∨ s = V ∨ s = W := by
  classical
  let L := Q.toList
  have n : L.length ≤ 3 := by simpa [L] using h
  refine ⟨L[0]?.getD ∅, L[1]?.getD ∅, L[2]?.getD ∅, ?_⟩
  intro s hs
  have hmem : s ∈ L := Finset.mem_toList.mpr hs
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hmem
  have : i < 3 := by omega
  interval_cases i
  · left
    simpa [List.getElem?_eq_getElem hi] using he.symm
  · right; left
    simpa [List.getElem?_eq_getElem hi] using he.symm
  · right; right
    simpa [List.getElem?_eq_getElem hi] using he.symm

def code (x y z : Bool) : Fin 8 :=
  ⟨x.toNat + 2 * y.toNat + 4 * z.toNat, by cases x <;> cases y <;> cases z <;> decide⟩

abbrev below (a b : Fin 8) : Prop := a.val &&& b.val = a.val

lemma code_preserves {x y z u v w : Bool} (h : below (code x y z) (code u v w)) :
    (x = true → u = true) ∧ (y = true → v = true) ∧ (z = true → w = true) := by
  revert x y z u v w
  decide

def chain (a : Fin 8) : Fin 3 :=
  if a = 2 ∨ a = 6 then 1 else if a = 4 ∨ a = 5 then 2 else 0

lemma sameChain (a b : Fin 8) (h : chain a = chain b) : below a b ∨ below b a := by
  revert a b
  decide

lemma separationTable :
    ∀ (row : Bool) (i k : Fin 5), i ≠ k →
      ∃ j : Fin 5, Nat.testBit 27965859 (5 * (along row i j).1.val + (along row i j).2.val) = true ∧
        Nat.testBit 27965859 (5 * (along row k j).1.val + (along row k j).2.val) = false := by
  decide

lemma separated (row : Bool) (i k : Fin 5) (h : i ≠ k) :
    ∃ j : Fin 5, along row i j ∈ target ∧ along row k j ∉ target := by
  obtain ⟨j, hj, hk⟩ := separationTable row i k h
  exact ⟨j, hj, by simp [target, hk]⟩

lemma enough (row : Bool) (P Q : Finset (Set Cell))
    (own : ∀ s ∈ Q, oneSide row s)
    (other : ∀ s ∈ P, s ∉ Q → oneSide (!row) s)
    (preserves : ∀ (a b : Cell), (∀ s ∈ P, a ∈ s → b ∈ s) → a ∈ target → b ∈ target) :
    4 ≤ Q.card := by
  classical
  by_contra! tooFew
  obtain ⟨U, V, W, covers⟩ := threeSets Q (by omega)
  let profile (i : Fin 5) := code (decide (along row i 0 ∈ U))
    (decide (along row i 0 ∈ V)) (decide (along row i 0 ∈ W))
  have direct (i k : Fin 5) (h : below (profile i) (profile k)) : i = k := by
    by_contra hne
    obtain ⟨j, hi, hk⟩ := separated row i k hne
    obtain ⟨hU, hV, hW⟩ := code_preserves h
    refine hk (preserves _ _ ?_ hi)
    intro s hs his
    by_cases hq : s ∈ Q
    · have keep (hs0 : along row i 0 ∈ s → along row k 0 ∈ s) :
          along row k j ∈ s :=
        (along_same (own s hq) k j).mp (hs0 ((along_same (own s hq) i j).mpr his))
      apply keep
      rcases covers s hq with rfl | rfl | rfl
      · simpa only [decide_eq_true_eq] using hU
      · simpa only [decide_eq_true_eq] using hV
      · simpa only [decide_eq_true_eq] using hW
    · exact (along_other (other s hs hq) i k j).mp his
  have hinj : Function.Injective (fun i => chain (profile i)) := by
    intro i k h
    rcases sameChain _ _ h with le | le
    · exact direct i k le
    · exact (direct k i le).symm
  have card := Fintype.card_le_of_injective _ hinj
  simp at card

lemma impossible (gs : List Gate) (short : gs.length ≤ 6)
    (comp : target ∈ gs.foldl step initial) : False := by
  classical
  have singleton : ∀ s ∈ ({target} : Finset (Set Cell)), s ∈ gs.foldl step initial := by
    intro s hs
    obtain rfl := Finset.mem_singleton.mp hs
    exact comp
  obtain ⟨P, members, count, hP⟩ := frontier gs initial {target} singleton
  have preserve (a b : Cell) (h : ∀ s ∈ P, a ∈ s → b ∈ s) : a ∈ target → b ∈ target :=
    hP a b h target (Finset.mem_singleton_self _)
  let R := P.filter (oneSide true)
  let C := P.filter (fun s => ¬ oneSide true s)
  have rowCount : 4 ≤ R.card := by
    apply enough true P R (fun s hs => (Finset.mem_filter.mp hs).2) _ preserve
    intro s hs hn
    exact (members s hs).resolve_left (fun h => hn (Finset.mem_filter.mpr ⟨hs, h⟩))
  have colCount : 4 ≤ C.card := by
    apply enough false P C _ _ preserve
    · intro s hs
      obtain ⟨hP, hn⟩ := Finset.mem_filter.mp hs
      exact (members s hP).resolve_left hn
    · intro s hs hn
      by_contra h
      exact hn (Finset.mem_filter.mpr ⟨hs, h⟩)
  have parts : R.card + C.card = P.card := Finset.card_filter_add_card_filter_not (oneSide true)
  simp only [Finset.card_singleton] at count
  omega

end PEqualNP.Outside.L_meta_61411

theorem PEqualNP.Outside.L_meta_61411 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 27965859 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  rintro ⟨gs, short, comp⟩
  exact PEqualNP.Outside.L_meta_61411.impossible gs short comp
