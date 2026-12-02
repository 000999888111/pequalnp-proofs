import Mathlib
import PEqualNP.Defs.ProofComplexity
import PEqualNP.Defs.DeMorganFormula

open PEqualNP.ProofComplexity PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_pcx_739_aux

abbrev Vars (n a b : ℕ) := Fin n ⊕ (Fin a ⊕ Fin b)

variable {n a b : ℕ}

def side : Literal (Vars n a b) → Bool
  | (Sum.inl _, s) => s
  | (Sum.inr (Sum.inl _), _) => true
  | (Sum.inr (Sum.inr _), _) => false

def fails (s : Bool) (z : Vars n a b → Bool) (C : Clause (Vars n a b)) : Prop :=
  ∀ l ∈ C, side l = s → z l.1 ≠ l.2

lemma fails_resolve {s : Bool} {z : Vars n a b → Bool} {C D R : Clause (Vars n a b)}
    {w : Vars n a b} (h : R = C.erase (w, true) ∪ D.erase (w, false))
    (hf : fails s z R) :
    ((side (w, true) = s → z w ≠ true) → fails s z C) ∧
    ((side (w, false) = s → z w ≠ false) → fails s z D) := by
  constructor
  · intro hp l hl hs
    by_cases he : l = (w, true)
    · subst l; exact hp hs
    · exact hf l (h.symm ▸ Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨he, hl⟩)) hs
  · intro hp l hl hs
    by_cases he : l = (w, false)
    · subst l; exact hp hs
    · exact hf l (h.symm ▸ Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨he, hl⟩)) hs

def stepEval (w : Vars n a b) (x : Fin n → Bool) (l r : Bool) : Bool :=
  match w with
  | Sum.inl i => l || (x i && r)
  | Sum.inr (Sum.inl _) => l || r
  | Sum.inr (Sum.inr _) => l && r

lemma step_sound {s : Bool} {x : Fin n → Bool} {z : Vars n a b → Bool}
    (hz : ∀ i, z (Sum.inl i) = x i)
    {C D R : Clause (Vars n a b)} {w : Vars n a b} {l r : Bool}
    (h : R = C.erase (w, true) ∪ D.erase (w, false))
    (hl : fails s z C → l = s) (hr : fails s z D → r = s)
    (hf : fails s z R) : stepEval w x l r = s := by
  obtain ⟨fl, fr⟩ := fails_resolve h hf
  have L (hp : side (w, true) = s → z w ≠ true) := hl (fl hp)
  have R (hp : side (w, false) = s → z w ≠ false) := hr (fr hp)
  rcases w with i | u | v
  · cases s
    · have hL := L (by simp [side])
      cases hx : x i
      · simp [stepEval, hx, hL]
      · have hR := R (by simp [hz, hx])
        simp [stepEval, hx, hL, hR]
    · have hR := R (by simp [side])
      cases hx : x i
      · have hL := L (by simp [hz, hx])
        simp [stepEval, hx, hL]
      · simp [stepEval, hx, hR]
  · cases s
    · have hL := L (by simp [side])
      have hR := R (by simp [side])
      simp [stepEval, hL, hR]
    · cases hz' : z (Sum.inr (Sum.inl u))
      · have hL := L (by simp [hz'])
        simp [stepEval, hL]
      · have hR := R (by simp [hz'])
        simp [stepEval, hR]
  · cases s
    · cases hz' : z (Sum.inr (Sum.inr v))
      · have hL := L (by simp [hz'])
        simp [stepEval, hL]
      · have hR := R (by simp [hz'])
        simp [stepEval, hR]
    · have hL := L (by simp [side])
      have hR := R (by simp [side])
      simp [stepEval, hL, hR]

abbrev Partial (n : ℕ) := Bool ⊕ DMFormula n

def value (x : Fin n → Bool) : Partial n → Bool
  | .inl c => c
  | .inr F => F.eval x

noncomputable def occurrences (i : Fin n) (s : Bool) (F : DMFormula n) : ℕ :=
  DMFormula.rec (motive := fun _ => ℕ)
    (fun j sign => if j = i ∧ sign = s then 1 else 0)
    (fun _ _ => Nat.add) (fun _ _ => Nat.add) F

noncomputable def count (i : Fin n) (s : Bool) : Partial n → ℕ
  | .inl _ => 0
  | .inr F => occurrences i s F

def andGate : Partial n → Partial n → Partial n
  | .inl c, R => if c then R else .inl false
  | .inr F, .inl c => if c then .inr F else .inl false
  | .inr F, .inr G => .inr (.and F G)

def orGate : Partial n → Partial n → Partial n
  | .inl c, R => if c then .inl true else R
  | .inr F, .inl c => if c then .inl true else .inr F
  | .inr F, .inr G => .inr (.or F G)

lemma and_value (x : Fin n → Bool) (L R : Partial n) :
    value x (andGate L R) = (value x L && value x R) := by
  rcases L with (c | F) <;> rcases R with (d | G) <;>
    (try cases c) <;> (try cases d) <;> simp [andGate, value, DMFormula.eval]

lemma or_value (x : Fin n → Bool) (L R : Partial n) :
    value x (orGate L R) = (value x L || value x R) := by
  rcases L with (c | F) <;> rcases R with (d | G) <;>
    (try cases c) <;> (try cases d) <;> simp [orGate, value, DMFormula.eval]

lemma and_count (i : Fin n) (s : Bool) (L R : Partial n) :
    count i s (andGate L R) ≤ count i s L + count i s R := by
  rcases L with (c | F) <;> rcases R with (d | G) <;>
    (try cases c) <;> (try cases d) <;> simp [andGate, count, occurrences]

lemma or_count (i : Fin n) (s : Bool) (L R : Partial n) :
    count i s (orGate L R) ≤ count i s L + count i s R := by
  rcases L with (c | F) <;> rcases R with (d | G) <;>
    (try cases c) <;> (try cases d) <;> simp [orGate, count, occurrences]

def step (w : Vars n a b) (L R : Partial n) : Partial n :=
  match w with
  | .inl i => orGate L (andGate (.inr (.lit i true)) R)
  | .inr (.inl _) => orGate L R
  | .inr (.inr _) => andGate L R

lemma step_value (w : Vars n a b) (x : Fin n → Bool) (L R : Partial n) :
    value x (step w L R) = stepEval w x (value x L) (value x R) := by
  rcases w with i | u | v <;> simp only [step, stepEval, and_value, or_value]
  rfl

lemma step_count (w : Vars n a b) (L R : Partial n) (i : Fin n) (s : Bool) :
    count i s (step w L R) ≤
      count i s L + count i s R + (if s = true ∧ w = Sum.inl i then 1 else 0) := by
  rcases w with j | u | v
  · let lit : Partial n := .inr (.lit j true)
    have hLit : count i s lit = (if s = true ∧ (Sum.inl j : Vars n a b) = Sum.inl i
        then 1 else 0) := by
      cases s <;> simp [lit, count, occurrences]
    have hAnd := and_count i s lit R
    have hOr := or_count i s L (andGate lit R)
    change count i s (orGate L (andGate lit R)) ≤ _
    rw [hLit] at hAnd
    omega
  · simpa [step] using or_count i s L R
  · simpa [step] using and_count i s L R

def below (S : Finset (List Bool)) (p : List Bool) : Finset (List Bool) :=
  S.filter (fun q => p <+: q)

lemma below_split (S : Finset (List Bool)) (p : List Bool) :
    (below S (p ++ [false])).card + (below S (p ++ [true])).card +
      (if p ∈ S then 1 else 0) ≤ (below S p).card := by
  let L := below S (p ++ [false])
  let R := below S (p ++ [true])
  have child_sub (c : Bool) : below S (p ++ [c]) ⊆ below S p := by
    intro q hq
    simp only [below, Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, (List.prefix_append p [c]).trans hq.2⟩
  have hsub : L ∪ R ⊆ below S p := Finset.union_subset (child_sub false) (child_sub true)
  have hdis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro q hL hR
    obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hL).2
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hR).2
    have he : false :: u = true :: v := by
      apply List.append_cancel_left (as := p)
      simpa only [List.append_assoc, List.singleton_append] using hu.trans hv.symm
    simp at he
  have hcard := Finset.card_union_of_disjoint hdis
  change L.card + R.card + (if p ∈ S then 1 else 0) ≤ _
  by_cases hp : p ∈ S
  · have hpc (c : Bool) : p ∉ below S (p ++ [c]) := by
      intro h
      have hlen := (Finset.mem_filter.mp h).2.length_le
      simp at hlen
    have hnot : p ∉ L ∪ R := by
      simpa only [Finset.mem_union, not_or] using And.intro (hpc false) (hpc true)
    have hps : p ∈ below S p := Finset.mem_filter.mpr ⟨hp, ⟨[], List.append_nil _⟩⟩
    have hcs := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hps, hsub⟩)
    rw [Finset.card_insert_of_notMem hnot, hcard] at hcs
    simpa [hp] using hcs
  · simpa [hp, ← hcard] using Finset.card_le_card hsub

def eligible (inner : Finset (List Bool)) (pivot : List Bool → Vars n a b)
    (i : Fin n) (s : Bool) : Finset (List Bool) :=
  inner.filter (fun p => s = true ∧ pivot p = Sum.inl i)

lemma budget_split (inner : Finset (List Bool)) (pivot : List Bool → Vars n a b)
    {p : List Bool} (hp : p ∈ inner) (i : Fin n) (s : Bool) :
    (below (eligible inner pivot i s) (p ++ [false])).card +
      (below (eligible inner pivot i s) (p ++ [true])).card +
      (if s = true ∧ pivot p = Sum.inl i then 1 else 0) ≤
        (below (eligible inner pivot i s) p).card := by
  simpa [eligible, Finset.mem_filter, hp] using below_split (eligible inner pivot i s) p

def aVar : Fin n ⊕ Fin a → Vars n a b :=
  Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i))

def bVar : Fin n ⊕ Fin b → Vars n a b :=
  Sum.elim Sum.inl (fun j => Sum.inr (Sum.inr j))

def aAssign (x : Fin n → Bool) (u : Fin a → Bool) : Vars n a b → Bool :=
  Sum.elim x (Sum.elim u (fun _ => false))

def bAssign (x : Fin n → Bool) (v : Fin b → Bool) : Vars n a b → Bool :=
  Sum.elim x (Sum.elim (fun _ => false) v)

def liftClause {W : Type} (e : W → Vars n a b) (C : Clause W) : Clause (Vars n a b) :=
  C.image (fun l => (e l.1, l.2))

lemma not_fails_image {W : Type} (e : W → Vars n a b) {s : Bool}
    {z : Vars n a b → Bool} {z₀ : W → Bool} {C : Clause W}
    (hsat : ClauseSat z₀ C) (htag : ∀ l ∈ C, side (e l.1, l.2) = s)
    (hagree : ∀ w, z (e w) = z₀ w) : ¬ fails s z (liftClause e C) := by
  intro hf
  obtain ⟨l, hl, hz⟩ := hsat
  have hmem : (e l.1, l.2) ∈ liftClause e C := Finset.mem_image_of_mem _ hl
  exact hf _ hmem (htag l hl) ((hagree l.1).trans hz)

def good (A : Set (Clause (Fin n ⊕ Fin a))) (B : Set (Clause (Fin n ⊕ Fin b)))
    (C : Clause (Vars n a b)) (F : Partial n) : Prop :=
  (∀ x u, Satisfies (Sum.elim x u) A → fails true (aAssign x u) C → value x F = true) ∧
  (∀ x v, Satisfies (Sum.elim x v) B → fails false (bAssign x v) C → value x F = false)

lemma leaf_good {A : Set (Clause (Fin n ⊕ Fin a))}
    {B : Set (Clause (Fin n ⊕ Fin b))}
    (hA : ∀ C ∈ A, ∀ i : Fin n, (Sum.inl i, false) ∉ C)
    (hB : ∀ D ∈ B, ∀ j : Fin n, (Sum.inl j, true) ∉ D)
    {C : Clause (Vars n a b)} (hC : C ∈ liftClause aVar '' A ∪ liftClause bVar '' B) :
    ∃ F, good A B C F ∧ ∀ i s, count i s F = 0 := by
  rcases hC with ⟨D, hD, rfl⟩ | ⟨D, hD, rfl⟩
  · refine ⟨.inl false, ⟨?_, ?_⟩, fun _ _ => rfl⟩
    · intro x u hs hf
      refine (not_fails_image aVar (hs D hD) ?_ ?_ hf).elim
      · rintro ⟨i | j, s⟩ hl
        · cases s
          · exact (hA D hD i hl).elim
          · rfl
        · rfl
      · rintro (i | j) <;> rfl
    · intros
      rfl
  · refine ⟨.inl true, ⟨?_, ?_⟩, fun _ _ => rfl⟩
    · intros
      rfl
    · intro x v hs hf
      refine (not_fails_image bVar (hs D hD) ?_ ?_ hf).elim
      · rintro ⟨i | j, s⟩ hl
        · cases s
          · rfl
          · exact (hB D hD i hl).elim
        · rfl
      · rintro (i | j) <;> rfl

lemma combine_good {A : Set (Clause (Fin n ⊕ Fin a))} {B : Set (Clause (Fin n ⊕ Fin b))}
    {C D R : Clause (Vars n a b)} {w : Vars n a b} {L M : Partial n}
    (he : R = C.erase (w, true) ∪ D.erase (w, false))
    (hL : good A B C L) (hM : good A B D M) : good A B R (step w L M) := by
  constructor
  · intro x u hs hf
    rw [step_value]
    exact step_sound (z := aAssign x u) (fun _ => rfl) he (hL.1 x u hs) (hM.1 x u hs) hf
  · intro x v hs hf
    rw [step_value]
    exact step_sound (z := bAssign x v) (fun _ => rfl) he (hL.2 x v hs) (hM.2 x v hs) hf

lemma split_model {X Y : Type} {S : Set (Clause (X ⊕ Y))} (h : Satisfiable S) :
    ∃ x : X → Bool, ∃ y : Y → Bool, Satisfies (Sum.elim x y) S := by
  obtain ⟨z, hz⟩ := h
  have he : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
    funext q
    cases q <;> rfl
  exact ⟨_, _, he.symm ▸ hz⟩

lemma interpolate {A : Set (Clause (Fin n ⊕ Fin a))} {B : Set (Clause (Fin n ⊕ Fin b))}
    (hA : ∀ C ∈ A, ∀ i : Fin n, (Sum.inl i, false) ∉ C)
    (hB : ∀ D ∈ B, ∀ j : Fin n, (Sum.inl j, true) ∉ D)
    (satA : Satisfiable A) (satB : Satisfiable B)
    (nodes inner : Finset (List Bool)) (pivot : List Bool → Vars n a b)
    (line : List Bool → Clause (Vars n a b))
    (hroot : [] ∈ nodes) (hempty : line [] = ∅)
    (hax : ∀ p ∈ nodes, p ∉ inner → line p ∈ liftClause aVar '' A ∪ liftClause bVar '' B)
    (hinner : ∀ p ∈ inner,
      let l := p ++ [false]
      let r := p ++ [true]
      l ∈ nodes ∧ r ∈ nodes ∧ (pivot p, true) ∈ line l ∧ (pivot p, false) ∈ line r ∧
        line p = (line l).erase (pivot p, true) ∪ (line r).erase (pivot p, false)) :
    ∃ F : DMFormula n,
      (∀ x u, Satisfies (Sum.elim x u) A → F.eval x = true) ∧
      (∀ x v, Satisfies (Sum.elim x v) B → F.eval x = false) ∧
      ∀ i s, occurrences i s F ≤ if s then (inner.filter (fun p => pivot p = Sum.inl i)).card else 0 := by
  have atLeaf (p : List Bool) (hp : p ∈ nodes) (hi : p ∉ inner) :
      ∃ F, good A B (line p) F ∧
        ∀ i s, count i s F ≤ (below (eligible inner pivot i s) p).card := by
    obtain ⟨F, hg, hc⟩ := leaf_good hA hB (hax p hp hi)
    exact ⟨F, hg, fun i s => (hc i s).symm ▸ Nat.zero_le _⟩
  have descend : ∀ (k : ℕ) (p : List Bool), p ∈ nodes → nodes.sup List.length ≤ k + p.length →
      ∃ F, good A B (line p) F ∧
        ∀ i s, count i s F ≤ (below (eligible inner pivot i s) p).card := by
    intro k
    induction k with
    | zero =>
        intro p hp hd
        by_cases hi : p ∈ inner
        · have hlt : (p ++ [false]).length ≤ nodes.sup List.length :=
            Finset.le_sup (hinner p hi).1
          simp only [List.length_append, List.length_cons, List.length_nil] at hlt
          omega
        · exact atLeaf p hp hi
    | succ k ih =>
        intro p hp hd
        by_cases hi : p ∈ inner
        · obtain ⟨hl, hr, _, _, he⟩ := hinner p hi
          have childDepth (c : Bool) : nodes.sup List.length ≤ k + (p ++ [c]).length := by
            simp only [List.length_append, List.length_cons, List.length_nil]
            omega
          obtain ⟨L, hLg, hLc⟩ := ih (p ++ [false]) hl (childDepth false)
          obtain ⟨R, hRg, hRc⟩ := ih (p ++ [true]) hr (childDepth true)
          refine ⟨step (pivot p) L R, combine_good he hLg hRg, ?_⟩
          intro i s
          have hstep := step_count (pivot p) L R i s
          have hbudget := budget_split inner pivot hi i s
          have hLc' := hLc i s
          have hRc' := hRc i s
          omega
        · exact atLeaf p hp hi
  obtain ⟨F, hG, hcount⟩ := descend (nodes.sup List.length) [] hroot (by simp)
  have hFA (x : Fin n → Bool) (u : Fin a → Bool) (hx : Satisfies (Sum.elim x u) A) :
      value x F = true := hG.1 x u hx (by rw [hempty]; simp [fails])
  have hFB (x : Fin n → Bool) (v : Fin b → Bool) (hx : Satisfies (Sum.elim x v) B) :
      value x F = false := hG.2 x v hx (by rw [hempty]; simp [fails])
  rcases F with c | F
  · obtain ⟨x, u, hx⟩ := split_model satA
    obtain ⟨y, v, hy⟩ := split_model satB
    have ha := hFA x u hx
    have hb := hFB y v hy
    cases c <;> simp [value] at ha hb
  · refine ⟨F, hFA, hFB, ?_⟩
    intro i s
    have hc := hcount i s
    cases s <;> simpa [count, below, eligible] using hc

end PEqualNP.Outside.L_pcx_739_aux

theorem PEqualNP.Outside.L_pcx_739 :
∀ (n a b : ℕ),
  let V := Fin n ⊕ (Fin a ⊕ Fin b)
  let left := fun u : Fin n ⊕ Fin a =>
    (Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i)) u : V)
  let right := fun v : Fin n ⊕ Fin b =>
    (Sum.elim Sum.inl (fun j => Sum.inr (Sum.inr j)) v : V)
  ∀ (A : Set (PEqualNP.ProofComplexity.Clause (Fin n ⊕ Fin a)))
    (B : Set (PEqualNP.ProofComplexity.Clause (Fin n ⊕ Fin b))),
    (∀ C ∈ A, ∀ i : Fin n, (Sum.inl i, false) ∉ C) →
    (∀ D ∈ B, ∀ j : Fin n, (Sum.inl j, true) ∉ D) →
    PEqualNP.ProofComplexity.Satisfiable A → PEqualNP.ProofComplexity.Satisfiable B →
    let axioms := Set.image (fun C => Finset.image (fun l => (left l.1, l.2)) C) A ∪ Set.image (fun D => Finset.image (fun m => (right m.1, m.2)) D) B
    ∀ (nodes inner : Finset (List Bool)) (pivot : List Bool → V)
      (line : List Bool → PEqualNP.ProofComplexity.Clause V),
      [] ∈ nodes → line [] = ∅ → inner ⊆ nodes →
      (∀ p ∈ nodes, p ∉ inner → line p ∈ axioms) →
      (∀ p ∈ inner, let l := p ++ [false]; let r := p ++ [true]
        l ∈ nodes ∧ r ∈ nodes ∧ (pivot p, true) ∈ line l ∧ (pivot p, false) ∈ line r ∧
        line p = (line l).erase (pivot p, true) ∪ (line r).erase (pivot p, false)) →
      ∃ φ : PEqualNP.MetaComplexity.DMFormula n,
        (∀ (x : Fin n → Bool) (u : Fin a → Bool),
          PEqualNP.ProofComplexity.Satisfies (Sum.elim x u) A → φ.eval x = true) ∧
        (∀ (y : Fin n → Bool) (v : Fin b → Bool),
          PEqualNP.ProofComplexity.Satisfies (Sum.elim y v) B → φ.eval y = false) ∧
        ∀ (i : Fin n) (s : Bool),
          PEqualNP.MetaComplexity.DMFormula.rec (motive := fun _tree => ℕ)
            (fun j sign => if j = i ∧ sign = s then 1 else 0)
            (fun _andL _andR => Nat.add) (fun _orL _orR => Nat.add) φ ≤
              if s then (inner.filter (fun pos => pivot pos = Sum.inl i)).card else 0 := by
  intro n a b V left right A B hA hB satA satB axioms nodes inner pivot line hroot hempty _ hax hinner
  exact PEqualNP.Outside.L_pcx_739_aux.interpolate hA hB satA satB
    nodes inner pivot line hroot hempty hax hinner
