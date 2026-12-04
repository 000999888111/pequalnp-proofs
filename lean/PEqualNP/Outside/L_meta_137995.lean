import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_137995

open PEqualNP.AndCount
open AndCountCircuit

private lemma side_congr {n k : Nat} (U B : Finset (Fin n)) (F : Finset (Fin k))
    (i : Fin k) (v w : Fin k → Bool) (h : ∀ j, j < i → v j = w j) :
    sideTrue U B F i v = sideTrue U B F i w := by
  unfold sideTrue
  congr 1
  apply propext
  constructor <;> rintro (raw | ⟨j, hj, hj', hv⟩)
  · exact Or.inl raw
  · exact Or.inr ⟨j, hj, hj', (h j hj').symm.trans hv⟩
  · exact Or.inl raw
  · exact Or.inr ⟨j, hj, hj', (h j hj').trans hv⟩

private lemma fuel_agrees {n : Nat} (C : AndCountCircuit n) (U : Finset (Fin n))
    {a b : Nat} (i : Fin C.size) (ha : i.val < a) (hb : i.val < b) :
    C.gateValFuel U a i = C.gateValFuel U b i := by
  induction a generalizing b i with
  | zero => omega
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      simp only [gateValFuel]
      have h (j : Fin C.size) (hj : j < i) :
          C.gateValFuel U a j = C.gateValFuel U b j := by
        have hji : j.val < i.val := hj
        exact ih j (by omega) (by omega)
      rw [side_congr _ _ _ _ _ _ h, side_congr _ _ _ _ _ _ h]

private def side {n : Nat} (C : AndCountCircuit n) (U : Finset (Fin n))
    (i : Fin C.size) (b : Bool) : Bool :=
  if b then sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U)
  else sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)

private lemma gate_eq {n : Nat} (C : AndCountCircuit n) (U : Finset (Fin n))
    (i : Fin C.size) : C.gateVal U i = (side C U i true && side C U i false) := by
  have h (j : Fin C.size) (hj : j < i) :
      C.gateValFuel U (C.size - 1) j = C.gateVal U j := by
    have hji : j.val < i.val := hj
    have hi := i.isLt
    exact fuel_agrees C U j (by omega) j.isLt
  have hs : C.size - 1 + 1 = C.size := by have hi := i.isLt; omega
  change C.gateValFuel U C.size i = _
  calc
    C.gateValFuel U C.size i = C.gateValFuel U (C.size - 1 + 1) i := by rw [hs]
    _ = _ := by
      simp only [gateValFuel, side, ite_true, Bool.false_eq_true, ite_false]
      rw [side_congr _ _ _ _ _ _ h, side_congr _ _ _ _ _ _ h]

private def chooseSide {n : Nat} (C : AndCountCircuit n) (U : Finset (Fin n))
    (i : Fin C.size) : Bool := !(side C U i true)

private lemma chosen_false {n : Nat} (C : AndCountCircuit n) (U : Finset (Fin n))
    (i : Fin C.size) (h : C.gateVal U i = false) :
    side C U i (chooseSide C U i) = false := by
  rw [gate_eq] at h
  cases hl : side C U i true <;> simp [chooseSide, hl] at h ⊢
  assumption

private lemma side_union_false {n : Nat} (C : AndCountCircuit n)
    (U V B : Finset (Fin n)) (F : Finset (Fin C.size)) (i : Fin C.size)
    (hU : sideTrue U B F i (C.gateVal U) = false)
    (hV : sideTrue V B F i (C.gateVal V) = false)
    (hprev : ∀ j < i, C.gateVal U j = false → C.gateVal V j = false →
      C.gateVal (U ∪ V) j = false) :
    sideTrue (U ∪ V) B F i (C.gateVal (U ∪ V)) = false := by
  simp only [sideTrue, decide_eq_false_iff_not] at hU hV ⊢
  rintro (⟨v, hv, hmem⟩ | ⟨j, hj, hji, hv⟩)
  · rcases Finset.mem_union.mp hmem with hmem | hmem
    · exact hU (Or.inl ⟨v, hv, hmem⟩)
    · exact hV (Or.inl ⟨v, hv, hmem⟩)
  · have hu : C.gateVal U j = false := by
      cases e : C.gateVal U j
      · rfl
      · exact (hU (Or.inr ⟨j, hj, hji, e⟩)).elim
    have hw : C.gateVal V j = false := by
      cases e : C.gateVal V j
      · rfl
      · exact (hV (Or.inr ⟨j, hj, hji, e⟩)).elim
    rw [hprev j hji hu hw] at hv
    contradiction

private lemma union_false {n : Nat} (C : AndCountCircuit n) (U V : Finset (Fin n))
    (he : chooseSide C U = chooseSide C V) (hu : C.eval U = false) (hv : C.eval V = false) :
    C.eval (U ∪ V) = false := by
  have gates (i : Fin C.size) : C.gateVal U i = false → C.gateVal V i = false →
      C.gateVal (U ∪ V) i = false := by
    induction i using WellFounded.induction (InvImage.wf Fin.val Nat.lt_wfRel.wf) with
    | h i ih =>
      intro hU hV
      have sU := chosen_false C U i hU
      have sV := chosen_false C V i hV
      rw [← he] at sV
      rw [gate_eq]
      cases hs : chooseSide C U i
      · simp only [hs, side, Bool.false_eq_true, ite_false] at sU sV
        have h := side_union_false C U V _ _ i sU sV (fun j hj => ih j hj)
        simp [side, h]
      · simp only [hs, side, ite_true] at sU sV
        have h := side_union_false C U V _ _ i sU sV (fun j hj => ih j hj)
        simp [side, h]
  simp only [eval, decide_eq_false_iff_not] at hu hv ⊢
  rintro (⟨v, hvo, hm⟩ | ⟨j, hj, he⟩)
  · rcases Finset.mem_union.mp hm with hm | hm
    · exact hu (Or.inl ⟨v, hvo, hm⟩)
    · exact hv (Or.inl ⟨v, hvo, hm⟩)
  · have hU : C.gateVal U j = false := by
      cases e : C.gateVal U j
      · rfl
      · exact (hu (Or.inr ⟨j, hj, e⟩)).elim
    have hV : C.gateVal V j = false := by
      cases e : C.gateVal V j
      · rfl
      · exact (hv (Or.inr ⟨j, hj, e⟩)).elim
    rw [gates j hU hV] at he
    contradiction

private lemma gate_mono {n : Nat} (C : AndCountCircuit n) {U V : Finset (Fin n)}
    (h : U ⊆ V) (a : Nat) (i : Fin C.size) :
    C.gateValFuel U a i = true → C.gateValFuel V a i = true := by
  induction a generalizing i with
  | zero => simp [gateValFuel]
  | succ a ih =>
    simp only [gateValFuel, Bool.and_eq_true, sideTrue, decide_eq_true_eq]
    have side_imp (B : Finset (Fin n)) (F : Finset (Fin C.size)) :
        ((∃ v ∈ B, v ∈ U) ∨ ∃ j ∈ F, j < i ∧ C.gateValFuel U a j = true) →
        ((∃ v ∈ B, v ∈ V) ∨ ∃ j ∈ F, j < i ∧ C.gateValFuel V a j = true) := by
      rintro (⟨v, hb, hv⟩ | ⟨j, hf, hj, hv⟩)
      · exact Or.inl ⟨v, hb, h hv⟩
      · exact Or.inr ⟨j, hf, hj, ih j hv⟩
    exact fun h => ⟨side_imp _ _ h.1, side_imp _ _ h.2⟩

private lemma eval_mono {n : Nat} (C : AndCountCircuit n) {U V : Finset (Fin n)}
    (h : U ⊆ V) (hu : C.eval U = true) : C.eval V = true := by
  simp only [eval, decide_eq_true_eq] at hu ⊢
  rcases hu with ⟨v, hv, hm⟩ | ⟨j, hj, he⟩
  · exact Or.inl ⟨v, hv, h hm⟩
  · exact Or.inr ⟨j, hj, gate_mono C h C.size j he⟩

private lemma count_maximal_false {n k : Nat} (C : AndCountCircuit n)
    (rows : Fin k → Finset (Fin n)) (distinct : Function.Injective rows)
    (h : ∀ i, C.eval (rows i) = false ∧
      ∀ v ∉ rows i, C.eval (insert v (rows i)) = true) : k ≤ 2 ^ C.size := by
  let fingerprint (i : Fin k) := chooseSide C (rows i)
  have inj : Function.Injective fingerprint := by
    intro i j he
    have hf := union_false C (rows i) (rows j) he (h i).1 (h j).1
    have inc (a b : Fin k) (hu : C.eval (rows a ∪ rows b) = false) : rows b ⊆ rows a := by
      intro v hv
      by_contra hn
      have hp := eval_mono C (Finset.insert_subset_iff.mpr
        ⟨Finset.mem_union_right _ hv, Finset.subset_union_left⟩) ((h a).2 v hn)
      rw [hu] at hp
      contradiction
    exact distinct (Finset.Subset.antisymm (inc j i (by rwa [Finset.union_comm])) (inc i j hf))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective fingerprint inj

private def rows : Fin 10 → Finset (Fin 8) :=
  ![{2, 3}, {0, 4}, {1, 4}, {3, 4}, {0, 5}, {1, 5}, {3, 5}, {0, 2, 6}, {1, 2, 6}, {7}]

private lemma rows_injective : Function.Injective rows := by
  unfold Function.Injective
  decide +kernel

private def adjacency (a b : Fin 8) : Prop :=
  (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 3) ∨ (a.val =
  3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧
  b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val =
  1) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨
  (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val =
  3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧
  b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val =
  6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨
  (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val =
  7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

private lemma rows_maximal : ∀ i : Fin 10,
    (∀ a ∈ rows i, ∀ b ∈ rows i, ¬ adjacency a b) ∧
      (∀ u : Fin 8, u ∉ rows i → ∃ a ∈ rows i, adjacency u a) := by
  letI : DecidableRel adjacency := fun a b => by unfold adjacency; infer_instance
  have independent : ∀ (i : Fin 10) (a b : Fin 8),
      a ∈ rows i → b ∈ rows i → ¬ adjacency a b := by decide
  have maximal : ∀ (i : Fin 10) (u : Fin 8), u ∉ rows i →
      ((rows i).filter (adjacency u)).Nonempty := by decide
  intro i
  refine ⟨fun a ha b hb => independent i a b ha hb, ?_⟩
  intro u hu
  obtain ⟨a, ha⟩ := maximal i u hu
  exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩

end PEqualNP.Outside.L_meta_137995

open PEqualNP.Outside.L_meta_137995 in
theorem PEqualNP.Outside.L_meta_137995 :
  ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b =>
      (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 3) ∨ (a.val =
      3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧
      b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val =
      1) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨
      (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val =
      3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧
      b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val =
      6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨
      (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val =
      7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)
     ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧
       ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧
         (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) →
       C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, hsize, hrow⟩
  have h := count_maximal_false C rows rows_injective (fun i => hrow (rows i) (rows_maximal i))
  have hbound : 2 ^ C.size ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hsize
  omega
