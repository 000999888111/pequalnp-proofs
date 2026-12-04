import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_137111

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

private def LegalChoice {n : Nat} (C : AndCountCircuit n) (U : Finset (Fin n))
    (choice : Fin C.size → Bool) : Prop :=
  ∀ i, C.gateVal U i = false → side C U i (choice i) = false

private lemma union_false {n : Nat} (C : AndCountCircuit n) (U V : Finset (Fin n))
    (choice : Fin C.size → Bool) (left : LegalChoice C U choice) (right : LegalChoice C V choice)
    (hu : C.eval U = false) (hv : C.eval V = false) :
    C.eval (U ∪ V) = false := by
  have gates (i : Fin C.size) : C.gateVal U i = false → C.gateVal V i = false →
      C.gateVal (U ∪ V) i = false := by
    induction i using WellFounded.induction (InvImage.wf Fin.val Nat.lt_wfRel.wf) with
    | h i ih =>
      intro hU hV
      have sU := left i hU
      have sV := right i hV
      rw [gate_eq]
      cases hs : choice i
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

private lemma same_choice {n k : Nat} (C : AndCountCircuit n)
    (rows : Fin k → Finset (Fin n)) (distinct : Function.Injective rows)
    (h : ∀ i, C.eval (rows i) = false ∧
      ∀ v ∉ rows i, C.eval (insert v (rows i)) = true)
    (i j : Fin k) (choice : Fin C.size → Bool)
    (hi : LegalChoice C (rows i) choice) (hj : LegalChoice C (rows j) choice) : i = j := by
  have hf := union_false C (rows i) (rows j) choice hi hj (h i).1 (h j).1
  have inc (a b : Fin k) (hu : C.eval (rows a ∪ rows b) = false) : rows b ⊆ rows a := by
    intro v hv
    by_contra hn
    have hp := eval_mono C (Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_right _ hv, Finset.subset_union_left⟩) ((h a).2 v hn)
    rw [hu] at hp
    contradiction
  exact distinct (Finset.Subset.antisymm (inc j i (by rwa [Finset.union_comm])) (inc i j hf))

-- If all available choices are needed for the maximal false inputs, no gate can be true
-- on one of those inputs, since either side of such a gate would give a legal choice.
private lemma saturated_false_gates {n k : Nat} (C : AndCountCircuit n)
    (rows : Fin k → Finset (Fin n)) (distinct : Function.Injective rows)
    (h : ∀ i, C.eval (rows i) = false ∧
      ∀ v ∉ rows i, C.eval (insert v (rows i)) = true) (hcap : 2 ^ C.size ≤ k) :
    ∀ i j, C.gateVal (rows i) j = false := by
  let fingerprint (i : Fin k) := chooseSide C (rows i)
  have legal (i : Fin k) : LegalChoice C (rows i) (fingerprint i) := chosen_false C (rows i)
  have inj : Function.Injective fingerprint := by
    intro i j he
    have hj := legal j
    rw [← he] at hj
    exact same_choice C rows distinct h i j (fingerprint i) (legal i) hj
  have hcard : Fintype.card (Fin k) = Fintype.card (Fin C.size → Bool) := by
    have hle : k ≤ 2 ^ C.size := by
      simpa [Fintype.card_fun] using Fintype.card_le_of_injective fingerprint inj
    simpa [Fintype.card_fun] using Nat.le_antisymm hle hcap
  have surj := ((Fintype.bijective_iff_injective_and_card fingerprint).2 ⟨inj, hcard⟩).2
  intro i j
  by_contra hj
  let flipped (w : Fin C.size) := if w = j then !(fingerprint i w) else fingerprint i w
  have hflip : LegalChoice C (rows i) flipped := by
    intro w hw
    by_cases hwj : w = j
    · subst w
      exact (hj hw).elim
    · simpa [flipped, hwj] using legal i w hw
  obtain ⟨z, hz⟩ := surj flipped
  have eq := same_choice C rows distinct h z i flipped (hz ▸ legal z) hflip
  subst z
  have diff := congrFun hz j
  change fingerprint i j = (if j = j then !(fingerprint i j) else fingerprint i j) at diff
  cases e : fingerprint i j <;> simp [e] at diff

private lemma bare_gate_of_gate {n : Nat} (C : AndCountCircuit n) (U : Finset (Fin n))
    (fuel : Nat) (i : Fin C.size) (h : C.gateValFuel U fuel i = true) :
    ∃ j, (∃ a ∈ C.leftVars j, a ∈ U) ∧ (∃ b ∈ C.rightVars j, b ∈ U) := by
  induction fuel generalizing i with
  | zero => simp [gateValFuel] at h
  | succ fuel ih =>
    simp only [gateValFuel, Bool.and_eq_true, sideTrue, decide_eq_true_eq] at h
    rcases h with ⟨hl | ⟨j, _, _, hj⟩, hr⟩
    · rcases hr with hr | ⟨j, _, _, hj⟩
      · exact ⟨i, hl, hr⟩
      · exact ih j hj
    · exact ih j hj

private lemma bare_gate_of_output {n k : Nat} (C : AndCountCircuit n)
    (rows : Fin k → Finset (Fin n)) (cover : ∀ v, ∃ i, v ∈ rows i)
    (falseRows : ∀ i, C.eval (rows i) = false) (U : Finset (Fin n)) (h : C.eval U = true) :
    ∃ j, (∃ a ∈ C.leftVars j, a ∈ U) ∧ (∃ b ∈ C.rightVars j, b ∈ U) := by
  simp only [eval, decide_eq_true_eq] at h
  rcases h with ⟨v, hvo, _⟩ | ⟨j, _, hj⟩
  · obtain ⟨i, hvi⟩ := cover v
    have hf := falseRows i
    simp only [eval, decide_eq_false_iff_not] at hf
    exact (hf (Or.inl ⟨v, hvo, hvi⟩)).elim
  · exact bare_gate_of_gate C U C.size j hj

private lemma bare_sides_trigger {n : Nat} (C : AndCountCircuit n) (U : Finset (Fin n))
    (i : Fin C.size) (left : ∃ a ∈ C.leftVars i, a ∈ U)
    (right : ∃ b ∈ C.rightVars i, b ∈ U) : C.gateVal U i = true := by
  rw [gate_eq]
  simp only [Bool.and_eq_true, side, ite_true, Bool.false_eq_true, ite_false,
    sideTrue, decide_eq_true_eq]
  exact ⟨Or.inl left, Or.inl right⟩

private def rows : Fin 8 → Finset (Fin 8) :=
  ![{0, 1, 2, 3}, {2, 3, 4}, {1, 3, 5}, {3, 4, 5}, {0, 1, 6}, {4, 6}, {0, 2, 7}, {5, 7}]

private def anchor : Fin 4 → Fin 8 := ![1, 6, 2, 4]

private def vertex : Fin 4 → Fin 8 := ![0, 1, 2, 3]

private def adjacency (a b : Fin 8) : Prop :=
  (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0) ∨
  (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨
  (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨
  (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨
  (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨
  (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨
  (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨
  (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨
  (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨
  (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨
  (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

private def sample (i : Fin 4) : Finset (Fin 8) := insert (vertex i) (rows (anchor i))

private lemma rows_injective : Function.Injective rows := by
  unfold Function.Injective
  decide +kernel

private lemma rows_cover : ∀ v : Fin 8, ∃ i : Fin 8, v ∈ rows i := by
  decide +kernel

private lemma extension_vertex : ∀ i, vertex i ∉ rows (anchor i) := by
  decide +kernel

private lemma rows_maximal : ∀ i : Fin 8,
    (∀ a ∈ rows i, ∀ b ∈ rows i, ¬ adjacency a b) ∧
      (∀ u : Fin 8, u ∉ rows i → ∃ a ∈ rows i, adjacency u a) := by
  letI : DecidableRel adjacency := fun a b => by unfold adjacency; infer_instance
  have independent : ∀ (i a b : Fin 8),
      a ∈ rows i → b ∈ rows i → ¬ adjacency a b := by decide
  have maximal : ∀ (i u : Fin 8), u ∉ rows i →
      ((rows i).filter (adjacency u)).Nonempty := by decide
  intro i
  refine ⟨fun a ha b hb => independent i a b ha hb, ?_⟩
  intro u hu
  obtain ⟨a, ha⟩ := maximal i u hu
  exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩

-- If one bare AND covers two of the positive samples, it also covers a negative row.
set_option maxHeartbeats 6000000 in
private lemma crosses : ∀ (i j : Fin 4) (a b c d : Fin 8), i ≠ j →
    a ∈ sample i → b ∈ sample i → c ∈ sample j → d ∈ sample j →
    ∃ k : Fin 8, (a ∈ rows k ∨ c ∈ rows k) ∧ (b ∈ rows k ∨ d ∈ rows k) := by
  decide +kernel

private lemma lower (C : AndCountCircuit 8) (hs : C.size ≤ 3)
    (hrow : ∀ i, C.eval (rows i) = false ∧
      ∀ v ∉ rows i, C.eval (insert v (rows i)) = true) : False := by
  classical
  have cap : 2 ^ C.size ≤ 8 := Nat.pow_le_pow_right (by decide) hs
  have falseGates := saturated_false_gates C rows rows_injective hrow cap
  have bare (i : Fin 4) : ∃ g : Fin C.size,
      (∃ a ∈ C.leftVars g, a ∈ sample i) ∧ (∃ b ∈ C.rightVars g, b ∈ sample i) :=
    bare_gate_of_output C rows rows_cover (fun k => (hrow k).1) (sample i)
      ((hrow (anchor i)).2 (vertex i) (extension_vertex i))
  let gate (i : Fin 4) := Classical.choose (bare i)
  have inj : Function.Injective gate := by
    intro i j he
    by_contra hij
    obtain ⟨⟨a, hal, hai⟩, ⟨b, hbr, hbi⟩⟩ := Classical.choose_spec (bare i)
    obtain ⟨⟨c, hcl, hcj⟩, ⟨d, hdr, hdj⟩⟩ := Classical.choose_spec (bare j)
    obtain ⟨k, hkL, hkR⟩ := crosses i j a b c d hij hai hbi hcj hdj
    change c ∈ C.leftVars (gate j) at hcl
    change d ∈ C.rightVars (gate j) at hdr
    rw [← he] at hcl hdr
    have hl : ∃ v ∈ C.leftVars (gate i), v ∈ rows k := by
      rcases hkL with hka | hkc
      · exact ⟨a, hal, hka⟩
      · exact ⟨c, hcl, hkc⟩
    have hr : ∃ v ∈ C.rightVars (gate i), v ∈ rows k := by
      rcases hkR with hkb | hkd
      · exact ⟨b, hbr, hkb⟩
      · exact ⟨d, hdr, hkd⟩
    have ht := bare_sides_trigger C (rows k) (gate i) hl hr
    rw [falseGates k (gate i)] at ht
    contradiction
  have hcount := Fintype.card_le_of_injective gate inj
  simpa using (show ¬ 4 ≤ C.size by omega) (by simpa using hcount)

end PEqualNP.Outside.L_meta_137111

open PEqualNP.Outside.L_meta_137111 in
theorem PEqualNP.Outside.L_meta_137111 :
  ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b =>
      (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0) ∨
      (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨
      (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨
      (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨
      (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨
      (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨
      (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨
      (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨
      (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨
      (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨
      (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)
     ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧
       ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧
         (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) →
       C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, hsize, hall⟩
  exact lower C hsize (fun i => hall (rows i) (rows_maximal i))
