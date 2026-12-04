import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_138763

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

-- Seven maximal false inputs require seven disjoint choices. An active gate
-- on a false input leaves its choice free and therefore consumes a spare choice.
private lemma choices {n : Nat} (C : AndCountCircuit n)
    (rows : Fin 7 → Finset (Fin n)) (distinct : Function.Injective rows)
    (h : ∀ i, C.eval (rows i) = false ∧
      ∀ v ∉ rows i, C.eval (insert v (rows i)) = true) (hs : C.size ≤ 3) :
    C.size = 3 ∧ ∀ (a b : Fin 7) (i j : Fin C.size),
      C.gateVal (rows a) i = true → C.gateVal (rows b) j = true → a = b ∧ i = j := by
  classical
  let fingerprint (a : Fin 7) := chooseSide C (rows a)
  have legal (a : Fin 7) : LegalChoice C (rows a) (fingerprint a) := chosen_false C (rows a)
  have inj : Function.Injective fingerprint := by
    intro a b he
    exact same_choice C rows distinct h a b (fingerprint a) (legal a) (he.symm ▸ legal b)
  have hcard : 7 ≤ 2 ^ C.size := by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective fingerprint inj
  have full : C.size = 3 := by
    by_contra hn
    have small : C.size ≤ 2 := by omega
    have : 2 ^ C.size ≤ 4 := Nat.pow_le_pow_right (by decide) small
    omega
  refine ⟨full, ?_⟩
  intro a b i j hi hj
  let flip (r : Fin 7) (g w : Fin C.size) :=
    if w = g then !(fingerprint r w) else fingerprint r w
  have flipLegal (r : Fin 7) (g : Fin C.size) (hg : C.gateVal (rows r) g = true) :
      LegalChoice C (rows r) (flip r g) := by
    intro w hw
    by_cases hwg : w = g
    · subst w
      simp [hg] at hw
    · simpa [flip, hwg] using legal r w hw
  let base := Finset.univ.image fingerprint
  have outside (r : Fin 7) (g : Fin C.size) (hg : C.gateVal (rows r) g = true) :
      flip r g ∉ base := by
    intro hm
    obtain ⟨s, _, he⟩ := Finset.mem_image.mp hm
    have hrs := same_choice C rows distinct h r s (flip r g) (flipLegal r g hg)
      (he ▸ legal s)
    subst s
    have hd := congrFun he g
    cases e : fingerprint r g <;> simp [flip, e] at hd
  have eqFlip : flip a i = flip b j := by
    by_contra hd
    have hbase : base.card = 7 := by
      simp [base, Finset.card_image_of_injective _ inj]
    have hcount : (insert (flip a i) (insert (flip b j) base)).card = 9 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem (outside b j hj), hbase]
      simpa [Finset.mem_insert, hd] using outside a i hi
    have hc := Finset.card_le_univ (insert (flip a i) (insert (flip b j) base))
    simp [full, hcount] at hc
  have e := same_choice C rows distinct h a b (flip a i) (flipLegal a i hi)
    (eqFlip.symm ▸ flipLegal b j hj)
  refine ⟨e, ?_⟩
  subst b
  by_contra hd
  have hh := congrFun eqFlip i
  cases v : fingerprint a i <;> simp [flip, hd, v] at hh

private def rows : Fin 7 → Finset (Fin 8) :=
  ![{0, 1, 2}, {1, 2, 3}, {0, 1, 4}, {3, 5}, {4, 5}, {0, 2, 6}, {0, 1, 7}]

private def anchor : Fin 9 → Fin 7 :=
  ![1, 2, 3, 3, 4, 4, 5, 6, 6]

private def vertex : Fin 9 → Fin 8 :=
  ![0, 2, 1, 2, 0, 3, 1, 2, 4]

private def sample (i : Fin 9) : Finset (Fin 8) := insert (vertex i) (rows (anchor i))

private def adjacency (a b : Fin 8) : Prop :=
  (a.val = 0 ∧ b.val = 3) ∨
  (a.val = 3 ∧ b.val = 0) ∨
  (a.val = 0 ∧ b.val = 5) ∨
  (a.val = 5 ∧ b.val = 0) ∨
  (a.val = 1 ∧ b.val = 5) ∨
  (a.val = 5 ∧ b.val = 1) ∨
  (a.val = 1 ∧ b.val = 6) ∨
  (a.val = 6 ∧ b.val = 1) ∨
  (a.val = 2 ∧ b.val = 4) ∨
  (a.val = 4 ∧ b.val = 2) ∨
  (a.val = 2 ∧ b.val = 5) ∨
  (a.val = 5 ∧ b.val = 2) ∨
  (a.val = 2 ∧ b.val = 7) ∨
  (a.val = 7 ∧ b.val = 2) ∨
  (a.val = 3 ∧ b.val = 4) ∨
  (a.val = 4 ∧ b.val = 3) ∨
  (a.val = 3 ∧ b.val = 6) ∨
  (a.val = 6 ∧ b.val = 3) ∨
  (a.val = 3 ∧ b.val = 7) ∨
  (a.val = 7 ∧ b.val = 3) ∨
  (a.val = 4 ∧ b.val = 6) ∨
  (a.val = 6 ∧ b.val = 4) ∨
  (a.val = 4 ∧ b.val = 7) ∨
  (a.val = 7 ∧ b.val = 4) ∨
  (a.val = 5 ∧ b.val = 6) ∨
  (a.val = 6 ∧ b.val = 5) ∨
  (a.val = 5 ∧ b.val = 7) ∨
  (a.val = 7 ∧ b.val = 5) ∨
  (a.val = 6 ∧ b.val = 7) ∨
  (a.val = 7 ∧ b.val = 6)

private def projected (m : BitVec 7) : BitVec 9 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45, 45, 0, 0, 45, 45,
    0, 0, 0, 0, 306, 306, 306, 306, 60, 60, 61, 61, 318, 318, 319, 319,
    64, 64, 64, 203, 64, 64, 64, 203, 64, 64, 109, 239, 64, 64, 109, 239,
    64, 64, 64, 203, 370, 370, 370, 507, 124, 124, 125, 255, 382, 382, 383, 511,
    384, 384, 384, 384, 384, 384, 384, 455, 384, 384, 429, 429, 384, 384, 429, 495,
    384, 384, 384, 384, 434, 434, 434, 503, 444, 444, 445, 445, 446, 446, 447, 511,
    448, 448, 448, 459, 448, 467, 448, 479, 448, 448, 493, 495, 448, 467, 493, 511,
    448, 448, 448, 459, 498, 499, 498, 511, 508, 508, 509, 511, 510, 511, 511, 511] : Array (BitVec 9))[m.toNat]!

private def safe : List (BitVec 9) :=
  [0, 1, 2, 4, 8, 10, 16, 17, 28, 32, 33, 34, 64, 68, 128, 130,
    136, 138, 162, 256, 258, 266, 288, 290, 384]

private def near : List (BitVec 9) :=
  [0, 1, 2, 4, 5, 8, 9, 10, 11, 13, 16, 17, 28, 29, 32, 33,
    34, 37, 41, 44, 45, 46, 48, 49, 50, 52, 56, 60, 64, 65, 66, 68,
    69, 72, 74, 80, 81, 92, 96, 97, 98, 101, 108, 116, 128, 130, 136, 137,
    138, 139, 162, 172, 174, 178, 192, 194, 200, 202, 226, 256, 258, 262, 266, 267,
    274, 275, 286, 288, 290, 300, 302, 304, 306, 320, 322, 326, 330, 352, 354, 384,
    385, 386, 388, 392, 394, 400, 401, 412, 416, 417, 418, 425, 440, 448, 452]

private lemma rows_injective : Function.Injective rows := by
  unfold Function.Injective
  decide +kernel

private lemma rows_cover : ∀ v : Fin 8, ∃ i : Fin 7, v ∈ rows i := by
  decide +kernel

private lemma extension_vertex : ∀ i, vertex i ∉ rows (anchor i) := by
  decide +kernel

private lemma rows_maximal : ∀ i : Fin 7,
    (∀ a ∈ rows i, ∀ b ∈ rows i, ¬ adjacency a b) ∧
      (∀ u : Fin 8, u ∉ rows i → ∃ a ∈ rows i, adjacency u a) := by
  letI : DecidableRel adjacency := fun a b => by unfold adjacency; infer_instance
  have independent : ∀ (i : Fin 7) (a b : Fin 8),
      a ∈ rows i → b ∈ rows i → ¬ adjacency a b := by decide
  have maximal : ∀ (i : Fin 7) (u : Fin 8), u ∉ rows i →
      ((rows i).filter (adjacency u)).Nonempty := by decide
  intro i
  refine ⟨fun a ha b hb => independent i a b ha hb, ?_⟩
  intro u hu
  obtain ⟨a, ha⟩ := maximal i u hu
  exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩

private def word {n : Nat} (p : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn p)).cast (by simp)

private lemma get_word {n : Nat} (p : Fin n → Bool) (i : Fin n) :
    (word p).getLsbD i.val = p i := by
  have hi : i.val < (List.ofFn p).length := by simpa using i.isLt
  rw [word, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem (List.ofFn p) false hi, List.getElem_ofFn]

private def hits (B A : Finset (Fin 8)) : Prop := ∃ v ∈ B, v ∈ A

private instance (B A : Finset (Fin 8)) : Decidable (hits B A) := by
  unfold hits
  infer_instance

private def negWord (B : Finset (Fin 8)) : BitVec 7 :=
  word (fun i => decide (hits B (rows i)))

private def posWord (B : Finset (Fin 8)) : BitVec 9 :=
  word (fun i => decide (hits B (sample i)))

private def saturate (m : BitVec 7) : Finset (Fin 8) :=
  Finset.univ.filter (fun v => (negWord {v} &&& m) = negWord {v})

private lemma subset_saturate (B : Finset (Fin 8)) : B ⊆ saturate (negWord B) := by
  intro v hv
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and]
  let t : Fin 7 := ⟨i, hi⟩
  have eq (A : Finset (Fin 8)) : (negWord A).getLsbD i = decide (hits A (rows t)) :=
    get_word _ t
  rw [eq, eq]
  cases h : decide (hits {v} (rows t))
  · rfl
  · obtain ⟨w, hw, hrow⟩ := of_decide_eq_true h
    have e : w = v := Finset.mem_singleton.mp hw
    simp [show hits B (rows t) from ⟨w, e.symm ▸ hv, hrow⟩]

set_option maxHeartbeats 6000000 in
private lemma projected_eq : ∀ m : BitVec 7, projected m = posWord (saturate m) := by
  decide +kernel

private def small (m : BitVec 7) : Bool := (m &&& (m - 1)) == 0

set_option maxHeartbeats 6000000 in
private lemma small_of_unique : ∀ m : BitVec 7,
    (∀ a b : Fin 7, m.getLsbD a.val = true → m.getLsbD b.val = true → a = b) →
    small m = true := by
  decide +kernel

private lemma exists_bit : ∀ m : BitVec 7, m ≠ 0 →
    ∃ a : Fin 7, m.getLsbD a.val = true := by
  decide +kernel

-- Only the seven negative row hits matter for each OR input. The table
-- records the positive sample hits after expanding each input as far as
-- those negative hits permit.
private def checkPair (a b : BitVec 7) : Bool :=
  let p := projected a &&& projected b
  (!(a &&& b == 0) || safe.contains p) &&
    (!(small (a &&& b)) || near.contains p)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma check_pairs :
    (List.finRange 128).all (fun a =>
      (List.finRange 128).all (fun b => checkPair (BitVec.ofFin a) (BitVec.ofFin b))) = true := by
  decide +kernel

private lemma pair_codes (a b : BitVec 7) :
    (a &&& b = 0 → projected a &&& projected b ∈ safe) ∧
    (small (a &&& b) = true → projected a &&& projected b ∈ near) := by
  have ha := List.all_eq_true.mp check_pairs a.toFin (List.mem_finRange _)
  have hab : checkPair a b = true :=
    List.all_eq_true.mp ha b.toFin (List.mem_finRange _)
  simp only [checkPair, Bool.and_eq_true] at hab
  exact ⟨fun h => by simpa [h] using hab.1, fun h => by simpa [h] using hab.2⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private lemma check_cover :
    safe.all (fun a => safe.all (fun b => near.all (fun c =>
      (a ||| b ||| c) != (511 : BitVec 9)))) = true := by
  decide +kernel

private lemma no_cover (a : BitVec 9) (ha : a ∈ safe) (b : BitVec 9) (hb : b ∈ safe)
    (c : BitVec 9) (hc : c ∈ near) : a ||| b ||| c ≠ (511 : BitVec 9) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check_cover a ha) b hb) c hc
  simpa using h

private lemma get_full : ∀ t : Fin 9, (511 : BitVec 9).getLsbD t.val = true := by
  decide +kernel
private lemma lower (C : AndCountCircuit 8) (hs : C.size ≤ 3)
    (hrow : ∀ i, C.eval (rows i) = false ∧
      ∀ v ∉ rows i, C.eval (insert v (rows i)) = true) : False := by
  obtain ⟨hsize, unique⟩ := choices C rows rows_injective hrow hs
  let neg (g : Fin C.size) := negWord (C.leftVars g) &&& negWord (C.rightVars g)
  let pos (g : Fin C.size) :=
    projected (negWord (C.leftVars g)) &&& projected (negWord (C.rightVars g))
  have triggers (g : Fin C.size) (r : Fin 7) (h : (neg g).getLsbD r.val = true) :
      C.gateVal (rows r) g = true := by
    simp only [neg, BitVec.getLsbD_and, Bool.and_eq_true, negWord, get_word,
      decide_eq_true_eq] at h
    exact bare_sides_trigger C (rows r) g h.1 h.2
  have narrow (g : Fin C.size) : pos g ∈ near :=
    (pair_codes _ _).2 (small_of_unique _ (fun a b ha hb =>
      (unique a b g g (triggers g a ha) (triggers g b hb)).1))
  have oneDirty (a b : Fin C.size) (ha : neg a ≠ 0) (hb : neg b ≠ 0) : a = b := by
    obtain ⟨r, hr⟩ := exists_bit (neg a) ha
    obtain ⟨s, hs⟩ := exists_bit (neg b) hb
    exact (unique r s a b (triggers a r hr) (triggers b s hs)).2
  have covers (t : Fin 9) : ∃ g, (pos g).getLsbD t.val = true := by
    obtain ⟨g, ⟨a, ha, hat⟩, ⟨b, hb, hbt⟩⟩ :=
      bare_gate_of_output C rows rows_cover (fun k => (hrow k).1) (sample t)
        ((hrow (anchor t)).2 (vertex t) (extension_vertex t))
    refine ⟨g, ?_⟩
    simp only [pos, BitVec.getLsbD_and, Bool.and_eq_true, projected_eq, posWord, get_word,
      decide_eq_true_eq]
    exact ⟨⟨a, subset_saturate _ ha, hat⟩, ⟨b, subset_saturate _ hb, hbt⟩⟩
  let g0 : Fin C.size := ⟨0, by omega⟩
  let g1 : Fin C.size := ⟨1, by omega⟩
  let g2 : Fin C.size := ⟨2, by omega⟩
  have different01 : g0 ≠ g1 := fun e => by cases congrArg Fin.val e
  have different02 : g0 ≠ g2 := fun e => by cases congrArg Fin.val e
  have different12 : g1 ≠ g2 := fun e => by cases congrArg Fin.val e
  have allGates (g : Fin C.size) : g = g0 ∨ g = g1 ∨ g = g2 := by
    have hg := g.isLt
    have e : g.val = 0 ∨ g.val = 1 ∨ g.val = 2 := by omega
    rcases e with e | e | e
    · exact Or.inl (Fin.ext e)
    · exact Or.inr (Or.inl (Fin.ext e))
    · exact Or.inr (Or.inr (Fin.ext e))
  have contradictionOf (a b c : Fin C.size) (ha : neg a = 0) (hb : neg b = 0)
      (all : ∀ g, g = a ∨ g = b ∨ g = c) : False := by
    apply no_cover (pos a) ((pair_codes _ _).1 ha) (pos b) ((pair_codes _ _).1 hb)
      (pos c) (narrow c)
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let t : Fin 9 := ⟨i, hi⟩
    rw [show (511 : BitVec 9).getLsbD i = true from get_full t]
    simp only [BitVec.getLsbD_or]
    obtain ⟨g, hg⟩ := covers t
    change (pos g).getLsbD i = true at hg
    rcases all g with rfl | rfl | rfl <;> simp [hg]
  by_cases h0 : neg g0 = 0
  · by_cases h1 : neg g1 = 0
    · exact contradictionOf g0 g1 g2 h0 h1 allGates
    · have h2 : neg g2 = 0 := by
        by_contra hn
        exact different12 (oneDirty _ _ h1 hn)
      exact contradictionOf g0 g2 g1 h0 h2 (fun g => by
        rcases allGates g with h | h | h <;> simp [h])
  · have h1 : neg g1 = 0 := by
      by_contra hn
      exact different01 (oneDirty _ _ h0 hn)
    have h2 : neg g2 = 0 := by
      by_contra hn
      exact different02 (oneDirty _ _ h0 hn)
    exact contradictionOf g1 g2 g0 h1 h2 (fun g => by
      rcases allGates g with h | h | h <;> simp [h])

end PEqualNP.Outside.L_meta_138763

open PEqualNP.Outside.L_meta_138763 in
theorem PEqualNP.Outside.L_meta_138763 :
  ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨
      (a.val = 3 ∧ b.val = 0) ∨
      (a.val = 0 ∧ b.val = 5) ∨
      (a.val = 5 ∧ b.val = 0) ∨
      (a.val = 1 ∧ b.val = 5) ∨
      (a.val = 5 ∧ b.val = 1) ∨
      (a.val = 1 ∧ b.val = 6) ∨
      (a.val = 6 ∧ b.val = 1) ∨
      (a.val = 2 ∧ b.val = 4) ∨
      (a.val = 4 ∧ b.val = 2) ∨
      (a.val = 2 ∧ b.val = 5) ∨
      (a.val = 5 ∧ b.val = 2) ∨
      (a.val = 2 ∧ b.val = 7) ∨
      (a.val = 7 ∧ b.val = 2) ∨
      (a.val = 3 ∧ b.val = 4) ∨
      (a.val = 4 ∧ b.val = 3) ∨
      (a.val = 3 ∧ b.val = 6) ∨
      (a.val = 6 ∧ b.val = 3) ∨
      (a.val = 3 ∧ b.val = 7) ∨
      (a.val = 7 ∧ b.val = 3) ∨
      (a.val = 4 ∧ b.val = 6) ∨
      (a.val = 6 ∧ b.val = 4) ∨
      (a.val = 4 ∧ b.val = 7) ∨
      (a.val = 7 ∧ b.val = 4) ∨
      (a.val = 5 ∧ b.val = 6) ∨
      (a.val = 6 ∧ b.val = 5) ∨
      (a.val = 5 ∧ b.val = 7) ∨
      (a.val = 7 ∧ b.val = 5) ∨
      (a.val = 6 ∧ b.val = 7) ∨
      (a.val = 7 ∧ b.val = 6)
     ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧
       ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧
         (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) →
       C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, hsize, hall⟩
  exact lower C hsize (fun i => hall (rows i) (rows_maximal i))
