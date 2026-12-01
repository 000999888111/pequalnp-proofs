import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_118553_aux

open PEqualNP.CircuitLowerBounds

def charge : GateOp → ℕ
  | .not => 0
  | _ => 1

def charges : List Gate → ℕ
  | [] => 0
  | g :: gs => charge g.op + charges gs

def readInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def agrees (S : Finset ℕ) (a b : List Bool) : Prop :=
  ∀ i ∈ S, a.getD i false = b.getD i false

def extend (g : Gate) (a : List Bool) : List Bool :=
  a ++ [g.op.eval (g.inputs.map fun i => a.getD i false)]

theorem charges_le (gs : List Gate) : charges gs ≤ gs.length := by
  induction gs with
  | nil => simp [charges]
  | cons g gs ih =>
    have c : charge g.op ≤ 1 := by cases g.op <;> simp [charge]
    simp only [charges, List.length_cons]
    omega

theorem charges_lt_of_not {gs : List Gate} {g : Gate} (mem : g ∈ gs)
    (neg : g.op = .not) : charges gs < gs.length := by
  induction gs with
  | nil => simp at mem
  | cons h hs ih =>
    simp only [charges, List.length_cons]
    rcases List.mem_cons.mp mem with same | tail
    · subst h
      rw [neg]
      have bound := charges_le hs
      simp [charge]
      omega
    · have bound := ih tail
      have c : charge h.op ≤ 1 := by cases h.op <;> simp [charge]
      omega

theorem read_card (g : Gate) (h : g.inputs.length ≤ 2) :
    (readInputs g).toFinset.card ≤ 1 + charge g.op := by
  refine (List.toFinset_card_le (readInputs g)).trans ?_
  cases e : g.op <;> simp_all [readInputs, charge, List.length_take]

theorem gate_eq (g : Gate) (a b : List Bool) (h : agrees (readInputs g).toFinset a b) :
    g.op.eval (g.inputs.map fun i => a.getD i false) =
      g.op.eval (g.inputs.map fun i => b.getD i false) := by
  obtain ⟨op, pins⟩ := g
  cases op with
  | not =>
    cases pins with
    | nil => rfl
    | cons i pins =>
      have atHead : a.getD i false = b.getD i false := h i (by simp [readInputs])
      change (!(a.getD i false)) = (!(b.getD i false))
      rw [atHead]
  | and | or | mod | maj =>
    have mapped : (pins.map fun i => a.getD i false) = pins.map (fun i => b.getD i false) :=
      List.map_congr_left (fun i hi => h i (by simpa [readInputs] using hi))
    exact congrArg _ mapped

theorem getD_extend_other (g : Gate) (a : List Bool) (i : ℕ) (h : i ≠ a.length) :
    (extend g a).getD i false = a.getD i false := by
  by_cases small : i < a.length
  · exact List.getD_append _ _ _ _ small
  · have le : a.length + 1 ≤ i := by omega
    have wireLength : (extend g a).length = a.length + 1 := by simp [extend]
    rw [List.getD_eq_default (extend g a) false (by omega),
        List.getD_eq_default a false (by omega)]

theorem extend_support (g : Gate) (n : ℕ) (T : Finset ℕ) (h : g.inputs.length ≤ 2) :
    ∃ S : Finset ℕ, S.card ≤ T.card + charge g.op ∧
      ∀ a b : List Bool, a.length = n → b.length = n → agrees S a b →
        agrees T (extend g a) (extend g b) := by
  by_cases hn : n ∈ T
  · refine ⟨T.erase n ∪ (readInputs g).toFinset, ?_, ?_⟩
    · have joined := Finset.card_union_le (T.erase n) (readInputs g).toFinset
      have erased := Finset.card_erase_add_one hn
      have read := read_card g h
      omega
    · intro a b ha hb eq i hi
      by_cases he : i = n
      · subst i
        have sub : agrees (readInputs g).toFinset a b :=
          fun j hj => eq j (Finset.mem_union_right _ hj)
        have eqValue := gate_eq g a b sub
        have left : (extend g a).getD n false =
            g.op.eval (g.inputs.map fun j => a.getD j false) := by rw [← ha]; simp [extend]
        have right : (extend g b).getD n false =
            g.op.eval (g.inputs.map fun j => b.getD j false) := by rw [← hb]; simp [extend]
        rw [left, right, eqValue]
      · rw [getD_extend_other g a i (by rwa [ha]), getD_extend_other g b i (by rwa [hb])]
        exact eq i (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨he, hi⟩))
  · refine ⟨T, by omega, ?_⟩
    intro a b ha hb eq i hi
    have he : i ≠ n := fun e => hn (e ▸ hi)
    rw [getD_extend_other g a i (by rwa [ha]), getD_extend_other g b i (by rwa [hb])]
    exact eq i hi

theorem support (gs : List Gate) (n : ℕ) (T : Finset ℕ)
    (h : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    ∃ S : Finset ℕ, S.card ≤ T.card + charges gs ∧
      ∀ a b : List Bool, a.length = n → b.length = n → agrees S a b →
        agrees T ((⟨gs, 0⟩ : Circuit).wires a) ((⟨gs, 0⟩ : Circuit).wires b) := by
  induction gs generalizing n T with
  | nil =>
    exact ⟨T, by simp [charges], fun _ _ _ _ eq => eq⟩
  | cons g gs ih =>
    obtain ⟨R, hR, hr⟩ := ih (n + 1) T (fun a ha => h a (List.mem_cons_of_mem g ha))
    obtain ⟨S, hS, hs⟩ := extend_support g n R (h g (List.mem_cons_self))
    refine ⟨S, by simp only [charges]; omega, ?_⟩
    intro a b ha hb eq
    exact hr (extend g a) (extend g b) (by simp [extend, ha]) (by simp [extend, hb])
      (hs a b ha hb eq)

theorem input_agreement {n : ℕ} (S : Finset ℕ) (a b : Fin n → Bool)
    (h : ∀ i : Fin n, i.val ∈ S → a i = b i) :
    agrees S (List.ofFn a) (List.ofFn b) := by
  intro i hi
  by_cases small : i < n
  · simpa [List.getD_eq_getElem, small] using h ⟨i, small⟩ hi
  · rw [List.getD_eq_default (List.ofFn a) false (by simpa using Nat.le_of_not_gt small),
        List.getD_eq_default (List.ofFn b) false (by simpa using Nat.le_of_not_gt small)]

theorem essential_charges {n : ℕ} {f : (Fin n → Bool) → Bool} {C : Circuit}
    (fanin : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (computes : ∀ x, C.eval (List.ofFn x) = f x)
    (essential : ∀ i : Fin n, ∃ a b : Fin n → Bool,
      (∀ j : Fin n, j ≠ i → a j = b j) ∧ f a ≠ f b) :
    n ≤ 1 + charges C.gates := by
  obtain ⟨S, bound, preserved⟩ := support C.gates n {C.output} fanin
  have each : ∀ i : Fin n, i.val ∈ S := by
    intro i
    by_contra out
    obtain ⟨a, b, same, diff⟩ := essential i
    have eq := input_agreement S a b (fun j hj => same j (by
      rintro rfl
      exact out hj))
    have eval := preserved (List.ofFn a) (List.ofFn b) (by simp) (by simp)
      eq C.output (Finset.mem_singleton_self _)
    have eqResult : C.eval (List.ofFn a) = C.eval (List.ofFn b) := eval
    exact diff ((computes a).symm.trans (eqResult.trans (computes b)))
  have included : Finset.range n ⊆ S := fun i hi => each ⟨i, Finset.mem_range.mp hi⟩
  exact (by simpa using Finset.card_le_card included : n ≤ S.card).trans (by simpa using bound)

theorem compare {n : ℕ} {f : (Fin n → Bool) → Bool} (witness : Circuit)
    (witnessBasis : PEqualNP.NotPremium.MonoBasis2 witness.gates)
    (witnessSize : witness.gates.length ≤ n)
    (witnessComputes : ∀ x, witness.eval (List.ofFn x) = f x)
    (essential : ∀ i : Fin n, ∃ a b : Fin n → Bool,
      (∀ j : Fin n, j ≠ i → a j = b j) ∧ f a ≠ f b)
    (gates : List Gate) (o : ℕ) (basis : PEqualNP.NotPremium.Basis2 gates)
    (computes : ∀ x, (⟨gates, o⟩ : Circuit).eval (List.ofFn x) = f x) :
    ∃ (gs : List Gate) (out : ℕ), PEqualNP.NotPremium.MonoBasis2 gs ∧
      gs.length ≤ gates.length ∧ ∀ x, (⟨gs, out⟩ : Circuit).eval (List.ofFn x) = f x := by
  by_cases large : n ≤ gates.length
  · exact ⟨witness.gates, witness.output, witnessBasis, witnessSize.trans large, witnessComputes⟩
  · have lower := essential_charges (C := ⟨gates, o⟩) (fun g hg => (basis g hg).2)
      computes essential
    refine ⟨gates, o, ?_, le_rfl, computes⟩
    intro g hg
    rcases basis g hg with ⟨op, arity⟩
    refine ⟨?_, arity⟩
    rcases op with and | or | not
    · exact Or.inl and
    · exact Or.inr or
    · have shorter := charges_lt_of_not hg not
      change n ≤ 1 + charges gates at lower
      omega

def edges : List ℕ := [0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7]

def graphFn (x : Fin 8 → Bool) : Bool :=
  decide (∃ i < edges.length / 2,
    (List.ofFn x).getD (edges.getD (2 * i) 0) false = true ∧
    (List.ofFn x).getD (edges.getD (2 * i + 1) 0) false = true)

def chosen : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
     ⟨GateOp.or, [2, 3]⟩,
     ⟨GateOp.or, [5, 6]⟩,
     ⟨GateOp.or, [10, 7]⟩,
     ⟨GateOp.and, [8, 4]⟩,
     ⟨GateOp.or, [9, 8]⟩,
     ⟨GateOp.and, [13, 11]⟩,
     ⟨GateOp.or, [12, 14]⟩], 15⟩

theorem chosenBasis : PEqualNP.NotPremium.MonoBasis2 chosen.gates := by
  simp [PEqualNP.NotPremium.MonoBasis2, chosen]

set_option maxHeartbeats 4000000 in
theorem chosenValue : ∀ x : Fin 8 → Bool, chosen.eval (List.ofFn x) = graphFn x := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem edgeDepends : ∀ i : Fin 8, ∃ j : Fin 8,
    graphFn (fun k => decide (k = j)) = false ∧
    graphFn (fun k => decide (k = j ∨ k = i)) = true := by
  decide +kernel

theorem graphDepends (i : Fin 8) : ∃ a b : Fin 8 → Bool,
    (∀ j : Fin 8, j ≠ i → a j = b j) ∧ graphFn a ≠ graphFn b := by
  obtain ⟨j, off, on⟩ := edgeDepends i
  refine ⟨fun k => decide (k = j), fun k => decide (k = j ∨ k = i), ?_, ?_⟩
  · intro k other
    simp [other]
  · rw [off, on]
    decide

end PEqualNP.Outside.L_meta_118553_aux

open PEqualNP.Outside.L_meta_118553_aux

theorem PEqualNP.Outside.L_meta_118553 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gates o basis _ computes
  exact compare chosen chosenBasis (by decide) chosenValue graphDepends gates o basis computes
