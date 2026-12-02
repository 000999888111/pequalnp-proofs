import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_1318

open PEqualNP.CircuitLowerBounds

theorem getD_snoc {α : Type} (l : List α) (a dflt : α) (i : ℕ) :
    (l ++ [a]).getD i dflt =
      if i < l.length then l.getD i dflt else if i = l.length then a else dflt := by
  by_cases h : i < l.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h, h]
  · by_cases h2 : i = l.length
    · subst h2; simp [List.getD_eq_getElem?_getD]
    · have h3 : l.length ≤ i := not_lt.mp h
      have h4 : l.length < i := lt_of_le_of_ne h3 (Ne.symm h2)
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h3, h, h2]
      have : i - l.length ≠ 0 := by omega
      rcases Nat.exists_eq_succ_of_ne_zero this with ⟨k, hk⟩
      rw [hk]
      simp

theorem foldr_max_le (l : List ℕ) (k : ℕ) (h : l.foldr max 0 ≤ k) : ∀ x ∈ l, x ≤ k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    intro x hx
    simp only [List.foldr_cons, max_le_iff] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx

/-- The invariant on the families of wire lists, one list per input `z`, and the degree list. -/
def Inv (W : (Fin 2 → Bool) → List Bool) (d : List ℕ) : Prop :=
  (∀ z, (W z).length = d.length) ∧
  (∀ i, d.getD i 0 = 0 → ∀ z z', (W z).getD i false = (W z').getD i false) ∧
  (∀ i, d.getD i 0 ≤ 1 → ∀ z, (W z).getD i false = true →
      ∃ z' : Fin 2 → Bool, (∀ j, z' j = true → z j = true) ∧
        (∀ j k, z' j = true → z' k = true → j = k) ∧ (W z').getD i false = true)

theorem step (W : (Fin 2 → Bool) → List Bool) (d : List ℕ) (g : Gate) (hI : Inv W d)
    (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (hlen : g.inputs.length ≤ 2) :
    Inv (fun z => W z ++ [g.op.eval (g.inputs.map fun i => (W z).getD i false)])
      (d ++ [g.lineDegree d]) := by
  obtain ⟨hL, hC, hLow⟩ := hI
  have hconst : g.lineDegree d = 0 → ∀ z z', g.op.eval (g.inputs.map fun i => (W z).getD i false)
      = g.op.eval (g.inputs.map fun i => (W z').getD i false) := by
    intro h z z'
    have hmap : (g.inputs.map fun i => (W z).getD i false)
        = (g.inputs.map fun i => (W z').getD i false) := by
      apply List.map_congr_left
      intro a ha
      apply hC
      rcases hop with hop | hop
      · simp only [Gate.lineDegree, if_pos hop] at h
        have := (List.sum_eq_zero_iff.mp h) (d.getD a 0) (List.mem_map.mpr ⟨a, ha, rfl⟩)
        exact this
      · simp only [Gate.lineDegree] at h
        rw [if_neg (by rw [hop]; intro e; cases e)] at h
        have := foldr_max_le _ 0 (le_of_eq h) (d.getD a 0) (List.mem_map.mpr ⟨a, ha, rfl⟩)
        omega
    rw [hmap]
  have hlow : g.lineDegree d ≤ 1 → ∀ z, g.op.eval (g.inputs.map fun i => (W z).getD i false) = true →
      ∃ z' : Fin 2 → Bool, (∀ j, z' j = true → z j = true) ∧
        (∀ j k, z' j = true → z' k = true → j = k) ∧
        g.op.eval (g.inputs.map fun i => (W z').getD i false) = true := by
    intro h z hz
    rcases hop with hop | hop
    · simp only [Gate.lineDegree, if_pos hop] at h
      rw [hop] at hz ⊢
      rcases hins : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
      · refine ⟨fun _ => false, by simp, by simp, ?_⟩
        simp [GateOp.eval]
      · rw [hins] at h hz
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
          Bool.and_true, id] at hz ⊢
        obtain ⟨z', h1, h2, h3⟩ := hLow a h z hz
        exact ⟨z', h1, h2, h3⟩
      · rw [hins] at h hz
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
          Bool.and_true, id, Bool.and_eq_true] at hz ⊢
        by_cases ha : d.getD a 0 = 0
        · obtain ⟨z', h1, h2, h3⟩ := hLow b (by omega) z hz.2
          refine ⟨z', h1, h2, ?_⟩
          rw [← hC a ha z z', h3]
          simpa using hz.1
        · have hb : d.getD b 0 = 0 := by omega
          obtain ⟨z', h1, h2, h3⟩ := hLow a (by omega) z hz.1
          refine ⟨z', h1, h2, ?_⟩
          rw [← hC b hb z z', h3]
          simpa using hz.2
      · rw [hins] at hlen
        simp at hlen
    · simp only [Gate.lineDegree] at h
      rw [if_neg (by rw [hop]; intro e; cases e)] at h
      have hall := foldr_max_le _ 1 h
      rw [hop] at hz ⊢
      simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id] at hz ⊢
      obtain ⟨a, ha, hva⟩ := hz
      obtain ⟨z', h1, h2, h3⟩ := hLow a (hall _ (List.mem_map.mpr ⟨a, ha, rfl⟩)) z hva
      exact ⟨z', h1, h2, a, ha, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · intro z; simp [hL z]
  · intro i hi z z'
    by_cases h1 : i < d.length
    · simp only [getD_snoc, hL z, hL z', if_pos h1] at hi ⊢
      exact hC i hi z z'
    · by_cases h2 : i = d.length
      · subst h2
        simp only [getD_snoc, hL z, hL z', lt_self_iff_false, if_false, if_true] at hi ⊢
        exact hconst hi z z'
      · rw [getD_snoc, getD_snoc, hL z, hL z']
        simp only [h1, h2, if_false]
  · intro i hi z hz
    by_cases h1 : i < d.length
    · simp only [getD_snoc, hL z, if_pos h1] at hi hz
      obtain ⟨z', e1, e2, e3⟩ := hLow i hi z hz
      refine ⟨z', e1, e2, ?_⟩
      simp only [getD_snoc, hL z', if_pos h1]
      exact e3
    · by_cases h2 : i = d.length
      · subst h2
        simp only [getD_snoc, hL z, lt_self_iff_false, if_false, if_true] at hi hz
        obtain ⟨z', e1, e2, e3⟩ := hlow hi z hz
        refine ⟨z', e1, e2, ?_⟩
        simp only [getD_snoc, hL z', lt_self_iff_false, if_false, if_true]
        exact e3
      · rw [getD_snoc, hL z, if_neg h1, if_neg h2] at hz
        exact absurd hz (by decide)

theorem foldInv (gs : List Gate)
    (hgs : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ∀ (W0 : (Fin 2 → Bool) → List Bool) (d0 : List ℕ), Inv W0 d0 →
      Inv (fun z => gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (W0 z)) (gs.foldl (fun d g => d ++ [g.lineDegree d]) d0) := by
  induction gs with
  | nil => intro W0 d0 h; exact h
  | cons g t ih =>
    intro W0 d0 h0
    simp only [List.foldl_cons]
    exact ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) _ _
      (step W0 d0 g h0 (hgs g (List.mem_cons_self)).1 (hgs g (List.mem_cons_self)).2)

theorem initInv : Inv (fun z => List.ofFn z) [1, 1] := by
  refine ⟨?_, ?_, ?_⟩
  · intro z; simp
  · intro i hi z z'
    have h2 : 2 ≤ i := by
      by_contra h
      push_neg at h
      interval_cases i <;> simp at hi
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
  · intro i hi z hz
    have hi2 : i < 2 := by
      by_contra h
      push_neg at h
      rw [List.getD_eq_default _ _ (by simp; omega)] at hz
      simp at hz
    have hv : (List.ofFn z).getD i false = z ⟨i, hi2⟩ := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi2)]
      simp only [List.getElem_ofFn]
    rw [hv] at hz
    refine ⟨fun k => decide (k = ⟨i, hi2⟩), ?_, ?_, ?_⟩
    · intro j hj
      simp at hj
      rw [hj]
      exact hz
    · intro j k hj hk
      simp at hj hk
      rw [hj, hk]
    · show (List.ofFn fun k : Fin 2 => decide (k = ⟨i, hi2⟩)).getD i false = true
      rw [List.getD_eq_getElem _ _ (by simpa using hi2)]
      simp only [List.getElem_ofFn]
      simp [Fin.ext_iff]

end PEqualNP.Outside.L_meta_1318

theorem PEqualNP.Outside.L_meta_1318 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → PEqualNP.CircuitLowerBounds.HasLineDegree 2 (Finset.Ico 0 2) C 1 → ¬ (∀ z : Fin 2 → Bool, PEqualNP.MetaComplexity.circuitFun 2 C z = (z 0 && z 1)) := by
  intro C hC hdeg hall
  have hgs : ∀ g ∈ C.gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    obtain ⟨h1, h2⟩ := hC g hg
    refine ⟨?_, h2⟩
    simpa using h1
  have hd0 : ((List.range 2).map fun i => if i ∈ Finset.Ico 0 2 then 1 else 0) = [1, 1] := by
    decide
  have key := PEqualNP.Outside.L_meta_1318.foldInv C.gates hgs (fun z => List.ofFn z) [1, 1]
    PEqualNP.Outside.L_meta_1318.initInv
  have hdeg' : (C.gates.foldl (fun d g => d ++ [g.lineDegree d]) [1, 1]).getD C.output 0 ≤ 1 := by
    have := hdeg
    unfold PEqualNP.CircuitLowerBounds.HasLineDegree PEqualNP.CircuitLowerBounds.Circuit.lineDeg
      PEqualNP.CircuitLowerBounds.Circuit.lineDegrees at this
    rw [hd0] at this
    exact this
  obtain ⟨z', e1, e2, e3⟩ := key.2.2 C.output hdeg' (fun _ => true) (by
    have := hall (fun _ => true)
    simpa [PEqualNP.MetaComplexity.circuitFun, PEqualNP.CircuitLowerBounds.Circuit.eval,
      PEqualNP.CircuitLowerBounds.Circuit.wires] using this)
  have h3 := hall z'
  simp only [PEqualNP.MetaComplexity.circuitFun, PEqualNP.CircuitLowerBounds.Circuit.eval,
    PEqualNP.CircuitLowerBounds.Circuit.wires] at h3
  rw [e3] at h3
  by_cases a0 : z' 0 = true
  · by_cases a1 : z' 1 = true
    · have := e2 0 1 a0 a1
      exact absurd this (by decide)
    · simp [a0] at h3
      simp at a1
      simp [a1] at h3
  · simp at a0
    simp [a0] at h3
