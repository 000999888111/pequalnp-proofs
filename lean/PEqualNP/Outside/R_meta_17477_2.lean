import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_17477_2
    (hAnd19 :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        PEqualNP.MetaComplexity.Monotone2 x1 →
        (42 : ℕ) ≤ x1.output ∧ x1.output < (42 : ℕ) + x1.size →
        (∀ (x3 : Fin (42 : ℕ) → Bool), x1.eval (List.ofFn x3) = Bool.true ↔ ∃ (x4 x5 : Fin (42 : ℕ)), ↑x4 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x5 ∧ (↑x5 + (21 : ℕ) - ↑x4) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)] ∧ x3 x4 = Bool.true ∧ x3 x5 = Bool.true) →
        {x4 : Fin x1.gates.length | (x1.gates.get x4).op = PEqualNP.CircuitLowerBounds.GateOp.and}.ncard = (19 : ℕ) →
        False)
    (hAnd20 :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        PEqualNP.MetaComplexity.Monotone2 x1 →
        (42 : ℕ) ≤ x1.output ∧ x1.output < (42 : ℕ) + x1.size →
        (∀ (x3 : Fin (42 : ℕ) → Bool), x1.eval (List.ofFn x3) = Bool.true ↔ ∃ (x4 x5 : Fin (42 : ℕ)), ↑x4 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x5 ∧ (↑x5 + (21 : ℕ) - ↑x4) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)] ∧ x3 x4 = Bool.true ∧ x3 x5 = Bool.true) →
        {x4 : Fin x1.gates.length | (x1.gates.get x4).op = PEqualNP.CircuitLowerBounds.GateOp.and}.ncard = (20 : ℕ) →
        False) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x1 → (∀ (x3 : Fin (42 : ℕ) → Bool), x1.eval (List.ofFn x3) = Bool.true ↔ ∃ (x4 : Fin (42 : ℕ)) (x5 : Fin (42 : ℕ)), (↑x4, ↑x5) ∈ List.flatMap (fun (x6 : ℕ) => [(x6, (21 : ℕ) + (x6 + (20 : ℕ)) % (21 : ℕ)), (x6, (21 : ℕ) + x6), (x6, (21 : ℕ) + (x6 + (5 : ℕ)) % (21 : ℕ)), (x6, (21 : ℕ) + (x6 + (7 : ℕ)) % (21 : ℕ)), (x6, (21 : ℕ) + (x6 + (17 : ℕ)) % (21 : ℕ))]) (List.range (21 : ℕ)) ∧ x3 x4 = Bool.true ∧ x3 x5 = Bool.true) → (19 : ℕ) ≤ {x4 : Fin x1.gates.length | (x1.gates.get x4).op = PEqualNP.CircuitLowerBounds.GateOp.and}.ncard → {x5 : Fin x1.gates.length | (x1.gates.get x5).op = PEqualNP.CircuitLowerBounds.GateOp.and}.ncard ≤ (20 : ℕ) → (21 : ℕ) ≤ {x6 : Fin x1.gates.length | (x1.gates.get x6).op = PEqualNP.CircuitLowerBounds.GateOp.and}.ncard := by
  intro C hMono hSpec hGe19 hLe20
  have hEdgeIff : ∀ (a b : Fin (42 : ℕ)),
      ((↑a, ↑b) ∈ List.flatMap (fun (k : ℕ) => [(k, (21 : ℕ) + (k + (20 : ℕ)) % (21 : ℕ)), (k, (21 : ℕ) + k), (k, (21 : ℕ) + (k + (5 : ℕ)) % (21 : ℕ)), (k, (21 : ℕ) + (k + (7 : ℕ)) % (21 : ℕ)), (k, (21 : ℕ) + (k + (17 : ℕ)) % (21 : ℕ))]) (List.range (21 : ℕ))) ↔
      (↑a < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑b ∧ (↑b + (21 : ℕ) - ↑a) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) := by
    intro a b
    rw [List.mem_flatMap]
    have hbLt : b.val < (42 : ℕ) := b.isLt
    constructor
    · rintro ⟨k, hk, hmem⟩
      rw [List.mem_range] at hk
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨by omega, by omega, Or.inr (Or.inr (Or.inr (Or.inr (by omega))))⟩
      · exact ⟨by omega, by omega, Or.inl (by omega)⟩
      · exact ⟨by omega, by omega, Or.inr (Or.inl (by omega))⟩
      · exact ⟨by omega, by omega, Or.inr (Or.inr (Or.inl (by omega)))⟩
      · exact ⟨by omega, by omega, Or.inr (Or.inr (Or.inr (Or.inl (by omega))))⟩
    · rintro ⟨ha, hb, hmod⟩
      refine ⟨a.val, List.mem_range.mpr ha, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmod
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      rcases hmod with h0 | h5 | h7 | h17 | h20
      · exact Or.inr (Or.inl ⟨trivial, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨trivial, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, by omega⟩)))
      · exact Or.inl ⟨trivial, by omega⟩
  have hSpec' : ∀ (x3 : Fin (42 : ℕ) → Bool), C.eval (List.ofFn x3) = Bool.true ↔
      ∃ (x4 x5 : Fin (42 : ℕ)), ↑x4 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x5 ∧ (↑x5 + (21 : ℕ) - ↑x4) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)] ∧ x3 x4 = Bool.true ∧ x3 x5 = Bool.true := by
    intro f
    rw [hSpec f]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with ⟨a, b, hMem, ha, hb⟩
      rcases (hEdgeIff a b).mp hMem with ⟨h1, h2, h3⟩
      exact ⟨a, b, h1, h2, h3, ha, hb⟩
    · rcases h with ⟨a, b, h1, h2, h3, ha, hb⟩
      exact ⟨a, b, (hEdgeIff a b).mpr ⟨h1, h2, h3⟩, ha, hb⟩
  let step : List Bool → PEqualNP.CircuitLowerBounds.Gate → List Bool :=
    fun ws g => ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]
  have hLen : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (s : List Bool),
      (gs.foldl step s).length = s.length + gs.length := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => intro s; rw [List.foldl_nil, List.length_nil, Nat.add_zero]
    | append_singleton gs g ih =>
      intro s
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      change ((gs.foldl step s) ++ [_]).length = s.length + (gs ++ [g]).length
      rw [List.length_append, List.length_singleton, List.length_append, List.length_singleton, ih s]
      omega
  have hPref : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (s : List Bool) (i : ℕ),
      i < s.length → (gs.foldl step s).getD i false = s.getD i false := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => intro s i _; rw [List.foldl_nil]
    | append_singleton gs g ih =>
      intro s i hi
      have hl : (gs.foldl step s).length = s.length + gs.length := hLen gs s
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      change ((gs.foldl step s) ++ [_]).getD i false = s.getD i false
      rw [List.getD_append _ _ _ _ (by omega)]
      exact ih s i hi
  let p0 : Fin (42 : ℕ) → Bool := PEqualNP.EdgeOwnership.pairInput (0 : Fin (42 : ℕ)) (21 : Fin (42 : ℕ))
  let p1 : Fin (42 : ℕ) → Bool := PEqualNP.EdgeOwnership.pairInput (1 : Fin (42 : ℕ)) (22 : Fin (42 : ℕ))
  let s0 : List Bool := List.ofFn p0
  let s1 : List Bool := List.ofFn p1
  have hs0L : s0.length = (42 : ℕ) := List.length_ofFn
  have hs1L : s1.length = (42 : ℕ) := List.length_ofFn
  have hDisj01 : ∀ w : Fin (42 : ℕ), !(s0.getD w.val Bool.false && s1.getD w.val Bool.false) = Bool.true := by decide
  have hPos0 : C.eval s0 = Bool.true := (hSpec' p0).mpr ⟨(0 : Fin (42 : ℕ)), (21 : Fin (42 : ℕ)), by decide, by decide, by decide, by decide, by decide⟩
  have hPos1 : C.eval s1 = Bool.true := (hSpec' p1).mpr ⟨(1 : Fin (42 : ℕ)), (22 : Fin (42 : ℕ)), by decide, by decide, by decide, by decide, by decide⟩
  have hOutLt : C.output < (42 : ℕ) + C.size := by
    by_contra hGe
    have hL : (C.gates.foldl step s0).length = (42 : ℕ) + C.gates.length := by rw [hLen, hs0L]
    have hDef : (C.gates.foldl step s0).getD C.output false = false :=
      List.getD_eq_default _ _ (by change ¬ C.output < (42 : ℕ) + C.gates.length at hGe; omega)
    change (C.gates.foldl step s0).getD C.output false = true at hPos0
    rw [hDef] at hPos0
    exact Bool.noConfusion hPos0
  have hOutGe : (42 : ℕ) ≤ C.output := by
    by_contra hLt
    have hw42 : C.output < (42 : ℕ) := Nat.lt_of_not_ge hLt
    have h0 : s0.getD C.output false = true := by
      have hP := hPref C.gates s0 C.output (by rw [hs0L]; exact hw42)
      rw [← hP]; exact hPos0
    have h1 : s1.getD C.output false = true := by
      have hP := hPref C.gates s1 C.output (by rw [hs1L]; exact hw42)
      rw [← hP]; exact hPos1
    have hd := hDisj01 ⟨C.output, hw42⟩
    rw [h0, h1] at hd
    exact Bool.noConfusion hd
  exfalso
  by_cases hEq19 : {x4 : Fin C.gates.length | (C.gates.get x4).op = PEqualNP.CircuitLowerBounds.GateOp.and}.ncard = (19 : ℕ)
  · exact hAnd19 C hMono ⟨hOutGe, hOutLt⟩ hSpec' hEq19
  · exact hAnd20 C hMono ⟨hOutGe, hOutLt⟩ hSpec' (by omega)
