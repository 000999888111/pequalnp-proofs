import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.MetaComplexity.NestedCover
open PEqualNP.EdgeOwnership PEqualNP.CleanedNonEdge

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.R_meta_8427_2 :
  (∀ C : Circuit, C.size ≤ 27 → IsAO2 14 C → (∀ gate ∈ C.gates, gate.inputs.Nodup) →
    (∀ x : Fin 14 → Bool, C.eval (List.ofFn x) = true ↔ ∃ p q : Fin 7, (p = q ∨ p = q + 1 ∨ p = q + 3) ∧
      x (Fin.castAdd 7 p) = true ∧ x (Fin.natAdd 7 q) = true) →
    let candidate (u : Fin 14) (j : ℕ) :=
      (gateAt C j).op = GateOp.and ∧ gateVal 14 C j (pairInput 0 7) = true ∧
      ∀ b : Fin 2, wireVal 14 C (opnd C j b) (pairInput u u) = false
    ∀ g h : ℕ, g ≠ h → ¬ InCone 14 C g h → ¬ InCone 14 C h g →
      InCone 14 C g (C.output - 14) →
      (14 + h = C.output ∨ InCone 14 C h (C.output - 14)) →
      candidate 0 g → candidate 7 h → gateVal 14 C g (pairInput 7 7) = false) →
  (∀ C : Circuit, C.size ≤ 27 → IsAO2 14 C → (∀ gate ∈ C.gates, gate.inputs.Nodup) →
    (∀ x : Fin 14 → Bool, C.eval (List.ofFn x) = true ↔ ∃ p q : Fin 7, (p = q ∨ p = q + 1 ∨ p = q + 3) ∧
      x (Fin.castAdd 7 p) = true ∧ x (Fin.natAdd 7 q) = true) →
    let candidate (u : Fin 14) (j : ℕ) :=
      (gateAt C j).op = GateOp.and ∧ gateVal 14 C j (pairInput 0 7) = true ∧
      ∀ b : Fin 2, wireVal 14 C (opnd C j b) (pairInput u u) = false
    ∀ g h : ℕ, g ≠ h → ¬ InCone 14 C g h → ¬ InCone 14 C h g →
      (14 + g = C.output ∨ InCone 14 C g (C.output - 14)) →
      InCone 14 C h (C.output - 14) →
      candidate 0 g → candidate 7 h → gateVal 14 C h (pairInput 0 0) = false) →
  (∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),   x1.size ≤ (27 : ℕ) →     PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 →       (∀ x4 ∈ x1.gates, x4.inputs.Nodup) →         (have x5 : ℕ → ℕ → Fin (14 : ℕ) → Bool := fun (x5 x6 : ℕ) (x7 : Fin (14 : ℕ)) => x5.testBit (↑x7 / (7 : ℕ) * (7 : ℕ) + (↑x7 % (7 : ℕ) + x6) % (7 : ℕ));           ∀ x6 < (7 : ℕ), (∀ x8 ∈ [(129 : ℕ), (130 : ℕ), (136 : ℕ)], x1.eval (List.ofFn (x5 x8 x6)) = Bool.true) ∧ ∀ x8 ∈ [(127 : ℕ), (244 : ℕ), (480 : ℕ), (720 : ℕ), (1188 : ℕ), (3008 : ℕ), (16256 : ℕ)], x1.eval (List.ofFn (x5 x8 x6)) = Bool.false) →           have x6 : ℕ → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := fun (x6 : ℕ) (x7 x8 : Fin (14 : ℕ)) => PEqualNP.EdgeOwnership.gateVal (14 : ℕ) x1 x6 (PEqualNP.EdgeOwnership.pairInput x7 x8);           have x7 : ℕ → ℕ → Prop := PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1;           have x8 : Fin (14 : ℕ) → ℕ → Prop := fun (x8 : Fin (14 : ℕ)) (x9 : ℕ) => (PEqualNP.MetaComplexity.NestedCover.gateAt x1 x9).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ ((14 : ℕ) + x9 = x1.output ∨ x7 x9 (x1.output - (14 : ℕ))) ∧ x6 x9 (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true ∧ ∀ (x10 : Fin (2 : ℕ)), PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1 (PEqualNP.TopForm.opnd x1 x9 x10) (PEqualNP.EdgeOwnership.pairInput x8 x8) = Bool.false;           ∀ (x9 x10 : ℕ), x9 ≠ x10 → ¬x7 x9 x10 → ¬x7 x10 x9 → x8 (0 : Fin (14 : ℕ)) x9 → x8 (7 : Fin (14 : ℕ)) x10 → x6 x9 (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.false ∧ x6 x10 (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.false) := by
  intro pointCase lineCase C size hAO unique samples
  have monotoneEval  : ∀ {x y : Fin 14 → Bool}, x ≤ y → C.eval (List.ofFn x) ≤ C.eval (List.ofFn y) := by
    intro x y hxy
    let ordered (a b : List Bool) := a.length = b.length ∧ ∀ i, a.getD i false ≤ b.getD i false
    have append (a b : List Bool) (ha : ordered a b) (p q : Bool) (hp : p ≤ q) :
        ordered (a ++ [p]) (b ++ [q]) := by
      constructor
      · simpa only [List.length_append, List.length_singleton] using congrArg (· + 1) ha.1
      · intro i
        by_cases hi : i < a.length
        · rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (ha.1 ▸ hi)]
          exact ha.2 i
        · rw [List.getD_append_right _ _ _ _ (by omega),
              List.getD_append_right _ _ _ _ (by have := ha.1; omega), ← ha.1]
          cases i - a.length with
          | zero => simpa using hp
          | succ i => simp
    have step (g : Gate) (a b : List Bool) (hg : g.op = .and ∨ g.op = .or)
        (ha : ordered a b) :
        g.op.eval (g.inputs.map fun i => a.getD i false) ≤
          g.op.eval (g.inputs.map fun i => b.getD i false) := by
      apply Bool.le_iff_imp.mpr
      rcases hg with hop | hop
      · rw [hop]
        change (g.inputs.map fun i => a.getD i false).all id = true →
          (g.inputs.map fun i => b.getD i false).all id = true
        simp only [List.all_eq_true, List.mem_map, id_eq]
        intro hall item hitem
        obtain ⟨i, hi, rfl⟩ := hitem
        exact Bool.le_iff_imp.mp (ha.2 i) (hall _ ⟨i, hi, rfl⟩)
      · rw [hop]
        change (g.inputs.map fun i => a.getD i false).any id = true →
          (g.inputs.map fun i => b.getD i false).any id = true
        simp only [List.any_eq_true, List.mem_map, id_eq]
        rintro ⟨item, ⟨i, hi, rfl⟩, hitem⟩
        exact ⟨_, ⟨i, hi, rfl⟩, Bool.le_iff_imp.mp (ha.2 i) hitem⟩
    let process (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
    have fold (gs : List Gate) (a b : List Bool) (ha : ordered a b)
        (hs : ∀ g ∈ gs, g.op = .and ∨ g.op = .or) : ordered (gs.foldl process a) (gs.foldl process b) := by
      induction gs generalizing a b with
      | nil => exact ha
      | cons g gs ih =>
        apply ih
        · exact append _ _ ha _ _ (step g a b (hs g (by simp)) ha)
        · intro g hg
          exact hs g (List.mem_cons_of_mem _ hg)
    have init : ordered (List.ofFn x) (List.ofFn y) := by
      refine ⟨by simp, fun i => ?_⟩
      by_cases hi : i < 14
      · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi)]
        simpa only [List.getElem_ofFn] using hxy ⟨i, hi⟩
      · rw [List.getD_eq_default _ _ (by simpa using hi), List.getD_eq_default _ _ (by simpa using hi)]
    have result := fold C.gates _ _ init hAO.1
    exact result.2 C.output
  let rotated (mask shift : ℕ) (i : Fin 14) : Bool :=
    mask.testBit (i.val / 7 * 7 + (i.val % 7 + shift) % 7)

  let positiveMasks : List ℕ := [129, 130, 136]
  let negativeMasks : List ℕ := [127, 244, 480, 720, 1188, 3008, 16256]

  let fanoIncidence (x : Fin 14 → Bool) : Prop :=
    ∃ p q : Fin 7, (p = q ∨ p = q + 1 ∨ p = q + 3) ∧
      x (Fin.castAdd 7 p) = true ∧ x (Fin.natAdd 7 q) = true

  let bitEncoding (x : Fin 14 → Bool) : BitVec 14 :=
    (BitVec.ofBoolListLE (List.ofFn x)).cast (List.length_ofFn)

  have bitEncoding_apply (x : Fin 14 → Bool) (i : Fin 14) :
      (bitEncoding x).toNat.testBit i.val = x i := by
    have hi : i.val < (List.ofFn x).length := by simp
    change ((BitVec.ofBoolListLE (List.ofFn x)).cast List.length_ofFn).toNat.testBit i.val = x i
    rw [BitVec.testBit_toNat, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
      List.getD_eq_getElem (List.ofFn x) false hi, List.getElem_ofFn]

  have pos_represent (p q : Fin 7) : (p = q ∨ p = q + 1 ∨ p = q + 3) →
      ∃ mask ∈ positiveMasks, ∃ shift : Fin 7, ∀ i : Fin 14,
        rotated mask shift.val i = decide (i = Fin.castAdd 7 p ∨ i = Fin.natAdd 7 q) := by
    revert p q
    unfold positiveMasks rotated
    decide +kernel

  have pos_sound : ∀ mask ∈ positiveMasks, ∀ shift : Fin 7, fanoIncidence (rotated mask shift.val) := by
    unfold positiveMasks fanoIncidence rotated
    decide +kernel

  let sampleMasks (masks : List ℕ) : List (ℕ × Fin 7 × ℕ) :=
    masks.flatMap fun mask => (List.finRange 7).map fun shift =>
      (mask, shift, (bitEncoding (rotated mask shift.val)).toNat)

  let posSamples : List (ℕ × Fin 7 × ℕ) :=
    [(129, 0, 129), (129, 1, 8256), (129, 2, 4128), (129, 3, 2064), (129, 4, 1032), (129, 5, 516), (129, 6, 258),
     (130, 0, 130), (130, 1, 8193), (130, 2, 4160), (130, 3, 2080), (130, 4, 1040), (130, 5, 520), (130, 6, 260),
     (136, 0, 136), (136, 1, 8196), (136, 2, 4098), (136, 3, 2049), (136, 4, 1088), (136, 5, 544), (136, 6, 272)]

  let negSamples : List (ℕ × Fin 7 × ℕ) :=
    [(127, 0, 127), (127, 1, 127), (127, 2, 127), (127, 3, 127), (127, 4, 127), (127, 5, 127), (127, 6, 127),
     (244, 0, 244), (244, 1, 8250), (244, 2, 4125), (244, 3, 2126), (244, 4, 1063), (244, 5, 595), (244, 6, 361),
     (480, 0, 480), (480, 1, 8368), (480, 2, 12312), (480, 3, 6156), (480, 4, 3078), (480, 5, 1539), (480, 6, 833),
     (720, 0, 720), (720, 1, 8488), (720, 2, 4244), (720, 3, 10250), (720, 4, 5125), (720, 5, 2626), (720, 6, 1313),
     (1188, 0, 1188), (1188, 1, 8722), (1188, 2, 4361), (1188, 3, 2244), (1188, 4, 9250), (1188, 5, 4625), (1188, 6, 2376),
     (3008, 0, 3008), (3008, 1, 9632), (3008, 2, 12944), (3008, 3, 14600), (3008, 4, 7300), (3008, 5, 11778), (3008, 6, 5889),
     (16256, 0, 16256), (16256, 1, 16256), (16256, 2, 16256), (16256, 3, 16256), (16256, 4, 16256), (16256, 5, 16256), (16256, 6, 16256)]

  have posSamples_eq : posSamples = sampleMasks positiveMasks := by decide +kernel

  have negSamples_eq : negSamples = sampleMasks negativeMasks := by decide +kernel

  let coverMask (mask : ℕ) : Bool :=
    posSamples.any (fun sample => sample.2.2 &&& mask == sample.2.2) ||
    negSamples.any (fun sample => mask &&& sample.2.2 == mask)

  have coverMask_block (high : Fin 16) (low : Fin 1024) :
      coverMask (1024 * high.val + low.val) = true := by
    fin_cases high <;> revert low <;> decide +kernel

  have sampleMasks_mem {masks : List ℕ} {sample : ℕ × Fin 7 × ℕ}
      (h : sample ∈ sampleMasks masks) : sample.1 ∈ masks ∧
        sample.2.2 = (bitEncoding (rotated sample.1 sample.2.1.val)).toNat := by
    simp only [sampleMasks, List.mem_flatMap, List.mem_map] at h
    obtain ⟨m, hm, q, _, rfl⟩ := h
    exact ⟨hm, rfl⟩

  have cover (x : Fin 14 → Bool) :
      (∃ mask ∈ positiveMasks, ∃ shift : Fin 7, ∀ i, rotated mask shift.val i = true → x i = true) ∨
      (∃ mask ∈ negativeMasks, ∃ shift : Fin 7, ∀ i, x i = true → rotated mask shift.val i = true) := by
    let n := (bitEncoding x).toNat
    have hn : n < 16384 := (bitEncoding x).isLt
    have h high low := coverMask_block high low
    specialize h ⟨n / 1024, by omega⟩ ⟨n % 1024, by omega⟩
    have heq : 1024 * (n / 1024) + n % 1024 = n := by omega
    change coverMask (1024 * (n / 1024) + n % 1024) = true at h
    rw [heq] at h
    simp only [coverMask, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h
    rcases h with ⟨sample, hs, sub⟩ | ⟨sample, hs, sub⟩
    · left
      obtain ⟨hm, he⟩ := sampleMasks_mem (posSamples_eq ▸ hs)
      refine ⟨sample.1, hm, sample.2.1, ?_⟩
      intro i hi
      have hb := congrArg (fun a : ℕ => a.testBit i.val) sub
      rw [Nat.testBit_and, he, bitEncoding_apply, hi] at hb
      simpa only [n, bitEncoding_apply, Bool.true_and] using hb
    · right
      obtain ⟨hm, he⟩ := sampleMasks_mem (negSamples_eq ▸ hs)
      refine ⟨sample.1, hm, sample.2.1, ?_⟩
      intro i hi
      have hb := congrArg (fun a : ℕ => a.testBit i.val) sub
      rw [Nat.testBit_and, he, bitEncoding_apply] at hb
      simpa only [n, bitEncoding_apply, hi, Bool.true_and] using hb

  have pos_of_fanoIncidence {x : Fin 14 → Bool} (h : fanoIncidence x) :
      ∃ mask ∈ positiveMasks, ∃ shift : Fin 7, ∀ i, rotated mask shift.val i = true → x i = true := by
    obtain ⟨p, q, hAdj, hp, hq⟩ := h
    obtain ⟨m, hm, r, hr⟩ := pos_represent p q hAdj
    refine ⟨m, hm, r, ?_⟩
    intro i hi
    rw [hr i, decide_eq_true_eq] at hi
    rcases hi with rfl | rfl
    · exact hp
    · exact hq

  have neg_of_not_fanoIncidence {x : Fin 14 → Bool} (h : ¬ fanoIncidence x) :
      ∃ mask ∈ negativeMasks, ∃ shift : Fin 7, ∀ i, x i = true → rotated mask shift.val i = true := by
    rcases cover x with ⟨m, hm, r, hr⟩ | hneg
    · obtain ⟨p, q, hAdj, hp, hq⟩ := pos_sound m hm r
      exact False.elim (h ⟨p, q, hAdj, hr _ hp, hr _ hq⟩)
    · exact hneg

  have exactIncidence (x : Fin 14 → Bool) : C.eval (List.ofFn x) = true ↔ ∃ p q : Fin 7, (p = q ∨ p = q + 1 ∨ p = q + 3) ∧
      x (Fin.castAdd 7 p) = true ∧ x (Fin.natAdd 7 q) = true := by
    change C.eval (List.ofFn x) = true ↔ fanoIncidence x
    constructor
    · intro accepted
      by_contra noEdge
      obtain ⟨mask, hm, shift, dominates⟩ := neg_of_not_fanoIncidence noEdge
      have rejected := (samples shift.val shift.isLt).2 mask hm
      have le : x ≤ rotated mask shift.val := fun i => Bool.le_iff_imp.mpr (dominates i)
      have observed := monotoneEval le
      change C.eval (List.ofFn (rotated mask shift.val)) = false at rejected
      rw [accepted, rejected] at observed
      contradiction
    · intro edge
      obtain ⟨mask, hm, shift, dominated⟩ := pos_of_fanoIncidence edge
      have accepted := (samples shift.val shift.isLt).1 mask hm
      have le : rotated mask shift.val ≤ x := fun i => Bool.le_iff_imp.mpr (dominated i)
      have observed := monotoneEval le
      change C.eval (List.ofFn (rotated mask shift.val)) = true at accepted
      exact Bool.le_iff_imp.mp observed accepted
  have noSingleton (u : Fin 14) (hu : ¬ fanoIncidence (pairInput u u)) :
      C.eval (List.ofFn (pairInput u u)) ≠ true := fun accepted => hu ((exactIncidence _).mp accepted)
  have noPoint : ¬ fanoIncidence (pairInput 0 0) := by decide +kernel
  have noLine : ¬ fanoIncidence (pairInput 7 7) := by decide +kernel
  intro val cone candidate g h different gOutsideH hOutsideG hg hh
  have gp : (gateAt C g).op = GateOp.and ∧ gateVal 14 C g (pairInput 0 7) = true ∧
      ∀ b : Fin 2, wireVal 14 C (opnd C g b) (pairInput 0 0) = false := ⟨hg.1, hg.2.2⟩
  have hp : (gateAt C h).op = GateOp.and ∧ gateVal 14 C h (pairInput 0 7) = true ∧
      ∀ b : Fin 2, wireVal 14 C (opnd C h b) (pairInput 7 7) = false := ⟨hh.1, hh.2.2⟩
  constructor
  · rcases hg.2.1 with output | strict
    · apply Bool.eq_false_iff.mpr
      intro accepted
      apply noSingleton 7 noLine
      change (C.wires (List.ofFn (pairInput 7 7))).getD (14 + g) false = true at accepted
      rw [output] at accepted
      exact accepted
    · exact pointCase C size hAO unique exactIncidence g h different gOutsideH hOutsideG strict hh.2.1 gp hp
  · rcases hh.2.1 with output | strict
    · apply Bool.eq_false_iff.mpr
      intro accepted
      apply noSingleton 0 noPoint
      change (C.wires (List.ofFn (pairInput 0 0))).getD (14 + h) false = true at accepted
      rw [output] at accepted
      exact accepted
    · exact lineCase C size hAO unique exactIncidence g h different gOutsideH hOutsideG hg.2.1 strict gp hp
