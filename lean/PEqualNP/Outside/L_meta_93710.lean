import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93710

lemma foldl_wires_length (gs : List PEqualNP.CircuitLowerBounds.Gate) (acc : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) acc).length =
      acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp only [List.length_append, List.length_singleton]
    omega

lemma foldl_wires_getD_lt (gs : List PEqualNP.CircuitLowerBounds.Gate) (acc : List Bool)
    {i : ℕ} (hi : i < acc.length) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) acc).getD i false =
      acc.getD i false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (acc ++ [g.op.eval (g.inputs.map fun j => acc.getD j false)]).length := by
      simp only [List.length_append, List.length_singleton]
      omega
    rw [ih _ hlt]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma foldl_wires_getD_step (gs : List PEqualNP.CircuitLowerBounds.Gate) (acc : List Bool)
    {k : ℕ} {g : PEqualNP.CircuitLowerBounds.Gate} (hk : gs[k]? = some g) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) acc).getD
        (acc.length + k) false =
      g.op.eval (g.inputs.map fun j =>
        if j < acc.length + k then
          (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun m => w.getD m false)]) acc).getD j false
        else false) := by
  induction gs generalizing acc k with
  | nil => simp at hk
  | cons hd tl ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      rcases hk with rfl
      simp only [List.foldl_cons, Nat.add_zero]
      have hlt : acc.length < (acc ++ [hd.op.eval (hd.inputs.map fun j => acc.getD j false)]).length := by
        simp only [List.length_append, List.length_singleton]
        omega
      rw [foldl_wires_getD_lt tl _ hlt]
      have hpre : (acc ++ [hd.op.eval (hd.inputs.map fun j => acc.getD j false)]).getD acc.length false =
          hd.op.eval (hd.inputs.map fun j => acc.getD j false) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      rw [hpre]
      congr 1
      apply List.map_congr_left
      intro j _
      by_cases hj : j < acc.length
      · simp only [hj, ite_true]
        rw [foldl_wires_getD_lt tl _ (Nat.lt_of_lt_of_le hj (by simp))]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
      · simp only [hj, ite_false]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
          Option.getD_none]
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hk
      simp only [List.foldl_cons]
      have hlen : (acc ++ [hd.op.eval (hd.inputs.map fun j => acc.getD j false)]).length + k' =
          acc.length + (k' + 1) := by
        simp only [List.length_append, List.length_singleton]
        omega
      rw [← hlen]
      exact ih _ hk

lemma wires_getD_lt (C : PEqualNP.CircuitLowerBounds.Circuit) (x : List Bool)
    {i : ℕ} (hi : i < x.length) :
    (C.wires x).getD i false = x.getD i false :=
  foldl_wires_getD_lt C.gates x hi

lemma wires_getD_ge (C : PEqualNP.CircuitLowerBounds.Circuit) (x : List Bool)
    {i : ℕ} (hi : x.length + C.gates.length ≤ i) :
    (C.wires x).getD i false = false := by
  unfold PEqualNP.CircuitLowerBounds.Circuit.wires
  have hlen := foldl_wires_length C.gates x
  conv_lhs => rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_none (by omega), Option.getD_none]

lemma wires_getD_gate (C : PEqualNP.CircuitLowerBounds.Circuit) (x : List Bool)
    {k : ℕ} {g : PEqualNP.CircuitLowerBounds.Gate} (hk : C.gates[k]? = some g) :
    (C.wires x).getD (x.length + k) false =
      g.op.eval (g.inputs.map fun j =>
        if j < x.length + k then (C.wires x).getD j false else false) :=
  foldl_wires_getD_step C.gates x hk

lemma oneEach_length (u v : Fin 3) : (PEqualNP.Represents.oneEach u v).length = 6 := by
  simp [PEqualNP.Represents.oneEach]

lemma oneEach_getD_0 (u v : Fin 3) : (PEqualNP.Represents.oneEach u v).getD 0 false = decide (u.val = 0) := by
  fin_cases u <;> fin_cases v <;> decide

lemma oneEach_getD_1 (u v : Fin 3) : (PEqualNP.Represents.oneEach u v).getD 1 false = decide (u.val = 1) := by
  fin_cases u <;> fin_cases v <;> decide

lemma oneEach_getD_2 (u v : Fin 3) : (PEqualNP.Represents.oneEach u v).getD 2 false = decide (u.val = 2) := by
  fin_cases u <;> fin_cases v <;> decide

lemma oneEach_getD_3 (u v : Fin 3) : (PEqualNP.Represents.oneEach u v).getD 3 false = decide (v.val = 0) := by
  fin_cases u <;> fin_cases v <;> decide

lemma oneEach_getD_4 (u v : Fin 3) : (PEqualNP.Represents.oneEach u v).getD 4 false = decide (v.val = 1) := by
  fin_cases u <;> fin_cases v <;> decide

lemma oneEach_getD_5 (u v : Fin 3) : (PEqualNP.Represents.oneEach u v).getD 5 false = decide (v.val = 2) := by
  fin_cases u <;> fin_cases v <;> decide

def gateFn {α : Type*} (val : ℕ → α → Bool) (w : ℕ)
    (g : PEqualNP.CircuitLowerBounds.Gate) (x : α) : Bool :=
  g.op.eval (g.inputs.map fun j => if j < w then val j x else false)

lemma monotone2_gate_repr {α : Type*} (val : ℕ → α → Bool) (w : ℕ)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or} :
      Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    ∃ a b : α → Bool,
      ((a = fun _ => false) ∨ (a = fun _ => true) ∨ ∃ i ∈ g.inputs, i < w ∧ a = val i) ∧
      ((b = fun _ => false) ∨ (b = fun _ => true) ∨ ∃ j ∈ g.inputs, j < w ∧ b = val j) ∧
      (gateFn val w g = (fun x => a x && b x) ∨ gateFn val w g = (fun x => a x || b x)) := by
  have hop' : g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.or := hop
  have hval' : ∀ i ∈ g.inputs,
      let f : α → Bool := fun x => if i < w then val i x else false
      (f = fun _ => false) ∨ (f = fun _ => true) ∨ ∃ j ∈ g.inputs, j < w ∧ f = val j := by
    intro i hi
    by_cases hw : i < w
    · right; right; exact ⟨i, hi, hw, by funext x; simp [hw]⟩
    · left; funext x; simp [hw]
  rcases g with ⟨op, ins⟩
  dsimp at hop' hlen hval'
  match ins with
  | [] =>
    rcases hop' with rfl | rfl
    · refine ⟨fun _ => true, fun _ => true, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), Or.inl ?_⟩
      funext x; simp [gateFn, PEqualNP.CircuitLowerBounds.GateOp.eval]
    · refine ⟨fun _ => false, fun _ => false, Or.inl rfl, Or.inl rfl, Or.inr ?_⟩
      funext x; simp [gateFn, PEqualNP.CircuitLowerBounds.GateOp.eval]
  | [i] =>
    let f : α → Bool := fun x => if i < w then val i x else false
    have hf := hval' i (by simp)
    rcases hop' with rfl | rfl
    · refine ⟨f, f, hf, hf, Or.inl ?_⟩
      funext x; simp [gateFn, f, PEqualNP.CircuitLowerBounds.GateOp.eval]
    · refine ⟨f, f, hf, hf, Or.inr ?_⟩
      funext x; simp [gateFn, f, PEqualNP.CircuitLowerBounds.GateOp.eval]
  | [i, j] =>
    let fi : α → Bool := fun x => if i < w then val i x else false
    let fj : α → Bool := fun x => if j < w then val j x else false
    have hfi := hval' i (by simp)
    have hfj := hval' j (by simp)
    rcases hop' with rfl | rfl
    · refine ⟨fi, fj, hfi, hfj, Or.inl ?_⟩
      funext x; simp [gateFn, fi, fj, PEqualNP.CircuitLowerBounds.GateOp.eval]
    · refine ⟨fi, fj, hfi, hfj, Or.inr ?_⟩
      funext x; simp [gateFn, fi, fj, PEqualNP.CircuitLowerBounds.GateOp.eval]
  | _ :: _ :: _ :: _ =>
    simp at hlen

lemma finset_card_le_two {m : ℕ} (S : Finset (Fin m)) (hS : S.card ≤ 2) :
    ∃ k1 k2 : ℕ, k1 ≤ k2 ∧ ∀ k ∈ S, k.val = k1 ∨ k.val = k2 := by
  rcases Nat.lt_trichotomy S.card 1 with h0 | h1 | hgt1
  · have hcard0 : S.card = 0 := by omega
    rw [Finset.card_eq_zero] at hcard0
    subst hcard0
    exact ⟨0, 0, le_refl _, fun k hk => False.elim (Finset.notMem_empty k hk)⟩
  · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
    exact ⟨a.val, a.val, le_refl _, fun k hk => Or.inl (congrArg Fin.val (Finset.mem_singleton.mp hk))⟩
  · have h2 : S.card = 2 := by omega
    rcases Finset.card_eq_two.mp h2 with ⟨a, b, _, rfl⟩
    refine ⟨min a.val b.val, max a.val b.val, min_le_max, fun k hk => ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> omega

def toFin3 (x : Fin 2) : Fin 3 := ⟨x.val, by omega⟩

def val2 (C : PEqualNP.CircuitLowerBounds.Circuit) (w : ℕ) (p : Fin 2 × Fin 2) : Bool :=
  (C.wires (PEqualNP.Represents.oneEach (toFin3 p.1) (toFin3 p.2))).getD w false

def Base2 (f : Fin 2 × Fin 2 → Bool) : Prop :=
  (f = fun _ => false) ∨
  (f = fun _ => true) ∨
  (f = fun p => decide (p.1.val = 0)) ∨
  (f = fun p => decide (p.1.val = 1)) ∨
  (f = fun p => decide (p.2.val = 0)) ∨
  (f = fun p => decide (p.2.val = 1))

lemma val2_0 (C : PEqualNP.CircuitLowerBounds.Circuit) :
    val2 C 0 = fun p => decide (p.1.val = 0) := by
  funext p; unfold val2; rw [wires_getD_lt _ _ (by rw [oneEach_length]; omega), oneEach_getD_0]; rfl

lemma val2_1 (C : PEqualNP.CircuitLowerBounds.Circuit) :
    val2 C 1 = fun p => decide (p.1.val = 1) := by
  funext p; unfold val2; rw [wires_getD_lt _ _ (by rw [oneEach_length]; omega), oneEach_getD_1]; rfl

lemma val2_3 (C : PEqualNP.CircuitLowerBounds.Circuit) :
    val2 C 3 = fun p => decide (p.2.val = 0) := by
  funext p; unfold val2; rw [wires_getD_lt _ _ (by rw [oneEach_length]; omega), oneEach_getD_3]; rfl

lemma val2_4 (C : PEqualNP.CircuitLowerBounds.Circuit) :
    val2 C 4 = fun p => decide (p.2.val = 1) := by
  funext p; unfold val2; rw [wires_getD_lt _ _ (by rw [oneEach_length]; omega), oneEach_getD_4]; rfl

lemma val2_gate (C : PEqualNP.CircuitLowerBounds.Circuit) {k : ℕ}
    {g : PEqualNP.CircuitLowerBounds.Gate} (hk : C.gates[k]? = some g) :
    val2 C (6 + k) = gateFn (val2 C) (6 + k) g := by
  funext p
  unfold val2 gateFn
  have hw := wires_getD_gate C (PEqualNP.Represents.oneEach (toFin3 p.1) (toFin3 p.2)) hk
  rw [oneEach_length] at hw
  exact hw

lemma val2_ge (C : PEqualNP.CircuitLowerBounds.Circuit) {w : ℕ} (hw : 6 + C.gates.length ≤ w) :
    val2 C w = fun _ => false := by
  funext p
  unfold val2
  apply wires_getD_ge
  rw [oneEach_length]
  exact hw

lemma base2_ge_tgt2 {f : Fin 2 × Fin 2 → Bool} (hf : Base2 f)
    (h01 : f (0, 1) = true) (h10 : f (1, 0) = true) : f = fun _ => true := by
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | exact absurd h01 (by decide) | exact absurd h10 (by decide)

lemma base2_le_tgt2 {f : Fin 2 × Fin 2 → Bool} (hf : Base2 f)
    (h00 : f (0, 0) = false) (h11 : f (1, 1) = false) : f = fun _ => false := by
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | exact absurd h00 (by decide) | exact absurd h11 (by decide)

def OneGate2 (S : (Fin 2 × Fin 2 → Bool) → Prop) (g : Fin 2 × Fin 2 → Bool) : Prop :=
  ∃ a b : Fin 2 × Fin 2 → Bool, S a ∧ S b ∧
    (g = (fun p => a p && b p) ∨ g = (fun p => a p || b p))

def Tgt2 (f : Fin 2 × Fin 2 → Bool) : Prop :=
  f (0, 0) = false ∧ f (0, 1) = true ∧ f (1, 0) = true ∧ f (1, 1) = false

lemma not_tgt2_base2 {f : Fin 2 × Fin 2 → Bool} (hf : Base2 f) : ¬ Tgt2 f := by
  rintro ⟨h00, h01, h10, _⟩
  rw [base2_ge_tgt2 hf h01 h10] at h00
  simp at h00

lemma not_tgt2_oneGate2 {g1 : Fin 2 × Fin 2 → Bool} (hg1 : OneGate2 Base2 g1) : ¬ Tgt2 g1 := by
  rintro ⟨h00, h01, h10, h11⟩
  rcases hg1 with ⟨a, b, ha, hb, h1 | h1⟩ <;> rw [h1] at h00 h01 h10 h11 <;>
    dsimp only at h00 h01 h10 h11
  · rcases Bool.and_eq_true_iff.mp h01 with ⟨ha01, hb01⟩
    rcases Bool.and_eq_true_iff.mp h10 with ⟨ha10, hb10⟩
    rw [base2_ge_tgt2 ha ha01 ha10, base2_ge_tgt2 hb hb01 hb10] at h00
    simp at h00
  · rcases Bool.or_eq_false_iff.mp h00 with ⟨ha00, hb00⟩
    rcases Bool.or_eq_false_iff.mp h11 with ⟨ha11, hb11⟩
    rw [base2_le_tgt2 ha ha00 ha11, base2_le_tgt2 hb hb00 hb11] at h01
    simp at h01

lemma not_tgt2_twoGate2 {g1 g2 : Fin 2 × Fin 2 → Bool}
    (hg1 : OneGate2 Base2 g1)
    (hg2 : OneGate2 (fun f => Base2 f ∨ f = g1) g2) :
    ¬ Tgt2 g2 := by
  rintro ⟨h00, h01, h10, h11⟩
  rcases hg2 with ⟨c, d, hc, hd, h2 | h2⟩ <;> rw [h2] at h00 h01 h10 h11 <;>
    dsimp only at h00 h01 h10 h11
  · rcases Bool.and_eq_true_iff.mp h01 with ⟨hc01, hd01⟩
    rcases Bool.and_eq_true_iff.mp h10 with ⟨hc10, hd10⟩
    rcases hc with hcB | hcG <;> rcases hd with hdB | hdG
    · rw [base2_ge_tgt2 hcB hc01 hc10, base2_ge_tgt2 hdB hd01 hd10] at h00; simp at h00
    · rw [base2_ge_tgt2 hcB hc01 hc10, hdG] at h00 h01 h10 h11; simp only [Bool.true_and] at h00 h01 h10 h11
      exact not_tgt2_oneGate2 hg1 ⟨h00, h01, h10, h11⟩
    · rw [base2_ge_tgt2 hdB hd01 hd10, hcG] at h00 h01 h10 h11; simp only [Bool.and_true] at h00 h01 h10 h11
      exact not_tgt2_oneGate2 hg1 ⟨h00, h01, h10, h11⟩
    · rw [hcG, hdG] at h00 h01 h10 h11; simp only [Bool.and_self] at h00 h01 h10 h11
      exact not_tgt2_oneGate2 hg1 ⟨h00, h01, h10, h11⟩
  · rcases Bool.or_eq_false_iff.mp h00 with ⟨hc00, hd00⟩
    rcases Bool.or_eq_false_iff.mp h11 with ⟨hc11, hd11⟩
    rcases hc with hcB | hcG <;> rcases hd with hdB | hdG
    · rw [base2_le_tgt2 hcB hc00 hc11, base2_le_tgt2 hdB hd00 hd11] at h01; simp at h01
    · rw [base2_le_tgt2 hcB hc00 hc11, hdG] at h00 h01 h10 h11; simp only [Bool.false_or] at h00 h01 h10 h11
      exact not_tgt2_oneGate2 hg1 ⟨h00, h01, h10, h11⟩
    · rw [base2_le_tgt2 hdB hd00 hd11, hcG] at h00 h01 h10 h11; simp only [Bool.or_false] at h00 h01 h10 h11
      exact not_tgt2_oneGate2 hg1 ⟨h00, h01, h10, h11⟩
    · rw [hcG, hdG] at h00 h01 h10 h11; simp only [Bool.or_self] at h00 h01 h10 h11
      exact not_tgt2_oneGate2 hg1 ⟨h00, h01, h10, h11⟩

def val3 (C : PEqualNP.CircuitLowerBounds.Circuit) (w : ℕ) (p : Fin 3 × Fin 3) : Bool :=
  (C.wires (PEqualNP.Represents.oneEach p.1 p.2)).getD w false

lemma val3_gate (C : PEqualNP.CircuitLowerBounds.Circuit) {k : ℕ}
    {g : PEqualNP.CircuitLowerBounds.Gate} (hk : C.gates[k]? = some g) :
    val3 C (6 + k) = gateFn (val3 C) (6 + k) g := by
  funext p
  unfold val3 gateFn
  have hw := wires_getD_gate C (PEqualNP.Represents.oneEach p.1 p.2) hk
  rw [oneEach_length] at hw
  exact hw

lemma val3_ge (C : PEqualNP.CircuitLowerBounds.Circuit) {w : ℕ} (hw : 6 + C.gates.length ≤ w) :
    val3 C w = fun _ => false := by
  funext p
  unfold val3
  apply wires_getD_ge
  rw [oneEach_length]
  exact hw

def IsMonoT (f : Fin 3 × Fin 3 → Bool) : Prop :=
  (f (0, 2) = true → f (0, 0) = true) ∧
  (f (2, 0) = true → f (0, 0) = true) ∧
  (∀ u v, f (2, 2) = true → f (u, v) = true)

lemma isMonoT_false : IsMonoT (fun _ => false) :=
  ⟨(fun h => Bool.noConfusion h), (fun h => Bool.noConfusion h), (fun _ _ h => Bool.noConfusion h)⟩

lemma isMonoT_true : IsMonoT (fun _ => true) :=
  ⟨(fun _ => rfl), (fun _ => rfl), (fun _ _ _ => rfl)⟩

lemma isMonoT_and {a b : Fin 3 × Fin 3 → Bool} (ha : IsMonoT a) (hb : IsMonoT b) :
    IsMonoT (fun p => a p && b p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp only [Bool.and_eq_true] at h ⊢; exact ⟨ha.1 h.1, hb.1 h.2⟩
  · intro h; simp only [Bool.and_eq_true] at h ⊢; exact ⟨ha.2.1 h.1, hb.2.1 h.2⟩
  · intro u v h; simp only [Bool.and_eq_true] at h ⊢; exact ⟨ha.2.2 u v h.1, hb.2.2 u v h.2⟩

lemma isMonoT_or {a b : Fin 3 × Fin 3 → Bool} (ha : IsMonoT a) (hb : IsMonoT b) :
    IsMonoT (fun p => a p || b p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp only [Bool.or_eq_true] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (ha.1 h1)
    · exact Or.inr (hb.1 h2)
  · intro h; simp only [Bool.or_eq_true] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (ha.2.1 h1)
    · exact Or.inr (hb.2.1 h2)
  · intro u v h; simp only [Bool.or_eq_true] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (ha.2.2 u v h1)
    · exact Or.inr (hb.2.2 u v h2)

lemma val3_0 (C : PEqualNP.CircuitLowerBounds.Circuit) :
    val3 C 0 = fun p => decide (p.1.val = 0) := by
  funext p; unfold val3; rw [wires_getD_lt _ _ (by rw [oneEach_length]; omega), oneEach_getD_0]

lemma val3_1 (C : PEqualNP.CircuitLowerBounds.Circuit) :
    val3 C 1 = fun p => decide (p.1.val = 1) := by
  funext p; unfold val3; rw [wires_getD_lt _ _ (by rw [oneEach_length]; omega), oneEach_getD_1]

lemma val3_2 (C : PEqualNP.CircuitLowerBounds.Circuit) :
    val3 C 2 = fun p => decide (p.1.val = 2) := by
  funext p; unfold val3; rw [wires_getD_lt _ _ (by rw [oneEach_length]; omega), oneEach_getD_2]

lemma val3_3 (C : PEqualNP.CircuitLowerBounds.Circuit) :
    val3 C 3 = fun p => decide (p.2.val = 0) := by
  funext p; unfold val3; rw [wires_getD_lt _ _ (by rw [oneEach_length]; omega), oneEach_getD_3]

lemma val3_4 (C : PEqualNP.CircuitLowerBounds.Circuit) :
    val3 C 4 = fun p => decide (p.2.val = 1) := by
  funext p; unfold val3; rw [wires_getD_lt _ _ (by rw [oneEach_length]; omega), oneEach_getD_4]

lemma val3_5 (C : PEqualNP.CircuitLowerBounds.Circuit) :
    val3 C 5 = fun p => decide (p.2.val = 2) := by
  funext p; unfold val3; rw [wires_getD_lt _ _ (by rw [oneEach_length]; omega), oneEach_getD_5]

lemma isMonoT_val3_0 (C : PEqualNP.CircuitLowerBounds.Circuit) : IsMonoT (val3 C 0) := by
  rw [val3_0]; exact ⟨(fun _ => rfl), (fun h => by simp at h), (fun _ _ h => by simp at h)⟩

lemma isMonoT_val3_1 (C : PEqualNP.CircuitLowerBounds.Circuit) : IsMonoT (val3 C 1) := by
  rw [val3_1]; exact ⟨(fun h => by simp at h), (fun h => by simp at h), (fun _ _ h => by simp at h)⟩

lemma isMonoT_val3_3 (C : PEqualNP.CircuitLowerBounds.Circuit) : IsMonoT (val3 C 3) := by
  rw [val3_3]; exact ⟨(fun h => by simp at h), (fun _ => rfl), (fun _ _ h => by simp at h)⟩

lemma isMonoT_val3_4 (C : PEqualNP.CircuitLowerBounds.Circuit) : IsMonoT (val3 C 4) := by
  rw [val3_4]; exact ⟨(fun h => by simp at h), (fun h => by simp at h), (fun _ _ h => by simp at h)⟩

def InPool0 (f : Fin 3 × Fin 3 → Bool) : Prop :=
  IsMonoT f ∨ f = (fun p => decide (p.1.val = 2)) ∨ f = (fun p => decide (p.2.val = 2))

def OneGate3 (S : (Fin 3 × Fin 3 → Bool) → Prop) (g : Fin 3 × Fin 3 → Bool) : Prop :=
  ∃ a b : Fin 3 × Fin 3 → Bool, S a ∧ S b ∧
    (g = (fun p => a p && b p) ∨ g = (fun p => a p || b p))

def Sup3 (f : Fin 3 × Fin 3 → Bool) : Prop :=
  f (0, 0) = false ∧ f (0, 1) = true ∧ f (0, 2) = true ∧ f (1, 0) = true ∧ f (2, 0) = true

def Sub3 (f : Fin 3 × Fin 3 → Bool) : Prop :=
  f (0, 0) = false ∧ f (2, 2) = false ∧ f (0, 2) = true ∧ f (2, 0) = true

def Tgt3 (f : Fin 3 × Fin 3 → Bool) : Prop :=
  f (0, 0) = false ∧ f (0, 1) = true ∧ f (0, 2) = true ∧
  f (1, 0) = true ∧ f (2, 0) = true ∧ f (2, 2) = false

lemma inPool0_02_20_imp_00 {f : Fin 3 × Fin 3 → Bool} (hf : InPool0 f)
    (h02 : f (0, 2) = true) (h20 : f (2, 0) = true) : f (0, 0) = true := by
  rcases hf with hm | rfl | rfl
  · exact hm.1 h02
  · simp at h02
  · simp at h20

lemma inPool0_00F_02T {f : Fin 3 × Fin 3 → Bool} (hf : InPool0 f)
    (h00 : f (0, 0) = false) (h02 : f (0, 2) = true) :
    f = fun p => decide (p.2.val = 2) := by
  rcases hf with hm | rfl | rfl
  · have := hm.1 h02; rw [h00] at this; simp at this
  · simp at h02
  · rfl

lemma inPool0_00F_20T {f : Fin 3 × Fin 3 → Bool} (hf : InPool0 f)
    (h00 : f (0, 0) = false) (h20 : f (2, 0) = true) :
    f = fun p => decide (p.1.val = 2) := by
  rcases hf with hm | rfl | rfl
  · have := hm.2.1 h20; rw [h00] at this; simp at this
  · rfl
  · simp at h20

lemma inPool0_sub_both_false {f : Fin 3 × Fin 3 → Bool} (hf : InPool0 f)
    (h00 : f (0, 0) = false) (h22 : f (2, 2) = false) :
    f (0, 2) = false ∧ f (2, 0) = false := by
  rcases hf with hm | rfl | rfl
  · constructor
    · by_contra h
      have h' : f (0, 2) = true := by cases h02 : f (0, 2) <;> simp_all
      have := hm.1 h'; rw [h00] at this; simp at this
    · by_contra h
      have h' : f (2, 0) = true := by cases h20 : f (2, 0) <;> simp_all
      have := hm.2.1 h'; rw [h00] at this; simp at this
  · simp at h22
  · simp at h22

lemma not_sup3_inPool0 {f : Fin 3 × Fin 3 → Bool} (hf : InPool0 f) : ¬ Sup3 f := by
  rintro ⟨h00, _, h02, _, h20⟩
  have := inPool0_02_20_imp_00 hf h02 h20
  rw [h00] at this
  simp at this

lemma not_sub3_inPool0 {f : Fin 3 × Fin 3 → Bool} (hf : InPool0 f) : ¬ Sub3 f := by
  rintro ⟨h00, h22, h02, _⟩
  have := (inPool0_sub_both_false hf h00 h22).1
  rw [h02] at this
  simp at this

lemma not_sup3_oneGate3 {gA : Fin 3 × Fin 3 → Bool} (hgA : OneGate3 InPool0 gA) : ¬ Sup3 gA := by
  rintro ⟨h00, h01, h02, _, h20⟩
  rcases hgA with ⟨a, b, ha, hb, heq | heq⟩ <;> rw [heq] at h00 h01 h02 h20 <;>
    dsimp only at h00 h01 h02 h20
  · rcases Bool.and_eq_true_iff.mp h02 with ⟨ha02, hb02⟩
    rcases Bool.and_eq_true_iff.mp h20 with ⟨ha20, hb20⟩
    rw [inPool0_02_20_imp_00 ha ha02 ha20, inPool0_02_20_imp_00 hb hb02 hb20] at h00
    simp at h00
  · rcases Bool.or_eq_false_iff.mp h00 with ⟨ha00, hb00⟩
    have hv : a = (fun p => decide (p.2.val = 2)) ∨ b = (fun p => decide (p.2.val = 2)) := by
      rw [Bool.or_eq_true] at h02
      rcases h02 with h02a | h02b
      · exact Or.inl (inPool0_00F_02T ha ha00 h02a)
      · exact Or.inr (inPool0_00F_02T hb hb00 h02b)
    have hu : a = (fun p => decide (p.1.val = 2)) ∨ b = (fun p => decide (p.1.val = 2)) := by
      rw [Bool.or_eq_true] at h20
      rcases h20 with h20a | h20b
      · exact Or.inl (inPool0_00F_20T ha ha00 h20a)
      · exact Or.inr (inPool0_00F_20T hb hb00 h20b)
    rcases hv with rfl | rfl <;> rcases hu with hcon | hcon
    · exact absurd (congrFun hcon (0, 2)) (by decide)
    · rw [hcon] at h01; simp at h01
    · rw [hcon] at h01; simp at h01
    · exact absurd (congrFun hcon (0, 2)) (by decide)

lemma not_sub3_oneGate3 {gA : Fin 3 × Fin 3 → Bool} (hgA : OneGate3 InPool0 gA) : ¬ Sub3 gA := by
  rintro ⟨h00, h22, h02, h20⟩
  rcases hgA with ⟨a, b, ha, hb, heq | heq⟩ <;> rw [heq] at h00 h22 h02 h20 <;>
    dsimp only at h00 h22 h02 h20
  · rcases Bool.and_eq_true_iff.mp h02 with ⟨ha02, hb02⟩
    rcases Bool.and_eq_true_iff.mp h20 with ⟨ha20, hb20⟩
    rw [inPool0_02_20_imp_00 ha ha02 ha20, inPool0_02_20_imp_00 hb hb02 hb20] at h00
    simp at h00
  · rcases Bool.or_eq_false_iff.mp h00 with ⟨ha00, hb00⟩
    rcases Bool.or_eq_false_iff.mp h22 with ⟨ha22, hb22⟩
    rw [(inPool0_sub_both_false ha ha00 ha22).1, (inPool0_sub_both_false hb hb00 hb22).1] at h02
    simp at h02

lemma not_tgt3_oneGate3 {gA : Fin 3 × Fin 3 → Bool} (hgA : OneGate3 InPool0 gA) : ¬ Tgt3 gA := by
  intro ⟨h00, h01, h02, h10, h20, _⟩
  exact not_sup3_oneGate3 hgA ⟨h00, h01, h02, h10, h20⟩

lemma not_tgt3_twoGate3 {gA gB : Fin 3 × Fin 3 → Bool}
    (hgA : OneGate3 InPool0 gA)
    (hgB : OneGate3 (fun f => InPool0 f ∨ f = gA) gB) :
    ¬ Tgt3 gB := by
  intro ⟨h00, h01, h02, h10, h20, h22⟩
  rcases hgB with ⟨c, d, hc, hd, heq | heq⟩ <;> rw [heq] at h00 h01 h02 h10 h20 h22 <;>
    dsimp only at h00 h01 h02 h10 h20 h22
  · rcases Bool.and_eq_true_iff.mp h01 with ⟨hc01, hd01⟩
    rcases Bool.and_eq_true_iff.mp h02 with ⟨hc02, hd02⟩
    rcases Bool.and_eq_true_iff.mp h10 with ⟨hc10, hd10⟩
    rcases Bool.and_eq_true_iff.mp h20 with ⟨hc20, hd20⟩
    have hc00 : c (0, 0) = true := by
      rcases hc with hc0 | hcG
      · exact inPool0_02_20_imp_00 hc0 hc02 hc20
      · by_contra hcF
        have hcF' : gA (0, 0) = false := by cases h : gA (0, 0) <;> simp_all
        rw [hcG] at hc01 hc02 hc10 hc20
        exact not_sup3_oneGate3 hgA ⟨hcF', hc01, hc02, hc10, hc20⟩
    have hd00 : d (0, 0) = true := by
      rcases hd with hd0 | hdG
      · exact inPool0_02_20_imp_00 hd0 hd02 hd20
      · by_contra hdF
        have hdF' : gA (0, 0) = false := by cases h : gA (0, 0) <;> simp_all
        rw [hdG] at hd01 hd02 hd10 hd20
        exact not_sup3_oneGate3 hgA ⟨hdF', hd01, hd02, hd10, hd20⟩
    rw [hc00, hd00] at h00
    simp at h00
  · rcases Bool.or_eq_false_iff.mp h00 with ⟨hc00, hd00⟩
    rcases Bool.or_eq_false_iff.mp h22 with ⟨hc22, hd22⟩
    rcases hc with hc0 | hcG <;> rcases hd with hd0 | hdG
    · rw [(inPool0_sub_both_false hc0 hc00 hc22).1,
        (inPool0_sub_both_false hd0 hd00 hd22).1] at h02
      simp at h02
    · rw [hdG] at hd00 hd22 h02 h20
      rw [(inPool0_sub_both_false hc0 hc00 hc22).1] at h02
      rw [(inPool0_sub_both_false hc0 hc00 hc22).2] at h20
      simp only [Bool.false_or] at h02 h20
      exact not_sub3_oneGate3 hgA ⟨hd00, hd22, h02, h20⟩
    · rw [hcG] at hc00 hc22 h02 h20
      rw [(inPool0_sub_both_false hd0 hd00 hd22).1] at h02
      rw [(inPool0_sub_both_false hd0 hd00 hd22).2] at h20
      simp only [Bool.or_false] at h02 h20
      exact not_sub3_oneGate3 hgA ⟨hc00, hc22, h02, h20⟩
    · rw [hcG] at hc00 hc22 h02 h20
      rw [hdG] at h02 h20
      simp only [Bool.or_self] at h02 h20
      exact not_sub3_oneGate3 hgA ⟨hc00, hc22, h02, h20⟩

end PEqualNP.Outside.L_meta_93710

theorem PEqualNP.Outside.L_meta_93710 :
    ¬ (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ → ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 5 ∧ ∀ n : ℕ, 2 ≤ n → n ≤ 3 → (∃ T : Set ℕ, o n ∈ T ∧ ∀ w ∈ T, (w < 6 → w < n ∨ (3 ≤ w ∧ w < 3 + n)) ∧ (6 ≤ w → ∀ g ∈ C.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ T)) ∧ ∀ u v : Fin 3, u.val < n → v.val < n → (C.wires (PEqualNP.Represents.oneEach u v)).getD (o n) false = xor (decide (u.val = 0)) (decide (v.val = 0))) := by
  classical
  rintro ⟨C, o, hmono, hsize, hspec⟩
  rcases hspec 2 (by omega) (by omega) with ⟨⟨T, ho2, hT⟩, hev2⟩
  rcases hspec 3 (by omega) (by omega) with ⟨_, hev3⟩
  let Tg : Finset (Fin C.size) := Finset.univ.filter (fun k : Fin C.size => 6 + k.val ∈ T)
  have hTg_ge3 : 3 ≤ Tg.card := by
    by_contra hlt
    have hle2 : Tg.card ≤ 2 := by omega
    rcases PEqualNP.Outside.L_meta_93710.finset_card_le_two Tg hle2 with ⟨k1, k2, hk12, hkcov⟩
    have hnot12_base2 : ∀ w ∈ T, w ≠ 6 + k1 → w ≠ 6 + k2 →
        PEqualNP.Outside.L_meta_93710.Base2 (PEqualNP.Outside.L_meta_93710.val2 C w) := by
      intro w hwT hw1 hw2
      rcases Nat.lt_or_ge w 6 with hwlt6 | hwge6
      · have hw_range := (hT w hwT).1 hwlt6
        rcases (show w = 0 ∨ w = 1 ∨ w = 3 ∨ w = 4 by omega) with rfl | rfl | rfl | rfl
        · rw [PEqualNP.Outside.L_meta_93710.val2_0]; exact Or.inr (Or.inr (Or.inl rfl))
        · rw [PEqualNP.Outside.L_meta_93710.val2_1]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · rw [PEqualNP.Outside.L_meta_93710.val2_3]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · rw [PEqualNP.Outside.L_meta_93710.val2_4]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · rcases Nat.lt_or_ge w (6 + C.size) with hwin | hwout
        · exfalso
          have hmem : (⟨w - 6, by omega⟩ : Fin C.size) ∈ Tg := by
            simp only [Tg, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [show 6 + (w - 6) = w by omega]
            exact hwT
          rcases hkcov _ hmem with hk | hk
          · apply hw1; dsimp at hk; omega
          · apply hw2; dsimp at hk; omega
        · rw [PEqualNP.Outside.L_meta_93710.val2_ge C (by simpa [PEqualNP.CircuitLowerBounds.Circuit.size] using hwout)]
          exact Or.inl rfl
    let g1 := if 6 + k1 ∈ T then PEqualNP.Outside.L_meta_93710.val2 C (6 + k1) else fun _ => false
    let g2 := if 6 + k2 ∈ T then PEqualNP.Outside.L_meta_93710.val2 C (6 + k2) else fun _ => false
    have hg1 : PEqualNP.Outside.L_meta_93710.OneGate2 PEqualNP.Outside.L_meta_93710.Base2 g1 := by
      by_cases h1T : 6 + k1 ∈ T
      · simp only [g1, h1T, ite_true]
        rcases Nat.lt_or_ge k1 C.gates.length with hk1lt | hk1ge
        · have hk1g : C.gates[k1]? = some C.gates[k1] := List.getElem?_eq_getElem hk1lt
          have hgmem : C.gates[k1] ∈ C.gates := List.getElem_mem hk1lt
          have hgm := hmono C.gates[k1] hgmem
          rw [PEqualNP.Outside.L_meta_93710.val2_gate C hk1g]
          rcases PEqualNP.Outside.L_meta_93710.monotone2_gate_repr
              (PEqualNP.Outside.L_meta_93710.val2 C) (6 + k1) C.gates[k1] hgm.1 hgm.2 with
            ⟨a, b, ha, hb, heq⟩
          refine ⟨a, b, ?_, ?_, heq⟩
          · rcases ha with rfl | rfl | ⟨i, hi, hilt, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · have hiT := (hT (6 + k1) h1T).2 (by omega) C.gates[k1] (by simp [hk1g]) i hi hilt
              exact hnot12_base2 i hiT (by omega) (by omega)
          · rcases hb with rfl | rfl | ⟨i, hi, hilt, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · have hiT := (hT (6 + k1) h1T).2 (by omega) C.gates[k1] (by simp [hk1g]) i hi hilt
              exact hnot12_base2 i hiT (by omega) (by omega)
        · rw [PEqualNP.Outside.L_meta_93710.val2_ge C (by omega)]
          exact ⟨fun _ => false, fun _ => false, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
      · simp only [g1, h1T, ite_false]
        exact ⟨fun _ => false, fun _ => false, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
    have hg2 : PEqualNP.Outside.L_meta_93710.OneGate2
        (fun f => PEqualNP.Outside.L_meta_93710.Base2 f ∨ f = g1) g2 := by
      by_cases h2T : 6 + k2 ∈ T
      · simp only [g2, h2T, ite_true]
        rcases Nat.lt_or_ge k2 C.gates.length with hk2lt | hk2ge
        · have hk2g : C.gates[k2]? = some C.gates[k2] := List.getElem?_eq_getElem hk2lt
          have hgmem : C.gates[k2] ∈ C.gates := List.getElem_mem hk2lt
          have hgm := hmono C.gates[k2] hgmem
          rw [PEqualNP.Outside.L_meta_93710.val2_gate C hk2g]
          rcases PEqualNP.Outside.L_meta_93710.monotone2_gate_repr
              (PEqualNP.Outside.L_meta_93710.val2 C) (6 + k2) C.gates[k2] hgm.1 hgm.2 with
            ⟨a, b, ha, hb, heq⟩
          refine ⟨a, b, ?_, ?_, heq⟩
          · rcases ha with rfl | rfl | ⟨i, hi, hilt, rfl⟩
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr (Or.inl rfl))
            · have hiT := (hT (6 + k2) h2T).2 (by omega) C.gates[k2] (by simp [hk2g]) i hi hilt
              by_cases hi1 : i = 6 + k1
              · right; subst hi1; simp [g1, hiT]
              · left; exact hnot12_base2 i hiT hi1 (by omega)
          · rcases hb with rfl | rfl | ⟨i, hi, hilt, rfl⟩
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr (Or.inl rfl))
            · have hiT := (hT (6 + k2) h2T).2 (by omega) C.gates[k2] (by simp [hk2g]) i hi hilt
              by_cases hi1 : i = 6 + k1
              · right; subst hi1; simp [g1, hiT]
              · left; exact hnot12_base2 i hiT hi1 (by omega)
        · rw [PEqualNP.Outside.L_meta_93710.val2_ge C (by omega)]
          exact ⟨fun _ => false, fun _ => false, Or.inl (Or.inl rfl), Or.inl (Or.inl rfl), Or.inl rfl⟩
      · simp only [g2, h2T, ite_false]
        exact ⟨fun _ => false, fun _ => false, Or.inl (Or.inl rfl), Or.inl (Or.inl rfl), Or.inl rfl⟩
    have htgt2 : PEqualNP.Outside.L_meta_93710.Tgt2 (PEqualNP.Outside.L_meta_93710.val2 C (o 2)) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [PEqualNP.Outside.L_meta_93710.val2, PEqualNP.Outside.L_meta_93710.toFin3] using
          hev2 0 0 (by decide) (by decide)
      · simpa [PEqualNP.Outside.L_meta_93710.val2, PEqualNP.Outside.L_meta_93710.toFin3] using
          hev2 0 1 (by decide) (by decide)
      · simpa [PEqualNP.Outside.L_meta_93710.val2, PEqualNP.Outside.L_meta_93710.toFin3] using
          hev2 1 0 (by decide) (by decide)
      · simpa [PEqualNP.Outside.L_meta_93710.val2, PEqualNP.Outside.L_meta_93710.toFin3] using
          hev2 1 1 (by decide) (by decide)
    by_cases ho1 : o 2 = 6 + k1
    · have ho_eq : PEqualNP.Outside.L_meta_93710.val2 C (o 2) = g1 := by
        rw [ho1]; simp [g1, show 6 + k1 ∈ T from ho1 ▸ ho2]
      rw [ho_eq] at htgt2
      exact PEqualNP.Outside.L_meta_93710.not_tgt2_oneGate2 hg1 htgt2
    · by_cases ho2k : o 2 = 6 + k2
      · have ho_eq : PEqualNP.Outside.L_meta_93710.val2 C (o 2) = g2 := by
          rw [ho2k]; simp [g2, show 6 + k2 ∈ T from ho2k ▸ ho2]
        rw [ho_eq] at htgt2
        exact PEqualNP.Outside.L_meta_93710.not_tgt2_twoGate2 hg1 hg2 htgt2
      · exact PEqualNP.Outside.L_meta_93710.not_tgt2_base2
          (hnot12_base2 (o 2) ho2 ho1 ho2k) htgt2
  have hT_mono3 : ∀ w : ℕ, w ∈ T → PEqualNP.Outside.L_meta_93710.IsMonoT (PEqualNP.Outside.L_meta_93710.val3 C w) := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hwT
      rcases Nat.lt_or_ge w 6 with hwlt6 | hwge6
      · have hw_range := (hT w hwT).1 hwlt6
        rcases (show w = 0 ∨ w = 1 ∨ w = 3 ∨ w = 4 by omega) with rfl | rfl | rfl | rfl
        · exact PEqualNP.Outside.L_meta_93710.isMonoT_val3_0 C
        · exact PEqualNP.Outside.L_meta_93710.isMonoT_val3_1 C
        · exact PEqualNP.Outside.L_meta_93710.isMonoT_val3_3 C
        · exact PEqualNP.Outside.L_meta_93710.isMonoT_val3_4 C
      · rcases Nat.lt_or_ge (w - 6) C.gates.length with hlt | hge
        · have hkg : C.gates[w - 6]? = some C.gates[w - 6] := List.getElem?_eq_getElem hlt
          have hgm := hmono C.gates[w - 6] (List.getElem_mem hlt)
          have hval_eq : PEqualNP.Outside.L_meta_93710.val3 C w =
              PEqualNP.Outside.L_meta_93710.gateFn (PEqualNP.Outside.L_meta_93710.val3 C) w C.gates[w - 6] := by
            have := PEqualNP.Outside.L_meta_93710.val3_gate C hkg
            simpa [show 6 + (w - 6) = w by omega] using this
          rw [hval_eq]
          rcases PEqualNP.Outside.L_meta_93710.monotone2_gate_repr
              (PEqualNP.Outside.L_meta_93710.val3 C) w C.gates[w - 6] hgm.1 hgm.2 with
            ⟨a, b, ha, hb, heq⟩
          have haM : PEqualNP.Outside.L_meta_93710.IsMonoT a := by
            rcases ha with rfl | rfl | ⟨i, hi, hilt, rfl⟩
            · exact PEqualNP.Outside.L_meta_93710.isMonoT_false
            · exact PEqualNP.Outside.L_meta_93710.isMonoT_true
            · exact ih i hilt ((hT w hwT).2 hwge6 C.gates[w - 6] (by simp [hkg]) i hi hilt)
          have hbM : PEqualNP.Outside.L_meta_93710.IsMonoT b := by
            rcases hb with rfl | rfl | ⟨i, hi, hilt, rfl⟩
            · exact PEqualNP.Outside.L_meta_93710.isMonoT_false
            · exact PEqualNP.Outside.L_meta_93710.isMonoT_true
            · exact ih i hilt ((hT w hwT).2 hwge6 C.gates[w - 6] (by simp [hkg]) i hi hilt)
          rcases heq with heq | heq <;> rw [heq]
          · exact PEqualNP.Outside.L_meta_93710.isMonoT_and haM hbM
          · exact PEqualNP.Outside.L_meta_93710.isMonoT_or haM hbM
        · rw [PEqualNP.Outside.L_meta_93710.val3_ge C (by omega)]
          exact PEqualNP.Outside.L_meta_93710.isMonoT_false
  let Rg : Finset (Fin C.size) := Finset.univ.filter (fun k : Fin C.size => 6 + k.val ∉ T)
  have hTgRg : Tg.card + Rg.card = C.size := by
    have hu : Tg ∪ Rg = Finset.univ := by
      ext k
      simp only [Tg, Rg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em _
    have hd : Disjoint Tg Rg := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      simp only [Tg, Rg, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2 h1
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
  have hRg_le2 : Rg.card ≤ 2 := by omega
  rcases PEqualNP.Outside.L_meta_93710.finset_card_le_two Rg hRg_le2 with ⟨r1, r2, hr12, hrcov⟩
  have hpool0 : ∀ w : ℕ, w ≠ 6 + r1 → w ≠ 6 + r2 →
      PEqualNP.Outside.L_meta_93710.InPool0 (PEqualNP.Outside.L_meta_93710.val3 C w) := by
    intro w hw1 hw2
    rcases Nat.lt_or_ge w 6 with hwlt6 | hwge6
    · rcases (show w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (PEqualNP.Outside.L_meta_93710.isMonoT_val3_0 C)
      · exact Or.inl (PEqualNP.Outside.L_meta_93710.isMonoT_val3_1 C)
      · exact Or.inr (Or.inl (PEqualNP.Outside.L_meta_93710.val3_2 C))
      · exact Or.inl (PEqualNP.Outside.L_meta_93710.isMonoT_val3_3 C)
      · exact Or.inl (PEqualNP.Outside.L_meta_93710.isMonoT_val3_4 C)
      · exact Or.inr (Or.inr (PEqualNP.Outside.L_meta_93710.val3_5 C))
    · rcases Nat.lt_or_ge w (6 + C.size) with hwin | hwout
      · have hwT : w ∈ T := by
          by_contra hwnt
          have hmem : (⟨w - 6, by omega⟩ : Fin C.size) ∈ Rg := by
            simp only [Rg, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [show 6 + (w - 6) = w by omega]
            exact hwnt
          rcases hrcov _ hmem with hr | hr
          · apply hw1; dsimp at hr; omega
          · apply hw2; dsimp at hr; omega
        exact Or.inl (hT_mono3 w hwT)
      · rw [PEqualNP.Outside.L_meta_93710.val3_ge C (by simpa [PEqualNP.CircuitLowerBounds.Circuit.size] using hwout)]
        exact Or.inl PEqualNP.Outside.L_meta_93710.isMonoT_false
  let gA := PEqualNP.Outside.L_meta_93710.val3 C (6 + r1)
  let gB := PEqualNP.Outside.L_meta_93710.val3 C (6 + r2)
  have hgA : PEqualNP.Outside.L_meta_93710.OneGate3 PEqualNP.Outside.L_meta_93710.InPool0 gA := by
    by_cases hr1lt : r1 < C.gates.length
    · have hk1g : C.gates[r1]? = some C.gates[r1] := List.getElem?_eq_getElem hr1lt
      have hgm := hmono C.gates[r1] (List.getElem_mem hr1lt)
      change PEqualNP.Outside.L_meta_93710.OneGate3 PEqualNP.Outside.L_meta_93710.InPool0
        (PEqualNP.Outside.L_meta_93710.val3 C (6 + r1))
      rw [PEqualNP.Outside.L_meta_93710.val3_gate C hk1g]
      rcases PEqualNP.Outside.L_meta_93710.monotone2_gate_repr
          (PEqualNP.Outside.L_meta_93710.val3 C) (6 + r1) C.gates[r1] hgm.1 hgm.2 with
        ⟨a, b, ha, hb, heq⟩
      refine ⟨a, b, ?_, ?_, heq⟩
      · rcases ha with rfl | rfl | ⟨i, _, hilt, rfl⟩
        · exact Or.inl PEqualNP.Outside.L_meta_93710.isMonoT_false
        · exact Or.inl PEqualNP.Outside.L_meta_93710.isMonoT_true
        · exact hpool0 i (by omega) (by omega)
      · rcases hb with rfl | rfl | ⟨i, _, hilt, rfl⟩
        · exact Or.inl PEqualNP.Outside.L_meta_93710.isMonoT_false
        · exact Or.inl PEqualNP.Outside.L_meta_93710.isMonoT_true
        · exact hpool0 i (by omega) (by omega)
    · change PEqualNP.Outside.L_meta_93710.OneGate3 PEqualNP.Outside.L_meta_93710.InPool0
        (PEqualNP.Outside.L_meta_93710.val3 C (6 + r1))
      rw [PEqualNP.Outside.L_meta_93710.val3_ge C (by omega)]
      exact ⟨fun _ => false, fun _ => false, Or.inl PEqualNP.Outside.L_meta_93710.isMonoT_false,
        Or.inl PEqualNP.Outside.L_meta_93710.isMonoT_false, Or.inl rfl⟩
  have hgB : PEqualNP.Outside.L_meta_93710.OneGate3
      (fun f => PEqualNP.Outside.L_meta_93710.InPool0 f ∨ f = gA) gB := by
    by_cases hr2lt : r2 < C.gates.length
    · have hk2g : C.gates[r2]? = some C.gates[r2] := List.getElem?_eq_getElem hr2lt
      have hgm := hmono C.gates[r2] (List.getElem_mem hr2lt)
      change PEqualNP.Outside.L_meta_93710.OneGate3
        (fun f => PEqualNP.Outside.L_meta_93710.InPool0 f ∨ f = gA)
        (PEqualNP.Outside.L_meta_93710.val3 C (6 + r2))
      rw [PEqualNP.Outside.L_meta_93710.val3_gate C hk2g]
      rcases PEqualNP.Outside.L_meta_93710.monotone2_gate_repr
          (PEqualNP.Outside.L_meta_93710.val3 C) (6 + r2) C.gates[r2] hgm.1 hgm.2 with
        ⟨a, b, ha, hb, heq⟩
      refine ⟨a, b, ?_, ?_, heq⟩
      · rcases ha with rfl | rfl | ⟨i, _, hilt, rfl⟩
        · exact Or.inl (Or.inl PEqualNP.Outside.L_meta_93710.isMonoT_false)
        · exact Or.inl (Or.inl PEqualNP.Outside.L_meta_93710.isMonoT_true)
        · by_cases hi1 : i = 6 + r1
          · right; subst hi1; rfl
          · left; exact hpool0 i hi1 (by omega)
      · rcases hb with rfl | rfl | ⟨i, _, hilt, rfl⟩
        · exact Or.inl (Or.inl PEqualNP.Outside.L_meta_93710.isMonoT_false)
        · exact Or.inl (Or.inl PEqualNP.Outside.L_meta_93710.isMonoT_true)
        · by_cases hi1 : i = 6 + r1
          · right; subst hi1; rfl
          · left; exact hpool0 i hi1 (by omega)
    · change PEqualNP.Outside.L_meta_93710.OneGate3
        (fun f => PEqualNP.Outside.L_meta_93710.InPool0 f ∨ f = gA)
        (PEqualNP.Outside.L_meta_93710.val3 C (6 + r2))
      rw [PEqualNP.Outside.L_meta_93710.val3_ge C (by omega)]
      exact ⟨fun _ => false, fun _ => false,
        Or.inl (Or.inl PEqualNP.Outside.L_meta_93710.isMonoT_false),
        Or.inl (Or.inl PEqualNP.Outside.L_meta_93710.isMonoT_false), Or.inl rfl⟩
  have htgt3 : PEqualNP.Outside.L_meta_93710.Tgt3 (PEqualNP.Outside.L_meta_93710.val3 C (o 3)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hev3 0 0 (by decide) (by decide)
    · exact hev3 0 1 (by decide) (by decide)
    · exact hev3 0 2 (by decide) (by decide)
    · exact hev3 1 0 (by decide) (by decide)
    · exact hev3 2 0 (by decide) (by decide)
    · exact hev3 2 2 (by decide) (by decide)
  by_cases ho3a : o 3 = 6 + r1
  · rw [ho3a] at htgt3
    exact PEqualNP.Outside.L_meta_93710.not_tgt3_oneGate3 hgA htgt3
  · by_cases ho3b : o 3 = 6 + r2
    · rw [ho3b] at htgt3
      exact PEqualNP.Outside.L_meta_93710.not_tgt3_twoGate3 hgA hgB htgt3
    · exact PEqualNP.Outside.L_meta_93710.not_sup3_inPool0 (hpool0 (o 3) ho3a ho3b)
        ⟨htgt3.1, htgt3.2.1, htgt3.2.2.1, htgt3.2.2.2.1, htgt3.2.2.2.2.1⟩
