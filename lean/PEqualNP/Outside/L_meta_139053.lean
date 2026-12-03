import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139053

open PEqualNP.AndCount

abbrev V := Fin 8
abbrev GraphCircuit := AndCountCircuit 8
abbrev ChoiceVector (C : GraphCircuit) := Fin C.size → Bool

private theorem stable (C : GraphCircuit) (U : Finset V) :
    ∀ (d e : ℕ) (i : Fin C.size), i.val < d → i.val < e →
      C.gateValFuel U d i = C.gateValFuel U e i := by
  intro d
  induction d with
  | zero => intro e i hi; omega
  | succ d ih =>
    intro e i hd he
    cases e with
    | zero => omega
    | succ e =>
      simp only [AndCountCircuit.gateValFuel, AndCountCircuit.sideTrue]
      congr 1 <;> (
        simp only [decide_eq_decide]
        refine or_congr Iff.rfl (exists_congr fun j => and_congr Iff.rfl ?_)
        refine ⟨?_, ?_⟩
        · rintro ⟨hj, hv⟩
          exact ⟨hj, by rw [← ih e j (by omega) (by omega)]; exact hv⟩
        · rintro ⟨hj, hv⟩
          exact ⟨hj, by rw [ih e j (by omega) (by omega)]; exact hv⟩)

private def vars (C : GraphCircuit) (i : Fin C.size) (b : Bool) : Finset V :=
  if b then C.leftVars i else C.rightVars i

private def gates (C : GraphCircuit) (i : Fin C.size) (b : Bool) : Finset (Fin C.size) :=
  if b then C.leftGates i else C.rightGates i

private def side (C : GraphCircuit) (U : Finset V) (i : Fin C.size) (b : Bool) : Bool :=
  AndCountCircuit.sideTrue U (vars C i b) (gates C i b) i (C.gateVal U)

private theorem step (C : GraphCircuit) (U : Finset V) (i : Fin C.size) :
    C.gateVal U i = (side C U i true && side C U i false) := by
  have h : C.gateVal U i = C.gateValFuel U (i.val+1) i :=
    stable C U C.size _ i i.isLt (by omega)
  rw [h]
  simp only [side, vars, gates, ite_true, Bool.false_eq_true, ite_false,
    AndCountCircuit.gateValFuel, AndCountCircuit.sideTrue, AndCountCircuit.gateVal]
  congr 1 <;> (
    simp only [decide_eq_decide]
    refine or_congr Iff.rfl (exists_congr fun j => and_congr Iff.rfl ?_)
    refine ⟨?_, ?_⟩
    · rintro ⟨hj, hv⟩
      exact ⟨hj, by rw [← stable C U i.val C.size j (by omega) j.isLt]; exact hv⟩
    · rintro ⟨hj, hv⟩
      exact ⟨hj, by rw [stable C U i.val C.size j (by omega) j.isLt]; exact hv⟩)

private theorem side_false (C : GraphCircuit) (U : Finset V) (i : Fin C.size) (b : Bool) :
    side C U i b = false ↔
      (∀ v ∈ vars C i b, v ∉ U) ∧
      (∀ j ∈ gates C i b, j < i → C.gateVal U j = false) := by
  simp [side, AndCountCircuit.sideTrue]

private theorem eval_false (C : GraphCircuit) (U : Finset V) :
    C.eval U = false ↔ (∀ v ∈ C.outVars, v ∉ U) ∧
      (∀ i ∈ C.outGates, C.gateVal U i = false) := by
  simp [AndCountCircuit.eval]

private theorem false_of_side {C : GraphCircuit} {U : Finset V} {i : Fin C.size} {b : Bool}
    (h : side C U i b = false) : C.gateVal U i = false := by
  rw [step]
  cases b <;> simp_all

private def Admits (C : GraphCircuit) (U : Finset V) (q : ChoiceVector C) : Prop :=
  ∀ i, C.gateVal U i = false → side C U i (q i) = false

private theorem admission (C : GraphCircuit) (U : Finset V) : ∃ q, Admits C U q := by
  refine ⟨fun i => !(side C U i true), ?_⟩
  intro i hi
  rw [step] at hi
  cases h : side C U i true <;> simp_all

private theorem union_gate {C : GraphCircuit} {U W : Finset V} {q : ChoiceVector C}
    (hu : Admits C U q) (hw : Admits C W q) : ∀ i,
    C.gateVal U i = false → C.gateVal W i = false → C.gateVal (U ∪ W) i = false := by
  refine Fin.strong_induction_on ?_
  intro i ih hu0 hw0
  obtain ⟨vu, gu⟩ := (side_false C U i (q i)).mp (hu i hu0)
  obtain ⟨vw, gw⟩ := (side_false C W i (q i)).mp (hw i hw0)
  apply false_of_side (b := q i)
  apply (side_false C (U ∪ W) i (q i)).mpr
  exact ⟨fun v hv h => (Finset.mem_union.mp h).elim (vu v hv) (vw v hv),
    fun j hj lt => ih j lt (gu j hj lt) (gw j hj lt)⟩

private theorem union_eval {C : GraphCircuit} {U W : Finset V} {q : ChoiceVector C}
    (hu : Admits C U q) (hw : Admits C W q) (eu : C.eval U = false)
    (ew : C.eval W = false) : C.eval (U ∪ W) = false := by
  obtain ⟨vu, gu⟩ := (eval_false C U).mp eu
  obtain ⟨vw, gw⟩ := (eval_false C W).mp ew
  apply (eval_false C (U ∪ W)).mpr
  exact ⟨fun v hv h => (Finset.mem_union.mp h).elim (vu v hv) (vw v hv),
    fun i hi => union_gate hu hw i (gu i hi) (gw i hi)⟩

private theorem monotone (C : GraphCircuit) {U W : Finset V} (h : U ⊆ W) :
    C.eval W = false → C.eval U = false := by
  have gd : ∀ i, C.gateVal W i = false → C.gateVal U i = false := by
    refine Fin.strong_induction_on ?_
    intro i ih hW
    obtain ⟨q, hq⟩ := admission C W
    obtain ⟨vs, gs⟩ := (side_false C W i (q i)).mp (hq i hW)
    apply false_of_side (b := q i)
    apply (side_false C U i (q i)).mpr
    exact ⟨fun v hv hu => vs v hv (h hu), fun j hj lt => ih j lt (gs j hj lt)⟩
  intro e
  obtain ⟨vs, gs⟩ := (eval_false C W).mp e
  exact (eval_false C U).mpr ⟨fun v hv hu => vs v hv (h hu), fun i hi => gd i (gs i hi)⟩

private def rows (k : Fin 8) : Finset V :=
  ([{1, 3}, {0, 2, 3}, {1, 4}, {0, 2, 4}, {0, 5}, {1, 5}, {0, 2, 6}, {1, 7}] :
    List (Finset V)).get ⟨k.val, k.isLt⟩

private theorem rows_inj : Function.Injective rows := by decide +kernel

private theorem distinct_choices (C : GraphCircuit)
    (he : ∀ a, C.eval (rows a) = false ∧ ∀ u ∉ rows a, C.eval (insert u (rows a)) = true)
    {a b : Fin 8} {q : ChoiceVector C} (ha : Admits C (rows a) q)
    (hb : Admits C (rows b) q) : a = b := by
  apply rows_inj
  have h := union_eval ha hb (he a).1 (he b).1
  apply Finset.Subset.antisymm
  · intro v hv
    by_contra miss
    have sub : insert v (rows b) ⊆ rows a ∪ rows b := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Finset.mem_union_left _ hv
      · exact Finset.mem_union_right _ hw
    have := monotone C sub h
    rw [(he b).2 v miss] at this
    contradiction
  · intro v hv
    by_contra miss
    have sub : insert v (rows a) ⊆ rows a ∪ rows b := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Finset.mem_union_right _ hv
      · exact Finset.mem_union_left _ hw
    have := monotone C sub h
    rw [(he a).2 v miss] at this
    contradiction

private def flipAt (C : GraphCircuit) (i : Fin C.size) (q : ChoiceVector C) : ChoiceVector C :=
  fun j => if j = i then !q j else q j

private theorem flip_twice (C : GraphCircuit) (i : Fin C.size) (q : ChoiceVector C) :
    flipAt C i (flipAt C i q) = q := by
  funext j
  by_cases h : j = i <;> simp [flipAt, h]

private theorem pow_prod (k : ℕ) (p : Fin k → Bool → Bool) :
    Fintype.card {x : Fin k → Bool // ∀ i, p i (x i) = false} = 0 ∨
      ∃ j, Fintype.card {x : Fin k → Bool // ∀ i, p i (x i) = false} = 2 ^ j := by
  have e : {x : Fin k → Bool // ∀ i, p i (x i) = false} ≃ ((i : Fin k) → {b : Bool // p i b = false}) :=
    Equiv.subtypePiEquivPi (β := fun _ => Bool) (p := fun i b => p i b = false)
  rw [Fintype.card_congr e, Fintype.card_pi]
  apply Finset.prod_induction _ (fun n => n = 0 ∨ ∃ j, n = 2 ^ j)
  · rintro a b (rfl | ⟨j, rfl⟩) (rfl | ⟨l, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inl (zero_mul _)
    · exact Or.inl (mul_zero _)
    · exact Or.inr ⟨j + l, (pow_add 2 j l).symm⟩
  · exact Or.inr ⟨0, rfl⟩
  · intro i _
    have hle : Fintype.card {b : Bool // p i b = false} ≤ 2 :=
      (Fintype.card_subtype_le _).trans (le_of_eq Fintype.card_bool)
    rcases (by omega : Fintype.card {b : Bool // p i b = false} = 0 ∨
        Fintype.card {b : Bool // p i b = false} = 1 ∨ Fintype.card {b : Bool // p i b = false} = 2)
      with h | h | h
    · exact Or.inl h
    · exact Or.inr ⟨0, h⟩
    · exact Or.inr ⟨1, h⟩

private def w : V := 2

private theorem w_count : Fintype.card {a : Fin 8 // w ∈ rows a} = 3 := by
  rw [Fintype.card_subtype]
  decide

private theorem impossible (C : GraphCircuit) (size : C.size ≤ 3)
    (he : ∀ a, C.eval (rows a) = false ∧ ∀ u ∉ rows a, C.eval (insert u (rows a)) = true) :
    False := by
  choose q hq using fun a => admission C (rows a)
  have cap : Fintype.card (ChoiceVector C) ≤ 8 := by
    simp only [ChoiceVector, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) size
  have inj : Function.Injective q := by
    intro a b eq
    exact distinct_choices C he (hq a) (by simpa only [eq] using hq b)
  have full : Function.Surjective q := by
    apply ((Fintype.bijective_iff_injective_and_card q).mpr ⟨inj, ?_⟩).2
    have lower := Fintype.card_le_of_injective q inj
    simp only [Fintype.card_fin] at lower ⊢
    omega
  have forced : ∀ a i, C.gateVal (rows a) i = false := by
    intro a i
    by_contra hf
    have adm : Admits C (rows a) (flipAt C i (q a)) := by
      intro j hj
      have ne : j ≠ i := by rintro rfl; exact hf hj
      simpa [flipAt, ne] using hq a j hj
    obtain ⟨b, hb⟩ := full _
    have ab := distinct_choices C he adm (hb ▸ hq b)
    subst b
    have impossible := congrFun hb i
    cases h : q a i <;> simp [flipAt, h] at impossible
  have no_out : w ∉ C.outVars := by
    intro h
    exact ((eval_false C (rows 1)).mp (he 1).1).1 w h (by decide)
  let p : Fin C.size → Bool → Bool := fun i b => decide (w ∈ vars C i b)
  have charac : ∀ a, w ∈ rows a ↔ ∀ i, p i (q a i) = false := by
    intro a
    constructor
    · intro hw i
      have h := ((side_false C (rows a) i (q a i)).mp (hq a i (forced a i))).1
      simp only [p, decide_eq_false_iff_not]
      exact fun hm => h w hm hw
    · intro hall
      by_contra hw
      have added : C.eval (insert w (rows a)) = false := by
        apply (eval_false C _).mpr
        refine ⟨?_, ?_⟩
        · intro v hv hm
          rcases Finset.mem_insert.mp hm with rfl | hm
          · exact no_out hv
          · exact ((eval_false C (rows a)).mp (he a).1).1 v hv hm
        · have all_false : ∀ i, C.gateVal (insert w (rows a)) i = false := by
            refine Fin.strong_induction_on ?_
            intro i ih
            apply false_of_side (b := q a i)
            apply (side_false C _ i (q a i)).mpr
            refine ⟨?_, fun j _ lt => ih j lt⟩
            intro v hv hm
            rcases Finset.mem_insert.mp hm with rfl | hm
            · have := hall i
              simp only [p, decide_eq_false_iff_not] at this
              exact this hv
            · exact ((side_false C (rows a) i (q a i)).mp (hq a i (forced a i))).1 v hv hm
          exact fun i _ => all_false i
      rw [(he a).2 w hw] at added
      contradiction
  have hp := pow_prod C.size p
  rw [← Fintype.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective q ⟨inj, full⟩) charac), w_count] at hp
  rcases hp with h | ⟨j, h⟩
  · omega
  · have hj : j < 4 := by
      by_contra hj
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (not_lt.mp hj)
      omega
    interval_cases j <;> omega

end PEqualNP.Outside.L_meta_139053

theorem PEqualNP.Outside.L_meta_139053 :
¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  intro hex
  obtain ⟨C, _, hsize, hC⟩ := hex
  apply PEqualNP.Outside.L_meta_139053.impossible C hsize
  intro a
  apply hC
  fin_cases a
  all_goals
    constructor
    · intro x hx y hy
      fin_cases x <;> fin_cases y <;>
        first | decide | exact ((by decide : ¬ _ ∈ _) hx).elim |
          exact ((by decide : ¬ _ ∈ _) hy).elim
    · intro x hx
      fin_cases x <;>
        first | exact (hx (by decide)).elim | exact ⟨0, by decide, by decide⟩ |
          exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩ |
          exact ⟨3, by decide, by decide⟩ | exact ⟨4, by decide, by decide⟩ |
          exact ⟨5, by decide, by decide⟩ | exact ⟨6, by decide, by decide⟩ |
          exact ⟨7, by decide, by decide⟩
