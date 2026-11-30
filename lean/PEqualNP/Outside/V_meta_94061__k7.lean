import PEqualNP.Defs

-- Support argument adapted from the project support helper and V_meta_78383__k10.

namespace PEqualNP.Outside.V_meta_94061__k7_aux.Lower



open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity



def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (charge : ℕ)
    (hg : g.inputs.length ≤ charge + 1)
    (h : Cnt t L) : Cnt (t + charge) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + (charge + 1) := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

def gateCharge (g : Gate) : ℕ :=
  match g.op with
  | .not => 0
  | _ => 1

def charges : List Gate → ℕ
  | [] => 0
  | g :: gs => gateCharge g + charges gs

theorem gateCharge_le (g : Gate) : gateCharge g ≤ 1 := by
  cases h : g.op <;> simp [gateCharge, h]

theorem charges_le (gs : List Gate) : charges gs ≤ gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hh := gateCharge_le g
    simp only [charges, List.length_cons]
    omega

theorem charges_lt_of_not (gs : List Gate)
    (hasNot : ∃ g ∈ gs, g.op = GateOp.not) : charges gs < gs.length := by
  induction gs with
  | nil => simp at hasNot
  | cons g gs ih =>
    obtain ⟨d, hd, nd⟩ := hasNot
    rcases List.mem_cons.mp hd with e | hd
    · subst d
      simpa [charges, gateCharge, nd] using Nat.lt_succ_of_le (charges_le gs)
    · have ht := ih ⟨d, hd, nd⟩
      have hg := gateCharge_le g
      simp only [charges, List.length_cons]
      omega

theorem arity_le_charge (g : Gate) (ok : NOk g) :
    g.inputs.length ≤ gateCharge g + 1 := by
  by_cases isNot : g.op = GateOp.not
  · simpa [gateCharge, isNot] using ok.2 isNot
  · have charge : gateCharge g = 1 := by
      cases h : g.op <;> simp_all [gateCharge]
    simpa [charge] using ok.1.2

theorem cnt_charged {n : ℕ} (gs : List Gate) :
    ∀ (t : ℕ) (L : List (Finset (Fin n))),
      (∀ g ∈ gs, NOk g) → Cnt t L → Cnt (t + charges gs) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have hs := cnt_step t L g (gateCharge g)
      (arity_le_charge g (hok g List.mem_cons_self)) h
    have hrest := ih (t + gateCharge g) (L ++ [gateSupp L g])
      (fun d hd => hok d (List.mem_cons_of_mem _ hd)) hs
    simpa [charges, suppsFrom, Nat.add_assoc] using hrest

theorem lower_of_not {n s : ℕ} {f : (Fin n → Bool) → Bool}
    (essential : ∀ i, ∃ x, f (Function.update x i (!x i)) ≠ f x)
    (hasNot : ∀ C : Circuit, FanInTwo C → (∀ x, C.eval (List.ofFn x) = f x) →
      ∃ g ∈ C.gates, g.op = GateOp.not)
    (small : HasCircuitSize n f s) : n ≤ s := by
  obtain ⟨C, ok, hsz, hev⟩ := small
  let gs := C.gates.map normGate
  have normOK : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hg
    exact normGate_nok d (ok d hd)
  have normNot : ∃ g ∈ gs, g.op = GateOp.not := by
    obtain ⟨g, hg, hn⟩ := hasNot C ok hev
    exact ⟨normGate g, List.mem_map.mpr ⟨g, hg, rfl⟩, by simp [normGate, hn]⟩
  have evalNorm (x : Fin n → Bool) :
      (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    change (wiresFrom (C.gates.map normGate) (List.ofFn x)).getD C.output false = f x
    rw [wiresFrom_norm]
    exact hev x
  set S := (suppsFrom gs (inputSupps n)).getD C.output ∅ with hS
  have hall : ∀ i : Fin n, i ∈ S := by
    intro i
    by_contra hi
    obtain ⟨x, hx⟩ := essential i
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have ne : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne ne])
    rw [← evalNorm, ← evalNorm]
    exact hag
  have hcard : S.card = n := by rw [Finset.eq_univ_of_forall hall]; simp
  have hc := cnt_charged gs 0 (inputSupps n) normOK cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS, hcard] at hc
  have hcharge := charges_lt_of_not gs normNot
  have hlen : gs.length ≤ s := by simpa [gs, Circuit.size] using hsz
  omega

end PEqualNP.Outside.V_meta_94061__k7_aux.Lower

namespace PEqualNP.Outside.V_meta_94061__k7_aux.Antitone

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def banksLe (x y : List Bool) : Prop :=
  x.length = y.length ∧ ∀ i, x.getD i false = true → y.getD i false = true

private def appendGate (wires : List Bool) (gate : Gate) : List Bool :=
  wires ++ [gate.op.eval (gate.inputs.map fun i => wires.getD i false)]

private theorem gateValueLe (gate : Gate) (op : gate.op = .and ∨ gate.op = .or)
    {x y : List Bool} (inputLe : banksLe x y)
    (oldTrue : gate.op.eval (gate.inputs.map fun i => x.getD i false) = true) :
    gate.op.eval (gate.inputs.map fun i => y.getD i false) = true := by
  rcases op with op | op <;> rw [op] at oldTrue ⊢ <;> simp [GateOp.eval] at oldTrue ⊢
  · intro i hi
    exact inputLe.2 i (oldTrue i hi)
  · obtain ⟨i, hi, active⟩ := oldTrue
    exact ⟨i, hi, inputLe.2 i active⟩

private theorem banksLe_appendGate (gate : Gate) (op : gate.op = .and ∨ gate.op = .or)
    {x y : List Bool} (inputLe : banksLe x y) :
    banksLe (appendGate x gate) (appendGate y gate) := by
  refine ⟨by simp [appendGate, inputLe.1], ?_⟩
  intro i oldTrue
  by_cases oldWire : i < x.length
  · have newWire : i < y.length := inputLe.1 ▸ oldWire
    rw [appendGate, List.getD_append _ _ _ _ oldWire] at oldTrue
    rw [appendGate, List.getD_append _ _ _ _ newWire]
    exact inputLe.2 i oldTrue
  · have notNewWire : ¬ i < y.length := inputLe.1 ▸ oldWire
    rw [appendGate, List.getD_append_right _ _ _ _ (Nat.le_of_not_gt oldWire)] at oldTrue
    rw [appendGate, List.getD_append_right _ _ _ _ (Nat.le_of_not_gt notNewWire), ← inputLe.1]
    cases h : i - x.length with
    | zero =>
      simp only [h, List.getD_cons_zero] at oldTrue ⊢
      exact gateValueLe gate op inputLe oldTrue
    | succ j => simp [h] at oldTrue

private theorem banksLe_fold (gates : List Gate)
    (basis : ∀ gate ∈ gates, gate.op = .and ∨ gate.op = .or) (x y : List Bool)
    (inputLe : banksLe x y) :
    banksLe (gates.foldl appendGate x) (gates.foldl appendGate y) := by
  induction gates generalizing x y with
  | nil => exact inputLe
  | cons gate rest ih =>
    exact ih (fun g hg => basis g (List.mem_cons_of_mem _ hg)) _ _
      (banksLe_appendGate gate (basis gate (by simp)) inputLe)

theorem eval_mono_noNot (circuit : Circuit) (fan : FanInTwo circuit)
    (noNot : ∀ gate ∈ circuit.gates, gate.op ≠ .not) {n : Nat} {x y : Fin n → Bool}
    (inputLe : ∀ i, x i = true → y i = true)
    (oldTrue : circuit.eval (List.ofFn x) = true) : circuit.eval (List.ofFn y) = true := by
  have basis (gate : Gate) (member : gate ∈ circuit.gates) :
      gate.op = .and ∨ gate.op = .or := by
    have ops := (fan gate member).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ops
    rcases ops with gateAnd | gateOr | gateNot
    · exact Or.inl gateAnd
    · exact Or.inr gateOr
    · exact (noNot gate member gateNot).elim
  have inputBanks : banksLe (List.ofFn x) (List.ofFn y) := by
    refine ⟨by simp, ?_⟩
    intro i active
    by_cases inRange : i < n
    · have inX : i < (List.ofFn x).length := by simpa using inRange
      have inY : i < (List.ofFn y).length := by simpa using inRange
      rw [List.getD_eq_getElem _ _ inX, List.getElem_ofFn] at active
      rw [List.getD_eq_getElem _ _ inY, List.getElem_ofFn]
      exact inputLe ⟨i, inRange⟩ active
    · have missing : (List.ofFn x).length ≤ i := by simpa using Nat.le_of_not_gt inRange
      rw [List.getD_eq_default _ _ missing] at active
      contradiction
  exact (banksLe_fold circuit.gates basis _ _ inputBanks).2 circuit.output oldTrue

theorem exists_not_of_drop (circuit : Circuit) (fan : FanInTwo circuit)
    {n : Nat} {x y : Fin n → Bool} (inputLe : ∀ i, x i = true → y i = true)
    (oldTrue : circuit.eval (List.ofFn x) = true)
    (newFalse : circuit.eval (List.ofFn y) = false) :
    ∃ gate ∈ circuit.gates, gate.op = .not := by
  by_contra absent
  have noNot : ∀ gate ∈ circuit.gates, gate.op ≠ .not :=
    fun gate member isNot => absent ⟨gate, member, isNot⟩
  have inconsistent := eval_mono_noNot circuit fan noNot inputLe oldTrue
  rw [newFalse] at inconsistent
  contradiction

theorem exists_not_of_constant_drop (circuit : Circuit) (fan : FanInTwo circuit)
    {n : Nat} {f : (Fin n → Bool) → Bool}
    (compute : ∀ x, circuit.eval (List.ofFn x) = f x)
    (atZero : f (fun _ => false) = true) (atOne : f (fun _ => true) = false) :
    ∃ gate ∈ circuit.gates, gate.op = .not :=
  exists_not_of_drop circuit fan (fun _ _ => rfl)
    ((compute (fun _ => false)).trans atZero) ((compute (fun _ => true)).trans atOne)

end PEqualNP.Outside.V_meta_94061__k7_aux.Antitone

namespace PEqualNP.Outside.V_meta_94061__k7_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target (x : Fin 7 → Bool) : Bool :=
  (1431786839 + 1431655767 * 2 ^ 32 + 1431655767 * 2 ^ 64 + 1431655767 * 2 ^ 96 : ℕ).testBit (tableIndex x)

def circuit : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [0, 11]⟩, ⟨.not, [12]⟩], 13⟩

theorem circuitFan : FanInTwo circuit := by
  intro gate belongs
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem circuitCorrect : ∀ x : Fin 7 → Bool, circuit.eval (List.ofFn x) = target x := by
  decide +kernel

def essentialRow (i : Fin 7) : ℕ := ([2, 1, 1, 1, 33, 17, 17] : List ℕ).get i

def inputs (row : ℕ) (i : Fin 7) : Bool := row.testBit i.val

set_option maxRecDepth 20000 in
theorem flips :
    ∀ i : Fin 7, target (Function.update (inputs (essentialRow i)) i (!(inputs (essentialRow i) i))) ≠
      target (inputs (essentialRow i)) := by
  decide +kernel

theorem essential (i : Fin 7) :
    ∃ x, target (Function.update x i (!x i)) ≠ target x :=
  ⟨inputs (essentialRow i), flips i⟩

theorem atZero : target (fun _ => false) = true := by decide +kernel
theorem atOne : target (fun _ => true) = false := by decide +kernel

end PEqualNP.Outside.V_meta_94061__k7_aux

theorem PEqualNP.Outside.V_meta_94061__k7 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1431786839 + 1431655767 * 2 ^ 32 + 1431655767 * 2 ^ 64 + 1431655767 * 2 ^ 96 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1431786839 + 1431655767 * 2 ^ 32 + 1431655767 * 2 ^ 64 + 1431655767 * 2 ^ 96 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t := by
  refine ⟨⟨PEqualNP.Outside.V_meta_94061__k7_aux.circuit, PEqualNP.Outside.V_meta_94061__k7_aux.circuitFan, by decide, PEqualNP.Outside.V_meta_94061__k7_aux.circuitCorrect⟩, ?_⟩
  intro t small
  exact PEqualNP.Outside.V_meta_94061__k7_aux.Lower.lower_of_not PEqualNP.Outside.V_meta_94061__k7_aux.essential
    (fun C fan compute => PEqualNP.Outside.V_meta_94061__k7_aux.Antitone.exists_not_of_constant_drop C fan compute
      PEqualNP.Outside.V_meta_94061__k7_aux.atZero PEqualNP.Outside.V_meta_94061__k7_aux.atOne) small

