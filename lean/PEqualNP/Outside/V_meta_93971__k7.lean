import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_93971__k7_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def gateCost (gate : Gate) : ℕ :=
  match gate.op with
  | .not => 0
  | _ => 1

def gateBudget (gates : List Gate) : ℕ := (gates.map gateCost).sum

@[simp] theorem gateBudget_append (a b : List Gate) :
    gateBudget (a ++ b) = gateBudget a + gateBudget b := by
  simp [gateBudget]

@[simp] theorem gateBudget_singleton (g : Gate) : gateBudget [g] = gateCost g := by
  simp [gateBudget]

theorem gateCost_le_one (g : Gate) : gateCost g ≤ 1 := by
  cases h : g.op <;> simp [gateCost, h]

theorem gateBudget_le_length (gs : List Gate) : gateBudget gs ≤ gs.length := by
  induction gs with
  | nil => decide
  | cons g gs ih =>
    change gateCost g + gateBudget gs ≤ gs.length + 1
    have := gateCost_le_one g
    omega

theorem gateBudget_lt_length_of_not (gs : List Gate)
    (hn : ∃ g ∈ gs, g.op = .not) : gateBudget gs < gs.length := by
  induction gs with
  | nil => simp at hn
  | cons g gs ih =>
    obtain ⟨j, hj, hnot⟩ := hn
    change gateCost g + gateBudget gs < gs.length + 1
    rcases List.mem_cons.mp hj with rfl | hj
    · have := gateBudget_le_length gs
      simp [gateCost, hnot]
      omega
    · have := ih ⟨j, hj, hnot⟩
      have := gateCost_le_one g
      omega

def effectiveInputs (gate : Gate) : List ℕ :=
  match gate.op with
  | .not => gate.inputs.take 1
  | _ => gate.inputs

theorem effectiveInputs_length (g : Gate) (hArity : g.inputs.length ≤ 2) :
    (effectiveInputs g).length ≤ 1 + gateCost g := by
  cases h : g.op <;> simp [effectiveInputs, gateCost, h, hArity]

def wireValues (gates : List Gate) (bits : List Bool) : List Bool :=
  (⟨gates, 0⟩ : Circuit).wires bits

def gateValue (gate : Gate) (values : List Bool) : Bool :=
  gate.op.eval (gate.inputs.map fun i => values.getD i false)

theorem gateValue_effective (gate : Gate) (values : List Bool) :
    gateValue gate values = gate.op.eval ((effectiveInputs gate).map fun i => values.getD i false) := by
  cases h : gate.op <;> simp [gateValue, effectiveInputs, GateOp.eval, h]
  cases hs : gate.inputs <;> simp

theorem wires_append (gates : List Gate) (gate : Gate) (bits : List Bool) :
    wireValues (gates ++ [gate]) bits =
      wireValues gates bits ++ [gateValue gate (wireValues gates bits)] := by
  simp [wireValues, Circuit.wires, gateValue, List.foldl_append]

theorem wires_length (gates : List Gate) (bits : List Bool) :
    (wireValues gates bits).length = bits.length + gates.length := by
  induction gates using List.reverseRecOn with
  | nil => rfl
  | append_singleton gates gate ih => simp [wires_append, ih, Nat.add_assoc]

theorem getD_extend (values : List Bool) (b : Bool) (i : ℕ) :
    (values ++ [b]).getD i false =
      if i = values.length then b else values.getD i false := by
  by_cases hEqual : i = values.length
  · subst i
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp
  · rw [ite_eq_right hEqual]
    by_cases hEarlier : i < values.length
    · exact List.getD_append _ _ _ _ hEarlier
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_wires_append (gates : List Gate) (gate : Gate) (bits : List Bool) (i : ℕ) :
    (wireValues (gates ++ [gate]) bits).getD i false =
      if i = bits.length + gates.length then gateValue gate (wireValues gates bits)
      else (wireValues gates bits).getD i false := by
  rw [wires_append, getD_extend, wires_length]

theorem dependencies (gates : List Gate) (n : ℕ) (outputs : Finset ℕ)
    (hArity : ∀ gate ∈ gates, gate.inputs.length ≤ 2) :
    ∃ inputs : Finset ℕ, inputs.card ≤ outputs.card + gateBudget gates ∧
      ∀ a b : List Bool, a.length = n → b.length = n →
        (∀ i ∈ inputs, a.getD i false = b.getD i false) →
        ∀ i ∈ outputs, (wireValues gates a).getD i false = (wireValues gates b).getD i false := by
  induction gates using List.reverseRecOn generalizing outputs with
  | nil => exact ⟨outputs, by simp [gateBudget], fun _ _ _ _ h => h⟩
  | append_singleton gates gate ih =>
    have hOld : ∀ g ∈ gates, g.inputs.length ≤ 2 :=
      fun g hg => hArity g (List.mem_append_left _ hg)
    let newWire := n + gates.length
    by_cases hUsed : newWire ∈ outputs
    · let required := outputs.erase newWire ∪ (effectiveInputs gate).toFinset
      obtain ⟨inputs, hCount, hDepends⟩ := ih required hOld
      have hRequired : required.card ≤ outputs.card + gateCost gate := by
        have hUnion := Finset.card_union_le (outputs.erase newWire) (effectiveInputs gate).toFinset
        have hErase := Finset.card_erase_add_one hUsed
        have hReads := List.toFinset_card_le (l := effectiveInputs gate)
        have hGate := effectiveInputs_length gate (hArity gate (by simp))
        unfold required
        omega
      refine ⟨inputs, by simp only [gateBudget_append, gateBudget_singleton]; omega, ?_⟩
      intro a b ha hb hAgree i hi
      have hPrevious := hDepends a b ha hb hAgree
      rw [getD_wires_append, getD_wires_append, ha, hb]
      change (if i = newWire then _ else _) = (if i = newWire then _ else _)
      by_cases hNew : i = newWire
      · simp only [ite_eq_left hNew]
        simp only [gateValue_effective]
        congr 1
        exact List.map_congr_left (fun j hj =>
          hPrevious j (Finset.mem_union_right _ (List.mem_toFinset.mpr hj)))
      · simp only [ite_eq_right hNew]
        exact hPrevious i (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hNew, hi⟩))
    · obtain ⟨inputs, hCount, hDepends⟩ := ih outputs hOld
      refine ⟨inputs, by simp only [gateBudget_append, gateBudget_singleton]; omega, ?_⟩
      intro a b ha hb hAgree i hi
      have hNew : i ≠ newWire := fun he => hUsed (he ▸ hi)
      rw [getD_wires_append, getD_wires_append, ha, hb]
      change (if i = newWire then _ else _) = (if i = newWire then _ else _)
      simp only [ite_eq_right hNew]
      exact hDepends a b ha hb hAgree i hi



def Rel (w w' : List Bool) : Prop := w.length = w'.length ∧ ∀ i, w.getD i false = true → w'.getD i false = true

theorem getD_snoc (w : List Bool) (b : Bool) (i : ℕ) :
    (w ++ [b]).getD i false = if i < w.length then w.getD i false else if i = w.length then b else false := by
  rcases Nat.lt_or_ge i w.length with h | h
  · simp [h, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · rcases Nat.eq_or_lt_of_le h with h | h
    · subst h; simp [List.getD_eq_getElem?_getD]
    · have h1 : ¬ i < w.length := by omega
      have h2 : i ≠ w.length := by omega
      simp only [h1, h2, if_false]
      rw [List.getD_eq_default]
      simp; omega

theorem eval_mono (g : Gate) (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) (w w' : List Bool) (h : Rel w w')
    (he : g.op.eval (g.inputs.map fun i => w.getD i false) = true) :
    g.op.eval (g.inputs.map fun i => w'.getD i false) = true := by
  rcases hg with hg | hg <;> rw [hg] at he ⊢ <;> simp only [GateOp.eval, List.all_map, List.any_map, List.all_eq_true, List.any_eq_true, Function.comp, id] at he ⊢
  · intro i hi; exact h.2 i (he i hi)
  · obtain ⟨i, hi, hv⟩ := he; exact ⟨i, hi, h.2 i hv⟩

theorem fold_mono : ∀ (gs : List Gate), (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) →
    ∀ w w' : List Bool, Rel w w' →
    Rel (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w)
        (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w')
  | [], _, w, w', h => h
  | g :: gs, hg, w, w', h => by
    simp only [List.foldl_cons]
    apply fold_mono gs (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    refine ⟨by simp [h.1], ?_⟩
    intro i hi
    rw [getD_snoc] at hi ⊢
    rw [← h.1]
    split_ifs at hi ⊢ with h1 h2
    · exact h.2 i hi
    · exact eval_mono g (hg g (List.mem_cons_self ..)) w w' h hi


def ProbeData (truth : (Fin 7 → Bool) → Bool) (probe : Fin 7 → ℕ) : Prop := 
    ∀ i : Fin 7,
      truth (fun j => (probe i).testBit j.val) ≠
        truth (fun j => (probe i - 2 ^ i.val).testBit j.val) ∧
      ∀ j : Fin 7, j ≠ i →
        (probe i).testBit j.val = (probe i - 2 ^ i.val).testBit j.val
theorem full_support (truth : (Fin 7 → Bool) → Bool) (probe : Fin 7 → ℕ) (probes : ProbeData truth probe) (gates : List Gate) (output : ℕ) (inputs : Finset ℕ)
    (hEval : ∀ x : Fin 7 → Bool, (⟨gates, output⟩ : Circuit).eval (List.ofFn x) = truth x)
    (hDepends : ∀ a b : List Bool, a.length = 7 → b.length = 7 →
      (∀ k ∈ inputs, a.getD k false = b.getD k false) →
      (⟨gates, output⟩ : Circuit).eval a = (⟨gates, output⟩ : Circuit).eval b) :
    7 ≤ inputs.card := by
  have hAll : (Finset.univ : Finset (Fin 7)).image Fin.val ⊆ inputs := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    by_contra hMissing
    let a : Fin 7 → Bool := fun k => (probe i).testBit k.val
    let b : Fin 7 → Bool := fun k => (probe i - 2 ^ i.val).testBit k.val
    have hBits : ∀ k ∈ inputs, (List.ofFn a).getD k false = (List.ofFn b).getD k false := by
      intro k hk
      by_cases hIndex : k < 7
      · have hDifferent : (⟨k, hIndex⟩ : Fin 7) ≠ i := by
          intro he
          exact hMissing (congrArg Fin.val he ▸ hk)
        rw [List.getD_eq_getElem _ _ (by simpa), List.getD_eq_getElem _ _ (by simpa)]
        simpa only [List.getElem_ofFn] using (probes i).2 ⟨k, hIndex⟩ hDifferent
      · have hOut : 7 ≤ k := by omega
        rw [List.getD_eq_default _ _ (by simpa using hOut),
          List.getD_eq_default _ _ (by simpa using hOut)]
    have hSame : (⟨gates, output⟩ : Circuit).eval (List.ofFn a) =
        (⟨gates, output⟩ : Circuit).eval (List.ofFn b) :=
      hDepends _ _ (by simp) (by simp) hBits
    rw [hEval, hEval] at hSame
    exact (probes i).1 hSame
  have hSize := Finset.card_le_card hAll
  rw [Finset.card_image_of_injective _ Fin.val_injective] at hSize
  simp only [Finset.card_univ, Fintype.card_fin] at hSize
  exact hSize



theorem lower (f : (Fin 7 → Bool) → Bool) (probe : Fin 7 → ℕ) (hp : ProbeData f probe)
    (h0 : f (fun _ => false) = true) (h1 : f (fun _ => true) = false)
    (s : ℕ) (hs : HasCircuitSize 7 f s) : 7 ≤ s := by
  obtain ⟨⟨gs, out⟩, fits, hSize, computes⟩ := hs
  change gs.length ≤ s at hSize
  have hasNot : ∃ g ∈ gs, g.op = .not := by
    by_contra hNo
    have hMono : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
      intro g hg
      have h := (fits g hg).1
      change g.op = .and ∨ g.op = .or ∨ g.op = .not at h
      rcases h with e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · exact False.elim (hNo ⟨g,hg,e⟩)
    have rel : Rel (List.ofFn (fun _ : Fin 7 => false)) (List.ofFn (fun _ : Fin 7 => true)) := by
      refine ⟨by simp, ?_⟩
      intro i h
      by_cases hi : i < 7
      · rw [List.getD_eq_getElem _ _ (by simpa using hi)]
        rw [List.getElem_ofFn]
      · rw [List.getD_eq_default _ _ (by simp; omega)] at h
        contradiction
    have m := (fold_mono gs hMono _ _ rel).2 out
    change (⟨gs,out⟩ : Circuit).eval (List.ofFn (fun _ : Fin 7 => false)) = true →
      (⟨gs,out⟩ : Circuit).eval (List.ofFn (fun _ : Fin 7 => true)) = true at m
    rw [computes, computes, h0, h1] at m
    exact Bool.noConfusion (m rfl)
  obtain ⟨inputs, hCount, hDepends⟩ := dependencies gs 7 {out} (fun g hg => (fits g hg).2)
  have hSeven := full_support f probe hp gs out inputs computes (fun a b ha hb h => hDepends a b ha hb h out (by simp))
  have hLess := gateBudget_lt_length_of_not gs hasNot
  simp only [Finset.card_singleton] at hCount
  omega

def target (x : Fin 7 → Bool) : Bool := ((6293595036912670583 * 2 ^ 64 + 6293595174351624055) : ℕ).testBit (tableIndex x)
def pbit (i : Fin 7) : ℕ := [3, 3, 13, 13, 21, 101, 101].getD i.val 0
theorem pbit_ok : ProbeData target pbit := by unfold ProbeData; decide +kernel
def witness : Circuit := ⟨[⟨.and, [5, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [0, 11]⟩, ⟨.not, [12]⟩],13⟩
theorem fits : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩
theorem result : HasCircuitSize 7 target 7 ∧ ∀ t, HasCircuitSize 7 target t → 7 ≤ t := by
  refine ⟨⟨witness, fits, by decide, ?_⟩, lower target pbit pbit_ok (by decide +kernel) (by decide +kernel)⟩
  decide +kernel
end PEqualNP.Outside.V_meta_93971__k7_aux
theorem PEqualNP.Outside.V_meta_93971__k7 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((6293595036912670583 * 2 ^ 64 + 6293595174351624055) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((6293595036912670583 * 2 ^ 64 + 6293595174351624055) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t) :=
  PEqualNP.Outside.V_meta_93971__k7_aux.result
