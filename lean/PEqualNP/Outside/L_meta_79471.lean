import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79471

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun ws g => ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]) w

def readInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def cost (g : Gate) : ℕ :=
  match g.op with
  | .not => 0
  | _ => 1

theorem eval_readInputs (g : Gate) (w : List Bool) :
    g.op.eval (g.inputs.map fun i => w.getD i false) =
    g.op.eval ((readInputs g).map fun i => w.getD i false) := by
  cases g with
  | mk op inputs => cases op <;> cases inputs <;> rfl

theorem length_readInputs (g : Gate) (fan : g.inputs.length ≤ 2) :
    (readInputs g).length ≤ 1 + cost g := by
  cases g with
  | mk op inputs =>
    cases op <;> first | exact fan | cases inputs <;> simp [readInputs, cost]

theorem cost_le_one (g : Gate) : cost g ≤ 1 := by
  cases g with
  | mk op inputs => cases op <;> simp [cost]

theorem sum_cost_le (gs : List Gate) : (gs.map cost).sum ≤ gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have h := cost_le_one g
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem cost_drops (gs : List Gate) (existsNot : ∃ g ∈ gs, g.op = GateOp.not) :
    (gs.map cost).sum + 1 ≤ gs.length := by
  induction gs with
  | nil => simp at existsNot
  | cons g gs ih =>
    obtain ⟨h, hh, op⟩ := existsNot
    rcases List.mem_cons.mp hh with eq | mem
    · subst h
      have z : cost g = 0 := by simp [cost, op]
      have h := sum_cost_le gs
      simp only [List.map_cons, List.sum_cons, List.length_cons, z, zero_add]
      omega
    · have t := ih ⟨h, mem, op⟩
      have h := cost_le_one g
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  ((readInputs g).map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ readInputs g, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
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
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq, eval_readInputs g w, eval_readInputs g w']
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : (readInputs g).length ≤ 1 + cost g)
    (h : Cnt t L) : Cnt (t + cost g) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ (readInputs g).toFinset).biUnion fun j => L.getD j ∅) := by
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
    have hc1 : (W.erase L.length ∪ (readInputs g).toFinset).card ≤ (W.card - 1) + (1 + cost g) := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ (readInputs g).toFinset)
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

theorem cnt_all {n : ℕ} (gs : List Gate) (t : ℕ) (L : List (Finset (Fin n)))
    (fan : ∀ g ∈ gs, g.inputs.length ≤ 2) (initial : Cnt t L) :
    Cnt (t + (gs.map cost).sum) (suppsFrom gs L) := by
  induction gs generalizing t L with
  | nil => simpa [suppsFrom] using initial
  | cons g gs ih =>
    have next := cnt_step t L g (length_readInputs g (fan g List.mem_cons_self)) initial
    have tail := ih (t + cost g) (L ++ [gateSupp L g]) (fun a ha => fan a (List.mem_cons_of_mem _ ha)) next
    simp only [List.map_cons, List.sum_cons]
    rw [← Nat.add_assoc]
    exact tail

def target (x : Fin 5 → Bool) : Bool :=
  Nat.testBit 3937058944 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)

theorem essential : ∀ i : Fin 5, ∃ x : Fin 5 → Bool,
    target (Function.update x i (! x i)) ≠ target x := by
  decide +kernel

theorem size_min (gates : List Gate) (o : ℕ)
    (fan : ∀ g ∈ gates, g.inputs.length ≤ 2)
    (eval_ok : ∀ x : Fin 5 → Bool, (⟨gates,o⟩ : Circuit).eval (List.ofFn x) = target x) :
    4 ≤ (gates.map cost).sum := by
  set S := (suppsFrom gates (inputSupps 5)).getD o ∅ with hS
  have all_mem : ∀ i : Fin 5, i ∈ S := by
    intro i
    by_contra hi
    obtain ⟨x, hx⟩ := essential i
    apply hx
    have agree := (agree_wiresFrom (Function.update x i (! x i)) x gates _ _ _
      (agree_inputs _ _)).2.2 o (by
        intro j hj
        have ne : j ≠ i := fun e => hi (e ▸ hj)
        simp [Function.update_of_ne ne])
    exact (eval_ok _).symm.trans (agree.trans (eval_ok x))
  have card : S.card = 5 := by
    rw [Finset.eq_univ_of_forall all_mem]
    simp
  have bound := cnt_all gates 0 (inputSupps 5) fan cnt_inputs {o}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at bound
  rw [← hS, card] at bound
  omega

def witness : List Gate := [⟨.or, [0, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [5, 8]⟩]

theorem witness_size : witness.length = 5 := rfl

theorem witness_ops : ∀ g ∈ witness,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  simp [witness]

theorem witness_eval : ∀ x : Fin 5 → Bool,
    (⟨witness, 9⟩ : Circuit).eval (List.ofFn x) = target x := by
  decide +kernel

end PEqualNP.Outside.L_meta_79471

theorem PEqualNP.Outside.L_meta_79471 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j k : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get k).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j ∨ i = k ∨ j = k) → (∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = Nat.testBit 3937058944 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = Nat.testBit 3937058944 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro gates o operations _ evaluates
  classical
  by_cases signed : ∃ g ∈ gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not
  · refine ⟨PEqualNP.Outside.L_meta_79471.witness, 9, PEqualNP.Outside.L_meta_79471.witness_ops, ?_, PEqualNP.Outside.L_meta_79471.witness_eval⟩
    rw [PEqualNP.Outside.L_meta_79471.witness_size]
    have required := PEqualNP.Outside.L_meta_79471.size_min gates o (fun g hg => (operations g hg).2) evaluates
    have cost := PEqualNP.Outside.L_meta_79471.cost_drops gates signed
    omega
  · refine ⟨gates, o, ?_, le_rfl, evaluates⟩
    intro g hg
    obtain ⟨op, fan⟩ := operations g hg
    rcases op with a | b | n
    · exact ⟨Or.inl a, fan⟩
    · exact ⟨Or.inr b, fan⟩
    · exact (signed ⟨g, hg, n⟩).elim
