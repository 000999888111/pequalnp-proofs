import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79756

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem wiresFrom_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wiresFrom (gs ++ [g]) x = wiresFrom gs x ++
      [g.op.eval (g.inputs.map fun i => (wiresFrom gs x).getD i false)] := by
  rw [wiresFrom_append]; rfl

theorem getD_snoc (V : List Bool) (e : Bool) (i : ℕ) :
    (V ++ [e]).getD i false = if i = V.length then e else V.getD i false := by
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact List.getD_append _ _ _ _ h
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem needed (n : ℕ) (gs : List Gate) (hg : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    ∀ N : Finset ℕ, ∃ N' : Finset ℕ, N'.card ≤ N.card + gs.length ∧
      ∀ x y : List Bool, x.length = n → y.length = n →
        (∀ i ∈ N', x.getD i false = y.getD i false) →
        ∀ i ∈ N, (wiresFrom gs x).getD i false = (wiresFrom gs y).getD i false := by
  induction gs using List.reverseRecOn with
  | nil => intro N; exact ⟨N, by simp, fun x y _ _ h => h⟩
  | append_singleton gs g ih =>
    intro N
    have hgs : ∀ g ∈ gs, g.inputs.length ≤ 2 := fun g' h => hg g' (List.mem_append_left _ h)
    have hg2 : g.inputs.length ≤ 2 := hg g (by simp)
    by_cases hm : n + gs.length ∈ N
    · obtain ⟨N', hc, hN⟩ := ih hgs (N.erase (n + gs.length) ∪ g.inputs.toFinset)
      refine ⟨N', ?_, fun x y hx hy h i hi => ?_⟩
      · have h1 := Finset.card_union_le (N.erase (n + gs.length)) g.inputs.toFinset
        have h2 := Finset.card_erase_of_mem hm
        have h3 := List.toFinset_card_le g.inputs
        have h4 : 0 < N.card := Finset.card_pos.2 ⟨_, hm⟩
        rw [List.length_append, List.length_singleton]
        omega
      · have H := hN x y hx hy h
        rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom,
          length_wiresFrom, hx, hy]
        split_ifs with hk
        · congr 1
          apply List.map_congr_left
          intro a ha
          exact H a (Finset.mem_union_right _ (List.mem_toFinset.2 ha))
        · exact H i (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hk, hi⟩))
    · obtain ⟨N', hc, hN⟩ := ih hgs N
      refine ⟨N', ?_, fun x y hx hy h i hi => ?_⟩
      · rw [List.length_append, List.length_singleton]; omega
      · rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom,
          length_wiresFrom, hx, hy]
        have hk : i ≠ n + gs.length := fun h => hm (h ▸ hi)
        rw [if_neg hk, if_neg hk]
        exact hN x y hx hy h i hi

def f (x : Fin 5 → Bool) : Bool :=
  Nat.testBit 4294901502 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)

lemma forces (i : Fin 5) :
    ∃ x y : Fin 5 → Bool, (∀ j : Fin 5, j ≠ i → x j = y j) ∧ f x ≠ f y := by
  fin_cases i
  · exact ⟨![false, false, false, false, false], ![true, false, false, false, false], by decide, by decide⟩
  · exact ⟨![false, false, false, false, false], ![false, true, false, false, false], by decide, by decide⟩
  · exact ⟨![false, false, false, false, false], ![false, false, true, false, false], by decide, by decide⟩
  · exact ⟨![false, false, false, false, true], ![false, false, false, true, true], by decide, by decide⟩
  · exact ⟨![false, false, false, true, false], ![false, false, false, true, true], by decide, by decide⟩

lemma fourGates (gs : List Gate) (o : ℕ) (arity : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (he : ∀ x : Fin 5 → Bool, (Circuit.mk gs o).eval (List.ofFn x) = f x) :
    4 ≤ gs.length := by
  obtain ⟨support, bound, agrees⟩ := needed 5 gs arity {o}
  have contains : ∀ i : Fin 5, i.val ∈ support := by
    intro i
    by_contra absent
    obtain ⟨x, y, same, diff⟩ := forces i
    have onSupport : ∀ j ∈ support, (List.ofFn x).getD j false = (List.ofFn y).getD j false := by
      intro j hj
      by_cases hj5 : j < 5
      · have neq : (⟨j, hj5⟩ : Fin 5) ≠ i := by
          intro eq
          exact absent ((congrArg Fin.val eq) ▸ hj)
        simpa only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj5, dif_pos,
          Option.getD_some] using same ⟨j, hj5⟩ neq
      · have xout : (List.ofFn x).length ≤ j := by simpa using Nat.le_of_not_gt hj5
        have yout : (List.ofFn y).length ≤ j := by simpa using Nat.le_of_not_gt hj5
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none xout, List.getElem?_eq_none yout]
    have eq := agrees (List.ofFn x) (List.ofFn y) (by simp) (by simp) onSupport o (by simp)
    change (Circuit.mk gs o).eval (List.ofFn x) = (Circuit.mk gs o).eval (List.ofFn y) at eq
    exact diff ((he x).symm.trans (eq.trans (he y)))
  have sub : Finset.range 5 ⊆ support := fun j hj => contains ⟨j, Finset.mem_range.mp hj⟩
  have cards := Finset.card_le_card sub
  simp at cards bound
  omega

def solution : List Gate := [⟨GateOp.and, [3, 4]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [0, 7]⟩]

end PEqualNP.Outside.L_meta_79756

open PEqualNP.Outside.L_meta_79756 in
theorem PEqualNP.Outside.L_meta_79756 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j k : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get k).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j ∨ i = k ∨ j = k) → (∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = Nat.testBit 4294901502 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = Nat.testBit 4294901502 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0) := by
  intro gates o arity _ eval
  have lo : 4 ≤ gates.length := fourGates gates o (fun g h => (arity g h).2) eval
  exact ⟨solution, 8, by simp [solution], lo, by decide +kernel⟩
