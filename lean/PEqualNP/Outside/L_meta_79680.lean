import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79680
open PEqualNP.CircuitLowerBounds

def run (gs : List Gate) (w : List Bool) :=
  gs.foldl (fun xs g => xs ++ [g.op.eval (g.inputs.map fun i => xs.getD i false)]) w

lemma otherWire (w : List Bool) (b : Bool) (i : ℕ) (hi : i ≠ w.length) :
    (w ++ [b]).getD i false = w.getD i false := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append, h]
  · have hn : (w ++ [b]).length ≤ i := by simp; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hn,
      List.getElem?_eq_none (Nat.le_of_not_gt h)]

lemma newWire (w : List Bool) (b : Bool) :
    (w ++ [b]).getD w.length false = b := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append]

lemma supports (gs : List Gate) (n : ℕ) (T : Finset ℕ)
    (hm : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    ∃ S : Finset ℕ, S.card ≤ T.card + gs.length ∧
      ∀ x y : List Bool, x.length = n → y.length = n →
        (∀ i ∈ S, x.getD i false = y.getD i false) →
        ∀ i ∈ T, (run gs x).getD i false = (run gs y).getD i false := by
  classical
  induction gs generalizing n with
  | nil => exact ⟨T, by simp, fun _ _ _ _ h => h⟩
  | cons g gs ih =>
    obtain ⟨U, hu, hU⟩ := ih (n+1) (fun z hz => hm z (by simp [hz]))
    let P := g.inputs.toFinset
    let S := if n ∈ U then U.erase n ∪ P else U
    refine ⟨S, ?_, ?_⟩
    · by_cases hn : n ∈ U
      · have h1 := Finset.card_union_le (U.erase n) P
        have h2 := Finset.card_erase_of_mem hn
        have h3 : P.card ≤ 2 := le_trans (List.toFinset_card_le g.inputs) (hm g (by simp))
        have h4 : 0 < U.card := Finset.card_pos.mpr ⟨n,hn⟩
        simp only [S, if_pos hn, List.length_cons]
        omega
      · simpa [S,hn] using (show U.card ≤ T.card + (gs.length + 1) by omega)
    · intro x y hx hy h
      apply hU
      · simp [hx]
      · simp [hy]
      · intro i hi
        by_cases eq : i = n
        · subst i
          rw [← hx, newWire, hx, ← hy, newWire]
          congr 1
          apply List.map_congr_left
          intro j hj
          exact h j (by simp [S,hi,P,hj])
        · rw [otherWire _ _ _ (by omega), otherWire _ _ _ (by omega)]
          apply h
          by_cases hn : n ∈ U <;> simp [S,hn,hi,eq]

def target (x : Fin 5 → Bool) :=
  Nat.testBit 4008636128 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)

lemma sensitive : ∀ i : Fin 5, ∃ x y : Fin 5 → Bool,
    (∀ j, j ≠ i → x j = y j) ∧ target x ≠ target y := by decide +kernel

lemma floorSize (gs : List Gate) (o : ℕ) (hm : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (ev : ∀ x : Fin 5 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) :
    4 ≤ gs.length := by
  obtain ⟨S,hs,h⟩ := supports gs 5 {o} hm
  have sub : Finset.range 5 ⊆ S := by
    intro v hv
    have hv5 := Finset.mem_range.mp hv
    by_contra absent
    let i : Fin 5 := ⟨v,hv5⟩
    obtain ⟨x,y,hxy,diff⟩ := sensitive i
    apply diff
    rw [← ev x, ← ev y]
    apply h (List.ofFn x) (List.ofFn y) (by simp) (by simp) _ o (by simp)
    intro j hj
    by_cases hj5 : j < 5
    · have ne : j ≠ v := by intro he; exact absent (he ▸ hj)
      have eq := hxy ⟨j,hj5⟩ (by intro he; exact ne (congrArg Fin.val he))
      interval_cases j <;> exact eq
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none, hj5]
  have hc := Finset.card_le_card sub
  simp only [Finset.card_range, Finset.card_singleton] at hc hs
  omega

def witness : List Gate := [⟨.or, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [5, 7]⟩]

end PEqualNP.Outside.L_meta_79680

open PEqualNP.Outside.L_meta_79680 in
theorem PEqualNP.Outside.L_meta_79680 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j k : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get k).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j ∨ i = k ∨ j = k) → (∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = Nat.testBit 4008636128 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = Nat.testBit 4008636128 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0) := by
  intro gs o h _ ev
  refine ⟨witness, 8, ?_, ?_, ?_⟩
  · simp [witness]
  · exact floorSize gs o (fun g hg => (h g hg).2) ev
  · decide +kernel
