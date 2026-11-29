import PEqualNP.Defs
import Mathlib.Data.List.GetD

namespace PEqualNP.Outside.L_meta_79547
open PEqualNP.CircuitLowerBounds

def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma readStep (w : List Bool) (g : Gate) (i : Nat) : (step w g).getD i false = if i = w.length then g.op.eval (g.inputs.map fun j => w.getD j false) else w.getD i false := by
  by_cases h : i = w.length
  · subst i; simp [step]
  · simp only [h, ↓reduceIte]; by_cases hl : i < w.length
    · exact List.getD_append _ _ _ _ hl
    · have h₁ : (step w g).length ≤ i := by simp [step]; omega
      have h₂ : w.length ≤ i := by omega
      rw [List.getD_eq_default _ _ h₁, List.getD_eq_default _ _ h₂]

lemma deps (gs : List Gate) (hg : ∀ g ∈ gs, g.inputs.length ≤ 2) (n o : Nat) :
    ∃ S : Finset Nat, S.card ≤ gs.length + 1 ∧ ∀ u v : List Bool, u.length = n → v.length = n →
      (∀ j ∈ S, u.getD j false = v.getD j false) → (gs.foldl step u).getD o false = (gs.foldl step v).getD o false := by
  induction gs generalizing n with
  | nil => exact ⟨{o}, by simp, fun u v _ _ h => h o (by simp)⟩
  | cons g gs ih =>
    obtain ⟨T, ht, he⟩ := ih (fun z hz => hg z (by simp [hz])) (n+1)
    let S := if n ∈ T then T.erase n ∪ g.inputs.toFinset else T
    refine ⟨S, ?_, ?_⟩
    · dsimp [S]; split_ifs with h
      · have hc := Finset.card_union_le (T.erase n) g.inputs.toFinset
        have hl := hg g (by simp)
        have hp := List.toFinset_card_le g.inputs
        have hn := Finset.card_pos.mpr ⟨n,h⟩
        rw [Finset.card_erase_of_mem h] at hc
        omega
      · omega
    · intro u v hu hv ha
      apply he (step u g) (step v g) (by simp [step, hu]) (by simp [step, hv])
      intro j hj
      rw [readStep, readStep, hu, hv]; split_ifs with h
      · subst j; congr 1; apply List.map_congr_left; intro k hk; apply ha; simp [S,hj,hk]
      · apply ha; by_cases hn : n ∈ T <;> simp [S,hn,h,hj]

def target (mask : Nat) (x : Fin 5 → Bool) := Nat.testBit mask (∑ i : Fin 5, if x i then 2 ^ (i : Nat) else 0)

lemma bound (gs : List Gate) (o mask : Nat) (hg : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (hc : ∀ x : Fin 5 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target mask x)
    (ess : ∀ i : Fin 5, ∃ x y : Fin 5 → Bool, (∀ j, j ≠ i → x j = y j) ∧ target mask x ≠ target mask y) : 4 ≤ gs.length := by
  obtain ⟨S,hs,he⟩ := deps gs hg 5 o
  have sub : Finset.range 5 ⊆ S := by
    intro j hj
    by_contra hn
    let i : Fin 5 := ⟨j, Finset.mem_range.mp hj⟩
    obtain ⟨x,y,hxy,hne⟩ := ess i
    apply hne; rw [← hc, ← hc]; apply he _ _ (List.length_ofFn) (List.length_ofFn)
    intro k hk
    by_cases h : k < 5
    · rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using h), List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using h)]
      simp only [List.getElem_ofFn]; apply hxy; intro eq; apply hn
      have hh : k = j := congrArg Fin.val eq
      exact hh ▸ hk
    · rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega), List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)]
  have hh := Finset.card_le_card sub; simp at hh; omega

end PEqualNP.Outside.L_meta_79547

open PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_meta_79547

theorem PEqualNP.Outside.L_meta_79547 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j k : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get k).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j ∨ i = k ∨ j = k) → (∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = Nat.testBit 3941263872 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = Nat.testBit 3941263872 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro gs o hg _ hc
  refine ⟨[⟨.or,[4,3]⟩, ⟨.and,[2,1]⟩, ⟨.or,[6,0]⟩, ⟨.and,[5,7]⟩], 8, ?_, ?_, ?_⟩
  · simp
  · exact bound gs o 3941263872 (fun g h => (hg g h).2) hc (by decide +kernel)
  · decide +kernel
