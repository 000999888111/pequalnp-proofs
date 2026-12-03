import PEqualNP.Defs
import Mathlib.Data.List.GetD

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_131225

private def ordered (a b : List Bool) : Prop :=
  a.length = b.length ∧ ∀ i, a.getD i false ≤ b.getD i false

private def value (w : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map fun i => w.getD i false)

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [value w g]

private def allowed (g : Gate) : Prop :=
  g.op = .and ∨ g.op = .or ∨ g.op = .not

private noncomputable def negs (gs : List Gate) : Nat :=
  PEqualNP.NotBracket.notCount ⟨gs, 0⟩

private theorem negs_cons_yes (g : Gate) (gs : List Gate) (h : g.op = .not) :
    negs (g :: gs) = negs gs + 1 := by
  simp [negs, PEqualNP.NotBracket.notCount, h]

private theorem negs_cons_no (g : Gate) (gs : List Gate) (h : g.op ≠ .not) :
    negs (g :: gs) = negs gs := by
  simp [negs, PEqualNP.NotBracket.notCount, h]

private theorem append_ordered {a b : List Bool} {u v : Bool}
    (h : ordered a b) (hu : u ≤ v) : ordered (a ++ [u]) (b ++ [v]) := by
  refine ⟨by simp [h.1], ?_⟩
  intro i
  by_cases hi : i < a.length
  · rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (h.1 ▸ hi)]
    exact h.2 i
  · have ha : a.length ≤ i := by omega
    have hb : b.length ≤ i := h.1 ▸ ha
    rw [List.getD_append_right _ _ _ _ ha, List.getD_append_right _ _ _ _ hb, h.1]
    cases i - b.length <;> simp_all

private theorem value_mono {a b : List Bool} (h : ordered a b) (g : Gate)
    (hg : allowed g) (hn : g.op ≠ .not) : value a g ≤ value b g := by
  rcases hg with he | he | he
  · simp only [value, he, GateOp.eval, Bool.le_iff_imp, List.all_eq_true, List.mem_map]
    intro ha y hy
    obtain ⟨i, hi, rfl⟩ := hy
    exact Bool.le_iff_imp.mp (h.2 i) (ha _ ⟨i, hi, rfl⟩)
  · simp only [value, he, GateOp.eval, Bool.le_iff_imp, List.any_eq_true, List.mem_map]
    rintro ⟨y, hy, hy'⟩
    obtain ⟨i, hi, rfl⟩ := hy
    exact ⟨_, ⟨i, hi, rfl⟩, Bool.le_iff_imp.mp (h.2 i) hy'⟩
  · exact (hn he).elim

private theorem value_anti {a b : List Bool} (h : ordered a b) (g : Gate)
    (hg : g.op = .not) : value b g ≤ value a g := by
  simp only [value, hg, GateOp.eval]
  cases hi : g.inputs with
  | nil => simp
  | cons i l =>
    simp only [List.map_cons, List.headD_cons]
    have hh := h.2 i
    revert hh
    cases a.getD i false <;> cases b.getD i false <;> decide

private theorem fold_mono (gs : List Gate) (hg : ∀ g ∈ gs, allowed g)
    (hn : negs gs = 0) {a b : List Bool} (h : ordered a b) :
    ordered (gs.foldl step a) (gs.foldl step b) := by
  induction gs generalizing a b with
  | nil => exact h
  | cons g gs ih =>
    have hnot : g.op ≠ .not := by
      intro e
      simp [negs_cons_yes _ _ e] at hn
    have htail : negs gs = 0 := by simpa [negs_cons_no _ _ hnot] using hn
    exact ih (fun j hj => hg j (List.mem_cons_of_mem _ hj)) htail
      (append_ordered h (value_mono h g (hg g (by simp)) hnot))

private theorem fold_one (gs : List Gate) (hg : ∀ g ∈ gs, allowed g)
    (hn : negs gs ≤ 1) {a b c d : List Bool}
    (hab : ordered a b) (hbc : ordered b c) (hcd : ordered c d) :
    ordered (gs.foldl step a) (gs.foldl step b) ∨
      ordered (gs.foldl step c) (gs.foldl step d) := by
  induction gs generalizing a b c d with
  | nil => exact Or.inl hab
  | cons g gs ih =>
    have ht : ∀ j ∈ gs, allowed j := fun j hj => hg j (List.mem_cons_of_mem _ hj)
    by_cases he : g.op = .not
    · have hz : negs gs = 0 := by simp [negs_cons_yes _ _ he] at hn; omega
      have hmid := value_anti hbc g he
      have hpair : value a g ≤ value b g ∨ value c g ≤ value d g := by
        revert hmid
        cases value a g <;> cases value b g <;> cases value c g <;> cases value d g <;> decide
      rcases hpair with h | h
      · exact Or.inl (fold_mono gs ht hz (append_ordered hab h))
      · exact Or.inr (fold_mono gs ht hz (append_ordered hcd h))
    · have ht' : negs gs ≤ 1 := by simpa [negs_cons_no _ _ he] using hn
      have hm := fun {x y} (h : ordered x y) => value_mono h g (hg g (by simp)) he
      exact ih ht ht' (append_ordered hab (hm hab)) (append_ordered hbc (hm hbc))
        (append_ordered hcd (hm hcd))

private def input (m : Nat) (i : Fin 6) : Bool := m.testBit i.val

private theorem input_ordered {m n : Nat} (h : ∀ i : Fin 6, input m i ≤ input n i) :
    ordered (List.ofFn (input m)) (List.ofFn (input n)) := by
  refine ⟨by simp, ?_⟩
  intro i
  by_cases hi : i < 6
  · simpa only [List.getD, List.getElem?_ofFn, hi, dite_eq_left, Option.getD_some] using h ⟨i, hi⟩
  · simp only [List.getD, List.getElem?_ofFn, hi, dite_false, Option.getD_none, le_refl]

end PEqualNP.Outside.L_meta_131225

open PEqualNP.Outside.L_meta_131225

theorem PEqualNP.Outside.L_meta_131225 :
∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (17846357604329648047 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C := by
  intro C hC hfun
  by_contra hh
  have hn : negs C.gates ≤ 1 := by
    change ¬ 2 ≤ negs C.gates at hh
    omega
  have hg : ∀ g ∈ C.gates, allowed g := by
    intro g h
    simpa [allowed] using (hC g h).1
  have hab : ordered (List.ofFn (input 9)) (List.ofFn (input 25)) :=
    input_ordered (by decide)
  have hbc : ordered (List.ofFn (input 25)) (List.ofFn (input 57)) :=
    input_ordered (by decide)
  have hcd : ordered (List.ofFn (input 57)) (List.ofFn (input 59)) :=
    input_ordered (by decide)
  have va : C.eval (List.ofFn (input 9)) = true := (hfun _).trans (by decide +kernel)
  have vb : C.eval (List.ofFn (input 25)) = false := (hfun _).trans (by decide +kernel)
  have vc : C.eval (List.ofFn (input 57)) = true := (hfun _).trans (by decide +kernel)
  have vd : C.eval (List.ofFn (input 59)) = false := (hfun _).trans (by decide +kernel)
  rcases fold_one C.gates hg hn hab hbc hcd with h | h
  · have ho : C.eval (List.ofFn (input 9)) ≤ C.eval (List.ofFn (input 25)) := h.2 C.output
    rw [va, vb] at ho
    exact (by decide : ¬ ((true : Bool) ≤ false)) ho
  · have ho : C.eval (List.ofFn (input 57)) ≤ C.eval (List.ofFn (input 59)) := h.2 C.output
    rw [vc, vd] at ho
    exact (by decide : ¬ ((true : Bool) ≤ false)) ho
