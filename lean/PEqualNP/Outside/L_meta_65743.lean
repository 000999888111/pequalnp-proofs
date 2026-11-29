import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65743_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def gateStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Preserves (S : Finset Nat) (x y : List Bool) : Prop :=
  ∀ i ∈ S, x.getD i false = true → y.getD i false = true

private theorem same_wire (w : List Bool) (next : Bool) (i : Nat) (h : i ≠ w.length) :
    (w ++ [next]).getD i false = w.getD i false := by
  by_cases before : i < w.length
  · exact List.getD_append _ _ _ _ before
  · rw [List.getD_eq_default, List.getD_eq_default]
    · omega
    · simp
      omega

private theorem new_wire (w : List Bool) (next : Bool) :
    (w ++ [next]).getD w.length false = next := by
  rw [List.getD_append_right _ _ _ _ (by omega)]
  simp

private theorem gate_mono (g : Gate) (good : g.op = .and ∨ g.op = .or) (x y : List Bool)
    (cmp : ∀ i ∈ g.inputs, x.getD i false = true → y.getD i false = true) :
    g.op.eval (g.inputs.map fun i => x.getD i false) = true →
      g.op.eval (g.inputs.map fun i => y.getD i false) = true := by
  rcases good with h | h
  · simp only [h, GateOp.eval, List.all_eq_true, List.mem_map]
    intro yes _ hy
    obtain ⟨i, hi, rfl⟩ := hy
    exact cmp i hi (yes _ ⟨i, hi, rfl⟩)
  · simp only [h, GateOp.eval, List.any_eq_true, List.mem_map]
    rintro ⟨_, ⟨i, hi, rfl⟩, value⟩
    exact ⟨_, ⟨i, hi, rfl⟩, cmp i hi value⟩

theorem slice (gs : List Gate) (n : Nat) (F : Finset Nat)
    (good : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) :
    ∃ B : Finset Nat, B.card ≤ F.card + gs.length ∧
      ∀ x y : List Bool, x.length = n → y.length = n → Preserves B x y →
        Preserves F (gs.foldl gateStep x) (gs.foldl gateStep y) := by
  induction gs generalizing n with
  | nil => exact ⟨F, by simp, fun _ _ _ _ h => h⟩
  | cons g gs ih =>
    have gg := good g (by simp)
    obtain ⟨S, upper, mono⟩ := ih (n + 1) (fun t ht => good t (List.mem_cons_of_mem _ ht))
    have after (w : List Bool) (h : w.length = n) : (gateStep w g).length = n + 1 := by
      simp [gateStep, h]
    have old (w : List Bool) (h : w.length = n) (i : Nat) (hne : i ≠ n) :
        (gateStep w g).getD i false = w.getD i false :=
      same_wire w _ i (h.symm ▸ hne)
    by_cases active : n ∈ S
    · let B := S.erase n ∪ g.inputs.toFinset
      refine ⟨B, ?_, ?_⟩
      · have erased := Finset.card_erase_add_one active
        have joined := Finset.card_union_le (S.erase n) g.inputs.toFinset
        have num := List.toFinset_card_le g.inputs
        change B.card ≤ F.card + gs.length + 1
        dsimp [B]
        omega
      · intro x y hx hy cmp
        change Preserves F (gs.foldl gateStep (gateStep x g)) (gs.foldl gateStep (gateStep y g))
        apply mono _ _ (after x hx) (after y hy)
        intro i hi
        by_cases en : i = n
        · subst i
          have atX : (gateStep x g).getD n false =
              g.op.eval (g.inputs.map fun i => x.getD i false) := hx ▸ new_wire x _
          have atY : (gateStep y g).getD n false =
              g.op.eval (g.inputs.map fun i => y.getD i false) := hy ▸ new_wire y _
          rw [atX, atY]
          exact gate_mono g gg.1 x y (fun j hj => cmp j (Finset.mem_union_right _ (by simpa using hj)))
        · rw [old x hx _ en, old y hy _ en]
          exact cmp i (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨en, hi⟩))
    · refine ⟨S, by simp only [List.length_cons]; omega, ?_⟩
      intro x y hx hy cmp
      change Preserves F (gs.foldl gateStep (gateStep x g)) (gs.foldl gateStep (gateStep y g))
      apply mono _ _ (after x hx) (after y hy)
      intro i hi
      have hn : i ≠ n := fun e => active (e ▸ hi)
      rw [old x hx _ hn, old y hy _ hn]
      exact cmp i hi

end PEqualNP.Outside.L_meta_65743_aux

namespace PEqualNP.Outside.L_meta_65743_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem read_one_each {n m : Nat} (u : Fin n) (v : Fin m) (k : Nat) :
    (oneEach u v).getD k false = true ↔ k = u.val ∨ k = n + v.val := by
  by_cases left : k < n
  · unfold oneEach
    rw [List.getD_append _ _ _ _ (by simpa)]
    rw [List.getD_eq_getElem _ _ (by simpa)]
    simp only [List.getElem_ofFn, decide_eq_true_eq, Fin.ext_iff]
    omega
  · unfold oneEach
    rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_ofFn]
    by_cases right : k - n < m
    · rw [List.getD_eq_getElem _ _ (by simpa)]
      simp only [List.getElem_ofFn, decide_eq_true_eq, Fin.ext_iff]
      have hu := u.isLt
      change k - n = v.val ↔ k = u.val ∨ k = n + v.val
      omega
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      have hu := u.isLt
      have hv := v.isLt
      simp only [Bool.false_eq_true, false_iff, not_or]
      omega

def EssentialRows {n m : Nat} (A : Fin n → Fin m → Bool) (R : Finset (Fin n)) : Prop :=
  ∀ i ∈ R, ∃ j v, A i v = true ∧ A j v = false

def EssentialCols {n m : Nat} (A : Fin n → Fin m → Bool) (K : Finset (Fin m)) : Prop :=
  ∀ i ∈ K, ∃ j u, A u i = true ∧ A u j = false

theorem bound {n m : Nat} {A : Fin n → Fin m → Bool} (R : Finset (Fin n)) (K : Finset (Fin m))
    (hr : EssentialRows A R) (hc : EssentialCols A K)
    {C : Circuit} (mono : Monotone2 C) (rep : Represents A C) :
    R.card + K.card ≤ C.size + 1 := by
  have good : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    simpa using mono g hg
  obtain ⟨B, upper, preserv⟩ := slice C.gates (n + m) {C.output} good
  have outputMono {i j : Fin n} {u v : Fin m}
      (h : Preserves B (oneEach i u) (oneEach j v)) :
      A i u = true → A j v = true := by
    have hlen₁ : (oneEach i u).length = n + m := by simp [oneEach]
    have hlen₂ : (oneEach j v).length = n + m := by simp [oneEach]
    have out := preserv _ _ hlen₁ hlen₂ h C.output (by simp)
    change C.eval (oneEach i u) = true → C.eval (oneEach j v) = true at out
    simpa only [rep i u, rep j v] using out
  have inRow (i : Fin n) (hi : i ∈ R) : i.val ∈ B := by
    by_contra absent
    obtain ⟨j, v, yes, no⟩ := hr _ hi
    have cmp : Preserves B (oneEach i v) (oneEach j v) := by
      intro k hk on
      apply (read_one_each j v k).mpr
      rcases (read_one_each i v k).mp on with e | e
      · exact (absent (e ▸ hk)).elim
      · exact Or.inr e
    have result := outputMono cmp yes
    simp [no] at result
  have inCol (v : Fin m) (hv : v ∈ K) : n + v.val ∈ B := by
    by_contra absent
    obtain ⟨w, i, yes, no⟩ := hc _ hv
    have cmp : Preserves B (oneEach i v) (oneEach i w) := by
      intro k hk on
      apply (read_one_each i w k).mpr
      rcases (read_one_each i v k).mp on with e | e
      · exact Or.inl e
      · exact (absent (e ▸ hk)).elim
    have result := outputMono cmp yes
    simp [no] at result
  let L := R.image Fin.val
  let D := K.image (fun v => n + v.val)
  have inside : L ∪ D ⊆ B := by
    intro k hk
    rcases Finset.mem_union.mp hk with h | h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact inRow i hi
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact inCol i hi
  have separate : Disjoint L D := by
    apply Finset.disjoint_left.mpr
    intro k hl hd
    obtain ⟨i, _, eqi⟩ := Finset.mem_image.mp hl
    obtain ⟨j, _, eqj⟩ := Finset.mem_image.mp hd
    have bound := i.isLt
    omega
  have cardL : L.card = R.card := Finset.card_image_of_injective _ Fin.val_injective
  have cardD : D.card = K.card := Finset.card_image_of_injective _ (by
    intro a b eq
    apply Fin.ext
    exact Nat.add_left_cancel eq)
  have need := Finset.card_le_card inside
  rw [Finset.card_union_of_disjoint separate, cardL, cardD] at need
  simp only [Finset.card_singleton] at upper
  exact need.trans (by simpa [Circuit.size, Nat.add_comm] using upper)

end PEqualNP.Outside.L_meta_65743_aux

namespace PEqualNP.Outside.L_meta_65743_aux

private def table (i : Fin 5) (j : Fin 5) : Bool :=
  Nat.testBit 20362669 (5 * i.val + j.val)

def rows : Finset (Fin 5) := {0, 1, 2, 3, 4}
def cols : Finset (Fin 5) := {0, 1, 2, 3, 4}

theorem rowWitness : EssentialRows table rows := by
  unfold EssentialRows table rows
  decide +kernel

theorem colWitness : EssentialCols table cols := by
  unfold EssentialCols table cols
  decide +kernel

theorem numWires : rows.card + cols.card = 10 := by decide +kernel

end PEqualNP.Outside.L_meta_65743_aux

theorem PEqualNP.Outside.L_meta_65743 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20362669 (5 * i.val + j.val)) C)) := by
  rintro ⟨C, mono, -, cap, represents⟩
  have necessary := PEqualNP.Outside.L_meta_65743_aux.bound PEqualNP.Outside.L_meta_65743_aux.rows PEqualNP.Outside.L_meta_65743_aux.cols
    PEqualNP.Outside.L_meta_65743_aux.rowWitness PEqualNP.Outside.L_meta_65743_aux.colWitness mono represents
  rw [PEqualNP.Outside.L_meta_65743_aux.numWires] at necessary
  omega
