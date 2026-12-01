import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_119808
open PEqualNP.CircuitLowerBounds

def weight : GateOp → ℕ
  | .not => 0
  | _ => 1

def parents (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def pull (n : ℕ) (g : Gate) (S : Finset ℕ) : Finset ℕ :=
  if n ∈ S then S.erase n ∪ (parents g).toFinset else S

def deps (n : ℕ) : List Gate → Finset ℕ → Finset ℕ
  | [], S => S
  | g :: gs, S => pull n g (deps (n+1) gs S)

def cost : List Gate → ℕ
  | [] => 0
  | g :: gs => weight g.op + cost gs

theorem parent_length (g : Gate) (h : g.inputs.length ≤ 2) :
    (parents g).length ≤ 1 + weight g.op := by
  obtain ⟨op, args⟩ := g
  cases op <;> simp_all [parents, weight]

theorem pull_card (n : ℕ) (g : Gate) (S : Finset ℕ) (h : g.inputs.length ≤ 2) :
    (pull n g S).card ≤ S.card + weight g.op := by
  by_cases hn : n ∈ S
  · simp only [pull, hn, ↓reduceIte]
    have hu := Finset.card_union_le (S.erase n) (parents g).toFinset
    have he := Finset.card_erase_add_one hn
    have hp := List.toFinset_card_le (parents g)
    have hw := parent_length g h
    omega
  · simp [pull, hn]

theorem deps_card (gs : List Gate) (small : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (n : ℕ) (S : Finset ℕ) : (deps n gs S).card ≤ S.card + cost gs := by
  induction gs generalizing n with
  | nil => simp [deps,cost]
  | cons g gs ih =>
    have h := ih (fun a ha => small a (List.mem_cons_of_mem _ ha)) (n+1)
    have h' := pull_card n g (deps (n+1) gs S) (small g List.mem_cons_self)
    simp only [deps,cost]
    omega

theorem cost_le (gs : List Gate) : cost gs ≤ gs.length := by
  induction gs with
  | nil => simp [cost]
  | cons g gs ih =>
    cases g with
    | mk op args => cases op <;> simp_all [cost, weight] <;> omega

theorem cost_lt (gs : List Gate) (has : ∃ g ∈ gs, g.op = GateOp.not) :
    cost gs < gs.length := by
  induction gs with
  | nil => simp at has
  | cons g gs ih =>
    obtain ⟨a,ha,hop⟩ := has
    rcases List.mem_cons.mp ha with rfl | h
    · have hl := cost_le gs
      simp [cost,hop,weight]; omega
    · have hl := ih ⟨a,h,hop⟩
      cases g with
      | mk op args => cases op <;> simp_all [cost,weight] <;> omega

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem gate_agree (g : Gate) (a b : List Bool)
    (h : ∀ i ∈ parents g, a.getD i false = b.getD i false) :
    g.op.eval (g.inputs.map fun i => a.getD i false) =
    g.op.eval (g.inputs.map fun i => b.getD i false) := by
  obtain ⟨op, ins⟩ := g
  cases op <;> simp only [parents] at h
  all_goals first
    | exact congrArg _ (List.map_congr_left h)
    | cases ins with
      | nil => rfl
      | cons i t => simpa [GateOp.eval] using congrArg Bool.not (h i (by simp))

theorem step_agree (n : ℕ) (g : Gate) (S : Finset ℕ) (a b : List Bool)
    (ha : a.length = n) (hb : b.length = n)
    (h : ∀ i ∈ pull n g S, a.getD i false = b.getD i false) :
    ∀ i ∈ S, (step a g).getD i false = (step b g).getD i false := by
  intro i hi
  by_cases lt : i < n
  · have mem : i ∈ pull n g S := by
      by_cases mem : n ∈ S <;> simp [pull,mem,hi,Nat.ne_of_lt lt]
    unfold step
    rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
    exact h i mem
  · simp only [step,List.getD_append_right _ _ _ _ (show a.length ≤ i by omega),
      List.getD_append_right _ _ _ _ (show b.length ≤ i by omega),ha,hb]
    by_cases eq : i = n
    · subst i
      simp only [Nat.sub_self,List.getD_cons_zero]
      apply gate_agree
      intro j hj
      exact h j (by simp [pull,hi,hj])
    · have pos : 0 < i - n := by omega
      rw [List.getD_eq_default, List.getD_eq_default] <;> simp <;> omega

theorem deps_agree (gs : List Gate) (n : ℕ) (S : Finset ℕ) (a b : List Bool)
    (ha : a.length = n) (hb : b.length = n)
    (h : ∀ i ∈ deps n gs S, a.getD i false = b.getD i false) :
    ∀ i ∈ S, (gs.foldl step a).getD i false = (gs.foldl step b).getD i false := by
  induction gs generalizing n a b with
  | nil => exact h
  | cons g gs ih =>
    apply ih (n+1) (step a g) (step b g) (by simp [step,ha]) (by simp [step,hb])
    exact step_agree n g (deps (n+1) gs S) a b ha hb h

def graph (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true)

def probe (i : Fin 8) (v : Bool) (j : Fin 8) : Bool :=
  if j = i then v else decide (j.val = ([5, 5, 5, 5, 6, 0, 0, 0] : List ℕ).getD i.val 0)

theorem sensitive : ∀ i : Fin 8, graph (probe i false) ≠ graph (probe i true) := by decide +kernel

theorem all_needed (gates : List Gate) (o : ℕ)
    (computes : ∀ x, Circuit.eval ⟨gates,o⟩ (List.ofFn x) = graph x) :
    Finset.range 8 ⊆ deps 8 gates {o} := by
  intro i hi
  have lt : i < 8 := Finset.mem_range.mp hi
  let j : Fin 8 := ⟨i,lt⟩
  by_contra missing
  have agree : ∀ k ∈ deps 8 gates {o},
      (List.ofFn (probe j false)).getD k false = (List.ofFn (probe j true)).getD k false := by
    intro k hk
    have ne : k ≠ i := fun eq => missing (eq ▸ hk)
    by_cases h : k < 8
    · rw [List.getD_eq_getElem _ _ (by simpa),List.getD_eq_getElem _ _ (by simpa)]
      rw [List.getElem_ofFn, List.getElem_ofFn]
      have diff : (⟨k,h⟩ : Fin 8) ≠ j := fun e => ne (congrArg Fin.val e)
      simp only [probe, diff, ↓reduceIte]
    · rw [List.getD_eq_default, List.getD_eq_default] <;> simp <;> omega
  have h := deps_agree gates 8 {o} _ _ (by simp) (by simp) agree o (by simp)
  change Circuit.eval ⟨gates,o⟩ (List.ofFn (probe j false)) =
      Circuit.eval ⟨gates,o⟩ (List.ofFn (probe j true)) at h
  exact sensitive j ((computes _).symm.trans (h.trans (computes _)))

def upper : List Gate := [⟨.or,[6,7]⟩,⟨.or,[0,1]⟩,⟨.or,[9,2]⟩,⟨.or,[10,3]⟩,⟨.or,[4,11]⟩,⟨.and,[12,8]⟩,⟨.and,[5,11]⟩,⟨.or,[13,14]⟩]

theorem upper_ok : ∀ x, Circuit.eval ⟨upper,15⟩ (List.ofFn x) = graph x := by decide +kernel

end PEqualNP.Outside.L_meta_119808

open PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_meta_119808 in
theorem PEqualNP.Outside.L_meta_119808 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o basis _ computes
  by_cases has : ∃ g ∈ gates, g.op = GateOp.not
  · have cover := Finset.card_le_card (all_needed gates o computes)
    have count := deps_card gates (fun g hg => (basis g hg).2) 8 {o}
    have strict := cost_lt gates has
    simp only [Finset.card_range, Finset.card_singleton] at cover count
    refine ⟨upper,15,?_,?_,upper_ok⟩
    · intro g hg
      simp only [upper,List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · change 8 ≤ gates.length
      omega
  · refine ⟨gates,o,?_,le_rfl,computes⟩
    intro g hg
    obtain ⟨hand | hor | hn,hl⟩ := basis g hg
    · exact ⟨Or.inl hand,hl⟩
    · exact ⟨Or.inr hor,hl⟩
    · exact (has ⟨g,hg,hn⟩).elim
