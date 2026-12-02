import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_131006_aux
open PEqualNP.CircuitLowerBounds

abbrev Sig := Nat → Bool

def Rise (x : Sig) (n : Nat) : Finset Nat :=
  (Finset.range n).filter (fun j => x j = false ∧ x (j+1) = true)
def Drop (x : Sig) (n : Nat) : Finset Nat :=
  (Finset.range n).filter (fun j => x j = true ∧ x (j+1) = false)

theorem transition_balance (x : Sig) (n : Nat) :
    (Rise x n).card + (if x 0 then 1 else 0) =
      (Drop x n).card + (if x n then 1 else 0) := by
  induction n with
  | zero => simp [Rise, Drop]
  | succ n ih =>
    have hr : Rise x (n+1) = if x n = false ∧ x (n+1) = true then
        insert n (Rise x n) else Rise x n := by
      unfold Rise
      rw [Finset.range_add_one, Finset.filter_insert]
    have hd : Drop x (n+1) = if x n = true ∧ x (n+1) = false then
        insert n (Drop x n) else Drop x n := by
      unfold Drop
      rw [Finset.range_add_one, Finset.filter_insert]
    have nr : n ∉ Rise x n := by simp [Rise]
    have nd : n ∉ Drop x n := by simp [Drop]
    rw [hr, hd]
    cases h₁ : x n <;> cases h₂ : x (n+1) <;>
      simp [h₁, Finset.card_insert_of_notMem, nr, nd] at ih ⊢ <;>
      omega

theorem rise_le_drop (x : Sig) (n : Nat) : (Rise x n).card ≤ (Drop x n).card + 1 := by
  have h := transition_balance x n
  cases h₁ : x 0 <;> cases h₂ : x n <;> simp [h₁, h₂] at h <;> omega

def orderAt (j : Nat) (x : Sig) : Prop := x j = true → x (j+1) = true

def Good (S : List Sig) (B : Finset Nat) (n : Nat) : Prop :=
  ∀ x ∈ S, ∀ j < n, j ∉ B → orderAt j x

def col (S : List Sig) (g : Gate) : Sig :=
  fun j => g.op.eval (g.inputs.map fun i => (S.getD i (fun _ => false)) j)
def step (S : List Sig) (g : Gate) : List Sig := S ++ [col S g]

theorem getD_good {S : List Sig} {B : Finset Nat} {n : Nat} (h : Good S B n)
    (i : Nat) (j : Nat) (hj : j < n) (hb : j ∉ B) : orderAt j (S.getD i (fun _ => false)) := by
  rw [List.getD_eq_getElem?_getD]
  cases e : S[i]? with
  | none => simp [orderAt]
  | some x => exact h x (List.mem_of_getElem? e) j hj hb

theorem ao_good {S : List Sig} {B : Finset Nat} {n : Nat} (h : Good S B n)
    (g : Gate) (hg : g.op = .and ∨ g.op = .or) : Good (step S g) B n := by
  intro x hx j hj hb
  simp only [step, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact h x hx j hj hb
  · rcases hg with ha | ho
    · intro hh
      simp only [col, ha, GateOp.eval, List.all_eq_true, List.mem_map] at hh ⊢
      rintro _ ⟨i, hi, rfl⟩
      exact getD_good h i j hj hb (hh _ ⟨i, hi, rfl⟩)
    · intro hh
      simp only [col, ho, GateOp.eval, List.any_eq_true, List.mem_map] at hh ⊢
      rcases hh with ⟨_, ⟨i, hi, rfl⟩, ht⟩
      exact ⟨_, ⟨i, hi, rfl⟩, getD_good h i j hj hb ht⟩

theorem drop_subset {S : List Sig} {B : Finset Nat} {n : Nat} (h : Good S B n)
    (i : Nat) : Drop (S.getD i (fun _ => false)) n ⊆ B := by
  intro j hj
  simp only [Drop, Finset.mem_filter, Finset.mem_range] at hj
  by_contra hb
  have ho := getD_good h i j hj.1 hb hj.2.1
  simp [ho] at hj

theorem not_good {S : List Sig} {B : Finset Nat} {n : Nat} (h : Good S B n)
    (g : Gate) (hg : g.op = .not) :
    ∃ D : Finset Nat, D.card + 1 ≤ 2 * (B.card + 1) ∧ Good (step S g) D n := by
  cases e : g.inputs with
  | nil =>
    refine ⟨B, by omega, ?_⟩
    intro x hx j hj hb
    simp only [step, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact h x hx j hj hb
    · simp [orderAt, col, hg, e, GateOp.eval]
  | cons i is =>
    let u : Sig := S.getD i (fun _ => false)
    let D := B ∪ Rise u n
    have hb : (Drop u n).card ≤ B.card := Finset.card_le_card (drop_subset h i)
    have hr : (Rise u n).card ≤ B.card + 1 := (rise_le_drop u n).trans (by omega)
    have hd : D.card ≤ B.card + (Rise u n).card := Finset.card_union_le _ _
    refine ⟨D, by omega, ?_⟩
    intro x hx j hj hn
    have hB : j ∉ B := fun hm => hn (Finset.mem_union_left _ hm)
    have hR : j ∉ Rise u n := fun hm => hn (Finset.mem_union_right _ hm)
    simp only [step, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact h x hx j hj hB
    · have he : col S g = fun j => !(u j) := by
        funext j
        simp [col, hg, e, GateOp.eval, u]
      rw [he]
      intro hl
      cases h₁ : u j <;> cases h₂ : u (j+1) <;> simp [h₁, h₂] at hl ⊢
      exact False.elim (hR (by simp [Rise, hj, h₁, h₂]))

def countNot : List Gate → Nat
  | [] => 0
  | g :: gs => (match g.op with | .not => 1 | _ => 0) + countNot gs

def legal (g : Gate) : Prop := g.op = .and ∨ g.op = .or ∨ g.op = .not

theorem fold_good (gs : List Gate) (S : List Sig) (B : Finset Nat) (n : Nat)
    (h : Good S B n) (hl : ∀ g ∈ gs, legal g) : ∃ D : Finset Nat,
      D.card + 1 ≤ (B.card + 1) * 2 ^ countNot gs ∧ Good (gs.foldl step S) D n := by
  induction gs generalizing S B with
  | nil => exact ⟨B, by simp [countNot], h⟩
  | cons g gs ih =>
    have ht : ∀ g' ∈ gs, legal g' := fun g' hm => hl g' (by simp [hm])
    have hl' := hl g (by simp)
    rcases hl' with ha | ho | hn
    · obtain ⟨D, hd, hf⟩ := ih (step S g) B (ao_good h g (.inl ha)) ht
      exact ⟨D, by simpa [countNot, ha] using hd, hf⟩
    · obtain ⟨D, hd, hf⟩ := ih (step S g) B (ao_good h g (.inr ho)) ht
      exact ⟨D, by simpa [countNot, ho] using hd, hf⟩
    · obtain ⟨E, hE, hG⟩ := not_good h g hn
      obtain ⟨D, hD, hF⟩ := ih (step S g) E hG ht
      refine ⟨D, ?_, hF⟩
      calc
        D.card + 1 ≤ (E.card + 1) * 2 ^ countNot gs := hD
        _ ≤ (2 * (B.card + 1)) * 2 ^ countNot gs := Nat.mul_le_mul_right _ hE
        _ = (B.card + 1) * 2 ^ countNot (g :: gs) := by simp [countNot, hn, pow_add]; ring

theorem map_getD (S : List Sig) (j i : Nat) :
    (S.map fun x => x j).getD i false = (S.getD i (fun _ => false)) j := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases S[i]? <;> rfl

theorem step_row (S : List Sig) (g : Gate) (j : Nat) :
    (step S g).map (fun x => x j) =
      (S.map fun x => x j) ++ [g.op.eval (g.inputs.map fun i =>
        (S.map fun x => x j).getD i false)] := by
  simp only [step, col, List.map_append, List.map_cons, List.map_nil, map_getD]

theorem fold_row (gs : List Gate) (S : List Sig) (j : Nat) :
    (gs.foldl step S).map (fun x => x j) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (S.map fun x => x j) := by
  induction gs generalizing S with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih (step S g), step_row]

theorem circuit_drop_bound (C : Circuit) (S : List Sig) (n : Nat)
    (h : ∀ x ∈ S, ∀ j < n, orderAt j x)
    (hl : ∀ g ∈ C.gates, legal g) :
    (Drop (fun j => C.eval (S.map fun x => x j)) n).card + 1 ≤ 2 ^ countNot C.gates := by
  obtain ⟨B, hb, hg⟩ := fold_good C.gates S ∅ n (fun x hx j hj _ => h x hx j hj) hl
  let v : Sig := (C.gates.foldl step S).getD C.output (fun _ => false)
  have hval : ∀ j, v j = C.eval (S.map fun x => x j) := by
    intro j
    unfold v Circuit.eval Circuit.wires
    rw [← fold_row C.gates S j, map_getD]
  have hsubset : Drop v n ⊆ B := by
    intro j hj
    simp only [Drop, Finset.mem_filter, Finset.mem_range] at hj
    by_contra hn
    have hbad := getD_good hg C.output j hj.1 hn hj.2.1
    exact Bool.noConfusion (hbad.symm.trans hj.2.2)
  have hc := Finset.card_le_card hsubset
  have he : v = fun j => C.eval (S.map fun x => x j) := funext hval
  rw [← he]
  simp only [Finset.card_empty, zero_add, one_mul] at hb
  omega

theorem countNot_matches_project (C : Circuit) : countNot C.gates = PEqualNP.NotBracket.notCount C := by
  unfold PEqualNP.NotBracket.notCount
  generalize C.gates = gs
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases e : g.op <;> simp [countNot, e, ih, Nat.add_comm]

theorem descents_of_fanin (C : Circuit) (S : List Sig) (n : Nat) (D : Finset Nat)
    (h : ∀ x ∈ S, ∀ j < n, orderAt j x)
    (hf : PEqualNP.MetaComplexity.FanInTwo C)
    (hd : ∀ j ∈ D, j < n ∧ C.eval (S.map fun x => x j) = true ∧
      C.eval (S.map fun x => x (j+1)) = false) :
    D.card + 1 ≤ 2 ^ PEqualNP.NotBracket.notCount C := by
  have hl : ∀ g ∈ C.gates, legal g := by
    intro g hg
    have hop := (hf g hg).1
    simpa [legal] using hop
  have hbound := circuit_drop_bound C S n h hl
  have hsub : D ⊆ Drop (fun j => C.eval (S.map fun x => x j)) n := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hd j hj).1, (hd j hj).2⟩
  rw [countNot_matches_project] at hbound
  exact (Nat.add_le_add_right (Finset.card_le_card hsub) 1).trans hbound

end PEqualNP.Outside.L_meta_131006_aux

namespace PEqualNP.Outside.L_meta_131006_aux

private def mask : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 5
  | _ => 13

private def inputAt (j : Nat) (i : Fin 6) : Bool := (mask j).testBit i.val

private def roots : List Sig := List.ofFn (fun i : Fin 6 => fun j => inputAt j i)

private theorem stepMonotone :
    ∀ (i : Fin 6) (j : Fin 3), inputAt j.val i = true → inputAt (j.val + 1) i = true := by
  decide +kernel

theorem rootsMonotone : ∀ x ∈ roots, ∀ j < 3, orderAt j x := by
  intro x hx j hj
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact stepMonotone i ⟨j, hj⟩

private def valueAt (j : Nat) : Bool :=
  (14771769101466261689 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex (inputAt j))

private theorem chainValues : valueAt 0 = true ∧ valueAt 1 = false ∧
    valueAt 2 = true ∧ valueAt 3 = false := by
  decide +kernel

theorem twoNot (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (14771769101466261689 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  have evalAt (j : Nat) : C.eval (roots.map fun x => x j) = valueAt j := by
    simpa [roots, valueAt, List.map_ofFn] using hval (inputAt j)
  have drops : ∀ j ∈ ({0, 2} : Finset Nat), j < 3 ∧
      C.eval (roots.map fun x => x j) = true ∧
      C.eval (roots.map fun x => x (j + 1)) = false := by
    intro j hj
    have hcases : j = 0 ∨ j = 2 := by simpa using hj
    rcases hcases with rfl | rfl
    · exact ⟨by decide, (evalAt 0).trans chainValues.1, (evalAt 1).trans chainValues.2.1⟩
    · exact ⟨by decide, (evalAt 2).trans chainValues.2.2.1, (evalAt 3).trans chainValues.2.2.2⟩
  have h := descents_of_fanin C roots 3 {0, 2} rootsMonotone hfan drops
  have hpow : 3 ≤ 2 ^ PEqualNP.NotBracket.notCount C := by simpa using h
  by_contra hsmall
  have hn : PEqualNP.NotBracket.notCount C = 0 ∨ PEqualNP.NotBracket.notCount C = 1 := by omega
  rcases hn with hn | hn <;> norm_num [hn] at hpow

end PEqualNP.Outside.L_meta_131006_aux

theorem PEqualNP.Outside.L_meta_131006 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (14771769101466261689 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) := by
  exact PEqualNP.Outside.L_meta_131006_aux.twoNot
