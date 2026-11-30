import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_104655

open PEqualNP.CircuitLowerBounds

def pi (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if h : i < n then ((σ ⟨i, h⟩ : Fin n) : ℕ) else i

lemma pi_lt (n : ℕ) (σ : Equiv.Perm (Fin n)) (m i : ℕ) (hm : n ≤ m) (hi : i < m) :
    pi n σ i < m := by
  unfold pi
  split_ifs with h
  · exact lt_of_lt_of_le (σ ⟨i, h⟩).isLt hm
  · exact hi

def trGate (n : ℕ) (σ : Equiv.Perm (Fin n)) (m : ℕ) : Gate → Gate
  | ⟨GateOp.and, l⟩ =>
      if l.all (fun i => decide (i < m)) then ⟨GateOp.or, l.map (pi n σ)⟩
      else ⟨GateOp.and, []⟩
  | ⟨GateOp.or, l⟩ => ⟨GateOp.and, (l.filter (fun i => decide (i < m))).map (pi n σ)⟩
  | ⟨GateOp.not, []⟩ => ⟨GateOp.or, []⟩
  | ⟨GateOp.not, i :: _⟩ => if i < m then ⟨GateOp.not, [pi n σ i]⟩ else ⟨GateOp.or, []⟩
  | g => g

def tr (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ → List Gate → List Gate
  | _, [] => []
  | m, g :: gs => trGate n σ m g :: tr n σ (m + 1) gs

lemma tr_length (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ∀ (gs : List Gate) (m : ℕ), (tr n σ m gs).length = gs.length := by
  intro gs
  induction gs with
  | nil => intro m; rfl
  | cons g gs ih => intro m; simp [tr, ih]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

lemma trGate_ok (n : ℕ) (σ : Equiv.Perm (Fin n)) (m : ℕ) (g : Gate) (hg : Ok g) :
    Ok (trGate n σ m g) := by
  obtain ⟨op, l⟩ := g
  obtain ⟨hop, hl⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h <;> subst h
  · simp only [trGate]
    split_ifs
    · exact ⟨by simp, by simpa using hl⟩
    · exact ⟨by simp, by simp⟩
  · simp only [trGate]
    refine ⟨by simp, ?_⟩
    simp only [List.length_map]
    exact le_trans (List.length_filter_le _ _) hl
  · cases l with
    | nil => exact ⟨by simp [trGate], by simp [trGate]⟩
    | cons i t =>
      simp only [trGate]
      split_ifs
      · exact ⟨by simp, by simp⟩
      · exact ⟨by simp, by simp⟩

lemma tr_ok (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ∀ (gs : List Gate) (m : ℕ), (∀ g ∈ gs, Ok g) → ∀ g ∈ tr n σ m gs, Ok g := by
  intro gs
  induction gs with
  | nil => intro m _ g hg; simp [tr] at hg
  | cons g gs ih =>
    intro m h g' hg'
    simp only [tr, List.mem_cons] at hg'
    rcases hg' with e | e
    · subst e; exact trGate_ok n σ m g (h g (by simp))
    · exact ih (m + 1) (fun g hg => h g (by simp [hg])) g' e

def Rel (n : ℕ) (σ : Equiv.Perm (Fin n)) (m : ℕ) (w w' : List Bool) : Prop :=
  w.length = m ∧ w'.length = m ∧ ∀ i < m, w'.getD (pi n σ i) false = !(w.getD i false)

lemma any_not (l : List ℕ) (b : ℕ → Bool) :
    (l.map fun i => !(b i)).any id = !((l.map b).all id) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

lemma all_not (l : List ℕ) (b : ℕ → Bool) :
    (l.map fun i => !(b i)).all id = !((l.map b).any id) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

lemma any_filter (m : ℕ) (w : List Bool) (hw : w.length = m) (l : List ℕ) :
    (l.map fun i => w.getD i false).any id
      = ((l.filter (fun i => decide (i < m))).map fun i => w.getD i false).any id := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases ha : a < m
    · rw [List.filter_cons_of_pos (by simpa using ha)]
      simp only [List.map_cons, List.any_cons]
      rw [ih]
    · have : w.getD a false = false := List.getD_eq_default _ _ (by omega)
      rw [List.filter_cons_of_neg (by simpa using ha)]
      simp only [List.map_cons, List.any_cons, this]
      exact ih

lemma map_rel (n : ℕ) (σ : Equiv.Perm (Fin n)) (m : ℕ) (w w' : List Bool)
    (hR : Rel n σ m w w') (l : List ℕ) (hl : ∀ i ∈ l, i < m) :
    (l.map (pi n σ)).map (fun i => w'.getD i false) = l.map fun i => !(w.getD i false) := by
  rw [List.map_map]
  exact List.map_congr_left (fun i hi => hR.2.2 i (hl i hi))

lemma gate_rel (n : ℕ) (σ : Equiv.Perm (Fin n)) (m : ℕ) (w w' : List Bool)
    (hR : Rel n σ m w w') (g : Gate) (hg : Ok g) :
    (trGate n σ m g).op.eval ((trGate n σ m g).inputs.map fun i => w'.getD i false)
      = !(g.op.eval (g.inputs.map fun i => w.getD i false)) := by
  obtain ⟨op, l⟩ := g
  obtain ⟨hop, _⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h <;> subst h
  · simp only [trGate]
    split_ifs with hall
    · have hl : ∀ i ∈ l, i < m := by
        intro i hi
        have := List.all_eq_true.mp hall i hi
        simpa using this
      simp only [GateOp.eval]
      rw [map_rel n σ m w w' hR l hl, any_not]
    · have : ∃ i ∈ l, ¬ i < m := by
        by_contra hc
        push Not at hc
        apply hall
        simp [List.all_eq_true]
        exact hc
      obtain ⟨i, hi, him⟩ := this
      have h0 : w.getD i false = false := List.getD_eq_default _ _ (by have := hR.1; omega)
      have : (l.map fun i => w.getD i false).all id = false := by
        rw [Bool.eq_false_iff]
        intro ht
        have := List.all_eq_true.mp ht (w.getD i false) (List.mem_map_of_mem hi)
        simp only [id_eq] at this
        rw [h0] at this
        exact Bool.false_ne_true this
      show ([] : List Bool).all id = !((l.map fun i => w.getD i false).all id)
      rw [this]
      rfl
  · simp only [trGate, GateOp.eval]
    rw [map_rel n σ m w w' hR _ (fun i hi => by simpa using (List.mem_filter.mp hi).2),
      all_not, any_filter m w hR.1 l]
  · cases l with
    | nil => simp [trGate, GateOp.eval]
    | cons i t =>
      simp only [trGate]
      split_ifs with hi
      · simp only [GateOp.eval, List.map_cons, List.map_nil, List.headD_cons]
        rw [hR.2.2 i hi]
      · have h0 : w.getD i false = false := List.getD_eq_default _ _ (by have := hR.1; omega)
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.headD_cons, List.any_nil]
        rw [h0]
        rfl

lemma rel_snoc (n : ℕ) (σ : Equiv.Perm (Fin n)) (m : ℕ) (hm : n ≤ m) (w w' : List Bool)
    (hR : Rel n σ m w w') (b b' : Bool) (hb : b' = !b) :
    Rel n σ (m + 1) (w ++ [b]) (w' ++ [b']) := by
  obtain ⟨h1, h2, h3⟩ := hR
  refine ⟨by simp [h1], by simp [h2], ?_⟩
  intro i hi
  by_cases him : i < m
  · have hp := pi_lt n σ m i hm him
    rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
    exact h3 i him
  · have hi' : i = m := by omega
    subst hi'
    have hp : pi n σ i = i := by
      unfold pi
      exact dite_eq_right_iff.mpr (fun h => absurd h (by omega))
    rw [hp, List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
    simp [h1, h2, hb]

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma fold_rel (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ∀ (gs : List Gate) (m : ℕ) (w w' : List Bool), n ≤ m → (∀ g ∈ gs, Ok g) →
      Rel n σ m w w' →
      Rel n σ (m + gs.length) (gs.foldl step w) ((tr n σ m gs).foldl step w') := by
  intro gs
  induction gs with
  | nil => intro m w w' _ _ hR; simpa [tr] using hR
  | cons g gs ih =>
    intro m w w' hm hok hR
    have hg : Ok g := hok g (by simp)
    have hR1 : Rel n σ (m + 1) (step w g) (step w' (trGate n σ m g)) :=
      rel_snoc n σ m hm w w' hR _ _ (gate_rel n σ m w w' hR g hg)
    have := ih (m + 1) _ _ (by omega) (fun g hg => hok g (by simp [hg])) hR1
    simp only [List.foldl_cons, tr, List.length_cons]
    convert this using 1
    omega

lemma fold_length : ∀ (gs : List Gate) (w : List Bool),
    (gs.foldl step w).length = w.length + gs.length := by
  intro gs
  induction gs with
  | nil => intro w; simp
  | cons g gs ih => intro w; simp [ih, step]; omega

lemma wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl step x := rfl

theorem fwd (n s : ℕ) (f : (Fin n → Bool) → Bool) (σ : Equiv.Perm (Fin n))
    (h : 0 < s ∨ ∃ x y : Fin n → Bool, f x ≠ f y) :
    PEqualNP.MetaComplexity.HasCircuitSize n f s →
      PEqualNP.MetaComplexity.HasCircuitSize n
        (fun x => Bool.not (f (fun i => Bool.not (x (σ i))))) s := by
  rintro ⟨C, hF, hs, hC⟩
  have hok : ∀ g ∈ C.gates, Ok g := hF
  by_cases ho : C.output < n + C.gates.length
  · refine ⟨⟨tr n σ n C.gates, pi n σ C.output⟩, tr_ok n σ C.gates n hok, ?_, ?_⟩
    · simpa [Circuit.size, tr_length] using hs
    · intro y
      have hR0 : Rel n σ n (List.ofFn fun i => !(y (σ i))) (List.ofFn y) := by
        refine ⟨by simp, by simp, ?_⟩
        intro i hi
        simp [pi, hi, List.getD_eq_getElem?_getD]
      have hR := fold_rel n σ C.gates n _ _ le_rfl hok hR0
      show Circuit.eval _ (List.ofFn y) = !(f fun i => !(y (σ i)))
      rw [← hC (fun i => !(y (σ i)))]
      simp only [Circuit.eval, wires_eq]
      rw [hR.2.2 _ ho]
  · have hconst : ∀ x, f x = false := by
      intro x
      rw [← hC x]
      simp only [Circuit.eval, wires_eq]
      apply List.getD_eq_default
      rw [fold_length]
      simp
      omega
    rcases h with hs0 | ⟨x, y, hxy⟩
    · refine ⟨⟨[⟨GateOp.and, []⟩], n⟩, ?_, ?_, ?_⟩
      · intro g hg
        simp at hg
        subst hg
        simp
      · simp [Circuit.size]; omega
      · intro y
        simp [Circuit.eval, Circuit.wires, GateOp.eval, hconst]
    · exact absurd ((hconst x).trans (hconst y).symm) hxy

end PEqualNP.Outside.L_meta_104655

theorem PEqualNP.Outside.L_meta_104655 : (∀ (n s : Nat) (f : (Fin n → Bool) → Bool) (σ : Equiv.Perm (Fin n)),
  (0 < s ∨ ∃ x y : Fin n → Bool, f x ≠ f y) →
    (PEqualNP.MetaComplexity.HasCircuitSize n f s ↔
      PEqualNP.MetaComplexity.HasCircuitSize n
        (fun x => Bool.not (f (fun i => Bool.not (x (σ i))))) s)) := by
  intro n s f σ h
  constructor
  · exact PEqualNP.Outside.L_meta_104655.fwd n s f σ h
  · intro hg
    have h' : 0 < s ∨ ∃ x y : Fin n → Bool,
        (fun x => Bool.not (f (fun i => Bool.not (x (σ i))))) x ≠
          (fun x => Bool.not (f (fun i => Bool.not (x (σ i))))) y := by
      rcases h with h | ⟨x, y, hxy⟩
      · exact Or.inl h
      · refine Or.inr ⟨fun k => !(x (σ⁻¹ k)), fun k => !(y (σ⁻¹ k)), ?_⟩
        simpa using hxy
    have := PEqualNP.Outside.L_meta_104655.fwd n s _ σ⁻¹ h' hg
    convert this using 2
    simp
