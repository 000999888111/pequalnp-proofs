import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.MetaComplexity
import Mathlib

/-!
# L-meta-115546: restricting the inputs of a fan-in-two circuit costs at most two gates

A circuit `C` on `n` inputs and a map `r` sending each input to one of `m` new inputs or to a
constant. The circuit `D` on `m` inputs: two constant gates first (wire `m` is `OR []`, false;
wire `m + 1` is `AND []`, true), then the gates of `C` with every wire index renamed by `phi`:
input `i` goes to `r i` (as an index below `m`) or to the matching constant wire, and every other
index `i ≥ n` goes to `i - n + m + 2`. No NOT gate is added, the op of every gate is kept.
-/

namespace PEqualNP.MetaComplexity.Restr115546

open PEqualNP.CircuitLowerBounds

/-- Where an input of `C` is read in `D`. -/
def tgt (m : ℕ) : Fin m ⊕ Bool → ℕ
  | .inl j => j.val
  | .inr b => if b then m + 1 else m

theorem tgt_lt (m : ℕ) (a : Fin m ⊕ Bool) : tgt m a < m + 2 := by
  cases a with
  | inl j => simp only [tgt]; omega
  | inr b => cases b <;> simp [tgt]

/-- The renaming of wire indices. -/
def phi (n m : ℕ) (r : Fin n → Fin m ⊕ Bool) (i : ℕ) : ℕ :=
  if h : i < n then tgt m (r ⟨i, h⟩) else i - n + m + 2

theorem phi_lt (n m : ℕ) (r : Fin n → Fin m ⊕ Bool) (i : ℕ) (h : i < n) :
    phi n m r i < m + 2 := by
  unfold phi
  rw [dif_pos h]
  exact tgt_lt m _

theorem phi_ge (n m : ℕ) (r : Fin n → Fin m ⊕ Bool) (i : ℕ) (h : ¬ i < n) :
    phi n m r i = i - n + m + 2 := by
  unfold phi
  rw [dif_neg h]

/-- A gate with its wire indices renamed. -/
def rg (n m : ℕ) (r : Fin n → Fin m ⊕ Bool) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (phi n m r)⟩

/-- One step of the wire fold. -/
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

/-- The simulation: wire `phi i` of the renamed gate list is wire `i` of the original one. -/
theorem sim (n m : ℕ) (r : Fin n → Fin m ⊕ Bool) : ∀ (gs : List Gate) (w w' : List Bool),
    n ≤ w.length → w'.length + n = w.length + m + 2 →
    (∀ i, w'.getD (phi n m r i) false = w.getD i false) →
    ∀ i, ((gs.map (rg n m r)).foldl step w').getD (phi n m r i) false
      = (gs.foldl step w).getD i false
  | [], _, _, _, _, hinv => by
      intro i
      exact hinv i
  | g :: gs, w, w', hw, hw', hinv => by
      intro i
      have hv : (rg n m r g).op.eval ((rg n m r g).inputs.map fun i => w'.getD i false)
          = g.op.eval (g.inputs.map fun i => w.getD i false) := by
        have : ((g.inputs.map (phi n m r)).map fun i => w'.getD i false)
            = g.inputs.map fun i => w.getD i false := by
          rw [List.map_map]
          apply List.map_congr_left
          intro a _
          exact hinv a
        show g.op.eval ((g.inputs.map (phi n m r)).map fun i => w'.getD i false) = _
        rw [this]
      rw [List.map_cons, List.foldl_cons, List.foldl_cons]
      refine sim n m r gs (step w g) (step w' (rg n m r g)) (by simp [step]; omega)
        (by simp [step]; omega) ?_ i
      intro j
      unfold step
      rw [hv]
      rcases lt_trichotomy j w.length with hj | hj | hj
      · have h1 : phi n m r j < w'.length := by
          by_cases hjn : j < n
          · have := phi_lt n m r j hjn
            omega
          · rw [phi_ge n m r j hjn]
            omega
        rw [List.getD_append _ _ _ _ h1, List.getD_append _ _ _ _ hj]
        exact hinv j
      · have h1 : phi n m r j = w'.length := by
          rw [phi_ge n m r j (by omega)]
          omega
        rw [h1, hj, List.getD_append_right _ _ _ _ (le_refl _),
          List.getD_append_right _ _ _ _ (le_refl _)]
        simp
      · have h1 : w'.length + 1 ≤ phi n m r j := by
          rw [phi_ge n m r j (by omega)]
          omega
        rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

/-- The two constant gates. -/
def cgates : List Gate := [⟨GateOp.or, []⟩, ⟨GateOp.and, []⟩]

theorem start_eq (m : ℕ) (y : Fin m → Bool) :
    cgates.foldl step (List.ofFn y) = List.ofFn y ++ [false, true] := by
  simp [cgates, step, GateOp.eval]

theorem tgt_read (m : ℕ) (y : Fin m → Bool) (a : Fin m ⊕ Bool) :
    (List.ofFn y ++ [false, true]).getD (tgt m a) false = Sum.elim y id a := by
  cases a with
  | inl j =>
      simp only [tgt, Sum.elim_inl]
      rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact j.isLt)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  | inr b =>
      cases b
      · simp only [tgt, Sum.elim_inr, id]
        rw [List.getD_append_right _ _ _ _ (by simp)]
        simp
      · simp only [tgt, Sum.elim_inr, id]
        rw [List.getD_append_right _ _ _ _ (by simp)]
        simp

theorem init (n m : ℕ) (r : Fin n → Fin m ⊕ Bool) (y : Fin m → Bool) (i : ℕ) :
    (List.ofFn y ++ [false, true]).getD (phi n m r i) false
      = (List.ofFn (fun i : Fin n => Sum.elim y id (r i))).getD i false := by
  by_cases h : i < n
  · unfold phi
    rw [dif_pos h, tgt_read]
    simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, h]
  · rw [phi_ge n m r i h, List.getD_eq_default _ _
      (by simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil]; omega),
      List.getD_eq_default _ _ (by simp; omega)]

theorem notcount (n m : ℕ) (r : Fin n → Fin m ⊕ Bool) (gs : List Gate) :
    ((cgates ++ gs.map (rg n m r)).filter (fun g => g.op.eval [true] = false)).length
      = (gs.filter (fun g => g.op.eval [true] = false)).length := by
  induction gs with
  | nil => simp [cgates, GateOp.eval]
  | cons g gs ih =>
      simp only [List.map_cons, List.filter_append, List.length_append] at ih ⊢
      rw [List.filter_cons, List.filter_cons]
      have hop : (rg n m r g).op = g.op := rfl
      rw [hop]
      split_ifs <;> (try simp only [List.length_cons]) <;> omega

end PEqualNP.MetaComplexity.Restr115546

theorem PEqualNP.MetaComplexity.L115546 : ∀ (n m s t : ℕ) (r : Fin n → Fin m ⊕ Bool) (C : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.MetaComplexity.FanInTwo C → C.size ≤ s → (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ t →
  ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo D ∧ D.size ≤ s + 2 ∧
    (D.gates.filter (fun g => g.op.eval [true] = false)).length ≤ t ∧
    (PEqualNP.MetaComplexity.Monotone2 C → PEqualNP.MetaComplexity.Monotone2 D) ∧
    ∀ y : Fin m → Bool, D.eval (List.ofFn y) = C.eval (List.ofFn (fun i : Fin n => Sum.elim y id (r i))) := by
  open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.Restr115546 in
  intro n m s t r C hF hs ht
  refine ⟨⟨cgates ++ C.gates.map (rg n m r), phi n m r C.output⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [cgates, List.cons_append, List.nil_append, List.mem_cons, List.mem_map] at hg
    rcases hg with hg | hg | ⟨g0, hg0, hg⟩
    · subst hg
      exact ⟨by simp, by simp⟩
    · subst hg
      exact ⟨by simp, by simp⟩
    · subst hg
      have := hF g0 hg0
      exact ⟨this.1, by simpa [rg] using this.2⟩
  · show (cgates ++ C.gates.map (rg n m r)).length ≤ s + 2
    simp only [cgates, List.length_append, List.length_map]
    simp only [Circuit.size] at hs
    simp
    omega
  · show ((cgates ++ C.gates.map (rg n m r)).filter (fun g => g.op.eval [true] = false)).length ≤ t
    rw [notcount]
    exact ht
  · intro hm g hg
    simp only [cgates, List.cons_append, List.nil_append, List.mem_cons, List.mem_map] at hg
    rcases hg with hg | hg | ⟨g0, hg0, hg⟩
    · subst hg
      exact ⟨by simp, by simp⟩
    · subst hg
      exact ⟨by simp, by simp⟩
    · subst hg
      have := hm g0 hg0
      exact ⟨this.1, by simpa [rg] using this.2⟩
  · intro y
    show ((cgates ++ C.gates.map (rg n m r)).foldl step (List.ofFn y)).getD
      (phi n m r C.output) false
      = (C.gates.foldl step (List.ofFn (fun i : Fin n => Sum.elim y id (r i)))).getD C.output false
    rw [List.foldl_append, start_eq]
    exact sim n m r C.gates _ _ (by simp) (by simp; omega) (init n m r y) C.output
