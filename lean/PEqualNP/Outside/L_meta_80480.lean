import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80480

namespace LiftLean
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma foldl_len (gs : List Gate) (w : List Bool) :
    (gs.foldl stepW w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [stepW]
    omega

lemma foldl_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl stepW w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (stepW w g).length := by simp [stepW]; omega
    rw [ih (stepW w g) hlt]
    simp [stepW, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma foldl_char (gs : List Gate) (w : List Bool) :
    ∀ j, j < gs.length → (gs.foldl stepW w).getD (w.length + j) false =
      (gs.getD j ⟨GateOp.or, []⟩).op.eval ((gs.getD j ⟨GateOp.or, []⟩).inputs.map fun i =>
        if i < w.length + j then (gs.foldl stepW w).getD i false else false) := by
  induction gs using List.reverseRecOn with
  | nil => intro j hj; simp at hj
  | append_singleton gs g ih =>
    intro j hj
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hlen := foldl_len gs w
    simp only [List.length_append, List.length_singleton] at hj
    have key : ∀ i, i < w.length + gs.length →
        (stepW (gs.foldl stepW w) g).getD i false = (gs.foldl stepW w).getD i false := by
      intro i hi
      simp only [stepW, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    rcases Nat.lt_or_ge j gs.length with h | h
    · have e1 : (gs ++ [g]).getD j ⟨GateOp.or, []⟩ = gs.getD j ⟨GateOp.or, []⟩ := by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left h]
      rw [e1, key _ (by omega), ih j h]
      congr 1
      apply List.map_congr_left
      intro i _
      split_ifs with hi
      · rw [key i (by omega)]
      · rfl
    · have hj' : j = gs.length := by omega
      subst hj'
      have e1 : (gs ++ [g]).getD gs.length ⟨GateOp.or, []⟩ = g := by
        simp [List.getD_eq_getElem?_getD]
      rw [e1]
      have e2 : (stepW (gs.foldl stepW w) g).getD (w.length + gs.length) false =
          g.op.eval (g.inputs.map fun i => (gs.foldl stepW w).getD i false) := by
        simp only [stepW, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega)]
        simp [hlen]
      rw [e2]
      congr 1
      apply List.map_congr_left
      intro i _
      split_ifs with hi
      · rw [key i hi]
      · simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by omega)]
        rfl

def wv (n : ℕ) (C : Circuit) (x : Fin n → Bool) (w : ℕ) : Bool :=
  (C.wires (List.ofFn x)).getD w false

lemma wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl stepW x := rfl

lemma wv_input (n : ℕ) (C : Circuit) (x : Fin n → Bool) (w : ℕ) (hw : w < n) :
    wv n C x w = x ⟨w, hw⟩ := by
  unfold wv
  rw [wires_eq, foldl_getD_lt _ _ _ (by simpa using hw)]
  simp [List.getD_eq_getElem?_getD, hw]

lemma wv_ge (n : ℕ) (C : Circuit) (x : Fin n → Bool) (w : ℕ) (hw : n + C.gates.length ≤ w) :
    wv n C x w = false := by
  unfold wv
  rw [wires_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  · rw [foldl_len]; simpa using hw

lemma circuitFun_eq (n : ℕ) (C : Circuit) (x : Fin n → Bool) :
    PEqualNP.MetaComplexity.circuitFun n C x = wv n C x C.output := rfl

def op1 (C : Circuit) (k : ℕ) : ℕ := (gateAt C k).inputs.getD 0 0
def op2 (C : Circuit) (k : ℕ) : ℕ := (gateAt C k).inputs.getD 1 0

variable {n : ℕ} {C : Circuit}

lemma gateAt_mem (hk : k < C.gates.length) : gateAt C k ∈ C.gates := by
  unfold gateAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  exact List.getElem_mem hk

lemma inputs_eq (hC : PEqualNP.TopForm.IsAO2 n C) (hk : k < C.gates.length) :
    (gateAt C k).inputs = [op1 C k, op2 C k] := by
  have h2 := hC.2.2 _ (gateAt_mem hk)
  unfold op1 op2
  match h : (gateAt C k).inputs, h2 with
  | [a, b], _ => rfl

lemma op_cases (hC : PEqualNP.TopForm.IsAO2 n C) (hk : k < C.gates.length) :
    (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or :=
  hC.1 _ (gateAt_mem hk)

lemma op1_lt (hC : PEqualNP.TopForm.IsAO2 n C) (hk : k < C.gates.length) : op1 C k < n + k :=
  hC.2.1 k hk _ (by rw [inputs_eq hC hk]; simp)

lemma op2_lt (hC : PEqualNP.TopForm.IsAO2 n C) (hk : k < C.gates.length) : op2 C k < n + k :=
  hC.2.1 k hk _ (by rw [inputs_eq hC hk]; simp)

lemma wv_gate (hC : PEqualNP.TopForm.IsAO2 n C) (x : Fin n → Bool) (hk : k < C.gates.length) :
    wv n C x (n + k) = (gateAt C k).op.eval [wv n C x (op1 C k), wv n C x (op2 C k)] := by
  have h := foldl_char C.gates (List.ofFn x) k hk
  simp only [List.length_ofFn] at h
  unfold wv
  rw [wires_eq, h]
  have hg : C.gates.getD k ⟨GateOp.or, []⟩ = gateAt C k := rfl
  rw [hg, inputs_eq hC hk]
  simp only [List.map_cons, List.map_nil, if_pos (op1_lt hC hk), if_pos (op2_lt hC hk)]

lemma wv_and (hC : PEqualNP.TopForm.IsAO2 n C) (x : Fin n → Bool) (hk : k < C.gates.length)
    (ho : (gateAt C k).op = GateOp.and) :
    wv n C x (n + k) = (wv n C x (op1 C k) && wv n C x (op2 C k)) := by
  rw [wv_gate hC x hk, ho]; simp [GateOp.eval]

lemma wv_or (hC : PEqualNP.TopForm.IsAO2 n C) (x : Fin n → Bool) (hk : k < C.gates.length)
    (ho : (gateAt C k).op = GateOp.or) :
    wv n C x (n + k) = (wv n C x (op1 C k) || wv n C x (op2 C k)) := by
  rw [wv_gate hC x hk, ho]; simp [GateOp.eval]

theorem wire_induction (hC : PEqualNP.TopForm.IsAO2 n C) (p : ℕ → Prop) (hin : ∀ w < n, p w)
    (hgate : ∀ k < C.gates.length, p (op1 C k) → p (op2 C k) → p (n + k)) :
    ∀ w < n + C.gates.length, p w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases h : w < n
    · exact hin w h
    · have hk : w - n < C.gates.length := by omega
      have h1 := op1_lt hC hk
      have h2 := op2_lt hC hk
      have := hgate (w - n) hk (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega))
      rwa [show n + (w - n) = w by omega] at this

theorem mono (hC : PEqualNP.TopForm.IsAO2 n C) (x y : Fin n → Bool)
    (hxy : ∀ a, x a = true → y a = true) :
    ∀ w, wv n C x w = true → wv n C y w = true := by
  intro w
  by_cases hw : w < n + C.gates.length
  · revert hw
    revert w
    refine fun w hw => wire_induction hC (fun w => wv n C x w = true → wv n C y w = true) ?_ ?_ w hw
    · intro w hw h
      rw [wv_input n C x w hw] at h
      rw [wv_input n C y w hw]
      exact hxy _ h
    · intro k hk h1 h2 hx
      rcases op_cases hC hk with ho | ho
      · rw [wv_and hC x hk ho, Bool.and_eq_true] at hx
        rw [wv_and hC y hk ho, Bool.and_eq_true]
        exact ⟨h1 hx.1, h2 hx.2⟩
      · rw [wv_or hC x hk ho, Bool.or_eq_true] at hx
        rw [wv_or hC y hk ho, Bool.or_eq_true]
        exact hx.imp h1 h2
  · intro h
    rw [wv_ge n C x w (by omega)] at h
    exact absurd h (by simp)

end LiftLean

namespace LiftLean.Del
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem foldl_step_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ s : List Bool, gs.foldl step w = w ++ s ∧ s.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp, rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨s, hs, hl⟩ := ih (step w g)
    refine ⟨(g.op.eval (g.inputs.map fun i => w.getD i false)) :: s, ?_, by simp [hl]⟩
    rw [List.foldl_cons, hs]
    simp [step]

theorem foldl_step_length (gs : List Gate) (w : List Bool) :
    (gs.foldl step w).length = w.length + gs.length := by
  obtain ⟨s, hs, hl⟩ := foldl_step_prefix gs w
  simp [hs, hl]

theorem getD_append_left (w s : List Bool) (i : ℕ) (hi : i < w.length) :
    (w ++ s).getD i false = w.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem foldl_step_getD (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl step w).getD i false = w.getD i false := by
  obtain ⟨s, hs, _⟩ := foldl_step_prefix gs w
  rw [hs, getD_append_left w s i hi]

theorem getD_append_singleton_last (w : List Bool) (b : Bool) :
    (w ++ [b]).getD w.length false = b := by
  simp [List.getD_eq_getElem?_getD]

theorem foldl_split (gs : List Gate) (k : ℕ) (g : Gate) (hg : gs[k]? = some g) (w0 : List Bool) :
    gs.foldl step w0 = (gs.drop (k + 1)).foldl step (step ((gs.take k).foldl step w0) g) := by
  have hk : k < gs.length := by
    rcases (List.getElem?_eq_some_iff.mp hg) with ⟨hk, _⟩
    exact hk
  have hgk : gs[k] = g := (List.getElem?_eq_some_iff.mp hg).2
  conv_lhs => rw [← List.take_append_drop k gs, List.drop_eq_getElem_cons hk, hgk]
  rw [List.foldl_append, List.foldl_cons]

theorem take_fold_length (gs : List Gate) (k : ℕ) (hk : k < gs.length) (w0 : List Bool) :
    ((gs.take k).foldl step w0).length = w0.length + k := by
  rw [foldl_step_length, List.length_take]
  omega

def sig (m u : ℕ) (i : ℕ) : ℕ := if i < m then i else if i = m then u else i - 1

def rd (m u : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (sig m u)⟩

def sg (k : ℕ) (j : ℕ) : ℕ := if j < k then j else j - 1

def del (n k u : ℕ) (E : Circuit) : Circuit :=
  ⟨(E.gates.eraseIdx k).map (rd (n + k) u), sig (n + k) u E.output⟩

theorem sig_gate (n k u j : ℕ) (hj : j ≠ k) : sig (n + k) u (n + j) = n + sg k j := by
  unfold sig sg
  split_ifs <;> omega

def Rel (m u : ℕ) (a b : List Bool) : Prop :=
  a.length = b.length + 1 ∧ m < a.length ∧ ∀ i, b.getD (sig m u i) false = a.getD i false

theorem getD_oob (w : List Bool) (i : ℕ) (hi : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

theorem rel_step (m u : ℕ) (hu : u < m) (a b : List Bool) (g : Gate) (h : Rel m u a b) :
    Rel m u (step a g) (step b (rd m u g)) := by
  obtain ⟨hl, hm, hv⟩ := h
  have hev : (rd m u g).op.eval ((rd m u g).inputs.map fun i => b.getD i false) =
      g.op.eval (g.inputs.map fun i => a.getD i false) := by
    simp only [rd, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    exact hv i
  unfold step
  rw [hev]
  set v := g.op.eval (g.inputs.map fun i => a.getD i false)
  refine ⟨by simp [hl], by simp; omega, ?_⟩
  intro i
  rcases Nat.lt_trichotomy i a.length with h1 | h1 | h1
  · have hs : sig m u i < b.length := by unfold sig; split_ifs <;> omega
    rw [getD_append_left _ _ _ hs, getD_append_left _ _ _ h1, hv]
  · have hs : sig m u i = b.length := by unfold sig; split_ifs <;> omega
    rw [hs, getD_append_singleton_last, h1, getD_append_singleton_last]
  · have hs : sig m u i > b.length := by unfold sig; split_ifs <;> omega
    rw [getD_oob _ _ (by simp; omega), getD_oob _ _ (by simp; omega)]

theorem rel_fold (m u : ℕ) (hu : u < m) (gs : List Gate) : ∀ a b : List Bool, Rel m u a b →
    Rel m u (gs.foldl step a) ((gs.map (rd m u)).foldl step b) := by
  induction gs with
  | nil => intro a b h; simpa using h
  | cons g gs ih =>
    intro a b h
    simp only [List.foldl_cons, List.map_cons]
    exact ih _ _ (rel_step m u hu a b g h)

theorem rd_id (m u : ℕ) (g : Gate) (h : ∀ i ∈ g.inputs, i < m) : rd m u g = g := by
  obtain ⟨op, ins⟩ := g
  simp only [rd, Gate.mk.injEq, true_and]
  conv_rhs => rw [← List.map_id ins]
  apply List.map_congr_left
  intro i hi
  have := h i hi
  simp [sig, this]

theorem del_length (n k u : ℕ) (E : Circuit) (hk : k < E.gates.length) :
    (del n k u E).gates.length + 1 = E.gates.length := by
  simp only [del, List.length_map, List.length_eraseIdx, if_pos hk]
  omega

theorem del_get (n k u : ℕ) (E : Circuit) (j : ℕ) (g : Gate) (hj : j ≠ k)
    (h : E.gates[j]? = some g) : (del n k u E).gates[sg k j]? = some (rd (n + k) u g) := by
  by_cases h1 : j < k
  · simp only [del, sg, if_pos h1, List.getElem?_map, List.getElem?_eraseIdx, h]; rfl
  · have h2 : ¬ (j - 1 < k) := by omega
    have h3 : j - 1 + 1 = j := by omega
    simp only [del, sg, if_neg h1, List.getElem?_map, List.getElem?_eraseIdx, if_neg h2, h3, h]
    rfl

theorem del_get_inv (n k u : ℕ) (E : Circuit) (j : ℕ) (g : Gate)
    (h : (del n k u E).gates[j]? = some g) :
    ∃ g0, E.gates[if j < k then j else j + 1]? = some g0 ∧ g = rd (n + k) u g0 := by
  simp only [del, List.getElem?_map, List.getElem?_eraseIdx] at h
  split_ifs at h ⊢ with h1
  · cases hh : E.gates[j]? with
    | none => rw [hh] at h; simp at h
    | some g0 => rw [hh] at h; simp at h; exact ⟨g0, rfl, h.symm⟩
  · cases hh : E.gates[j + 1]? with
    | none => rw [hh] at h; simp at h
    | some g0 => rw [hh] at h; simp at h; exact ⟨g0, rfl, h.symm⟩

theorem gateAt_some (C : Circuit) (j : ℕ) (hj : j < C.gates.length) :
    C.gates[j]? = some (gateAt C j) := by
  rw [List.getElem?_eq_getElem hj]
  simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem readsBack_get (n : ℕ) (C : Circuit) (h : ReadsBack n C) (j : ℕ) (g : Gate)
    (hg : C.gates[j]? = some g) : ∀ i ∈ g.inputs, i < n + j := by
  have hj : j < C.gates.length := (List.getElem?_eq_some_iff.mp hg).1
  have := gateAt_some C j hj
  rw [hg] at this
  cases this
  exact h j hj

theorem readsBack_of_get (n : ℕ) (C : Circuit)
    (h : ∀ j (g : Gate), C.gates[j]? = some g → ∀ i ∈ g.inputs, i < n + j) : ReadsBack n C := by
  intro j hj
  exact h j _ (gateAt_some C j hj)

theorem del_readsBack (n k u : ℕ) (E : Circuit) (hE : ReadsBack n E) (hu : u < n + k) :
    ReadsBack n (del n k u E) := by
  apply readsBack_of_get
  intro j g hg
  obtain ⟨g0, hg0, rfl⟩ := del_get_inv n k u E j g hg
  have hr := readsBack_get n E hE _ g0 hg0
  intro i hi
  simp only [rd, List.mem_map] at hi
  obtain ⟨i0, hi0, rfl⟩ := hi
  have := hr i0 hi0
  unfold sig
  split_ifs at this ⊢ <;> omega

theorem del_AO (n k u : ℕ) (E : Circuit) (hE : IsAO2 n E) (hu : u < n + k) :
    IsAO2 n (del n k u E) := by
  refine ⟨fun g hg => ?_, del_readsBack n k u E hE.2.1 hu, fun g hg => ?_⟩
  · simp only [del, List.mem_map] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    simpa [rd] using hE.1 g0 (List.mem_of_mem_eraseIdx hg0)
  · simp only [del, List.mem_map] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    simpa [rd] using hE.2.2 g0 (List.mem_of_mem_eraseIdx hg0)

theorem wires_eq' (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl step x := rfl

theorem del_wire (n k u : ℕ) (E : Circuit) (hk : k < E.gates.length) (hu : u < n + k)
    (hpre : ∀ g ∈ E.gates.take k, ∀ i ∈ g.inputs, i < n + k) (w0 : List Bool) (hw0l : w0.length = n)
    (hc : (E.wires w0).getD (n + k) false = (E.wires w0).getD u false) :
    ∀ i, ((del n k u E).wires w0).getD (sig (n + k) u i) false = (E.wires w0).getD i false := by
  have hgk : E.gates[k]? = some E.gates[k] := List.getElem?_eq_getElem hk
  set gk := E.gates[k]
  have hl := take_fold_length E.gates k hk w0
  rw [hw0l] at hl
  set Wp := (E.gates.take k).foldl step w0 with hWp
  have hW : E.wires w0 = (E.gates.drop (k + 1)).foldl step (step Wp gk) := by
    rw [wires_eq', foldl_split E.gates k gk hgk w0]
  have hD : (del n k u E).wires w0 =
      ((E.gates.drop (k + 1)).map (rd (n + k) u)).foldl step Wp := by
    rw [wires_eq']
    simp only [del]
    rw [List.eraseIdx_eq_take_drop_succ, List.map_append, List.foldl_append]
    congr 1
    rw [hWp]
    congr 1
    conv_rhs => rw [← List.map_id (E.gates.take k)]
    apply List.map_congr_left
    intro g hg
    exact rd_id _ _ g (hpre g hg)
  have hvk : (step Wp gk).getD (n + k) false = Wp.getD u false := by
    rw [hW, foldl_step_getD _ _ _ (by simp [step]; omega),
      foldl_step_getD _ _ _ (by simp [step]; omega)] at hc
    rw [hc]
    unfold step
    exact getD_append_left _ _ _ (by omega)
  have hrel0 : Rel (n + k) u (step Wp gk) Wp := by
    refine ⟨by simp [step], by simp [step]; omega, ?_⟩
    intro i
    rcases Nat.lt_trichotomy i (n + k) with h1 | h1 | h1
    · have : sig (n + k) u i = i := by simp [sig, h1]
      rw [this]
      unfold step
      rw [getD_append_left _ _ _ (by omega)]
    · have : sig (n + k) u i = u := by simp [sig, h1]
      rw [this, h1, hvk]
    · have : sig (n + k) u i = i - 1 := by
        unfold sig; split_ifs <;> omega
      rw [this, getD_oob _ _ (by omega), getD_oob _ _ (by simp [step]; omega)]
  have hrel := rel_fold (n + k) u hu (E.gates.drop (k + 1)) _ _ hrel0
  rw [hD, hW]
  exact hrel.2.2

end LiftLean.Del

namespace LiftLean
open PEqualNP.CircuitLowerBounds LiftLean.Del
variable {n : ℕ}
def edgeRow (p l : Fin n) : Fin (n + n) → Bool :=
  Fin.addCases (motive := fun _ => Bool) (fun q => decide (q = p)) (fun l' => decide (l' = l))

theorem fold_take_getD (gs : List Gate) (w0 : List Bool) (j i : ℕ) (hi : i < w0.length + j)
    (hj : j ≤ gs.length) :
    (gs.foldl step w0).getD i false = ((gs.take j).foldl step w0).getD i false := by
  conv_lhs => rw [← List.take_append_drop j gs]
  rw [List.foldl_append, foldl_step_getD]
  rw [foldl_step_length, List.length_take]
  omega

end LiftLean

namespace LiftLean.ContextRepair

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open LiftLean.Del

variable {m n : ℕ}

def cofactor (C : Circuit) (k : ℕ) (x : Fin m → Bool) (bit : Bool) : Bool :=
  let before := (C.gates.take k).foldl step (List.ofFn x)
  ((C.gates.drop (k+1)).foldl step (before ++ [bit])).getD C.output false

private theorem prefix_length (C : Circuit) {k : ℕ} (hk : k < C.gates.length)
    (x : Fin m → Bool) : ((C.gates.take k).foldl step (List.ofFn x)).length = m+k := by
  simp [take_fold_length _ _ hk]

private theorem copy_rel (p : List Bool) (u : ℕ) (hu : u < p.length) :
    Rel p.length u (p ++ [p.getD u false]) p := by
  refine ⟨by simp, by simp, ?_⟩
  intro i
  rcases Nat.lt_trichotomy i p.length with hi | rfl | hi
  · rw [show sig p.length u i = i by simp [sig, hi], getD_append_left _ _ _ hi]
  · rw [show sig p.length u p.length = u by simp [sig], getD_append_singleton_last]
  · rw [show sig p.length u i = i-1 by unfold sig; split_ifs <;> omega]
    rw [getD_oob p (i-1) (by omega), getD_oob _ i (by simp; omega)]

theorem del_eq_cofactor (C : Circuit) (hC : IsAO2 m C) (k u : ℕ)
    (hk : k < C.gates.length) (hu : u < m + k) (x : Fin m → Bool) :
    wv m (del m k u C) x (del m k u C).output = cofactor C k x (wv m C x u) := by
  let p := (C.gates.take k).foldl step (List.ofFn x)
  have hl : p.length = m + k := prefix_length C hk x
  have hv : wv m C x u = p.getD u false := by
    unfold wv
    rw [wires_eq']
    apply fold_take_getD
    · simpa using hu
    · omega
  have hpre : ((C.gates.take k).map (rd (m + k) u)) = C.gates.take k := by
    conv_rhs => rw [← List.map_id (C.gates.take k)]
    apply List.map_congr_left
    intro g hg
    apply rd_id
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    rw [List.getElem_take] at hi
    have hjk : j < k := by simp at hj; omega
    have hback := readsBack_get m C hC.2.1 j _ (List.getElem?_eq_getElem (by omega)) i hi
    omega
  have hr := copy_rel p u (by omega)
  rw [hl] at hr
  have h := rel_fold (m+k) u hu (C.gates.drop (k+1)) _ _ hr
  change (((C.gates.eraseIdx k).map (rd (m+k) u)).foldl step (List.ofFn x)).getD
    (sig (m+k) u C.output) false = _
  rw [List.eraseIdx_eq_take_drop_succ, List.map_append, List.foldl_append, hpre, hv]
  exact h.2.2 C.output

theorem original_eq_cofactor (C : Circuit) (k : ℕ) (hk : k < C.gates.length)
    (x : Fin m → Bool) : wv m C x C.output = cofactor C k x (wv m C x (m+k)) := by
  let p := (C.gates.take k).foldl step (List.ofFn x)
  have hl : p.length = m + k := prefix_length C hk x
  have split : C.wires (List.ofFn x) =
      (C.gates.drop (k+1)).foldl step (step p C.gates[k]) := by
    rw [wires_eq', foldl_split C.gates k _ (List.getElem?_eq_getElem hk)]
  have hv : wv m C x (m+k) = C.gates[k].op.eval
      (C.gates[k].inputs.map fun i => p.getD i false) := by
    unfold wv
    rw [split, foldl_step_getD _ _ _ (by simp [step, hl]), ← hl]
    exact getD_append_singleton_last _ _
  rw [hv]
  change (C.wires (List.ofFn x)).getD C.output false = _
  rw [split]
  rfl

private def Below (a b : List Bool) : Prop :=
  a.length = b.length ∧ ∀ i, a.getD i false = true → b.getD i false = true

private theorem below_snoc {a b : List Bool} (h : Below a b) {s t : Bool}
    (hst : s = true → t = true) : Below (a ++ [s]) (b ++ [t]) := by
  obtain ⟨hlen, hvals⟩ := h
  refine ⟨by simp [hlen], ?_⟩
  intro i
  rcases Nat.lt_trichotomy i a.length with hi | rfl | hi
  · rw [getD_append_left _ _ _ hi, getD_append_left _ _ _ (by omega)]
    exact hvals i
  · rw [getD_append_singleton_last, hlen, getD_append_singleton_last]
    exact hst
  · rw [getD_oob _ _ (by simp; omega)]
    simp

private theorem fold_below (gs : List Gate)
    (hops : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    {a b : List Bool} (h : Below a b) : Below (gs.foldl step a) (gs.foldl step b) := by
  induction gs generalizing a b with
  | nil => exact h
  | cons g gs ih =>
    apply ih (fun q hq => hops q (List.mem_cons_of_mem _ hq))
    apply below_snoc h
    rcases hops g (by simp) with hop | hop
    · simp only [hop, GateOp.eval, List.all_eq_true, List.mem_map, id_eq]
      intro ha y hy
      obtain ⟨i, hi, rfl⟩ := hy
      exact h.2 i (ha _ ⟨i, hi, rfl⟩)
    · simp only [hop, GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
      rintro ⟨y, ⟨i, hi, rfl⟩, hv⟩
      exact ⟨_, ⟨i, hi, rfl⟩, h.2 i hv⟩

theorem cofactor_mono (C : Circuit) (hC : IsAO2 m C) (k : ℕ) (x : Fin m → Bool)
    {s t : Bool} (h : s = true → t = true) :
    cofactor C k x s = true → cofactor C k x t = true := by
  let p := (C.gates.take k).foldl step (List.ofFn x)
  have hp : Below p p := ⟨rfl, fun _ hv => hv⟩
  exact (fold_below (C.gates.drop (k+1)) (fun g hg => hC.1 g (List.mem_of_mem_drop hg))
    (below_snoc hp h)).2 C.output

end LiftLean.ContextRepair

namespace LiftLean.Del
open PEqualNP.CircuitLowerBounds PEqualNP.CircuitMoves PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm

theorem eraseGate_eq_del {m : ℕ} (C : Circuit) (hC : IsAO2 m C) (k u : ℕ) (hk : k < C.size) :
    eraseGate m C k u = del m k u C := by
  have hs : eraseRedirect m k u = sig (m+k) u := by
    funext i
    unfold eraseRedirect sig
    split_ifs <;> omega
  have ht : (C.gates.take k).map (rd (m+k) u) = C.gates.take k := by
    conv_rhs => rw [← List.map_id (C.gates.take k)]
    apply List.map_congr_left
    intro g hg
    apply rd_id
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    rw [List.getElem_take] at hi
    have hjk : j < k := by simp at hj; omega
    have hg' : j < C.gates.length := lt_trans hjk hk
    have := readsBack_get m C hC.2.1 j _ (List.getElem?_eq_getElem hg') i hi
    omega
  simp only [eraseGate, if_pos (show k < C.gates.length from hk), del, hs,
    List.eraseIdx_eq_take_drop_succ, List.map_append, ht]
  rfl
end LiftLean.Del

namespace LiftLean
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open Del ContextRepair

theorem unit80480 : ∀ (Np Nl : ℕ) (I : Fin Np → Fin Nl → Prop) [DecidableRel I] (C : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.TopForm.IsAO2 (Np + Nl) C →
  (∀ z : Fin (Np + Nl) → Bool, PEqualNP.MetaComplexity.circuitFun (Np + Nl) C z =
    decide (∃ p : Fin Np, ∃ l : Fin Nl, I p l ∧ z (Fin.castAdd Nl p) = true ∧ z (Fin.natAdd Np l) = true)) →
  (∀ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.TopForm.IsAO2 (Np + Nl) D →
    (∀ z : Fin (Np + Nl) → Bool, PEqualNP.MetaComplexity.circuitFun (Np + Nl) D z =
    decide (∃ p : Fin Np, ∃ l : Fin Nl, I p l ∧ z (Fin.castAdd Nl p) = true ∧ z (Fin.natAdd Np l) = true)) → C.size ≤ D.size) →
  ∀ k a b : ℕ, C.gates[k]? = some ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [a, b]⟩ →
    ∀ u ∈ [a, b], ∃ (p : Fin Np) (l : Fin Nl), I p l ∧
      PEqualNP.MetaComplexity.circuitFun (Np + Nl) (PEqualNP.CircuitMoves.eraseGate (Np + Nl) C k u)
        (fun z : Fin (Np + Nl) => decide (z = Fin.castAdd Nl p ∨ z = Fin.natAdd Np l)) = false := by
  intro n m I _ C hC hf hmin k a b hg u hu
  have hk := (List.getElem?_eq_some_iff.mp hg).1
  have hgate : gateAt C k = ⟨GateOp.or, [a,b]⟩ :=
    Option.some.inj ((Del.gateAt_some C k hk).symm.trans hg)
  have hlt := Del.readsBack_get (n+m) C hC.2.1 k _ hg u hu
  let D := del (n+m) k u C
  have hD : IsAO2 (n+m) D := del_AO _ _ _ _ hC hlt
  rw [eraseGate_eq_del C hC k u hk]
  change ∃ p l, I p l ∧ wv (n+m) D _ D.output = false
  by_contra! hall
  have hsize := hmin D hD (by
    intro x
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    constructor
    · intro h
      change wv (n+m) D x D.output = true at h
      rw [show D = del (n+m) k u C from rfl, del_eq_cofactor C hC k u hk hlt] at h
      have hold : wv (n+m) C x C.output = true := by
        rw [original_eq_cofactor C k hk]
        apply cofactor_mono C hC k x _ h
        intro hx
        rw [wv_or hC x hk (by rw [hgate]), Bool.or_eq_true]
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
        rcases hu with rfl | rfl
        · exact Or.inl (by simpa [op1, hgate] using hx)
        · exact Or.inr (by simpa [op2, hgate] using hx)
      rw [← circuitFun_eq, hf, decide_eq_true_eq] at hold
      exact hold
    · rintro ⟨p,l,hpl,hp,hl⟩
      let e : Fin (n+m) → Bool := fun z => decide (z = Fin.castAdd m p ∨ z = Fin.natAdd n l)
      have he : wv (n+m) D e D.output = true := by simpa [e] using hall p l hpl
      apply mono hD e x _ D.output he
      intro i hi
      rcases (of_decide_eq_true (show decide (_ ∨ _) = true from hi)) with rfl | rfl
      · exact hp
      · exact hl)
  have hlen := del_length (n+m) k u C hk
  change C.gates.length ≤ (del (n+m) k u C).gates.length at hsize
  omega

end LiftLean

end PEqualNP.Outside.L_meta_80480

theorem PEqualNP.Outside.L_meta_80480 : ∀ (Np Nl : ℕ) (I : Fin Np → Fin Nl → Prop) [DecidableRel I] (C : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.TopForm.IsAO2 (Np + Nl) C →
  (∀ z : Fin (Np + Nl) → Bool, PEqualNP.MetaComplexity.circuitFun (Np + Nl) C z =
    decide (∃ p : Fin Np, ∃ l : Fin Nl, I p l ∧ z (Fin.castAdd Nl p) = true ∧ z (Fin.natAdd Np l) = true)) →
  (∀ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.TopForm.IsAO2 (Np + Nl) D →
    (∀ z : Fin (Np + Nl) → Bool, PEqualNP.MetaComplexity.circuitFun (Np + Nl) D z =
    decide (∃ p : Fin Np, ∃ l : Fin Nl, I p l ∧ z (Fin.castAdd Nl p) = true ∧ z (Fin.natAdd Np l) = true)) → C.size ≤ D.size) →
  ∀ k a b : ℕ, C.gates[k]? = some ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [a, b]⟩ →
    ∀ u ∈ [a, b], ∃ (p : Fin Np) (l : Fin Nl), I p l ∧
      PEqualNP.MetaComplexity.circuitFun (Np + Nl) (PEqualNP.CircuitMoves.eraseGate (Np + Nl) C k u)
        (fun z : Fin (Np + Nl) => decide (z = Fin.castAdd Nl p ∨ z = Fin.natAdd Np l)) = false :=
  PEqualNP.Outside.L_meta_80480.LiftLean.unit80480
