import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80479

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
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm

variable {n : ℕ}

def rowR (n : ℕ) : Fin (n + n) → Bool := Fin.addCases (motive := fun _ => Bool) (fun _ => false) (fun _ => true)

def negRow (E : Finset (Fin n × Fin n)) (p : Fin n) : Fin (n + n) → Bool :=
  Fin.addCases (motive := fun _ => Bool) (fun q => decide (q = p)) (fun l => decide ((p, l) ∉ E))

def edgeRow (p l : Fin n) : Fin (n + n) → Bool :=
  Fin.addCases (motive := fun _ => Bool) (fun q => decide (q = p)) (fun l' => decide (l' = l))

def SliceCorrect (E : Finset (Fin n × Fin n)) (C : Circuit) : Prop :=
  (∀ p l, (p, l) ∈ E → wv (n + n) C (edgeRow p l) C.output = true) ∧
  wv (n + n) C (rowR n) C.output = false ∧
  ∀ p, wv (n + n) C (negRow E p) C.output = false

def AndOK (C : Circuit) : Prop :=
  ∀ k < C.gates.length, (gateAt C k).op = GateOp.and →
    wv (n + n) C (rowR n) (op1 C k) = true ∨ wv (n + n) C (rowR n) (op2 C k) = true

def Safe (E : Finset (Fin n × Fin n)) (C : Circuit) : Prop :=
  ∀ k < C.gates.length, (gateAt C k).op = GateOp.or → ∀ u, (u = op1 C k ∨ u = op2 C k) →
    wv (n + n) C (rowR n) u = false →
    (wv (n + n) C (rowR n) (op1 C k) = true ∨ wv (n + n) C (rowR n) (op2 C k) = true) →
    ∀ p, wv (n + n) C (negRow E p) u = false

def IsMixed (C : Circuit) (k : ℕ) : Prop :=
  (gateAt C k).op = GateOp.or ∧ wv (n + n) C (rowR n) (op1 C k) ≠ wv (n + n) C (rowR n) (op2 C k)

open Classical in
noncomputable def mixedCount (n : ℕ) (C : Circuit) : ℕ :=
  ((Finset.range C.gates.length).filter (fun k => @IsMixed n C k)).card

section Fold
open LiftLean.Del

theorem fold_take_getD (gs : List Gate) (w0 : List Bool) (j i : ℕ) (hi : i < w0.length + j)
    (hj : j ≤ gs.length) :
    (gs.foldl step w0).getD i false = ((gs.take j).foldl step w0).getD i false := by
  conv_lhs => rw [← List.take_append_drop j gs]
  rw [List.foldl_append, foldl_step_getD]
  rw [foldl_step_length, List.length_take]
  omega

theorem fold_set_same (gs : List Gate) (k : ℕ) (hk : k < gs.length) (g' : Gate) (w0 : List Bool)
    (h : g'.op.eval (g'.inputs.map fun i => ((gs.take k).foldl step w0).getD i false) =
      gs[k].op.eval (gs[k].inputs.map fun i => ((gs.take k).foldl step w0).getD i false)) :
    (gs.set k g').foldl step w0 = gs.foldl step w0 := by
  have hk' : k < (gs.set k g').length := by simpa using hk
  rw [foldl_split (gs.set k g') k g' (by simp [hk]) w0, foldl_split gs k gs[k] (by simp [hk]) w0]
  have ht : (gs.set k g').take k = gs.take k := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_take, List.getElem_set]
      rw [if_neg (by simp at h1; omega)]
  have hd : (gs.set k g').drop (k + 1) = gs.drop (k + 1) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_drop, List.getElem_set]
      rw [if_neg (by omega)]
  rw [ht, hd]
  congr 1
  simp only [step] at h ⊢
  rw [h]

end Fold

section Surgery
open LiftLean.Del

def preLift (m : ℕ) (C : Circuit) (k A U : ℕ) : Circuit :=
  ⟨C.gates.set k ⟨GateOp.or, [A, A]⟩ ++ [⟨GateOp.or, [C.output, U]⟩], m + C.gates.length⟩

def lifted (m : ℕ) (C : Circuit) (k A U : ℕ) : Circuit := del m k A (preLift m C k A U)

variable {m : ℕ} {C : Circuit} {k A U : ℕ}

theorem gateAt_of_get {D : Circuit} {j : ℕ} {g : Gate} (h : D.gates[j]? = some g) : gateAt D j = g := by
  unfold gateAt; rw [List.getD_eq_getElem?_getD, h]; rfl

theorem preLift_len : (preLift m C k A U).gates.length = C.gates.length + 1 := by simp [preLift]

theorem preLift_get_lt {j : ℕ} (hj : j < C.gates.length) (hjk : j ≠ k) :
    (preLift m C k A U).gates[j]? = C.gates[j]? := by
  simp only [preLift]
  rw [List.getElem?_append_left (by simpa using hj), List.getElem?_set]
  simp [Ne.symm hjk]

theorem preLift_get_k (hk : k < C.gates.length) :
    (preLift m C k A U).gates[k]? = some ⟨GateOp.or, [A, A]⟩ := by
  simp only [preLift]
  rw [List.getElem?_append_left (by simpa using hk), List.getElem?_set]
  simp [hk]

theorem preLift_get_last : (preLift m C k A U).gates[C.gates.length]? = some ⟨GateOp.or, [C.output, U]⟩ := by
  simp only [preLift]
  rw [List.getElem?_append_right (by simp)]
  simp

theorem preLift_AO (hC : IsAO2 m C) (hk : k < C.gates.length) (hA : A < m + k) (hU : U < m + k)
    (hout : C.output < m + C.gates.length) : IsAO2 m (preLift m C k A U) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    simp only [preLift, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · rcases List.mem_or_eq_of_mem_set hg with hg | rfl
      · exact hC.1 g hg
      · exact Or.inr rfl
    · exact Or.inr rfl
  · apply readsBack_of_get
    intro j g hg
    have hj : j < C.gates.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hg).1; simpa [preLift_len] using this
    rcases Nat.lt_or_ge j C.gates.length with hjl | hjl
    · by_cases hjk : j = k
      · subst hjk
        rw [preLift_get_k hk] at hg
        cases hg
        intro i hi; simp at hi; omega
      · rw [preLift_get_lt hjl hjk] at hg
        exact readsBack_get m C hC.2.1 j g hg
    · have hje : j = C.gates.length := by omega
      subst hje
      rw [preLift_get_last] at hg
      cases hg
      intro i hi; simp at hi; omega
  · intro g hg
    simp only [preLift, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · rcases List.mem_or_eq_of_mem_set hg with hg | rfl
      · exact hC.2.2 g hg
      · rfl
    · rfl

theorem preLift_take (hk : k < C.gates.length) : (preLift m C k A U).gates.take k = C.gates.take k := by
  apply List.ext_getElem
  · simp [preLift]; omega
  · intro i h1 h2
    simp only [List.getElem_take, preLift]
    rw [List.getElem_append_left (by simp at h2 ⊢; omega), List.getElem_set]
    rw [if_neg (by simp at h2; omega)]

theorem wv_preLift_low (hk : k < C.gates.length) (x : Fin m → Bool) {i : ℕ} (hi : i < m + k) :
    wv m (preLift m C k A U) x i = wv m C x i := by
  unfold wv
  rw [wires_eq', wires_eq']
  have h1 := fold_take_getD (preLift m C k A U).gates (List.ofFn x) k i (by simpa using hi)
    (by simp [preLift_len]; omega)
  have h2 := fold_take_getD C.gates (List.ofFn x) k i (by simpa using hi) (by omega)
  rw [h1, h2, preLift_take hk]

theorem wv_preLift_eq (hC : IsAO2 m C) (hk : k < C.gates.length) (hor : (gateAt C k).op = GateOp.or)
    (hAU : (A = op1 C k ∧ U = op2 C k) ∨ (A = op2 C k ∧ U = op1 C k))
    (x : Fin m → Bool) (hUx : wv m C x U = false) :
    ∀ i < m + C.gates.length, wv m (preLift m C k A U) x i = wv m C x i := by
  intro i hi
  have hA : A < m + k := by rcases hAU with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [op1_lt hC hk, op2_lt hC hk]
  have hU : U < m + k := by rcases hAU with ⟨_, rfl⟩ | ⟨_, rfl⟩; exacts [op2_lt hC hk, op1_lt hC hk]
  set P := (C.gates.take k).foldl step (List.ofFn x) with hP
  have hPv : ∀ j < m + k, P.getD j false = wv m C x j := by
    intro j hj
    unfold wv
    rw [wires_eq', fold_take_getD C.gates (List.ofFn x) k j (by simpa using hj) (by omega)]
  have hset : (C.gates.set k ⟨GateOp.or, [A, A]⟩).foldl step (List.ofFn x) =
      C.gates.foldl step (List.ofFn x) := by
    apply fold_set_same _ _ hk
    have hgk : C.gates[k] = gateAt C k := by
      unfold gateAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
    rw [hgk, inputs_eq hC hk, hor]
    simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id, Bool.or_false]
    rw [← hP]
    have h1 := op1_lt hC hk
    have h2 := op2_lt hC hk
    rcases hAU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hPv _ h1, hPv _ h2, hUx]; simp
    · rw [hPv _ h1, hPv _ h2, hUx]; simp
  unfold wv
  rw [wires_eq', wires_eq']
  simp only [preLift]
  rw [List.foldl_append, hset, List.foldl_cons, List.foldl_nil]
  exact getD_append_left _ _ _ (by rw [foldl_step_length]; simpa using hi)

theorem wv_preLift_last (hC1 : IsAO2 m (preLift m C k A U)) (x : Fin m → Bool) :
    wv m (preLift m C k A U) x (m + C.gates.length) =
      (wv m (preLift m C k A U) x C.output || wv m (preLift m C k A U) x U) := by
  have hl : C.gates.length < (preLift m C k A U).gates.length := by simp [preLift_len]
  have hg := gateAt_of_get (preLift_get_last (m := m) (C := C) (k := k) (A := A) (U := U))
  rw [wv_gate hC1 x hl]
  have h1 : op1 (preLift m C k A U) C.gates.length = C.output := by unfold op1; rw [hg]; rfl
  have h2 : op2 (preLift m C k A U) C.gates.length = U := by unfold op2; rw [hg]; rfl
  rw [h1, h2, hg]
  simp [GateOp.eval]

theorem lifted_len (hk : k < C.gates.length) : (lifted m C k A U).gates.length = C.gates.length := by
  have := del_length m k A (preLift m C k A U) (by simp [preLift_len]; omega)
  simp only [preLift_len] at this
  unfold lifted; omega

theorem lifted_output : (lifted m C k A U).output = sig (m + k) A (m + C.gates.length) := rfl

theorem wv_lifted (hC1 : IsAO2 m (preLift m C k A U)) (hk : k < C.gates.length) (hA : A < m + k)
    (x : Fin m → Bool) : ∀ i, wv m (lifted m C k A U) x (sig (m + k) A i) = wv m (preLift m C k A U) x i := by
  have hk1 : k < (preLift m C k A U).gates.length := by simp [preLift_len]; omega
  have hpre : ∀ g ∈ (preLift m C k A U).gates.take k, ∀ i ∈ g.inputs, i < m + k := by
    intro g hg i hi
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    rw [List.getElem_take] at hi
    have hjl : j < k := by simp at hj; omega
    have hj' : j < (preLift m C k A U).gates.length := by simp at hj; omega
    have := readsBack_get m _ hC1.2.1 j _ (List.getElem?_eq_getElem hj') i hi
    omega
  have hcopy : ((preLift m C k A U).wires (List.ofFn x)).getD (m + k) false =
      ((preLift m C k A U).wires (List.ofFn x)).getD A false := by
    have hg := gateAt_of_get (preLift_get_k (m := m) (C := C) (A := A) (U := U) hk)
    have := wv_gate hC1 x hk1
    have h1 : op1 (preLift m C k A U) k = A := by unfold op1; rw [hg]; rfl
    have h2 : op2 (preLift m C k A U) k = A := by unfold op2; rw [hg]; rfl
    rw [h1, h2, hg] at this
    simp only [GateOp.eval, List.any_cons, List.any_nil, id, Bool.or_false, Bool.or_self] at this
    exact this
  intro i
  exact del_wire m k A _ hk1 hA hpre (List.ofFn x) (by simp) hcopy i

theorem lifted_gate {j : ℕ} (hj : j < (lifted m C k A U).gates.length) :
    gateAt (lifted m C k A U) j =
      rd (m + k) A (gateAt (preLift m C k A U) (if j < k then j else j + 1)) := by
  obtain ⟨g0, hg0, he⟩ := del_get_inv m k A (preLift m C k A U) j _ (gateAt_some _ j hj)
  rw [gateAt_of_get hg0]
  exact he

end Surgery

theorem lift_step (E : Finset (Fin n × Fin n)) (C : Circuit) (hC : IsAO2 (n + n) C)
    (hout : C.output < n + n + C.gates.length) (hSC : SliceCorrect E C) (hA : @AndOK n C)
    (hS : Safe E C) (k : ℕ) (hk : k < C.gates.length) (hmix : @IsMixed n C k) :
    ∃ D : Circuit, IsAO2 (n + n) D ∧ D.gates.length = C.gates.length ∧
      D.output < n + n + D.gates.length ∧ SliceCorrect E D ∧ @AndOK n D ∧ Safe E D ∧
      mixedCount n D < mixedCount n C := by
  have hor : (gateAt C k).op = GateOp.or := hmix.1
  obtain ⟨A, U, hAU, hAR, hUR⟩ : ∃ A U, ((A = op1 C k ∧ U = op2 C k) ∨ (A = op2 C k ∧ U = op1 C k)) ∧
      wv (n + n) C (rowR n) A = true ∧ wv (n + n) C (rowR n) U = false := by
    have hne := hmix.2
    cases h1 : wv (n + n) C (rowR n) (op1 C k) <;> cases h2 : wv (n + n) C (rowR n) (op2 C k) <;>
      rw [h1, h2] at hne
    · exact absurd rfl hne
    · exact ⟨op2 C k, op1 C k, Or.inr ⟨rfl, rfl⟩, h2, h1⟩
    · exact ⟨op1 C k, op2 C k, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
    · exact absurd rfl hne
  have hAl : A < n + n + k := by rcases hAU with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [op1_lt hC hk, op2_lt hC hk]
  have hUl : U < n + n + k := by rcases hAU with ⟨_, rfl⟩ | ⟨_, rfl⟩; exacts [op2_lt hC hk, op1_lt hC hk]
  have hUop : U = op1 C k ∨ U = op2 C k := by rcases hAU with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  have hC1 : IsAO2 (n + n) (preLift (n + n) C k A U) := preLift_AO hC hk hAl hUl hout
  set D := lifted (n + n) C k A U with hDdef
  have hDlen : D.gates.length = C.gates.length := lifted_len hk
  have hDAO : IsAO2 (n + n) D := LiftLean.Del.del_AO _ _ _ _ hC1 hAl
  
  have sig_lo : ∀ i, i < n + n + k → LiftLean.Del.sig (n + n + k) A i = i := by
    intro i hi; simp [LiftLean.Del.sig, hi]
  have hlowD : ∀ x, wv (n + n) C x U = false → ∀ i < n + n + C.gates.length,
      wv (n + n) D x (LiftLean.Del.sig (n + n + k) A i) = wv (n + n) C x i := by
    intro x hx i hi
    rw [wv_lifted hC1 hk hAl x i, wv_preLift_eq hC hk hor hAU x hx i hi]
  have houtD : ∀ x, wv (n + n) D x D.output =
      (wv (n + n) (preLift (n + n) C k A U) x C.output || wv (n + n) C x U) := by
    intro x
    rw [lifted_output, wv_lifted hC1 hk hAl x, wv_preLift_last hC1 x, wv_preLift_low hk x hUl]
  have hDout0 : ∀ x, wv (n + n) C x U = false → wv (n + n) D x D.output = wv (n + n) C x C.output := by
    intro x hx
    rw [houtD, hx, wv_preLift_eq hC hk hor hAU x hx _ hout]; simp
  have hDout1 : ∀ x, wv (n + n) C x U = true → wv (n + n) D x D.output = true := by
    intro x hx; rw [houtD, hx]; simp
  have hUneg : ∀ p, wv (n + n) C (negRow E p) U = false :=
    hS k hk hor U hUop hUR (by rcases hAU with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [hAR])
  
  have hgate : ∀ j2 < D.gates.length,
      (∃ j < C.gates.length, j ≠ k ∧ j = (if j2 < k then j2 else j2 + 1) ∧
        gateAt D j2 = LiftLean.Del.rd (n + n + k) A (gateAt C j)) ∨
      ((if j2 < k then j2 else j2 + 1) = C.gates.length ∧
        gateAt D j2 = LiftLean.Del.rd (n + n + k) A ⟨GateOp.or, [C.output, U]⟩) := by
    intro j2 hj2
    have hg := lifted_gate (m := n + n) (C := C) (k := k) (A := A) (U := U) hj2
    rw [hDlen] at hj2
    by_cases hlt : (if j2 < k then j2 else j2 + 1) < C.gates.length
    · left
      have hne : (if j2 < k then j2 else j2 + 1) ≠ k := by split_ifs <;> omega
      refine ⟨_, hlt, hne, rfl, ?_⟩
      rw [hg, gateAt_of_get ((preLift_get_lt (m := n + n) (k := k) (A := A) (U := U) hlt hne).trans
        (LiftLean.Del.gateAt_some C _ hlt))]
    · right
      have he : (if j2 < k then j2 else j2 + 1) = C.gates.length := by split_ifs at hlt ⊢ <;> omega
      refine ⟨he, ?_⟩
      rw [hg, he, gateAt_of_get preLift_get_last]
  have rd_op1 : ∀ g : Gate, ∀ a b, g.inputs = [a, b] →
      (LiftLean.Del.rd (n + n + k) A g).inputs.getD 0 0 = LiftLean.Del.sig (n + n + k) A a := by
    intro g a b h; simp [LiftLean.Del.rd, h]
  have rd_op2 : ∀ g : Gate, ∀ a b, g.inputs = [a, b] →
      (LiftLean.Del.rd (n + n + k) A g).inputs.getD 1 0 = LiftLean.Del.sig (n + n + k) A b := by
    intro g a b h; simp [LiftLean.Del.rd, h]
  
  have hold : ∀ j2 j, j < C.gates.length → gateAt D j2 = LiftLean.Del.rd (n + n + k) A (gateAt C j) →
      (gateAt D j2).op = (gateAt C j).op ∧
      op1 D j2 = LiftLean.Del.sig (n + n + k) A (op1 C j) ∧ op2 D j2 = LiftLean.Del.sig (n + n + k) A (op2 C j) := by
    intro j2 j hj h
    refine ⟨by rw [h]; rfl, ?_, ?_⟩
    · unfold op1; rw [h]; exact rd_op1 _ _ _ (inputs_eq hC hj)
    · unfold op2; rw [h]; exact rd_op2 _ _ _ (inputs_eq hC hj)
  have hnew : ∀ j2, gateAt D j2 = LiftLean.Del.rd (n + n + k) A ⟨GateOp.or, [C.output, U]⟩ →
      (gateAt D j2).op = GateOp.or ∧ op1 D j2 = LiftLean.Del.sig (n + n + k) A C.output ∧ op2 D j2 = U := by
    intro j2 h
    refine ⟨by rw [h]; rfl, ?_, ?_⟩
    · unfold op1; rw [h]; exact rd_op1 _ _ _ rfl
    · unfold op2; rw [h]; rw [rd_op2 _ C.output U rfl]; exact sig_lo U hUl
  have hRout : wv (n + n) C (rowR n) C.output = false := hSC.2.1
  have hlowR := hlowD (rowR n) hUR
  have hlowN : ∀ p, ∀ i < n + n + C.gates.length,
      wv (n + n) D (negRow E p) (LiftLean.Del.sig (n + n + k) A i) = wv (n + n) C (negRow E p) i :=
    fun p => hlowD (negRow E p) (hUneg p)
  refine ⟨D, hDAO, hDlen, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · 
    rw [lifted_output, hDlen]
    simp only [LiftLean.Del.sig]
    split_ifs <;> omega
  · intro p l hpl
    by_cases hx : wv (n + n) C (edgeRow p l) U = true
    · exact hDout1 _ hx
    · rw [hDout0 _ (by simpa using hx)]; exact hSC.1 p l hpl
  · rw [hDout0 _ hUR]; exact hRout
  · intro p; rw [hDout0 _ (hUneg p)]; exact hSC.2.2 p
  · 
    intro j2 hj2 hand
    rcases hgate j2 hj2 with ⟨j, hj, _, _, hg⟩ | ⟨_, hg⟩
    · obtain ⟨hop, h1, h2⟩ := hold j2 j hj hg
      rw [hop] at hand
      rw [h1, h2, hlowR _ (by have := op1_lt hC hj; omega), hlowR _ (by have := op2_lt hC hj; omega)]
      exact hA j hj hand
    · rw [(hnew j2 hg).1] at hand; cases hand
  · 
    intro j2 hj2 hor2 u hu huR hone p
    rcases hgate j2 hj2 with ⟨j, hj, _, _, hg⟩ | ⟨_, hg⟩
    · obtain ⟨hop, h1, h2⟩ := hold j2 j hj hg
      rw [hop] at hor2
      have hl1 : op1 C j < n + n + C.gates.length := by have := op1_lt hC hj; omega
      have hl2 : op2 C j < n + n + C.gates.length := by have := op2_lt hC hj; omega
      rw [h1, h2, hlowR _ hl1, hlowR _ hl2] at hone
      rcases hu with rfl | rfl
      · rw [h1] at huR ⊢; rw [hlowR _ hl1] at huR; rw [hlowN p _ hl1]
        exact hS j hj hor2 _ (Or.inl rfl) huR hone p
      · rw [h2] at huR ⊢; rw [hlowR _ hl2] at huR; rw [hlowN p _ hl2]
        exact hS j hj hor2 _ (Or.inr rfl) huR hone p
    · obtain ⟨_, h1, h2⟩ := hnew j2 hg
      rw [h1, h2, hlowR _ hout] at hone
      have hUR' : wv (n + n) D (rowR n) U = false := by
        rw [← sig_lo U hUl, hlowR _ (by omega)]; exact hUR
      rw [hRout, hUR'] at hone
      simp at hone
  · 
    classical
    unfold mixedCount
    set SD := (Finset.range D.gates.length).filter (fun j2 => @IsMixed n D j2)
    set SC := (Finset.range C.gates.length).filter (fun j => @IsMixed n C j)
    have hkSC : k ∈ SC := by simp [SC, hk, hmix]
    have hmap : ∀ j2 ∈ SD, (if j2 < k then j2 else j2 + 1) ∈ SC.erase k := by
      intro j2 hj2
      simp only [SD, Finset.mem_filter, Finset.mem_range] at hj2
      obtain ⟨hj2l, hmD⟩ := hj2
      rcases hgate j2 hj2l with ⟨j, hj, hjk, hje, hg⟩ | ⟨_, hg⟩
      · rw [← hje]
        obtain ⟨hop, h1, h2⟩ := hold j2 j hj hg
        have hl1 : op1 C j < n + n + C.gates.length := by have := op1_lt hC hj; omega
        have hl2 : op2 C j < n + n + C.gates.length := by have := op2_lt hC hj; omega
        refine Finset.mem_erase.2 ⟨hjk, ?_⟩
        simp only [SC, Finset.mem_filter, Finset.mem_range]
        refine ⟨hj, ?_, ?_⟩
        · rw [← hop]; exact hmD.1
        · have := hmD.2; rw [h1, h2, hlowR _ hl1, hlowR _ hl2] at this; exact this
      · exfalso
        obtain ⟨_, h1, h2⟩ := hnew j2 hg
        have := hmD.2
        rw [h1, h2, hlowR _ hout, hRout] at this
        have hUR' : wv (n + n) D (rowR n) U = false := by
          rw [← sig_lo U hUl, hlowR _ (by omega)]; exact hUR
        rw [hUR'] at this
        exact this rfl
    have hinj : Set.InjOn (fun j2 => if j2 < k then j2 else j2 + 1) SD := by
      intro a _ b _ hab
      simp only at hab
      split_ifs at hab <;> omega
    have hle := Finset.card_le_card_of_injOn _ hmap hinj
    have hlt : (SC.erase k).card < SC.card := Finset.card_erase_lt_of_mem hkSC
    exact lt_of_le_of_lt hle hlt

theorem lift_all (E : Finset (Fin n × Fin n)) :
    ∀ (m : ℕ) (C : Circuit), mixedCount n C = m → IsAO2 (n + n) C →
      C.output < n + n + C.gates.length → SliceCorrect E C → @AndOK n C → Safe E C →
      ∃ D : Circuit, IsAO2 (n + n) D ∧ D.gates.length = C.gates.length ∧
        D.output < n + n + D.gates.length ∧ SliceCorrect E D ∧ @AndOK n D ∧
        ∀ k < D.gates.length, ¬ @IsMixed n D k := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro C hm hC hout hSC hA hS
    by_cases h : ∃ k < C.gates.length, @IsMixed n C k
    · obtain ⟨k, hk, hmix⟩ := h
      obtain ⟨D, hD, hlen, hDo, hDSC, hDA, hDS, hlt⟩ := lift_step E C hC hout hSC hA hS k hk hmix
      obtain ⟨F, hF, hFlen, hFo, hFSC, hFA, hFno⟩ :=
        ih (mixedCount n D) (by omega) D rfl hD hDo hDSC hDA hDS
      exact ⟨F, hF, by omega, hFo, hFSC, hFA, hFno⟩
    · push_neg at h
      exact ⟨C, hC, rfl, hout, hSC, hA, h⟩

end LiftLean

namespace LiftLean
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm

variable {n : ℕ} {C : Circuit}

def Pure (n : ℕ) (C : Circuit) : Prop := @AndOK n C ∧ ∀ k < C.gates.length, ¬ @IsMixed n C k

def AgreeLines (x y : Fin (n + n) → Bool) : Prop := ∀ l : Fin n, x (Fin.natAdd n l) = y (Fin.natAdd n l)

theorem rowR_castAdd (p : Fin n) : rowR n (Fin.castAdd n p) = false := by
  unfold rowR; exact Fin.addCases_left _
theorem rowR_natAdd (l : Fin n) : rowR n (Fin.natAdd n l) = true := by
  unfold rowR; exact Fin.addCases_right _

theorem input_true_line (w : ℕ) (hw : w < n + n) (h : rowR n ⟨w, hw⟩ = true) :
    ∃ l : Fin n, (⟨w, hw⟩ : Fin (n + n)) = Fin.natAdd n l := by
  by_cases hlt : w < n
  · exfalso
    have : (⟨w, hw⟩ : Fin (n + n)) = Fin.castAdd n ⟨w, hlt⟩ := rfl
    rw [this, rowR_castAdd] at h; exact absurd h (by simp)
  · exact ⟨⟨w - n, by omega⟩, by ext; simp; omega⟩

theorem pure_or (hP : Pure n C) {k : ℕ} (hk : k < C.gates.length) (ho : (gateAt C k).op = GateOp.or) :
    wv (n + n) C (rowR n) (op1 C k) = wv (n + n) C (rowR n) (op2 C k) := by
  by_contra h
  exact hP.2 k hk ⟨ho, h⟩

theorem pure_lines (hC : IsAO2 (n + n) C) (hP : Pure n C) (x y : Fin (n + n) → Bool) (hxy : AgreeLines x y) :
    ∀ w, wv (n + n) C (rowR n) w = true → wv (n + n) C x w = wv (n + n) C y w := by
  intro w
  by_cases hw : w < n + n + C.gates.length
  · revert hw; revert w
    refine fun w hw => wire_induction hC (fun w => wv (n + n) C (rowR n) w = true →
      wv (n + n) C x w = wv (n + n) C y w) ?_ ?_ w hw
    · intro w hw hR
      rw [wv_input _ _ _ w hw] at hR
      obtain ⟨l, hl⟩ := input_true_line w hw hR
      rw [wv_input _ _ _ w hw, wv_input _ _ _ w hw, hl]
      exact hxy l
    · intro k hk h1 h2 hR
      rcases op_cases hC hk with ho | ho
      · rw [wv_and hC _ hk ho, Bool.and_eq_true] at hR
        rw [wv_and hC _ hk ho, wv_and hC _ hk ho, h1 hR.1, h2 hR.2]
      · have heq := pure_or hP hk ho
        rw [wv_or hC _ hk ho, Bool.or_eq_true] at hR
        have hb : wv (n + n) C (rowR n) (op1 C k) = true ∧ wv (n + n) C (rowR n) (op2 C k) = true := by
          rcases hR with h | h <;> [exact ⟨h, heq ▸ h⟩; exact ⟨heq ▸ h, h⟩]
        rw [wv_or hC _ hk ho, wv_or hC _ hk ho, h1 hb.1, h2 hb.2]
  · intro _
    rw [wv_ge _ _ _ w (by omega), wv_ge _ _ _ w (by omega)]

theorem vanish_lines (hC : IsAO2 (n + n) C) (x : Fin (n + n) → Bool) (hx : ∀ p : Fin n, x (Fin.castAdd n p) = false)
    (w : ℕ) (hw : wv (n + n) C (rowR n) w = false) : wv (n + n) C x w = false := by
  by_contra h
  have h' : wv (n + n) C x w = true := by simpa using h
  have := mono hC x (rowR n) (fun a ha => by
    refine Fin.addCases (motive := fun a => x a = true → rowR n a = true) (fun p hp => ?_) (fun l _ => ?_) a ha
    · rw [hx p] at hp; exact absurd hp (by simp)
    · exact rowR_natAdd l) w h'
  rw [hw] at this; exact absurd this (by simp)

theorem pure_and_vanish (hC : IsAO2 (n + n) C) (hP : Pure n C) {k : ℕ} (hk : k < C.gates.length)
    (ho : (gateAt C k).op = GateOp.and) (hR : wv (n + n) C (rowR n) (n + n + k) = false) :
    (wv (n + n) C (rowR n) (op1 C k) = false ∧ wv (n + n) C (rowR n) (op2 C k) = true) ∨
    (wv (n + n) C (rowR n) (op1 C k) = true ∧ wv (n + n) C (rowR n) (op2 C k) = false) := by
  rw [wv_and hC _ hk ho] at hR
  rcases hP.1 k hk ho with h | h <;> simp_all

theorem pure_or_vanish (hC : IsAO2 (n + n) C) {k : ℕ} (hk : k < C.gates.length)
    (ho : (gateAt C k).op = GateOp.or) (hR : wv (n + n) C (rowR n) (n + n + k) = false) :
    wv (n + n) C (rowR n) (op1 C k) = false ∧ wv (n + n) C (rowR n) (op2 C k) = false := by
  rw [wv_or hC _ hk ho] at hR
  simpa using hR

end LiftLean

namespace LiftLean
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm

variable {n : ℕ} {C : Circuit}

def ptRow (p : Fin n) : Fin (n + n) → Bool :=
  Fin.addCases (motive := fun _ => Bool) (fun q => decide (q = p)) (fun _ => false)
def lnRow (l : Fin n) : Fin (n + n) → Bool :=
  Fin.addCases (motive := fun _ => Bool) (fun _ => false) (fun l' => decide (l' = l))

def RowLe (x y : Fin (n + n) → Bool) : Prop := ∀ a, x a = true → y a = true

theorem ptRow_le_neg (E : Finset (Fin n × Fin n)) (p : Fin n) : RowLe (ptRow p) (negRow E p) := by
  intro a; refine Fin.addCases (motive := fun a => ptRow p a = true → negRow E p a = true) ?_ ?_ a
  · intro q h; simp only [ptRow, negRow, Fin.addCases_left] at h ⊢; exact h
  · intro l h; rw [ptRow, Fin.addCases_right] at h; exact absurd h (by simp)
theorem ptRow_le_edge (p l : Fin n) : RowLe (ptRow p) (edgeRow p l) := by
  intro a; refine Fin.addCases (motive := fun a => ptRow p a = true → edgeRow p l a = true) ?_ ?_ a
  · intro q h; simp only [ptRow, edgeRow, Fin.addCases_left] at h ⊢; exact h
  · intro l' h; rw [ptRow, Fin.addCases_right] at h; exact absurd h (by simp)
theorem lnRow_le_edge (p l : Fin n) : RowLe (lnRow l) (edgeRow p l) := by
  intro a; refine Fin.addCases (motive := fun a => lnRow l a = true → edgeRow p l a = true) ?_ ?_ a
  · intro q h; rw [lnRow, Fin.addCases_left] at h; exact absurd h (by simp)
  · intro l' h; simp only [lnRow, edgeRow, Fin.addCases_right] at h ⊢; exact h
theorem edge_le_neg (E : Finset (Fin n × Fin n)) (p l : Fin n) (hpl : (p, l) ∉ E) :
    RowLe (edgeRow p l) (negRow E p) := by
  intro a; refine Fin.addCases (motive := fun a => edgeRow p l a = true → negRow E p a = true) ?_ ?_ a
  · intro q h; simp only [edgeRow, negRow, Fin.addCases_left] at h ⊢; exact h
  · intro l' h; simp only [edgeRow, negRow, Fin.addCases_right, decide_eq_true_eq] at h ⊢; subst h; exact hpl
theorem edge_agree_ln (p l : Fin n) : AgreeLines (edgeRow p l) (lnRow l) := by
  intro l'; simp only [edgeRow, lnRow, Fin.addCases_right]
theorem lnRow_points (l : Fin n) : ∀ q : Fin n, lnRow l (Fin.castAdd n q) = false := by
  intro q; simp only [lnRow, Fin.addCases_left]

def force (C : Circuit) (j : ℕ) : Circuit := ⟨C.gates.set j ⟨GateOp.and, []⟩, C.output⟩

theorem force_len : (force C j).gates.length = C.gates.length := by simp [force]

theorem force_gateAt (k : ℕ) : gateAt (force C j) k = if k = j ∧ k < C.gates.length
    then ⟨GateOp.and, []⟩ else gateAt C k := by
  unfold gateAt force
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h1 : j = k
  · subst h1
    by_cases h2 : j < C.gates.length
    · simp [h2]
    · simp [h2]
  · simp [h1, Ne.symm h1]

theorem wvF_forced (hC : IsAO2 (n + n) C) (x : Fin (n + n) → Bool) (hj : j < C.gates.length) :
    wv (n + n) (force C j) x (n + n + j) = true := by
  have h := foldl_char (force C j).gates (List.ofFn x) j (by simpa [force_len] using hj)
  simp only [List.length_ofFn] at h
  unfold wv; rw [wires_eq, h]
  have : (force C j).gates.getD j ⟨GateOp.or, []⟩ = ⟨GateOp.and, []⟩ := by
    have := force_gateAt (C := C) (j := j) j; simp [hj] at this; exact this
  rw [this]; simp [GateOp.eval]

theorem wvF_gate (hC : IsAO2 (n + n) C) (x : Fin (n + n) → Bool) {k : ℕ} (hk : k < C.gates.length)
    (hkj : k ≠ j) : wv (n + n) (force C j) x (n + n + k) =
      (gateAt C k).op.eval [wv (n + n) (force C j) x (op1 C k), wv (n + n) (force C j) x (op2 C k)] := by
  have h := foldl_char (force C j).gates (List.ofFn x) k (by simpa [force_len] using hk)
  simp only [List.length_ofFn] at h
  unfold wv; rw [wires_eq, h]
  have hg : (force C j).gates.getD k ⟨GateOp.or, []⟩ = gateAt C k := by
    have := force_gateAt (C := C) (j := j) k; simp [hkj] at this; exact this
  rw [hg, inputs_eq hC hk]
  simp only [List.map_cons, List.map_nil, if_pos (op1_lt hC hk), if_pos (op2_lt hC hk)]

theorem wvF_input (x : Fin (n + n) → Bool) (w : ℕ) (hw : w < n + n) :
    wv (n + n) (force C j) x w = wv (n + n) C x w := by
  rw [wv_input _ _ _ w hw, wv_input _ _ _ w hw]

theorem wvF_ge (x : Fin (n + n) → Bool) (w : ℕ) (hw : n + n + C.gates.length ≤ w) :
    wv (n + n) (force C j) x w = false := wv_ge _ _ _ w (by rw [force_len]; exact hw)

theorem forced_T (hC : IsAO2 (n + n) C) (hP : Pure n C) (hjR : wv (n + n) C (rowR n) (n + n + j) = false)
    (x : Fin (n + n) → Bool) : ∀ w, wv (n + n) C (rowR n) w = true →
      wv (n + n) (force C j) x w = wv (n + n) C x w := by
  intro w
  by_cases hw : w < n + n + C.gates.length
  · revert hw; revert w
    refine fun w hw => wire_induction hC (fun w => wv (n + n) C (rowR n) w = true →
      wv (n + n) (force C j) x w = wv (n + n) C x w) (fun w hw _ => wvF_input x w hw) ?_ w hw
    intro k hk h1 h2 hR
    have hkj : k ≠ j := by rintro rfl; rw [hjR] at hR; exact absurd hR (by simp)
    rw [wvF_gate hC x hk hkj, wv_gate hC x hk]
    rcases op_cases hC hk with ho | ho
    · rw [wv_and hC _ hk ho, Bool.and_eq_true] at hR
      rw [h1 hR.1, h2 hR.2]
    · have heq := pure_or hP hk ho
      rw [wv_or hC _ hk ho, Bool.or_eq_true] at hR
      have hb : wv (n + n) C (rowR n) (op1 C k) = true ∧ wv (n + n) C (rowR n) (op2 C k) = true := by
        rcases hR with h | h <;> [exact ⟨h, heq ▸ h⟩; exact ⟨heq ▸ h, h⟩]
      rw [h1 hb.1, h2 hb.2]
  · intro _; rw [wvF_ge x w (by omega), wv_ge _ _ _ w (by omega)]

theorem forced_le (hC : IsAO2 (n + n) C) (hj : j < C.gates.length) (y x : Fin (n + n) → Bool)
    (hyx : RowLe y x) (hjx : wv (n + n) C x (n + n + j) = true) :
    ∀ w, wv (n + n) (force C j) y w = true → wv (n + n) C x w = true := by
  intro w
  by_cases hw : w < n + n + C.gates.length
  · revert hw; revert w
    refine fun w hw => wire_induction hC (fun w => wv (n + n) (force C j) y w = true →
      wv (n + n) C x w = true) ?_ ?_ w hw
    · intro w hw h
      rw [wvF_input y w hw, wv_input _ _ _ w hw] at h
      rw [wv_input _ _ _ w hw]; exact hyx _ h
    · intro k hk h1 h2 h
      by_cases hkj : k = j
      · subst hkj; exact hjx
      · rw [wvF_gate hC y hk hkj] at h
        rw [wv_gate hC x hk]
        rcases op_cases hC hk with ho | ho
        · rw [ho] at h ⊢; simp [GateOp.eval] at h ⊢; exact ⟨h1 h.1, h2 h.2⟩
        · rw [ho] at h ⊢; simp [GateOp.eval] at h ⊢; exact h.imp h1 h2
  · intro h; rw [wvF_ge y w (by omega)] at h; exact absurd h (by simp)

def IsFilter (n : ℕ) (C : Circuit) (j u A : ℕ) : Prop :=
  j < C.gates.length ∧ (gateAt C j).op = GateOp.and ∧
  ((u = op1 C j ∧ A = op2 C j) ∨ (u = op2 C j ∧ A = op1 C j)) ∧
  wv (n + n) C (rowR n) u = false ∧ wv (n + n) C (rowR n) A = true

theorem decomp (hC : IsAO2 (n + n) C) (hP : Pure n C) (p l : Fin n) :
    ∀ w, wv (n + n) C (rowR n) w = false → wv (n + n) C (edgeRow p l) w = true →
      wv (n + n) C (ptRow p) w = true ∨
      ∃ j u A, IsFilter n C j u A ∧ wv (n + n) C (ptRow p) u = true ∧ wv (n + n) C (lnRow l) A = true ∧
        wv (n + n) (force C j) (lnRow l) w = true := by
  intro w
  by_cases hw : w < n + n + C.gates.length
  · revert hw; revert w
    refine fun w hw => wire_induction hC (fun w => wv (n + n) C (rowR n) w = false →
      wv (n + n) C (edgeRow p l) w = true → wv (n + n) C (ptRow p) w = true ∨
      ∃ j u A, IsFilter n C j u A ∧ wv (n + n) C (ptRow p) u = true ∧ wv (n + n) C (lnRow l) A = true ∧
        wv (n + n) (force C j) (lnRow l) w = true) ?_ ?_ w hw
    · intro w hw hR hx
      left
      rw [wv_input _ _ _ w hw] at hR hx ⊢
      refine Fin.addCases (motive := fun a => rowR n a = false → edgeRow p l a = true → ptRow p a = true)
        (fun q _ h => ?_) (fun l' h _ => ?_) ⟨w, hw⟩ hR hx
      · simp only [edgeRow, ptRow, Fin.addCases_left] at h ⊢; exact h
      · rw [rowR_natAdd] at h; exact absurd h (by simp)
    · intro k hk h1 h2 hR hx
      rcases op_cases hC hk with ho | ho
      · 
        have hv := pure_and_vanish hC hP hk ho hR
        rw [wv_and hC _ hk ho, Bool.and_eq_true] at hx
        obtain ⟨u, A, huA, huR, hAR, hux, hAx, ihu⟩ : ∃ u A, ((u = op1 C k ∧ A = op2 C k) ∨ (u = op2 C k ∧ A = op1 C k)) ∧
            wv (n + n) C (rowR n) u = false ∧ wv (n + n) C (rowR n) A = true ∧
            wv (n + n) C (edgeRow p l) u = true ∧ wv (n + n) C (edgeRow p l) A = true ∧
            (wv (n + n) C (ptRow p) u = true ∨ ∃ j u' A', IsFilter n C j u' A' ∧ wv (n + n) C (ptRow p) u' = true ∧
              wv (n + n) C (lnRow l) A' = true ∧ wv (n + n) (force C j) (lnRow l) u = true) := by
          rcases hv with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, ha, hb, hx.1, hx.2, h1 ha hx.1⟩
          · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, hb, ha, hx.2, hx.1, h2 hb hx.2⟩
        have hAl : wv (n + n) C (lnRow l) A = true := by
          rw [← pure_lines hC hP _ _ (edge_agree_ln p l) A hAR]; exact hAx
        have hfil : IsFilter n C k u A := ⟨hk, ho, huA, huR, hAR⟩
        rcases ihu with hpu | ⟨j, u', A', hf, hpu', hA', hF⟩
        · right; exact ⟨k, u, A, hfil, hpu, hAl, wvF_forced hC _ hk⟩
        · right
          refine ⟨j, u', A', hf, hpu', hA', ?_⟩
          by_cases hkj : k = j
          · subst hkj; exact wvF_forced hC _ hk
          · have hjR : wv (n + n) C (rowR n) (n + n + j) = false := by
              obtain ⟨hj, hjo, hj3, hj4, _⟩ := hf
              rw [wv_and hC _ hj hjo]
              rcases hj3 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [hj4]
            have hAF := forced_T hC hP hjR (lnRow l) A hAR
            rw [wvF_gate hC _ hk hkj, ho]
            simp only [GateOp.eval, List.all_cons, List.all_nil, id, Bool.and_true, Bool.and_eq_true]
            rcases huA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hF, by rw [hAF]; exact hAl⟩
            · exact ⟨by rw [hAF]; exact hAl, hF⟩
      · 
        have hv := pure_or_vanish hC hk ho hR
        rw [wv_or hC _ hk ho, Bool.or_eq_true] at hx
        have key : ∀ b, (b = op1 C k ∨ b = op2 C k) → wv (n + n) C (rowR n) b = false →
            (wv (n + n) C (ptRow p) b = true ∨ ∃ j u A, IsFilter n C j u A ∧ wv (n + n) C (ptRow p) u = true ∧
              wv (n + n) C (lnRow l) A = true ∧ wv (n + n) (force C j) (lnRow l) b = true) →
            (wv (n + n) C (ptRow p) (n + n + k) = true ∨ ∃ j u A, IsFilter n C j u A ∧
              wv (n + n) C (ptRow p) u = true ∧ wv (n + n) C (lnRow l) A = true ∧
              wv (n + n) (force C j) (lnRow l) (n + n + k) = true) := by
          intro b hb _ hcase
          rcases hcase with hpb | ⟨j, u, A, hf, hpu, hA, hF⟩
          · left; rw [wv_or hC _ hk ho, Bool.or_eq_true]; rcases hb with rfl | rfl <;> simp [hpb]
          · right
            refine ⟨j, u, A, hf, hpu, hA, ?_⟩
            by_cases hkj : k = j
            · subst hkj; exact wvF_forced hC _ hk
            · rw [wvF_gate hC _ hk hkj, ho]
              simp only [GateOp.eval, List.any_cons, List.any_nil, id, Bool.or_false, Bool.or_eq_true]
              rcases hb with rfl | rfl <;> simp [hF]
        rcases hx with hx | hx
        · exact key _ (Or.inl rfl) hv.1 (h1 hv.1 hx)
        · exact key _ (Or.inr rfl) hv.2 (h2 hv.2 hx)
  · intro _ hx; rw [wv_ge _ _ _ w (by omega)] at hx; exact absurd hx (by simp)

theorem filter_val (hC : IsAO2 (n + n) C) {j u A : ℕ} (hf : IsFilter n C j u A) (x : Fin (n + n) → Bool) :
    wv (n + n) C x (n + n + j) = (wv (n + n) C x u && wv (n + n) C x A) := by
  obtain ⟨hj, ho, huA, _, _⟩ := hf
  rw [wv_and hC x hj ho]
  rcases huA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Bool.and_comm _ _

theorem decomp_conv (hC : IsAO2 (n + n) C) (hP : Pure n C) {j u A : ℕ} (hf : IsFilter n C j u A) (p l : Fin n)
    (hu : wv (n + n) C (ptRow p) u = true) (hA : wv (n + n) C (lnRow l) A = true)
    (hF : wv (n + n) (force C j) (lnRow l) C.output = true) :
    wv (n + n) C (edgeRow p l) C.output = true := by
  have hjx : wv (n + n) C (edgeRow p l) (n + n + j) = true := by
    rw [filter_val hC hf, Bool.and_eq_true]
    refine ⟨mono hC _ _ (ptRow_le_edge p l) u hu, ?_⟩
    rw [pure_lines hC hP _ _ (edge_agree_ln p l) A hf.2.2.2.2]; exact hA
  exact forced_le hC hf.1 _ _ (lnRow_le_edge p l) hjx _ hF

open Classical in

theorem filters_ge (E : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n))
    (hc4 : ∀ a b c d : Fin n, a ≠ b → c ≠ d → ¬((a, c) ∈ E ∧ (a, d) ∈ E ∧ (b, c) ∈ E ∧ (b, d) ∈ E))
    (hπ : ∀ p, (p, π p) ∈ E) (hC : IsAO2 (n + n) C) (hP : Pure n C) (hSC : SliceCorrect E C) :
    n ≤ ((Finset.range C.gates.length).filter
      (fun j => (gateAt C j).op = GateOp.and ∧ wv (n + n) C (rowR n) (n + n + j) = false)).card := by
  classical
  have hoR : wv (n + n) C (rowR n) C.output = false := hSC.2.1
  have hpt : ∀ p, wv (n + n) C (ptRow p) C.output = false := by
    intro p
    by_contra h
    have := mono hC _ _ (ptRow_le_neg E p) _ (by simpa using h)
    rw [hSC.2.2 p] at this; exact absurd this (by simp)
  have hedge_in : ∀ p l, wv (n + n) C (edgeRow p l) C.output = true → (p, l) ∈ E := by
    intro p l h
    by_contra hpl
    have := mono hC _ _ (edge_le_neg E p l hpl) _ h
    rw [hSC.2.2 p] at this; exact absurd this (by simp)
  have hex : ∀ p : Fin n, ∃ j u A, IsFilter n C j u A ∧ wv (n + n) C (ptRow p) u = true ∧
      wv (n + n) C (lnRow (π p)) A = true ∧ wv (n + n) (force C j) (lnRow (π p)) C.output = true := by
    intro p
    rcases decomp hC hP p (π p) C.output hoR (hSC.1 p (π p) (hπ p)) with h | h
    · rw [hpt p] at h; exact absurd h (by simp)
    · exact h
  choose J U A hJ using hex
  
  have huniq : ∀ p q, J p = J q → U p = U q ∧ A p = A q := by
    intro p q hpq
    obtain ⟨_, _, h1, h2, h3⟩ := (hJ p).1
    obtain ⟨_, _, h1', h2', h3'⟩ := (hJ q).1
    rw [← hpq] at h1'
    rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases h1' with ⟨e1', e2'⟩ | ⟨e1', e2'⟩
    · exact ⟨e1.trans e1'.symm, e2.trans e2'.symm⟩
    · exfalso; rw [e1, ← e2'] at h2; rw [h2] at h3'; exact absurd h3' (by simp)
    · exfalso; rw [e1, ← e2'] at h2; rw [h2] at h3'; exact absurd h3' (by simp)
    · exact ⟨e1.trans e1'.symm, e2.trans e2'.symm⟩
  have hinj : Set.InjOn J (Finset.univ : Finset (Fin n)) := by
    intro p _ q _ hpq
    by_contra hne
    obtain ⟨hU, hA⟩ := huniq p q hpq
    have hf := (hJ p).1
    
    have e1 : (p, π q) ∈ E := by
      apply hedge_in
      have hfq := (hJ q)
      rw [← hpq] at hfq
      exact decomp_conv hC hP hf p (π q) (hJ p).2.1 (by rw [hA]; exact hfq.2.2.1) hfq.2.2.2
    have e2 : (q, π p) ∈ E := by
      apply hedge_in
      have hfq := (hJ q).1
      rw [← hpq] at hfq
      exact decomp_conv hC hP (j := J p) (u := U q) (A := A q) hfq q (π p) (hJ q).2.1
        (by rw [← hA]; exact (hJ p).2.2.1) (hJ p).2.2.2
    exact hc4 p q (π p) (π q) hne (fun h => hne (π.injective h)) ⟨hπ p, e1, e2, hπ q⟩
  have hmaps : ∀ p ∈ (Finset.univ : Finset (Fin n)), J p ∈ (Finset.range C.gates.length).filter
      (fun j => (gateAt C j).op = GateOp.and ∧ wv (n + n) C (rowR n) (n + n + j) = false) := by
    intro p _
    obtain ⟨hj, ho, _, h4, _⟩ := (hJ p).1
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨hj, ho, ?_⟩
    rw [filter_val hC (hJ p).1, h4]; rfl
  have := Finset.card_le_card_of_injOn J hmaps hinj
  simpa using this

end LiftLean

namespace LiftLean

theorem frontier_claim {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (rank : ι → ℕ) (σ : ι → Finset α) (K : ι → Finset ι) (leaf : ι → Bool) (T : Finset ι)
    (hleaf : ∀ x ∈ T, leaf x = true → (σ x).card ≤ 1)
    (hdec : ∀ x ∈ T, leaf x = false → ∀ y ∈ K x, rank y < rank x)
    (hcl : ∀ x ∈ T, leaf x = false → K x ⊆ T)
    (hcov : ∀ x ∈ T, leaf x = false → σ x ⊆ (K x).biUnion σ) :
    ∀ k : ℕ, ∀ F : Finset ι, F ⊆ T → (∀ x ∈ F, leaf x = false → rank x < k) →
      (F.biUnion σ).card ≤ F.card +
        ∑ x ∈ T.filter (fun x => leaf x = false ∧ rank x < k), ((K x).card - 1) := by
  intro k
  induction k with
  | zero =>
    intro F hFT hF
    have h1 : (F.biUnion σ).card ≤ ∑ x ∈ F, (σ x).card := Finset.card_biUnion_le
    have h2 : ∑ x ∈ F, (σ x).card ≤ ∑ x ∈ F, 1 := by
      apply Finset.sum_le_sum
      intro x hx
      cases hlx : leaf x with
      | true => exact hleaf x (hFT hx) hlx
      | false => exact absurd (hF x hx hlx) (Nat.not_lt_zero _)
    have h3 : ∑ x ∈ F, (1 : ℕ) = F.card := by simp
    omega
  | succ k ih =>
    intro F hFT hF
    let L := F.filter (fun x => leaf x = false ∧ rank x = k)
    let F' := (F \ L) ∪ L.biUnion K
    have hLF : L ⊆ F := Finset.filter_subset _ _
    have hF'T : F' ⊆ T := by
      intro y hy
      rcases Finset.mem_union.1 hy with hy | hy
      · exact hFT (Finset.sdiff_subset hy)
      · obtain ⟨x, hx, hyx⟩ := Finset.mem_biUnion.1 hy
        have hx' := Finset.mem_filter.1 hx
        exact hcl x (hFT hx'.1) hx'.2.1 hyx
    have hF'r : ∀ y ∈ F', leaf y = false → rank y < k := by
      intro y hy hly
      rcases Finset.mem_union.1 hy with hy | hy
      · obtain ⟨hyF, hyL⟩ := Finset.mem_sdiff.1 hy
        have h1 := hF y hyF hly
        have h2 : rank y ≠ k := fun h => hyL (Finset.mem_filter.2 ⟨hyF, hly, h⟩)
        omega
      · obtain ⟨x, hx, hyx⟩ := Finset.mem_biUnion.1 hy
        have hx' := Finset.mem_filter.1 hx
        have := hdec x (hFT hx'.1) hx'.2.1 y hyx
        omega
    have hsub : F.biUnion σ ⊆ F'.biUnion σ := by
      intro a ha
      obtain ⟨x, hx, hax⟩ := Finset.mem_biUnion.1 ha
      by_cases hxL : x ∈ L
      · have hx' := Finset.mem_filter.1 hxL
        obtain ⟨y, hy, hay⟩ := Finset.mem_biUnion.1 (hcov x (hFT hx) hx'.2.1 hax)
        exact Finset.mem_biUnion.2
          ⟨y, Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, hxL, hy⟩), hay⟩
      · exact Finset.mem_biUnion.2
          ⟨x, Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, hxL⟩), hax⟩
    have hcard1 : F'.card ≤ (F \ L).card + (L.biUnion K).card := Finset.card_union_le _ _
    have hcard2 : (L.biUnion K).card ≤ ∑ x ∈ L, (K x).card := Finset.card_biUnion_le
    have hcard3 : ∑ x ∈ L, (K x).card ≤ ∑ x ∈ L, (1 + ((K x).card - 1)) :=
      Finset.sum_le_sum (fun x _ => by omega)
    have hcard4 : ∑ x ∈ L, (1 + ((K x).card - 1)) = L.card + ∑ x ∈ L, ((K x).card - 1) := by
      rw [Finset.sum_add_distrib]; simp
    have hcard5 : (F \ L).card + L.card = F.card := Finset.card_sdiff_add_card_eq_card hLF
    have hsumL : ∑ x ∈ L, ((K x).card - 1) ≤
        ∑ x ∈ T.filter (fun x => leaf x = false ∧ rank x = k), ((K x).card - 1) := by
      apply Finset.sum_le_sum_of_subset
      intro x hx
      have hx' := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨hFT hx'.1, hx'.2⟩
    have hsplit : ∑ x ∈ T.filter (fun x => leaf x = false ∧ rank x < k), ((K x).card - 1) +
        ∑ x ∈ T.filter (fun x => leaf x = false ∧ rank x = k), ((K x).card - 1) ≤
        ∑ x ∈ T.filter (fun x => leaf x = false ∧ rank x < k + 1), ((K x).card - 1) := by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro x _
      by_cases hl : leaf x = false
      · by_cases hk : rank x < k
        · have hk' : rank x ≠ k := by omega
          have hk'' : rank x < k + 1 := by omega
          simp [hl, hk, hk', hk'']
        · by_cases hk' : rank x = k
          · have hk'' : rank x < k + 1 := by omega
            simp [hl, hk']
          · have hk'' : ¬ rank x < k + 1 := by omega
            simp [hl, hk, hk', hk'']
      · simp [hl]
    have hih := ih F' hF'T hF'r
    have hmono := Finset.card_le_card hsub
    omega

theorem frontier_bound {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (rank : ι → ℕ) (σ : ι → Finset α) (K : ι → Finset ι) (leaf : ι → Bool) (T : Finset ι)
    (hleaf : ∀ x ∈ T, leaf x = true → (σ x).card ≤ 1)
    (hdec : ∀ x ∈ T, leaf x = false → ∀ y ∈ K x, rank y < rank x)
    (hcl : ∀ x ∈ T, leaf x = false → K x ⊆ T)
    (hcov : ∀ x ∈ T, leaf x = false → σ x ⊆ (K x).biUnion σ)
    (r : ι) (hr : r ∈ T) :
    (σ r).card ≤ 1 + ∑ x ∈ T.filter (fun x => leaf x = false), ((K x).card - 1) := by
  have h := frontier_claim rank σ K leaf T hleaf hdec hcl hcov (rank r + 1) {r}
    (Finset.singleton_subset_iff.2 hr)
    (fun x hx _ => by rw [Finset.mem_singleton.1 hx]; omega)
  rw [Finset.singleton_biUnion, Finset.card_singleton] at h
  have hle : ∑ x ∈ T.filter (fun x => leaf x = false ∧ rank x < rank r + 1), ((K x).card - 1) ≤
      ∑ x ∈ T.filter (fun x => leaf x = false), ((K x).card - 1) := by
    apply Finset.sum_le_sum_of_subset
    intro x hx
    have hx' := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨hx'.1, hx'.2.1⟩
  omega

end LiftLean

namespace LiftLean
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm

variable {n : ℕ} {C : Circuit}

inductive Live (N : ℕ) (C : Circuit) : ℕ → Prop
  | out : Live N C C.output
  | op1 {k : ℕ} : k < C.gates.length → Live N C (N + k) → Live N C (op1 C k)
  | op2 {k : ℕ} : k < C.gates.length → Live N C (N + k) → Live N C (op2 C k)

inductive Suf (n : ℕ) (C : Circuit) (y : Fin (n + n) → Bool) : ℕ → Prop
  | out : Suf n C y C.output
  | viaOr {k u : ℕ} : k < C.gates.length → (op1 C k = u ∨ op2 C k = u) → (gateAt C k).op = GateOp.or →
      Suf n C y (n + n + k) → Suf n C y u
  | viaAnd {k u v : ℕ} : k < C.gates.length → ((op1 C k = u ∧ op2 C k = v) ∨ (op2 C k = u ∧ op1 C k = v)) →
      (gateAt C k).op = GateOp.and → wv (n + n) C y v = true → Suf n C y (n + n + k) → Suf n C y u

theorem live_le_out (hC : IsAO2 N C) {w : ℕ} (h : Live N C w) : w ≤ C.output := by
  induction h with
  | out => exact le_refl _
  | op1 hk _ ih => have := op1_lt hC hk; omega
  | op2 hk _ ih => have := op2_lt hC hk; omega

theorem suf_live {y : Fin (n + n) → Bool} {w : ℕ} (h : Suf n C y w) : Live (n + n) C w := by
  induction h with
  | out => exact Live.out
  | viaOr hk hu _ _ ih => rcases hu with rfl | rfl; exacts [Live.op1 hk ih, Live.op2 hk ih]
  | viaAnd hk hu _ _ _ ih => rcases hu with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [Live.op1 hk ih, Live.op2 hk ih]

theorem suf_mono (hC : IsAO2 (n + n) C) {y y' : Fin (n + n) → Bool} (hyy : RowLe y y') {w : ℕ}
    (h : Suf n C y w) : Suf n C y' w := by
  induction h with
  | out => exact Suf.out
  | viaOr hk hu ho _ ih => exact Suf.viaOr hk hu ho ih
  | viaAnd hk hu ho hv _ ih => exact Suf.viaAnd hk hu ho (mono hC _ _ hyy _ hv) ih

theorem reader_vanish (hC : IsAO2 (n + n) C) (hP : Pure n C) {k u : ℕ} (hk : k < C.gates.length)
    (hu : op1 C k = u ∨ op2 C k = u) (huR : wv (n + n) C (rowR n) u = false) :
    wv (n + n) C (rowR n) (n + n + k) = false := by
  rcases op_cases hC hk with ho | ho
  · rw [wv_and hC _ hk ho]; rcases hu with rfl | rfl <;> simp [huR]
  · have heq := pure_or hP hk ho
    rw [wv_or hC _ hk ho]; rcases hu with rfl | rfl
    · rw [← heq, huR]; rfl
    · rw [heq, huR]; rfl

theorem and_other_true (hP : Pure n C) {k u v : ℕ} (hk : k < C.gates.length)
    (huv : (op1 C k = u ∧ op2 C k = v) ∨ (op2 C k = u ∧ op1 C k = v)) (ho : (gateAt C k).op = GateOp.and)
    (huR : wv (n + n) C (rowR n) u = false) : wv (n + n) C (rowR n) v = true := by
  rcases hP.1 k hk ho with h | h <;> rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

theorem suf_sound (hC : IsAO2 (n + n) C) (hP : Pure n C) (x y : Fin (n + n) → Bool) (hxy : AgreeLines x y)
    {u : ℕ} (h : Suf n C y u) : wv (n + n) C (rowR n) u = false → wv (n + n) C x u = true →
      wv (n + n) C x C.output = true := by
  induction h with
  | out => intro _ hx; exact hx
  | viaOr hk hu ho _ ih =>
    intro huR hx
    apply ih (reader_vanish hC hP hk hu huR)
    rw [wv_or hC _ hk ho]; rcases hu with rfl | rfl <;> simp [hx]
  | @viaAnd k u v hk huv ho hv _ ih =>
    intro huR hx
    have hu : op1 C k = u ∨ op2 C k = u := by rcases huv with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    apply ih (reader_vanish hC hP hk hu huR)
    have hvR := and_other_true hP hk huv ho huR
    have hvx : wv (n + n) C x v = true := by rw [pure_lines hC hP x y hxy v hvR]; exact hv
    rw [wv_and hC _ hk ho]; rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hx, hvx]

theorem suf_complete (hC : IsAO2 (n + n) C) (hP : Pure n C) (p : Fin n) (x y : Fin (n + n) → Bool)
    (hxy : AgreeLines x y) (hxp : ∀ q : Fin n, x (Fin.castAdd n q) = true → q = p) :
    ∀ v, wv (n + n) C (rowR n) v = false → wv (n + n) C x v = true → Suf n C y v → Suf n C y p.val := by
  intro v
  by_cases hv : v < n + n + C.gates.length
  · revert hv; revert v
    refine fun v hv => wire_induction hC (fun v => wv (n + n) C (rowR n) v = false →
      wv (n + n) C x v = true → Suf n C y v → Suf n C y p.val) ?_ ?_ v hv
    · intro w hw hR hx hs
      rw [wv_input _ _ _ w hw] at hR hx
      refine Fin.addCases (motive := fun a : Fin (n + n) => a = ⟨w, hw⟩ → rowR n a = false →
        x a = true → Suf n C y p.val) (fun q hq hR' hx' => ?_) (fun l _ hR' _ => ?_) ⟨w, hw⟩ rfl hR hx
      · have := hxp q hx'; subst this
        have : w = q.val := by have := congrArg Fin.val hq; simp at this; omega
        rw [this] at hs; exact hs
      · rw [rowR_natAdd] at hR'; exact absurd hR' (by simp)
    · intro k hk h1 h2 hR hx hs
      rcases op_cases hC hk with ho | ho
      · rcases pure_and_vanish hC hP hk ho hR with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [wv_and hC _ hk ho, Bool.and_eq_true] at hx
          have hb' : wv (n + n) C y (op2 C k) = true := by rw [← pure_lines hC hP x y hxy _ hb]; exact hx.2
          exact h1 ha hx.1 (Suf.viaAnd hk (Or.inl ⟨rfl, rfl⟩) ho hb' hs)
        · rw [wv_and hC _ hk ho, Bool.and_eq_true] at hx
          have ha' : wv (n + n) C y (op1 C k) = true := by rw [← pure_lines hC hP x y hxy _ ha]; exact hx.1
          exact h2 hb hx.2 (Suf.viaAnd hk (Or.inr ⟨rfl, rfl⟩) ho ha' hs)
      · have hv2 := pure_or_vanish hC hk ho hR
        rw [wv_or hC _ hk ho, Bool.or_eq_true] at hx
        rcases hx with hx | hx
        · exact h1 hv2.1 hx (Suf.viaOr hk (Or.inl rfl) ho hs)
        · exact h2 hv2.2 hx (Suf.viaOr hk (Or.inr rfl) ho hs)
  · intro hR hx; rw [wv_ge _ _ _ v (by omega)] at hx; exact absurd hx (by simp)

def lnNeg (E : Finset (Fin n × Fin n)) (p : Fin n) : Fin (n + n) → Bool :=
  Fin.addCases (motive := fun _ => Bool) (fun _ => false) (fun l => decide ((p, l) ∉ E))

theorem neg_agree (E : Finset (Fin n × Fin n)) (p : Fin n) : AgreeLines (negRow E p) (lnNeg E p) := by
  intro l; simp only [negRow, lnNeg, Fin.addCases_right]

theorem negRow_p (E : Finset (Fin n × Fin n)) (p : Fin n) : negRow E p (Fin.castAdd n p) = true := by
  simp only [negRow, Fin.addCases_left, decide_true]

theorem suf_neg (hC : IsAO2 (n + n) C) (hP : Pure n C) (E : Finset (Fin n × Fin n)) (hSC : SliceCorrect E C)
    (p : Fin n) : ¬ Suf n C (lnNeg E p) p.val := by
  intro hs
  have hpR : wv (n + n) C (rowR n) p.val = false := by
    rw [wv_input _ _ _ p.val (by omega)]
    have : (⟨p.val, by omega⟩ : Fin (n + n)) = Fin.castAdd n p := rfl
    rw [this, rowR_castAdd]
  have hpx : wv (n + n) C (negRow E p) p.val = true := by
    rw [wv_input _ _ _ p.val (by omega)]
    have : (⟨p.val, by omega⟩ : Fin (n + n)) = Fin.castAdd n p := rfl
    rw [this, negRow_p]
  have := suf_sound hC hP (negRow E p) (lnNeg E p) (neg_agree E p) hs hpR hpx
  rw [hSC.2.2 p] at this; exact absurd this (by simp)

theorem suf_edge (hC : IsAO2 (n + n) C) (hP : Pure n C) (E : Finset (Fin n × Fin n)) (hSC : SliceCorrect E C)
    (p l : Fin n) (hpl : (p, l) ∈ E) : Suf n C (lnRow l) p.val := by
  apply suf_complete hC hP p (edgeRow p l) (lnRow l) (edge_agree_ln p l) ?_ C.output hSC.2.1 (hSC.1 p l hpl) Suf.out
  intro q hq; simpa [edgeRow, Fin.addCases_left] using hq

section Counting
open Classical

noncomputable def dpos (N : ℕ) (C : Circuit) (u : ℕ) : ℕ :=
  ((Finset.range C.gates.length).filter (fun k => Live N C (N + k) ∧ op1 C k = u)).card +
  ((Finset.range C.gates.length).filter (fun k => Live N C (N + k) ∧ op2 C k = u)).card

noncomputable def Ag (n : ℕ) (C : Circuit) : Finset ℕ :=
  (Finset.range (n + n + C.gates.length)).filter (fun u => wv (n + n) C (rowR n) u = false)

noncomputable def Alive (n : ℕ) (C : Circuit) : ℕ :=
  ((Finset.range C.gates.length).filter (fun k => Live (n + n) C (n + n + k) ∧
    (gateAt C k).op = GateOp.or ∧ wv (n + n) C (rowR n) (n + n + k) = false)).card
noncomputable def Flive (n : ℕ) (C : Circuit) : ℕ :=
  ((Finset.range C.gates.length).filter (fun k => Live (n + n) C (n + n + k) ∧
    (gateAt C k).op = GateOp.and ∧ wv (n + n) C (rowR n) (n + n + k) = false)).card

noncomputable def Xc (n : ℕ) (C : Circuit) : ℕ := ∑ u ∈ Ag n C, (dpos (n + n) C u - 1)

theorem sum_pred_card {S : Finset ℕ} {f : ℕ → ℕ} {o : ℕ} (ho : o ∈ S) (hfo : f o = 0)
    (hf : ∀ u ∈ S, u ≠ o → 1 ≤ f u) : (∑ u ∈ S, (f u - 1)) + S.card = (∑ u ∈ S, f u) + 1 := by
  rw [← Finset.add_sum_erase S _ ho, ← Finset.add_sum_erase S f ho, ← Finset.card_erase_add_one ho, hfo]
  have : ∑ u ∈ S.erase o, (f u - 1) + (S.erase o).card = ∑ u ∈ S.erase o, f u := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    have := hf u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)
    omega
  omega

theorem dpos_zero_of_dead {N : ℕ} {u : ℕ} (hu : ¬ Live N C u) : dpos N C u = 0 := by
  unfold dpos
  rw [Finset.card_eq_zero.2, Finset.card_eq_zero.2]
  · apply Finset.filter_eq_empty_iff.2; rintro k hk ⟨hl, rfl⟩; exact hu (Live.op2 (Finset.mem_range.1 hk) hl)
  · apply Finset.filter_eq_empty_iff.2; rintro k hk ⟨hl, rfl⟩; exact hu (Live.op1 (Finset.mem_range.1 hk) hl)

theorem dpos_pos {N : ℕ} {u k : ℕ} (hk : k < C.gates.length) (hl : Live N C (N + k))
    (hu : op1 C k = u ∨ op2 C k = u) : 1 ≤ dpos N C u := by
  unfold dpos
  rcases hu with rfl | rfl
  · have : k ∈ (Finset.range C.gates.length).filter (fun k' => Live N C (N + k') ∧ op1 C k' = op1 C k) := by
      simp [hk, hl]
    have := Finset.card_pos.2 ⟨k, this⟩; omega
  · have : k ∈ (Finset.range C.gates.length).filter (fun k' => Live N C (N + k') ∧ op2 C k' = op2 C k) := by
      simp [hk, hl]
    have := Finset.card_pos.2 ⟨k, this⟩; omega

theorem sum_dpos (hC : IsAO2 (n + n) C) (hP : Pure n C) :
    ∑ u ∈ Ag n C, dpos (n + n) C u = 2 * Alive n C + Flive n C := by
  have fib : ∀ (f : ℕ → ℕ), (∀ k < C.gates.length, f k < n + n + C.gates.length) →
      ∑ u ∈ Ag n C, ((Finset.range C.gates.length).filter (fun k => Live (n + n) C (n + n + k) ∧ f k = u)).card =
      ((Finset.range C.gates.length).filter (fun k => Live (n + n) C (n + n + k) ∧
        wv (n + n) C (rowR n) (f k) = false)).card := by
    intro f hf
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Ag n C)]
    · apply Finset.sum_congr rfl
      intro u hu
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hk, hl, rfl⟩; exact ⟨⟨hk, hl, (Finset.mem_filter.1 hu).2⟩, rfl⟩
      · rintro ⟨⟨hk, hl, _⟩, rfl⟩; exact ⟨hk, hl, rfl⟩
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_coe]
      simp only [Ag, Finset.mem_filter, Finset.mem_range]
      exact ⟨hf k hk.1, hk.2.2⟩
  have e1 := fib (op1 C) (fun k hk => by have := op1_lt hC hk; omega)
  have e2 := fib (op2 C) (fun k hk => by have := op2_lt hC hk; omega)
  unfold dpos
  rw [Finset.sum_add_distrib, e1, e2]
  unfold Alive Flive
  simp only [Finset.card_filter]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.1 hk
  by_cases hl : Live (n + n) C (n + n + k)
  · rcases op_cases hC hk' with ho | ho
    · by_cases hR : wv (n + n) C (rowR n) (n + n + k) = false
      · rcases pure_and_vanish hC hP hk' ho hR with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [hl, ho, hR, ha, hb]
      · have hR' : wv (n + n) C (rowR n) (n + n + k) = true := by simpa using hR
        rw [wv_and hC _ hk' ho, Bool.and_eq_true] at hR'
        simp [hl, ho, hR, hR'.1, hR'.2]
    · by_cases hR : wv (n + n) C (rowR n) (n + n + k) = false
      · have := pure_or_vanish hC hk' ho hR; simp [hl, ho, hR, this.1, this.2]
      · have hR' : wv (n + n) C (rowR n) (n + n + k) = true := by simpa using hR
        have heq := pure_or hP hk' ho
        rw [wv_or hC _ hk' ho, Bool.or_eq_true] at hR'
        have hb : wv (n + n) C (rowR n) (op1 C k) = true ∧ wv (n + n) C (rowR n) (op2 C k) = true := by
          rcases hR' with h | h <;> [exact ⟨h, heq ▸ h⟩; exact ⟨heq ▸ h, h⟩]
        simp [hl, ho, hR, hb.1, hb.2]
  · simp [hl]

theorem out_gate (E : Finset (Fin n × Fin n)) (hSC : SliceCorrect E C) : n + n ≤ C.output := by
  by_contra h
  push_neg at h
  rcases Nat.lt_or_ge C.output n with h1 | h1
  · have := hSC.2.2 ⟨C.output, h1⟩
    rw [wv_input _ _ _ _ h] at this
    have e : (⟨C.output, h⟩ : Fin (n + n)) = Fin.castAdd n ⟨C.output, h1⟩ := rfl
    rw [e, negRow_p] at this; exact absurd this (by simp)
  · have := hSC.2.1
    rw [wv_input _ _ _ _ h] at this
    have e : (⟨C.output, h⟩ : Fin (n + n)) = Fin.natAdd n ⟨C.output - n, by omega⟩ := by ext; simp; omega
    rw [e, rowR_natAdd] at this; exact absurd this (by simp)

theorem dpos_out (hC : IsAO2 (n + n) C) : dpos (n + n) C C.output = 0 := by
  unfold dpos
  rw [Finset.card_eq_zero.2, Finset.card_eq_zero.2]
  · apply Finset.filter_eq_empty_iff.2; rintro k hk ⟨hl, he⟩
    have := live_le_out hC hl; have := op2_lt hC (Finset.mem_range.1 hk); omega
  · apply Finset.filter_eq_empty_iff.2; rintro k hk ⟨hl, he⟩
    have := live_le_out hC hl; have := op1_lt hC (Finset.mem_range.1 hk); omega

theorem count_b (E : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) (hπ : ∀ p, (p, π p) ∈ E)
    (hC : IsAO2 (n + n) C) (hP : Pure n C) (hSC : SliceCorrect E C)
    (hout : C.output < n + n + C.gates.length) : n + Xc n C ≤ Alive n C + 1 := by
  have hoN := out_gate E hSC
  set Lag := (Ag n C).filter (fun u => u < n + n ∨ Live (n + n) C u) with hLag
  have hpred : ∀ u ∈ Ag n C, ¬ (u < n + n ∨ Live (n + n) C u) → dpos (n + n) C u = 0 :=
    fun u _ h => dpos_zero_of_dead (fun hl => h (Or.inr hl))
  have hs1 : ∑ u ∈ Lag, (dpos (n + n) C u - 1) = Xc n C := by
    unfold Xc
    rw [hLag]
    apply Finset.sum_filter_of_ne
    intro u hu hne
    by_contra h
    exact hne (by simp [hpred u hu h])
  have hs2 : ∑ u ∈ Lag, dpos (n + n) C u = ∑ u ∈ Ag n C, dpos (n + n) C u := by
    rw [hLag]
    apply Finset.sum_filter_of_ne
    intro u hu hne
    by_contra h
    exact hne (hpred u hu h)
  have houtL : C.output ∈ Lag := by
    simp only [hLag, Ag, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨hout, hSC.2.1⟩, Or.inr Live.out⟩
  have hpos : ∀ u ∈ Lag, u ≠ C.output → 1 ≤ dpos (n + n) C u := by
    intro u hu hne
    simp only [hLag, Ag, Finset.mem_filter, Finset.mem_range] at hu
    obtain ⟨⟨_, huR⟩, hu⟩ := hu
    have reader : ∀ y, Suf n C y u → 1 ≤ dpos (n + n) C u := by
      intro y hs
      cases hs with
      | out => exact absurd rfl hne
      | viaOr hk hu' _ hsk => exact dpos_pos hk (suf_live hsk) hu'
      | viaAnd hk huv _ _ hsk =>
        exact dpos_pos hk (suf_live hsk) (by rcases huv with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h])
    rcases hu with hu | hu
    · 
      have hun : u < n := by
        by_contra h'
        rw [wv_input _ _ _ _ hu] at huR
        have e : (⟨u, hu⟩ : Fin (n + n)) = Fin.natAdd n ⟨u - n, by omega⟩ := by ext; simp; omega
        rw [e, rowR_natAdd] at huR; exact absurd huR (by simp)
      exact reader _ (suf_edge hC hP E hSC ⟨u, hun⟩ (π ⟨u, hun⟩) (hπ _))
    · cases hu with
      | out => exact absurd rfl hne
      | op1 hk hl => exact dpos_pos hk hl (Or.inl rfl)
      | op2 hk hl => exact dpos_pos hk hl (Or.inr rfl)
  have hid := sum_pred_card houtL (dpos_out hC) hpos
  
  have hcard : Lag.card = n + (Alive n C + Flive n C) := by
    rw [← Finset.card_filter_add_card_filter_not (fun u => u < n + n)]
    congr 1
    · have : Lag.filter (fun u => u < n + n) = Finset.range n := by
        ext u
        simp only [hLag, Ag, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨⟨⟨_, huR⟩, _⟩, hu⟩
          by_contra h'
          rw [wv_input _ _ _ _ hu] at huR
          have e : (⟨u, hu⟩ : Fin (n + n)) = Fin.natAdd n ⟨u - n, by omega⟩ := by ext; simp; omega
          rw [e, rowR_natAdd] at huR; exact absurd huR (by simp)
        · intro hu
          refine ⟨⟨⟨by omega, ?_⟩, Or.inl (by omega)⟩, by omega⟩
          rw [wv_input _ _ _ _ (by omega)]
          have e : (⟨u, by omega⟩ : Fin (n + n)) = Fin.castAdd n ⟨u, hu⟩ := rfl
          rw [e, rowR_castAdd]
      rw [this, Finset.card_range]
    · have himg : Lag.filter (fun u => ¬ u < n + n) = ((Finset.range C.gates.length).filter
          (fun k => Live (n + n) C (n + n + k) ∧ wv (n + n) C (rowR n) (n + n + k) = false)).image (n + n + ·) := by
        ext u
        simp only [hLag, Ag, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨⟨⟨hu1, huR⟩, hl⟩, hu2⟩
          refine ⟨u - (n + n), ⟨by omega, ?_, ?_⟩, by omega⟩
          · rcases hl with h | h; · omega
            rwa [show n + n + (u - (n + n)) = u by omega]
          · rwa [show n + n + (u - (n + n)) = u by omega]
        · rintro ⟨k, ⟨hk, hl, hR⟩, rfl⟩
          exact ⟨⟨⟨by omega, hR⟩, Or.inr hl⟩, by omega⟩
      rw [himg, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
      rw [← Finset.card_filter_add_card_filter_not (fun k => (gateAt C k).op = GateOp.or)]
      unfold Alive Flive
      congr 1
      · congr 1; ext k; simp only [Finset.mem_filter]; tauto
      · congr 1; ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨⟨hk, hl, hR⟩, hno⟩
          exact ⟨hk, hl, (op_cases hC hk).resolve_right hno, hR⟩
        · rintro ⟨hk, hl, ho, hR⟩
          exact ⟨⟨hk, hl, hR⟩, by rw [ho]; simp⟩
  have hsd := sum_dpos hC hP
  omega

end Counting

end LiftLean

namespace LiftLean
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open Classical

variable {n : ℕ} {C : Circuit}

noncomputable def sigN (n : ℕ) (C : Circuit) : ℕ ⊕ ℕ → Finset (Fin n)
  | Sum.inl w => Finset.univ.filter (fun l => wv (n + n) C (lnRow l) w = true)
  | Sum.inr u => Finset.univ.filter (fun l => Suf n C (lnRow l) u)

def InT (n : ℕ) (C : Circuit) (E : Finset (Fin n × Fin n)) (p : Fin n) : ℕ ⊕ ℕ → Prop
  | Sum.inl w => w < n + n + C.gates.length ∧ wv (n + n) C (rowR n) w = true ∧ wv (n + n) C (lnNeg E p) w = false
  | Sum.inr u => u < n + n + C.gates.length ∧ wv (n + n) C (rowR n) u = false ∧ ¬ Suf n C (lnNeg E p) u

noncomputable def Tset (n : ℕ) (C : Circuit) (E : Finset (Fin n × Fin n)) (p : Fin n) : Finset (ℕ ⊕ ℕ) :=
  ((Finset.range (n + n + C.gates.length)).disjSum (Finset.range (n + n + C.gates.length))).filter (InT n C E p)

def leafN (n : ℕ) : ℕ ⊕ ℕ → Bool
  | Sum.inl w => decide (w < n + n)
  | Sum.inr _ => false

def rankN (M : ℕ) : ℕ ⊕ ℕ → ℕ
  | Sum.inl w => w
  | Sum.inr u => M + (M - u)

noncomputable def childAt (n : ℕ) (C : Circuit) (E : Finset (Fin n × Fin n)) (p : Fin n) (k v : ℕ) : ℕ ⊕ ℕ :=
  if (gateAt C k).op = GateOp.or then Sum.inr (n + n + k)
  else if wv (n + n) C (lnNeg E p) v = false then Sum.inl v else Sum.inr (n + n + k)

noncomputable def Reps (n : ℕ) (C : Circuit) (E : Finset (Fin n × Fin n)) (p : Fin n) : ℕ ⊕ ℕ → Finset (ℕ ⊕ ℕ)
  | Sum.inl w =>
    if (gateAt C (w - (n + n))).op = GateOp.or then {Sum.inl (op1 C (w - (n + n))), Sum.inl (op2 C (w - (n + n)))}
    else ({Sum.inl (op1 C (w - (n + n))), Sum.inl (op2 C (w - (n + n)))} : Finset (ℕ ⊕ ℕ)).filter
      (fun c => match c with | Sum.inl z => wv (n + n) C (lnNeg E p) z = false | Sum.inr _ => False)
  | Sum.inr u =>
    ((Finset.range C.gates.length).filter (fun k => Live (n + n) C (n + n + k) ∧ op1 C k = u)).image
        (fun k => childAt n C E p k (op2 C k)) ∪
    ((Finset.range C.gates.length).filter (fun k => Live (n + n) C (n + n + k) ∧ op2 C k = u)).image
        (fun k => childAt n C E p k (op1 C k))

noncomputable def Kids (n : ℕ) (C : Circuit) (E : Finset (Fin n × Fin n)) (p : Fin n) (x : ℕ ⊕ ℕ) :
    Finset (ℕ ⊕ ℕ) :=
  if h : ∃ c ∈ Reps n C E p x, sigN n C x ⊆ sigN n C c then {Classical.choose h} else Reps n C E p x

theorem kids_sub (p : Fin n) (E : Finset (Fin n × Fin n)) (x : ℕ ⊕ ℕ) : Kids n C E p x ⊆ Reps n C E p x := by
  unfold Kids
  split_ifs with h
  · exact Finset.singleton_subset_iff.2 (Classical.choose_spec h).1
  · exact le_refl _

theorem lnRow_le_neg (E : Finset (Fin n × Fin n)) (p l : Fin n) (hpl : (p, l) ∉ E) : RowLe (lnRow l) (lnNeg E p) := by
  intro a; refine Fin.addCases (motive := fun a => lnRow l a = true → lnNeg E p a = true) ?_ ?_ a
  · intro q h; rw [lnRow, Fin.addCases_left] at h; exact absurd h (by simp)
  · intro l' h; simp only [lnRow, lnNeg, Fin.addCases_right, decide_eq_true_eq] at h ⊢; subst h; exact hpl

section Hyps
variable (E : Finset (Fin n × Fin n)) (p : Fin n)

theorem mem_T_inl {w : ℕ} : Sum.inl w ∈ Tset n C E p ↔ InT n C E p (Sum.inl w) := by
  unfold Tset; rw [Finset.mem_filter, Finset.inl_mem_disjSum, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
theorem mem_T_inr {u : ℕ} : Sum.inr u ∈ Tset n C E p ↔ InT n C E p (Sum.inr u) := by
  unfold Tset; rw [Finset.mem_filter, Finset.inr_mem_disjSum, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem hleafT : ∀ x ∈ Tset n C E p, leafN n x = true → (sigN n C x).card ≤ 1 := by
  intro x _ hx
  cases x with
  | inr u => simp [leafN] at hx
  | inl w =>
    simp only [leafN, decide_eq_true_eq] at hx
    apply Finset.card_le_one.2
    intro a ha b hb
    simp only [sigN, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [wv_input _ _ _ _ hx] at ha hb
    have key : ∀ c : Fin n, lnRow c ⟨w, hx⟩ = true → w = n + c.val := by
      intro c hc
      by_cases hw : w < n
      · have e : (⟨w, hx⟩ : Fin (n + n)) = Fin.castAdd n ⟨w, hw⟩ := rfl
        rw [e, lnRow, Fin.addCases_left] at hc; exact absurd hc (by simp)
      · have e : (⟨w, hx⟩ : Fin (n + n)) = Fin.natAdd n ⟨w - n, by omega⟩ := by ext; simp; omega
        rw [e, lnRow, Fin.addCases_right, decide_eq_true_eq] at hc
        rw [← hc]; simp; omega
    have h1 := key a ha; have h2 := key b hb
    ext; omega

theorem hdecT (hC : IsAO2 (n + n) C) : ∀ x ∈ Tset n C E p, leafN n x = false →
    ∀ y ∈ Kids n C E p x, rankN (n + n + C.gates.length) y < rankN (n + n + C.gates.length) x := by
  intro x hxT hleaf y hy
  have hy' := kids_sub (C := C) p E x hy
  cases x with
  | inl w =>
    simp only [leafN, decide_eq_false_iff_not, not_lt] at hleaf
    have hw := ((mem_T_inl E p).1 hxT).1
    have hk : w - (n + n) < C.gates.length := by omega
    have h1 := op1_lt hC hk; have h2 := op2_lt hC hk
    simp only [Reps] at hy'
    split_ifs at hy'
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
      rcases hy' with rfl | rfl <;> simp only [rankN] <;> omega
    · simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hy'
      rcases hy'.1 with rfl | rfl <;> simp only [rankN] <;> omega
  | inr u =>
    simp only [Reps, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hy'
    have hchild : ∀ k v, k < C.gates.length → u < n + n + k → v < n + n + k → y = childAt n C E p k v →
        rankN (n + n + C.gates.length) y < rankN (n + n + C.gates.length) (Sum.inr u) := by
      intro k v hk hu hv hy
      subst hy
      unfold childAt
      split_ifs <;> simp only [rankN] <;> omega
    rcases hy' with ⟨k, ⟨hk, _, hu⟩, rfl⟩ | ⟨k, ⟨hk, _, hu⟩, rfl⟩
    · exact hchild k _ hk (hu ▸ op1_lt hC hk) (op2_lt hC hk) rfl
    · exact hchild k _ hk (hu ▸ op2_lt hC hk) (op1_lt hC hk) rfl

theorem hclT (hC : IsAO2 (n + n) C) (hP : Pure n C) : ∀ x ∈ Tset n C E p, leafN n x = false →
    Kids n C E p x ⊆ Tset n C E p := by
  intro x hxT hleaf y hy
  have hy' := kids_sub (C := C) p E x hy
  cases x with
  | inl w =>
    simp only [leafN, decide_eq_false_iff_not, not_lt] at hleaf
    obtain ⟨hw, hR, hY⟩ := (mem_T_inl E p).1 hxT
    have hk : w - (n + n) < C.gates.length := by omega
    have hwk : w = n + n + (w - (n + n)) := by omega
    simp only [Reps] at hy'
    set k := w - (n + n)
    have h1 := op1_lt hC hk; have h2 := op2_lt hC hk
    split_ifs at hy' with ho
    · have heq := pure_or hP hk ho
      rw [hwk, wv_or hC _ hk ho, Bool.or_eq_true] at hR
      rw [hwk, wv_or hC _ hk ho, Bool.or_eq_false_iff] at hY
      have hb : wv (n + n) C (rowR n) (op1 C k) = true ∧ wv (n + n) C (rowR n) (op2 C k) = true := by
        rcases hR with h | h <;> [exact ⟨h, heq ▸ h⟩; exact ⟨heq ▸ h, h⟩]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
      rcases hy' with rfl | rfl
      · exact (mem_T_inl E p).2 ⟨by omega, hb.1, hY.1⟩
      · exact (mem_T_inl E p).2 ⟨by omega, hb.2, hY.2⟩
    · have ha : (gateAt C k).op = GateOp.and := (op_cases hC hk).resolve_right ho
      rw [hwk, wv_and hC _ hk ha, Bool.and_eq_true] at hR
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hy'
      obtain ⟨hy1, hy2⟩ := hy'
      rcases hy1 with rfl | rfl
      · exact (mem_T_inl E p).2 ⟨by omega, hR.1, hy2⟩
      · exact (mem_T_inl E p).2 ⟨by omega, hR.2, hy2⟩
  | inr u =>
    obtain ⟨hu, huR, hns⟩ := (mem_T_inr E p).1 hxT
    simp only [Reps, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hy'
    have hchild : ∀ k v, k < C.gates.length → ((op1 C k = u ∧ op2 C k = v) ∨ (op2 C k = u ∧ op1 C k = v)) →
        childAt n C E p k v ∈ Tset n C E p := by
      intro k v hk huv
      have hreads : op1 C k = u ∨ op2 C k = u := by rcases huv with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
      have hv : v < n + n + C.gates.length := by
        rcases huv with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · have := op2_lt hC hk; omega
        · have := op1_lt hC hk; omega
      have hkR := reader_vanish hC hP hk hreads huR
      unfold childAt
      split_ifs with ho hvY
      · refine (mem_T_inr E p).2 ⟨by omega, hkR, fun hs => hns (Suf.viaOr hk hreads ho hs)⟩
      · have ha : (gateAt C k).op = GateOp.and := (op_cases hC hk).resolve_right ho
        exact (mem_T_inl E p).2 ⟨hv, and_other_true hP hk huv ha huR, hvY⟩
      · have ha : (gateAt C k).op = GateOp.and := (op_cases hC hk).resolve_right ho
        have hvY' : wv (n + n) C (lnNeg E p) v = true := by simpa using hvY
        exact (mem_T_inr E p).2 ⟨by omega, hkR, fun hs => hns (Suf.viaAnd hk huv ha hvY' hs)⟩
    rcases hy' with ⟨k, ⟨hk, _, hu1⟩, rfl⟩ | ⟨k, ⟨hk, _, hu2⟩, rfl⟩
    · exact hchild k _ hk (Or.inl ⟨hu1, rfl⟩)
    · exact hchild k _ hk (Or.inr ⟨hu2, rfl⟩)

theorem hcovT (hC : IsAO2 (n + n) C) (hP : Pure n C) : ∀ x ∈ Tset n C E p, leafN n x = false →
    sigN n C x ⊆ (Kids n C E p x).biUnion (sigN n C) := by
  intro x hxT hleaf
  unfold Kids
  split_ifs with h
  · rw [Finset.singleton_biUnion]; exact (Classical.choose_spec h).2
  · intro l hl
    rw [Finset.mem_biUnion]
    cases x with
    | inl w =>
      simp only [leafN, decide_eq_false_iff_not, not_lt] at hleaf
      obtain ⟨hw, hR, hY⟩ := (mem_T_inl E p).1 hxT
      have hk : w - (n + n) < C.gates.length := by omega
      have hwk : w = n + n + (w - (n + n)) := by omega
      simp only [sigN, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp only [Reps]
      set k := w - (n + n)
      split_ifs with ho
      · rw [hwk, wv_or hC _ hk ho, Bool.or_eq_true] at hl
        rcases hl with hl | hl
        · exact ⟨Sum.inl (op1 C k), by simp, by simp [sigN, hl]⟩
        · exact ⟨Sum.inl (op2 C k), by simp, by simp [sigN, hl]⟩
      · have ha : (gateAt C k).op = GateOp.and := (op_cases hC hk).resolve_right ho
        rw [hwk, wv_and hC _ hk ha, Bool.and_eq_true] at hl
        rw [hwk, wv_and hC _ hk ha, Bool.and_eq_false_iff] at hY
        rcases hY with hY | hY
        · exact ⟨Sum.inl (op1 C k), by simp [hY], by simp [sigN, hl.1]⟩
        · exact ⟨Sum.inl (op2 C k), by simp [hY], by simp [sigN, hl.2]⟩
    | inr u =>
      obtain ⟨hu, huR, hns⟩ := (mem_T_inr E p).1 hxT
      simp only [sigN, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have hmemR : ∀ k v, k < C.gates.length → Live (n + n) C (n + n + k) →
          ((op1 C k = u ∧ op2 C k = v) ∨ (op2 C k = u ∧ op1 C k = v)) →
          childAt n C E p k v ∈ Reps n C E p (Sum.inr u) := by
        intro k v hk hl huv
        simp only [Reps, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        rcases huv with ⟨h1, rfl⟩ | ⟨h2, rfl⟩
        · exact Or.inl ⟨k, ⟨hk, hl, h1⟩, rfl⟩
        · exact Or.inr ⟨k, ⟨hk, hl, h2⟩, rfl⟩
      cases hl with
      | out => exact absurd Suf.out hns
      | @viaOr k _ hk hreads ho hs =>
        have hl' := suf_live hs
        have hc : childAt n C E p k (if op1 C k = u then op2 C k else op1 C k) = Sum.inr (n + n + k) := by
          unfold childAt; rw [if_pos ho]
        refine ⟨Sum.inr (n + n + k), ?_, by simp [sigN, hs]⟩
        rw [← hc]
        apply hmemR k _ hk hl'
        by_cases h1 : op1 C k = u
        · left; exact ⟨h1, by rw [if_pos h1]⟩
        · right; exact ⟨hreads.resolve_left h1, by rw [if_neg h1]⟩
      | @viaAnd k _ v hk huv ha hv hs =>
        have hl' := suf_live hs
        have ho : ¬ (gateAt C k).op = GateOp.or := by rw [ha]; simp
        refine ⟨childAt n C E p k v, hmemR k v hk hl' huv, ?_⟩
        unfold childAt
        rw [if_neg ho]
        split_ifs
        · simp [sigN, hv]
        · simp [sigN, hs]

end Hyps

theorem per_point (hC : IsAO2 (n + n) C) (hP : Pure n C) (E : Finset (Fin n × Fin n)) (hSC : SliceCorrect E C)
    (p : Fin n) : (Finset.univ.filter (fun l => (p, l) ∈ E)).card ≤
      1 + ∑ x ∈ (Tset n C E p).filter (fun x => leafN n x = false), ((Kids n C E p x).card - 1) := by
  have hroot : Sum.inr p.val ∈ Tset n C E p := by
    refine (mem_T_inr E p).2 ⟨by omega, ?_, suf_neg hC hP E hSC p⟩
    rw [wv_input _ _ _ _ (by omega)]
    have e : (⟨p.val, by omega⟩ : Fin (n + n)) = Fin.castAdd n p := rfl
    rw [e, rowR_castAdd]
  have hsub : Finset.univ.filter (fun l => (p, l) ∈ E) ⊆ sigN n C (Sum.inr p.val) := by
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    simp only [sigN, Finset.mem_filter, Finset.mem_univ, true_and]
    exact suf_edge hC hP E hSC p l hl
  exact le_trans (Finset.card_le_card hsub)
    (frontier_bound (rankN (n + n + C.gates.length)) (sigN n C) (Kids n C E p) (leafN n) (Tset n C E p)
      (hleafT E p) (hdecT E p hC) (hclT E p hC hP) (hcovT E p hC hP) _ hroot)

noncomputable def ORr (n : ℕ) (C : Circuit) : ℕ :=
  ((Finset.range C.gates.length).filter (fun k => (gateAt C k).op = GateOp.or ∧
    wv (n + n) C (rowR n) (n + n + k) = true)).card

noncomputable def bnd (n : ℕ) (C : Circuit) : ℕ ⊕ ℕ → ℕ
  | Sum.inl w => if n + n ≤ w ∧ (gateAt C (w - (n + n))).op = GateOp.or ∧ wv (n + n) C (rowR n) w = true
      then 1 else 0
  | Sum.inr u => if u ∈ Ag n C then dpos (n + n) C u - 1 else 0

noncomputable def chg (n : ℕ) (C : Circuit) (E : Finset (Fin n × Fin n)) (p : Fin n) (x : ℕ ⊕ ℕ) : ℕ :=
  if x ∈ (Tset n C E p).filter (fun x => leafN n x = false) then (Kids n C E p x).card - 1 else 0

theorem charge_facts (hC : IsAO2 (n + n) C) (hP : Pure n C) (E : Finset (Fin n × Fin n)) (p : Fin n)
    (x : ℕ ⊕ ℕ) (hx : chg n C E p x ≠ 0) :
    2 ≤ (sigN n C x).card ∧ sigN n C x ⊆ Finset.univ.filter (fun l => (p, l) ∈ E) ∧ chg n C E p x ≤ bnd n C x := by
  unfold chg at hx ⊢
  split_ifs at hx ⊢ with hmem
  swap; · exact absurd rfl hx
  rw [Finset.mem_filter] at hmem
  obtain ⟨hxT, hleaf⟩ := hmem
  have hK2 : 2 ≤ (Kids n C E p x).card := by omega
  
  have hno : ¬ ∃ c ∈ Reps n C E p x, sigN n C x ⊆ sigN n C c := by
    intro h
    have : Kids n C E p x = {Classical.choose h} := by unfold Kids; rw [dif_pos h]
    rw [this, Finset.card_singleton] at hK2; omega
  have hKR : Kids n C E p x = Reps n C E p x := by unfold Kids; rw [dif_neg hno]
  have hcov := hcovT E p hC hP x hxT hleaf
  
  have hsig : 2 ≤ (sigN n C x).card := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨c0, hc0⟩ : (Reps n C E p x).Nonempty := by
      rw [← hKR]; exact Finset.card_pos.1 (by omega)
    rcases Nat.lt_or_ge (sigN n C x).card 1 with h0 | h1
    · have : sigN n C x = ∅ := Finset.card_eq_zero.1 (by omega)
      exact hno ⟨c0, hc0, by rw [this]; exact Finset.empty_subset _⟩
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (show (sigN n C x).card = 1 by omega)
      have : a ∈ (Kids n C E p x).biUnion (sigN n C) := hcov (by rw [ha]; exact Finset.mem_singleton_self a)
      obtain ⟨c, hc, hac⟩ := Finset.mem_biUnion.1 this
      exact hno ⟨c, hKR ▸ hc, by rw [ha]; exact Finset.singleton_subset_iff.2 hac⟩
  refine ⟨hsig, ?_, ?_⟩
  · 
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hpl
    have hle := lnRow_le_neg E p l hpl
    cases x with
    | inl w =>
      simp only [sigN, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have := mono hC _ _ hle w hl
      rw [((mem_T_inl E p).1 hxT).2.2] at this; exact absurd this (by simp)
    | inr u =>
      simp only [sigN, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      exact ((mem_T_inr E p).1 hxT).2.2 (suf_mono hC hle hl)
  · 
    cases x with
    | inl w =>
      simp only [leafN, decide_eq_false_iff_not, not_lt] at hleaf
      obtain ⟨hw, hR, hY⟩ := (mem_T_inl E p).1 hxT
      have hk : w - (n + n) < C.gates.length := by omega
      have hwk : w = n + n + (w - (n + n)) := by omega
      by_cases ho : (gateAt C (w - (n + n))).op = GateOp.or
      · have hR2 : Reps n C E p (Sum.inl w) = {Sum.inl (op1 C (w - (n + n))), Sum.inl (op2 C (w - (n + n)))} := by
          simp only [Reps]; rw [if_pos ho]
        have hc2 : (Kids n C E p (Sum.inl w)).card ≤ 2 := by
          rw [hKR, hR2]; exact Finset.card_le_two
        simp only [bnd]; rw [if_pos ⟨hleaf, ho, hR⟩]; omega
      · exfalso
        have ha : (gateAt C (w - (n + n))).op = GateOp.and := (op_cases hC hk).resolve_right ho
        apply hno
        rw [hwk, wv_and hC _ hk ha, Bool.and_eq_false_iff] at hY
        have hsub : ∀ c, (c = op1 C (w - (n + n)) ∨ c = op2 C (w - (n + n))) →
            sigN n C (Sum.inl w) ⊆ sigN n C (Sum.inl c) := by
          intro c hc l hl
          simp only [sigN, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
          rw [hwk, wv_and hC _ hk ha, Bool.and_eq_true] at hl
          rcases hc with rfl | rfl; exacts [hl.1, hl.2]
        simp only [Reps]; rw [if_neg ho]
        rcases hY with hY | hY
        · exact ⟨Sum.inl (op1 C (w - (n + n))), by simp [hY], hsub _ (Or.inl rfl)⟩
        · exact ⟨Sum.inl (op2 C (w - (n + n))), by simp [hY], hsub _ (Or.inr rfl)⟩
    | inr u =>
      obtain ⟨hu, huR, _⟩ := (mem_T_inr E p).1 hxT
      have hcard : (Kids n C E p (Sum.inr u)).card ≤ dpos (n + n) C u := by
        rw [hKR]; simp only [Reps, dpos]
        exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
      have hAg : u ∈ Ag n C := by simp [Ag, hu, huR]
      simp only [bnd]; rw [if_pos hAg]; omega

theorem charge_unique (hC : IsAO2 (n + n) C) (hP : Pure n C) (E : Finset (Fin n × Fin n))
    (hc4 : ∀ a b c d : Fin n, a ≠ b → c ≠ d → ¬((a, c) ∈ E ∧ (a, d) ∈ E ∧ (b, c) ∈ E ∧ (b, d) ∈ E))
    (x : ℕ ⊕ ℕ) (p q : Fin n) (hp : chg n C E p x ≠ 0) (hq : chg n C E q x ≠ 0) : p = q := by
  obtain ⟨h2, hsp, _⟩ := charge_facts hC hP E p x hp
  obtain ⟨_, hsq, _⟩ := charge_facts hC hP E q x hq
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < (sigN n C x).card)
  by_contra hpq
  have m : ∀ r : Fin n, sigN n C x ⊆ Finset.univ.filter (fun l => (r, l) ∈ E) → (r, a) ∈ E ∧ (r, b) ∈ E := by
    intro r hr
    exact ⟨by simpa using hr ha, by simpa using hr hb⟩
  exact hc4 p q a b hpq hab ⟨(m p hsp).1, (m p hsp).2, (m q hsq).1, (m q hsq).2⟩

theorem trace_bound (hC : IsAO2 (n + n) C) (hP : Pure n C) (E : Finset (Fin n × Fin n)) (hSC : SliceCorrect E C)
    (hc4 : ∀ a b c d : Fin n, a ≠ b → c ≠ d → ¬((a, c) ∈ E ∧ (a, d) ∈ E ∧ (b, c) ∈ E ∧ (b, d) ∈ E)) :
    E.card ≤ n + ORr n C + Xc n C := by
  set M := n + n + C.gates.length
  set U := (Finset.range M).disjSum (Finset.range M)
  
  have hE : E.card = ∑ p : Fin n, (Finset.univ.filter (fun l => (p, l) ∈ E)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.card_bij (fun e _ => e.2)
    · intro e he; simp only [Finset.mem_filter] at he ⊢; obtain ⟨h1, rfl⟩ := he; simpa using h1
    · intro e1 he1 e2 he2 h
      simp only [Finset.mem_filter] at he1 he2
      exact Prod.ext (he1.2.trans he2.2.symm) h
    · intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      exact ⟨(p, l), by simp [hl], rfl⟩
  
  have hpp : ∀ p : Fin n, (Finset.univ.filter (fun l => (p, l) ∈ E)).card ≤ 1 + ∑ x ∈ U, chg n C E p x := by
    intro p
    have h := per_point hC hP E hSC p
    have hsum : ∑ x ∈ (Tset n C E p).filter (fun x => leafN n x = false), ((Kids n C E p x).card - 1) =
        ∑ x ∈ U, chg n C E p x := by
      unfold chg
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hT, hl⟩
        exact ⟨(Finset.mem_filter.1 hT).1, hT, hl⟩
      · rintro ⟨_, hT, hl⟩; exact ⟨hT, hl⟩
    omega
  
  have hswap : ∑ p : Fin n, ∑ x ∈ U, chg n C E p x ≤ ∑ x ∈ U, bnd n C x := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro x _
    by_cases h : ∃ p, chg n C E p x ≠ 0
    · obtain ⟨p0, hp0⟩ := h
      rw [Finset.sum_eq_single p0]
      · exact (charge_facts hC hP E p0 x hp0).2.2
      · intro q _ hq
        by_contra hne
        exact hq (charge_unique hC hP E hc4 x q p0 hne hp0)
      · intro h'; exact absurd (Finset.mem_univ p0) h'
    · push_neg at h
      simp [h]
  
  have hbnd : ∑ x ∈ U, bnd n C x = ORr n C + Xc n C := by
    rw [Finset.sum_disjSum]
    congr 1
    · simp only [bnd]
      rw [Finset.sum_range_add]
      have h0 : ∑ x ∈ Finset.range (n + n), (if n + n ≤ x ∧ (gateAt C (x - (n + n))).op = GateOp.or ∧
          wv (n + n) C (rowR n) x = true then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x hx; rw [Finset.mem_range] at hx; rw [if_neg (by omega)]
      rw [h0, zero_add, ORr, Finset.card_filter]
      apply Finset.sum_congr rfl
      intro k _
      simp
    · simp only [bnd, Xc]
      rw [← Finset.sum_filter]
      congr 1
      ext u
      simp only [Finset.mem_filter, Ag, Finset.mem_range]
      tauto
  have hsum := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => hpp p)
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  omega

end LiftLean

namespace LiftLean
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open Classical

variable {n : ℕ}

theorem core_points (E : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n))
    (hc4 : ∀ a b c d : Fin n, a ≠ b → c ≠ d → ¬((a, c) ∈ E ∧ (a, d) ∈ E ∧ (b, c) ∈ E ∧ (b, d) ∈ E))
    (hπ : ∀ p, (p, π p) ∈ E) (C : Circuit) (hC : IsAO2 (n + n) C) (hSC : SliceCorrect E C)
    (hA : @AndOK n C) (hS : Safe E C) (hout : C.output < n + n + C.gates.length) :
    E.card + n ≤ C.gates.length + 1 := by
  obtain ⟨D, hD, hlen, hDo, hDSC, hDA, hno⟩ := lift_all E _ C rfl hC hout hSC hA hS
  have hP : Pure n D := ⟨hDA, hno⟩
  have hF := filters_ge E π hc4 hπ hD hP hDSC
  have hb := count_b E π hπ hD hP hDSC hDo
  have ht := trace_bound hD hP E hDSC hc4
  
  set S1 := (Finset.range D.gates.length).filter (fun k => (gateAt D k).op = GateOp.or ∧
    wv (n + n) D (rowR n) (n + n + k) = true) with hS1
  set S2 := (Finset.range D.gates.length).filter (fun k => Live (n + n) D (n + n + k) ∧
    (gateAt D k).op = GateOp.or ∧ wv (n + n) D (rowR n) (n + n + k) = false) with hS2
  set S3 := (Finset.range D.gates.length).filter
    (fun j => (gateAt D j).op = GateOp.and ∧ wv (n + n) D (rowR n) (n + n + j) = false) with hS3
  have d12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro k h1 h2
    rw [hS1, Finset.mem_filter] at h1; rw [hS2, Finset.mem_filter] at h2
    rw [h1.2.2] at h2; exact absurd h2.2.2.2 (by simp)
  have d123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro k h12 h3
    rw [hS3, Finset.mem_filter] at h3
    rcases Finset.mem_union.1 h12 with h | h
    · rw [hS1, Finset.mem_filter] at h; rw [h.2.1] at h3; exact absurd h3.2.1 (by simp)
    · rw [hS2, Finset.mem_filter] at h; rw [h.2.2.1] at h3; exact absurd h3.2.1 (by simp)
  have hsub : S1 ∪ S2 ∪ S3 ⊆ Finset.range D.gates.length := by
    intro k hk
    rcases Finset.mem_union.1 hk with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact (Finset.mem_filter.1 h).1
      · exact (Finset.mem_filter.1 h).1
    · exact (Finset.mem_filter.1 h).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint d123, Finset.card_union_of_disjoint d12, Finset.card_range] at hcard
  have e1 : ORr n D = S1.card := rfl
  have e2 : Alive n D = S2.card := rfl
  rw [e1] at ht; rw [e2] at hb
  omega

theorem exact_slice (E : Finset (Fin n × Fin n)) (C : Circuit)
    (hfun : ∀ x : Fin (n + n) → Bool, PEqualNP.MetaComplexity.circuitFun (n + n) C x =
      decide (∃ p l : Fin n, (p, l) ∈ E ∧ x (Fin.castAdd n p) = true ∧ x (Fin.natAdd n l) = true)) :
    SliceCorrect E C := by
  refine ⟨?_, ?_, ?_⟩
  · intro p l hpl
    rw [← circuitFun_eq, hfun, decide_eq_true_eq]
    exact ⟨p, l, hpl, by simp only [edgeRow, Fin.addCases_left, decide_true],
      by simp only [edgeRow, Fin.addCases_right, decide_true]⟩
  · rw [← circuitFun_eq, hfun, decide_eq_false_iff_not]
    rintro ⟨p, l, _, hp, _⟩
    rw [rowR_castAdd] at hp; exact absurd hp (by simp)
  · intro p
    rw [← circuitFun_eq, hfun, decide_eq_false_iff_not]
    rintro ⟨p', l, hpl, hp, hl⟩
    simp only [negRow, Fin.addCases_left, Fin.addCases_right, decide_eq_true_eq] at hp hl
    subst hp; exact hl hpl

theorem exact_out (E : Finset (Fin n × Fin n)) (C : Circuit) (hSC : SliceCorrect E C) (p l : Fin n)
    (hpl : (p, l) ∈ E) : C.output < n + n + C.gates.length := by
  by_contra h
  have := hSC.1 p l hpl
  rw [wv_ge _ _ _ _ (by omega)] at this; exact absurd this (by simp)

theorem lift_points_conv (E : Finset (Fin n × Fin n)) (C : Circuit) (hC : IsAO2 (n + n) C)
    (hL : (∀ j < C.size, ∀ a b : ℕ, (gateAt C j).inputs = [a, b] →
            (gateAt C j).op = GateOp.and →
              (C.wires (List.ofFn (rowR n))).getD a false = true ∨ (C.wires (List.ofFn (rowR n))).getD b false = true) ∧
          (∀ j < C.size, ∀ a b : ℕ, (gateAt C j).inputs = [a, b] →
            (gateAt C j).op = GateOp.or → ∀ u ∈ [a, b], (C.wires (List.ofFn (rowR n))).getD u false = false →
              ((C.wires (List.ofFn (rowR n))).getD a false = true ∨ (C.wires (List.ofFn (rowR n))).getD b false = true) →
              ∀ y ∈ List.ofFn (fun p : Fin n => negRow E p), (C.wires (List.ofFn y)).getD u false = false)) :
    @AndOK n C ∧ Safe E C := by
  refine ⟨fun k hk ho => hL.1 k hk _ _ (inputs_eq hC hk) ho, ?_⟩
  intro k hk ho u hu huR hone p
  exact hL.2 k hk _ _ (inputs_eq hC hk) ho u (by rcases hu with rfl | rfl <;> simp) huR hone _
    (List.mem_ofFn.2 ⟨p, rfl⟩)

end LiftLean

namespace LiftLean
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open Classical

variable {n : ℕ}

def swapI (n : ℕ) (i : ℕ) : ℕ := if i < n then i + n else if i < n + n then i - n else i

theorem swapI_lt (i : ℕ) (hi : i < n + n) : swapI n i < n + n := by unfold swapI; split_ifs <;> omega
theorem swapI_ge (i : ℕ) (hi : n + n ≤ i) : swapI n i = i := by unfold swapI; split_ifs <;> omega
theorem swapI_le (i m : ℕ) (hm : n + n ≤ m) (hi : i < m) : swapI n i < m := by unfold swapI; split_ifs <;> omega

def swapF (n : ℕ) (i : Fin (n + n)) : Fin (n + n) := ⟨swapI n i.val, swapI_lt i.val i.isLt⟩

theorem swapF_castAdd (p : Fin n) : swapF n (Fin.castAdd n p) = Fin.natAdd n p := by
  ext; simp [swapF, swapI]
theorem swapF_natAdd (l : Fin n) : swapF n (Fin.natAdd n l) = Fin.castAdd n l := by
  ext; simp [swapF, swapI]

def tgate (n : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (swapI n)⟩

def transpose (n : ℕ) (C : Circuit) : Circuit := ⟨C.gates.map (tgate n), swapI n C.output⟩

theorem transpose_len (C : Circuit) : (transpose n C).gates.length = C.gates.length := by simp [transpose]

theorem transpose_gateAt (C : Circuit) {k : ℕ} (hk : k < C.gates.length) :
    gateAt (transpose n C) k = tgate n (gateAt C k) := by
  unfold gateAt transpose
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
  rfl

def TRel (n : ℕ) (a b : List Bool) : Prop :=
  a.length = b.length ∧ n + n ≤ a.length ∧ ∀ i, b.getD (swapI n i) false = a.getD i false

theorem trel_step (a b : List Bool) (g : Gate) (h : TRel n a b) :
    TRel n (LiftLean.Del.step a g) (LiftLean.Del.step b (tgate n g)) := by
  obtain ⟨hl, hN, hv⟩ := h
  have hev : (tgate n g).op.eval ((tgate n g).inputs.map fun i => b.getD i false) =
      g.op.eval (g.inputs.map fun i => a.getD i false) := by
    simp only [tgate, List.map_map]
    congr 1; apply List.map_congr_left; intro i _; exact hv i
  unfold LiftLean.Del.step
  rw [hev]
  refine ⟨by simp [hl], by simp; omega, ?_⟩
  intro i
  rcases Nat.lt_trichotomy i a.length with h1 | h1 | h1
  · have hs : swapI n i < b.length := by unfold swapI; split_ifs <;> omega
    rw [LiftLean.Del.getD_append_left _ _ _ hs, LiftLean.Del.getD_append_left _ _ _ h1, hv]
  · have hs : swapI n i = b.length := by unfold swapI; split_ifs <;> omega
    rw [hs, LiftLean.Del.getD_append_singleton_last, h1, LiftLean.Del.getD_append_singleton_last]
  · have hs : swapI n i > b.length := by unfold swapI; split_ifs <;> omega
    rw [LiftLean.Del.getD_oob _ _ (by simp; omega), LiftLean.Del.getD_oob _ _ (by simp; omega)]

theorem trel_fold (gs : List Gate) : ∀ a b : List Bool, TRel n a b →
    TRel n (gs.foldl LiftLean.Del.step a) ((gs.map (tgate n)).foldl LiftLean.Del.step b) := by
  induction gs with
  | nil => intro a b h; simpa using h
  | cons g gs ih =>
    intro a b h
    simp only [List.foldl_cons, List.map_cons]
    exact ih _ _ (trel_step a b g h)

theorem wv_transpose (C : Circuit) (x : Fin (n + n) → Bool) (w : ℕ) :
    wv (n + n) (transpose n C) x (swapI n w) = wv (n + n) C (fun i => x (swapF n i)) w := by
  have h0 : TRel n (List.ofFn fun i => x (swapF n i)) (List.ofFn x) := by
    refine ⟨by simp, by simp, ?_⟩
    intro i
    by_cases hi : i < n + n
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      rw [dif_pos (swapI_lt i hi), dif_pos hi]
      rfl
    · rw [swapI_ge i (by omega), LiftLean.Del.getD_oob _ _ (by simp; omega), LiftLean.Del.getD_oob _ _ (by simp; omega)]
  have := (trel_fold C.gates _ _ h0).2.2 w
  unfold wv
  rw [LiftLean.Del.wires_eq', LiftLean.Del.wires_eq']
  exact this

theorem transpose_AO (C : Circuit) (hC : IsAO2 (n + n) C) : IsAO2 (n + n) (transpose n C) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    simp only [transpose, List.mem_map] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    exact hC.1 g0 hg0
  · intro k hk i hi
    rw [transpose_len] at hk
    rw [transpose_gateAt C hk] at hi
    simp only [tgate, List.mem_map] at hi
    obtain ⟨i0, hi0, rfl⟩ := hi
    exact swapI_le i0 _ (by omega) (hC.2.1 k hk i0 hi0)
  · intro g hg
    simp only [transpose, List.mem_map] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    simp [tgate, hC.2.2 g0 hg0]

theorem transpose_op1 (C : Circuit) (hC : IsAO2 (n + n) C) {k : ℕ} (hk : k < C.gates.length) :
    op1 (transpose n C) k = swapI n (op1 C k) := by
  unfold op1; rw [transpose_gateAt C hk]; simp only [tgate]; rw [inputs_eq hC hk]; rfl
theorem transpose_op2 (C : Circuit) (hC : IsAO2 (n + n) C) {k : ℕ} (hk : k < C.gates.length) :
    op2 (transpose n C) k = swapI n (op2 C k) := by
  unfold op2; rw [transpose_gateAt C hk]; simp only [tgate]; rw [inputs_eq hC hk]; rfl
theorem transpose_op (C : Circuit) {k : ℕ} (hk : k < C.gates.length) :
    (gateAt (transpose n C) k).op = (gateAt C k).op := by rw [transpose_gateAt C hk]; rfl

theorem rowR_swap : (fun i => rowR n (swapF n i)) =
    Fin.addCases (motive := fun _ => Bool) (fun _ => true) (fun _ => false) := by
  funext i
  refine Fin.addCases (motive := fun i => rowR n (swapF n i) =
    Fin.addCases (motive := fun _ => Bool) (fun _ => true) (fun _ => false) i) (fun p => ?_) (fun l => ?_) i
  · rw [swapF_castAdd, rowR_natAdd, Fin.addCases_left]
  · rw [swapF_natAdd, rowR_castAdd, Fin.addCases_right]

theorem negRow_swap (E : Finset (Fin n × Fin n)) (l : Fin n) :
    (fun i => negRow (E.image Prod.swap) l (swapF n i)) =
    Fin.addCases (motive := fun _ => Bool) (fun q => decide ((q, l) ∉ E)) (fun l' => decide (l' = l)) := by
  funext i
  refine Fin.addCases (motive := fun i => negRow (E.image Prod.swap) l (swapF n i) =
    Fin.addCases (motive := fun _ => Bool) (fun q => decide ((q, l) ∉ E)) (fun l' => decide (l' = l)) i)
    (fun q => ?_) (fun l' => ?_) i
  · rw [swapF_castAdd, Fin.addCases_left]
    simp only [negRow, Fin.addCases_right]
    by_cases hql : (q, l) ∈ E
    · have : (l, q) ∈ E.image Prod.swap := Finset.mem_image.2 ⟨(q, l), hql, rfl⟩
      simp [this, hql]
    · have : (l, q) ∉ E.image Prod.swap := by
        intro h; obtain ⟨⟨a, b⟩, hab, he⟩ := Finset.mem_image.1 h
        simp only [Prod.swap_prod_mk, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he; exact hql hab
      simp [this, hql]
  · rw [swapF_natAdd, Fin.addCases_right]
    simp only [negRow, Fin.addCases_left]

end LiftLean

namespace LiftLean
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open Classical

theorem lift_lines_conv {n : ℕ} (E : Finset (Fin n × Fin n)) (C : Circuit) (hC : IsAO2 (n + n) C)
    (hL : (∀ j < C.size, ∀ a b : ℕ, (gateAt C j).inputs = [a, b] →
            (gateAt C j).op = GateOp.and →
              (C.wires (List.ofFn (Fin.addCases (motive := fun _ => Bool) (fun _ : Fin n => true) (fun _ : Fin n => false)))).getD a false = true ∨
              (C.wires (List.ofFn (Fin.addCases (motive := fun _ => Bool) (fun _ : Fin n => true) (fun _ : Fin n => false)))).getD b false = true) ∧
          (∀ j < C.size, ∀ a b : ℕ, (gateAt C j).inputs = [a, b] →
            (gateAt C j).op = GateOp.or → ∀ u ∈ [a, b],
              (C.wires (List.ofFn (Fin.addCases (motive := fun _ => Bool) (fun _ : Fin n => true) (fun _ : Fin n => false)))).getD u false = false →
              ((C.wires (List.ofFn (Fin.addCases (motive := fun _ => Bool) (fun _ : Fin n => true) (fun _ : Fin n => false)))).getD a false = true ∨
               (C.wires (List.ofFn (Fin.addCases (motive := fun _ => Bool) (fun _ : Fin n => true) (fun _ : Fin n => false)))).getD b false = true) →
              ∀ y ∈ List.ofFn (fun l : Fin n => Fin.addCases (motive := fun _ => Bool)
                (fun q => decide ((q, l) ∉ E)) (fun l' => decide (l' = l))),
              (C.wires (List.ofFn y)).getD u false = false)) :
    @AndOK n (transpose n C) ∧ Safe (E.image Prod.swap) (transpose n C) := by
  have hR : ∀ v, wv (n + n) (transpose n C) (rowR n) (swapI n v) =
      (C.wires (List.ofFn (Fin.addCases (motive := fun _ => Bool) (fun _ : Fin n => true) (fun _ : Fin n => false)))).getD v false := by
    intro v; rw [wv_transpose, rowR_swap]; rfl
  refine ⟨?_, ?_⟩
  · intro k hk ho
    rw [transpose_len] at hk
    rw [transpose_op C hk] at ho
    rw [transpose_op1 C hC hk, transpose_op2 C hC hk, hR, hR]
    exact hL.1 k hk _ _ (inputs_eq hC hk) ho
  · intro k hk ho u hu huR hone l
    rw [transpose_len] at hk
    rw [transpose_op C hk] at ho
    rw [transpose_op1 C hC hk, transpose_op2 C hC hk] at hu hone
    rw [hR, hR] at hone
    rcases hu with rfl | rfl
    · rw [hR] at huR
      rw [wv_transpose, negRow_swap]
      exact hL.2 k hk _ _ (inputs_eq hC hk) ho _ (by simp) huR hone _ (List.mem_ofFn.2 ⟨l, rfl⟩)
    · rw [hR] at huR
      rw [wv_transpose, negRow_swap]
      exact hL.2 k hk _ _ (inputs_eq hC hk) ho _ (by simp) huR hone _ (List.mem_ofFn.2 ⟨l, rfl⟩)

theorem hLift_proof : ∀ (n : ℕ) (E : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) (C : Circuit),
      (∀ a b c d : Fin n, a ≠ b → c ≠ d →
        ¬((a, c) ∈ E ∧ (a, d) ∈ E ∧ (b, c) ∈ E ∧ (b, d) ∈ E)) →
      (∀ p : Fin n, (p, π p) ∈ E) →
      PEqualNP.TopForm.IsAO2 (n + n) C →
      (∀ x : Fin (n + n) → Bool, PEqualNP.MetaComplexity.circuitFun (n + n) C x =
        decide (∃ p l : Fin n, (p, l) ∈ E ∧ x (Fin.castAdd n p) = true ∧
          x (Fin.natAdd n l) = true)) →
      (let val := fun (x : Fin (n + n) → Bool) (w : ℕ) => (C.wires (List.ofFn x)).getD w false
       let lift := fun (R : Fin (n + n) → Bool) (neg : List (Fin (n + n) → Bool)) =>
         (∀ j < C.size, ∀ a b : ℕ, (gateAt C j).inputs = [a, b] →
            (gateAt C j).op = GateOp.and → val R a = true ∨ val R b = true) ∧
         (∀ j < C.size, ∀ a b : ℕ, (gateAt C j).inputs = [a, b] →
            (gateAt C j).op = GateOp.or → ∀ u ∈ [a, b], val R u = false →
              (val R a = true ∨ val R b = true) → ∀ y ∈ neg, val y u = false)
       lift (Fin.addCases (motive := fun _ => Bool) (fun _ => false) (fun _ => true))
           (List.ofFn fun p : Fin n => Fin.addCases (motive := fun _ => Bool)
             (fun q => decide (q = p)) (fun l => decide ((p, l) ∉ E))) ∨
       lift (Fin.addCases (motive := fun _ => Bool) (fun _ => true) (fun _ => false))
           (List.ofFn fun l : Fin n => Fin.addCases (motive := fun _ => Bool)
             (fun q => decide ((q, l) ∉ E)) (fun l' => decide (l' = l)))) →
      E.card + n ≤ C.size + 1 := by
  intro n E π C hc4 hπ hC hfun hL
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : E = ∅ := Finset.eq_empty_of_forall_notMem (fun e _ => Fin.elim0 e.1)
    simp [this]
  have hSC := exact_slice E C hfun
  have hout := exact_out E C hSC ⟨0, hn⟩ (π ⟨0, hn⟩) (hπ _)
  dsimp only at hL
  rcases hL with hL | hL
  · obtain ⟨hA, hS⟩ := lift_points_conv E C hC hL
    exact core_points E π hc4 hπ C hC hSC hA hS hout
  · obtain ⟨hA, hS⟩ := lift_lines_conv E C hC hL
    have hT := transpose_AO C hC
    have hfunT : ∀ x : Fin (n + n) → Bool, PEqualNP.MetaComplexity.circuitFun (n + n) (transpose n C) x =
        decide (∃ p l : Fin n, (p, l) ∈ E.image Prod.swap ∧ x (Fin.castAdd n p) = true ∧
          x (Fin.natAdd n l) = true) := by
      intro x
      rw [circuitFun_eq]
      have : (transpose n C).output = swapI n C.output := rfl
      rw [this, wv_transpose, ← circuitFun_eq, hfun]
      congr 1
      apply propext
      constructor
      · rintro ⟨p, l, hpl, hp, hl⟩
        rw [swapF_castAdd] at hp; rw [swapF_natAdd] at hl
        exact ⟨l, p, Finset.mem_image.2 ⟨(p, l), hpl, rfl⟩, hl, hp⟩
      · rintro ⟨a, b, hab, ha, hb⟩
        obtain ⟨⟨p, l⟩, hpl, he⟩ := Finset.mem_image.1 hab
        simp only [Prod.swap_prod_mk, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨p, l, hpl, by rw [swapF_castAdd]; exact hb, by rw [swapF_natAdd]; exact ha⟩
    have hSCT := exact_slice (E.image Prod.swap) (transpose n C) hfunT
    have hmem : ∀ a b, (a, b) ∈ E.image Prod.swap ↔ (b, a) ∈ E := by
      intro a b
      constructor
      · intro h
        obtain ⟨⟨p, l⟩, hpl, he⟩ := Finset.mem_image.1 h
        simp only [Prod.swap_prod_mk, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he; exact hpl
      · intro h; exact Finset.mem_image.2 ⟨(b, a), h, rfl⟩
    have hc4' : ∀ a b c d : Fin n, a ≠ b → c ≠ d → ¬((a, c) ∈ E.image Prod.swap ∧ (a, d) ∈ E.image Prod.swap ∧
        (b, c) ∈ E.image Prod.swap ∧ (b, d) ∈ E.image Prod.swap) := by
      intro a b c d hab hcd h
      rw [hmem, hmem, hmem, hmem] at h
      exact hc4 c d a b hcd hab ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩
    have hπ' : ∀ l : Fin n, (l, π.symm l) ∈ E.image Prod.swap := by
      intro l; rw [hmem]; have := hπ (π.symm l); rwa [Equiv.apply_symm_apply] at this
    have hoT := exact_out (E.image Prod.swap) (transpose n C) hSCT ⟨0, hn⟩ (π.symm ⟨0, hn⟩) (hπ' _)
    have key := core_points (E.image Prod.swap) π.symm hc4' hπ' (transpose n C) hT hSCT hA hS hoT
    rw [Finset.card_image_of_injective _ Prod.swap_injective, transpose_len] at key
    exact key

end LiftLean

namespace LiftLean
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open Classical

theorem R_true {n : ℕ} : (fun i : Fin (n + n) => decide (n ≤ i.val) == true) = rowR n := by
  funext i
  refine Fin.addCases (motive := fun i => (decide (n ≤ i.val) == true) = rowR n i) (fun p => ?_) (fun l => ?_) i
  · rw [rowR_castAdd]; simp
  · rw [rowR_natAdd]; simp

theorem R_false {n : ℕ} : (fun i : Fin (n + n) => decide (n ≤ i.val) == false) =
    Fin.addCases (motive := fun _ => Bool) (fun _ : Fin n => true) (fun _ : Fin n => false) := by
  funext i
  refine Fin.addCases (motive := fun i => (decide (n ≤ i.val) == false) =
    Fin.addCases (motive := fun _ => Bool) (fun _ : Fin n => true) (fun _ : Fin n => false) i) (fun p => ?_) (fun l => ?_) i
  · rw [Fin.addCases_left]; simp
  · rw [Fin.addCases_right]; simp

theorem compact_to_old {n : ℕ} (C : Circuit) (hC : IsAO2 (n + n) C) (R : Fin (n + n) → Bool) (N : Fin n → Fin (n + n) → Bool)
    (h : ∀ g ∈ C.gates, ∀ a b : ℕ, g.inputs = [a, b] →
        (g.op.eval [false, true] || (C.wires (List.ofFn R)).getD a false || (C.wires (List.ofFn R)).getD b false) = true ∧
        (g.op.eval [false, true] = true → (C.wires (List.ofFn R)).getD a false ≠ (C.wires (List.ofFn R)).getD b false →
          ∀ q : Fin n, (C.wires (List.ofFn (N q))).getD (if (C.wires (List.ofFn R)).getD a false then b else a) false = false)) :
    (∀ j < C.size, ∀ a b : ℕ, (gateAt C j).inputs = [a, b] →
        (gateAt C j).op = GateOp.and →
          (C.wires (List.ofFn R)).getD a false = true ∨ (C.wires (List.ofFn R)).getD b false = true) ∧
    (∀ j < C.size, ∀ a b : ℕ, (gateAt C j).inputs = [a, b] →
        (gateAt C j).op = GateOp.or → ∀ u ∈ [a, b], (C.wires (List.ofFn R)).getD u false = false →
          ((C.wires (List.ofFn R)).getD a false = true ∨ (C.wires (List.ofFn R)).getD b false = true) →
          ∀ y ∈ List.ofFn N, (C.wires (List.ofFn y)).getD u false = false) := by
  refine ⟨fun j hj a b hin ho => ?_, fun j hj a b hin ho u hu huR hone y hy => ?_⟩
  · have h1 := (h _ (gateAt_mem hj) a b hin).1
    rw [ho] at h1
    simp only [GateOp.eval, List.all_cons, List.all_nil, id, Bool.false_and, Bool.false_or, Bool.or_eq_true] at h1
    exact h1
  · have h2 := (h _ (gateAt_mem hj) a b hin).2
    rw [ho] at h2
    have hev : GateOp.or.eval [false, true] = true := by simp [GateOp.eval]
    obtain ⟨q, rfl⟩ := List.mem_ofFn.1 hy
    have hne : (C.wires (List.ofFn R)).getD a false ≠ (C.wires (List.ofFn R)).getD b false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> rcases hone with h | h <;> simp_all
    have key := h2 hev hne q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · rw [huR] at key; simpa using key
    · have ha : (C.wires (List.ofFn R)).getD a false = true := by
        rcases hone with h' | h'
        · exact h'
        · rw [huR] at h'; exact absurd h' (by simp)
      rw [ha] at key; simpa using key

theorem hLift_compact : ∀ (n : ℕ) (E : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit),
      (∀ a b c d : Fin n, a ≠ b → c ≠ d → ¬((a, c) ∈ E ∧ (a, d) ∈ E ∧ (b, c) ∈ E ∧ (b, d) ∈ E)) →
      (∀ p : Fin n, (p, π p) ∈ E) → PEqualNP.TopForm.IsAO2 (n + n) C →
      (∀ x : Fin (n + n) → Bool, PEqualNP.MetaComplexity.circuitFun (n + n) C x =
        decide (∃ p l : Fin n, (p, l) ∈ E ∧ x (Fin.castAdd n p) = true ∧ x (Fin.natAdd n l) = true)) →
      (∃ s : Bool, ∀ g ∈ C.gates, ∀ a b : ℕ, g.inputs = [a, b] →
        let v := fun (x : Fin (n + n) → Bool) (w : ℕ) => (C.wires (List.ofFn x)).getD w false
        let R := fun i : Fin (n + n) => decide (n ≤ i.val) == s
        (g.op.eval [false, true] || v R a || v R b) = true ∧
        (g.op.eval [false, true] = true → v R a ≠ v R b → ∀ q : Fin n,
          v (Fin.addCases (fun p => decide (if s then p = q else (p, q) ∉ E))
            (fun l => decide (if s then (q, l) ∉ E else l = q))) (if v R a then b else a) = false)) → E.card + n ≤ C.size + 1 := by
  intro n E π C hc4 hπ hC hfun hL
  apply hLift_proof n E π C hc4 hπ hC hfun
  obtain ⟨s, hs⟩ := hL
  cases s
  · right
    have h := compact_to_old (n := n) C hC _
      (fun l : Fin n => Fin.addCases (motive := fun _ => Bool) (fun q => decide ((q, l) ∉ E)) (fun l' => decide (l' = l)))
      (by
        intro g hg a b hin
        have := hs g hg a b hin
        simp only [R_false] at this
        simpa using this)
    rw [← R_false] at h ⊢
    simpa [R_false] using h
  · left
    have h := compact_to_old (n := n) C hC _
      (fun p : Fin n => Fin.addCases (motive := fun _ => Bool) (fun q => decide (q = p)) (fun l => decide ((p, l) ∉ E)))
      (by
        intro g hg a b hin
        have := hs g hg a b hin
        simp only [R_true] at this
        simpa using this)
    simpa [R_true, rowR] using h

end LiftLean

namespace LiftLean.Del
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm

theorem getD_append_singleton (w : List Bool) (b : Bool) (i : ℕ) (hi : i ≠ w.length) :
    (w ++ [b]).getD i false = w.getD i false := by
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · exact getD_append_left w [b] i h
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega : (w ++ [b]).length ≤ i),
      List.getElem?_eq_none (by omega : w.length ≤ i)]

theorem fold_agree (m : ℕ) (gs : List Gate) (hgs : ∀ g ∈ gs, m ∉ g.inputs) :
    ∀ a b : List Bool, a.length = b.length → (∀ i, i ≠ m → a.getD i false = b.getD i false) →
      (gs.foldl step a).length = (gs.foldl step b).length ∧
      ∀ i, i ≠ m → (gs.foldl step a).getD i false = (gs.foldl step b).getD i false := by
  induction gs with
  | nil => intro a b hl hab; exact ⟨hl, hab⟩
  | cons g gs ih =>
    intro a b hl hab
    simp only [List.foldl_cons]
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
    · simp [step, hl]
    · have hv : g.op.eval (g.inputs.map fun i => a.getD i false) =
          g.op.eval (g.inputs.map fun i => b.getD i false) := by
        congr 1
        apply List.map_congr_left
        intro i hi
        exact hab i (fun e => hgs g (by simp) (e ▸ hi))
      intro i hi
      unfold step
      by_cases hia : i = a.length
      · subst hia
        rw [getD_append_singleton_last, hl, getD_append_singleton_last]
        exact hv
      · rw [getD_append_singleton _ _ _ hia, getD_append_singleton _ _ _ (by rw [← hl]; exact hia)]
        exact hab i hi

theorem set_unread_fun (n : ℕ) (C : Circuit) (h : ℕ) (X : Gate) (hh : h < C.gates.length)
    (hun : ∀ j < C.gates.length, n + h ∉ (gateAt C j).inputs) (ho : C.output ≠ n + h) :
    circuitFun n ⟨C.gates.set h X, C.output⟩ = circuitFun n C := by
  funext x
  unfold circuitFun Circuit.eval
  simp only [wires_eq']
  have hw0l : (List.ofFn x).length = n := by simp
  have hgk : C.gates[h]? = some C.gates[h] := List.getElem?_eq_getElem hh
  have hsk : (C.gates.set h X)[h]? = some X := by simp [List.getElem?_set, hh]
  rw [foldl_split C.gates h _ hgk, foldl_split (C.gates.set h X) h X hsk,
    List.take_set_of_le (le_refl h), List.drop_set_of_lt (Nat.lt_succ_self h)]
  have hl := take_fold_length C.gates h hh (List.ofFn x)
  set Wp := (C.gates.take h).foldl step (List.ofFn x)
  have hall : ∀ g ∈ C.gates.drop (h + 1), n + h ∉ g.inputs := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_drop hg)
    have := hun j hj
    rwa [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at this
  have := fold_agree (n + h) _ hall (step Wp X) (step Wp C.gates[h]) (by simp [step]) (by
    intro i hi
    unfold step
    rw [getD_append_singleton _ _ _ (by omega), getD_append_singleton _ _ _ (by omega)])
  exact this.2 _ ho

theorem gateAt_set (C : Circuit) (o h : ℕ) (X : Gate) (hh : h < C.gates.length) (j : ℕ) :
    gateAt ⟨C.gates.set h X, o⟩ j = if j = h then X else gateAt C j := by
  unfold gateAt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hj : j = h
  · subst hj; simp [hh]
  · simp [Ne.symm hj, hj]

theorem isAO2_set (n : ℕ) (C : Circuit) (o h : ℕ) (X : Gate) (hC : IsAO2 n C)
    (hh : h < C.gates.length) (hop : X.op = GateOp.and ∨ X.op = GateOp.or)
    (hl : X.inputs.length = 2) (hr : ∀ i ∈ X.inputs, i < n + h) :
    IsAO2 n ⟨C.gates.set h X, o⟩ := by
  refine ⟨fun g hg => ?_, fun j hj => ?_, fun g hg => ?_⟩
  · rcases List.mem_or_eq_of_mem_set hg with h1 | h1
    · exact hC.1 g h1
    · subst h1; exact hop
  · rw [gateAt_set C o h X hh j]
    simp only [List.length_set] at hj
    split_ifs with h1
    · subst h1; exact hr
    · exact hC.2.1 j hj
  · rcases List.mem_or_eq_of_mem_set hg with h1 | h1
    · exact hC.2.2 g h1
    · subst h1; exact hl

end LiftLean.Del

namespace LiftLean
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open Classical

variable {n : ℕ}

def SliceAgree (E : Finset (Fin n × Fin n)) (C : Circuit) (a b : ℕ) : Prop :=
  wv (n + n) C (rowR n) a = wv (n + n) C (rowR n) b ∧
  (∀ p, wv (n + n) C (negRow E p) a = wv (n + n) C (negRow E p) b) ∧
  (∀ p l, (p, l) ∈ E → wv (n + n) C (edgeRow p l) a = wv (n + n) C (edgeRow p l) b)

inductive SliceStep (E : Finset (Fin n × Fin n)) : Circuit → Circuit → Prop
  | merge {C : Circuit} (k u : ℕ) : k < C.gates.length → u < n + n + k → SliceAgree E C (n + n + k) u →
      SliceStep E C (Del.del (n + n) k u C)
  | kill {C : Circuit} (k : ℕ) : k < C.gates.length → (∀ j < C.gates.length, n + n + k ∉ (gateAt C j).inputs) →
      C.output ≠ n + n + k → 0 < n → SliceStep E C ⟨C.gates.set k ⟨GateOp.or, [0, 0]⟩, C.output⟩

theorem slice_step_ok (E : Finset (Fin n × Fin n)) {C D : Circuit} (hC : IsAO2 (n + n) C)
    (hSC : SliceCorrect E C) (h : SliceStep E C D) :
    IsAO2 (n + n) D ∧ SliceCorrect E D ∧ D.gates.length ≤ C.gates.length := by
  cases h with
  | merge k u hk hu hag =>
    have hpre : ∀ g ∈ C.gates.take k, ∀ i ∈ g.inputs, i < n + n + k := by
      intro g hg i hi
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
      rw [List.getElem_take] at hi
      have hjl : j < k := by simp at hj; omega
      have hj' : j < C.gates.length := by simp at hj; omega
      have := Del.readsBack_get (n + n) C hC.2.1 j _ (List.getElem?_eq_getElem hj') i hi
      omega
    have hout : ∀ x : Fin (n + n) → Bool, wv (n + n) C x (n + n + k) = wv (n + n) C x u →
        wv (n + n) (Del.del (n + n) k u C) x (Del.del (n + n) k u C).output = wv (n + n) C x C.output := by
      intro x hx
      exact Del.del_wire (n + n) k u C hk hu hpre (List.ofFn x) (by simp) hx C.output
    refine ⟨Del.del_AO _ _ _ _ hC hu, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro p l hpl; rw [hout _ (hag.2.2 p l hpl)]; exact hSC.1 p l hpl
    · rw [hout _ hag.1]; exact hSC.2.1
    · intro p; rw [hout _ (hag.2.1 p)]; exact hSC.2.2 p
    · have := Del.del_length (n + n) k u C hk; omega
  | kill k hk hun hno hn =>
    have hfun := Del.set_unread_fun (n + n) C k ⟨GateOp.or, [0, 0]⟩ hk hun hno
    have hout : ∀ x : Fin (n + n) → Bool, wv (n + n) ⟨C.gates.set k ⟨GateOp.or, [0, 0]⟩, C.output⟩ x C.output =
        wv (n + n) C x C.output := fun x => congrFun hfun x
    refine ⟨Del.isAO2_set (n + n) C C.output k _ hC hk (Or.inr rfl) rfl (by intro i hi; simp at hi; omega),
      ⟨?_, ?_, ?_⟩, by simp⟩
    · intro p l hpl
      have := hout (edgeRow p l); simp only at this ⊢; rw [this]; exact hSC.1 p l hpl
    · have := hout (rowR n); simp only at this ⊢; rw [this]; exact hSC.2.1
    · intro p; have := hout (negRow E p); simp only at this ⊢; rw [this]; exact hSC.2.2 p

theorem slice_steps_ok (E : Finset (Fin n × Fin n)) {C D : Circuit} (h : Relation.ReflTransGen (SliceStep E) C D)
    (hC : IsAO2 (n + n) C) (hSC : SliceCorrect E C) :
    IsAO2 (n + n) D ∧ SliceCorrect E D ∧ D.gates.length ≤ C.gates.length := by
  induction h with
  | refl => exact ⟨hC, hSC, le_refl _⟩
  | tail _ hstep ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨g1, g2, g3⟩ := slice_step_ok E h1 h2 hstep
    exact ⟨g1, g2, le_trans g3 h3⟩

theorem repair_bound (E : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n))
    (hc4 : ∀ a b c d : Fin n, a ≠ b → c ≠ d → ¬((a, c) ∈ E ∧ (a, d) ∈ E ∧ (b, c) ∈ E ∧ (b, d) ∈ E))
    (hπ : ∀ p, (p, π p) ∈ E) (C D : Circuit) (hC : IsAO2 (n + n) C) (hSC : SliceCorrect E C)
    (hsteps : Relation.ReflTransGen (SliceStep E) C D) (hA : @AndOK n D) (hS : Safe E D) :
    E.card + n ≤ C.gates.length + 1 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : E = ∅ := Finset.eq_empty_of_forall_notMem (fun e _ => Fin.elim0 e.1)
    simp [this]
  obtain ⟨hD, hDSC, hlen⟩ := slice_steps_ok E hsteps hC hSC
  have hout := exact_out E D hDSC ⟨0, hn⟩ (π ⟨0, hn⟩) (hπ _)
  have := core_points E π hc4 hπ D hD hDSC hA hS hout
  omega

theorem repair_bound_exact (E : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n))
    (hc4 : ∀ a b c d : Fin n, a ≠ b → c ≠ d → ¬((a, c) ∈ E ∧ (a, d) ∈ E ∧ (b, c) ∈ E ∧ (b, d) ∈ E))
    (hπ : ∀ p, (p, π p) ∈ E) (C D : Circuit) (hC : IsAO2 (n + n) C)
    (hfun : ∀ x : Fin (n + n) → Bool, PEqualNP.MetaComplexity.circuitFun (n + n) C x =
      decide (∃ p l : Fin n, (p, l) ∈ E ∧ x (Fin.castAdd n p) = true ∧ x (Fin.natAdd n l) = true))
    (hsteps : Relation.ReflTransGen (SliceStep E) C D) (hA : @AndOK n D) (hS : Safe E D) :
    E.card + n ≤ C.gates.length + 1 :=
  repair_bound E π hc4 hπ C D hC (exact_slice E C hfun) hsteps hA hS

end LiftLean

namespace LiftLean
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open Classical

variable {n : ℕ} {C : Circuit}

def IsCover (E : Finset (Fin n × Fin n)) (P L : Finset (Fin n)) : Prop := ∀ e ∈ E, e.1 ∈ P ∨ e.2 ∈ L

noncomputable def tau (E : Finset (Fin n × Fin n)) : ℕ :=
  sInf {k | ∃ P L : Finset (Fin n), IsCover E P L ∧ P.card + L.card = k}

theorem tau_le (E : Finset (Fin n × Fin n)) {P L : Finset (Fin n)} (h : IsCover E P L) :
    tau E ≤ P.card + L.card :=
  Nat.sInf_le ⟨P, L, h, rfl⟩

theorem tau_spec (E : Finset (Fin n × Fin n)) : ∃ P L : Finset (Fin n), IsCover E P L ∧ P.card + L.card = tau E :=
  Nat.sInf_mem (s := {k | ∃ P L : Finset (Fin n), IsCover E P L ∧ P.card + L.card = k})
    ⟨_, Finset.univ, ∅, fun _ _ => Or.inl (Finset.mem_univ _), rfl⟩

noncomputable def nI (E : Finset (Fin n × Fin n)) : ℕ :=
  (Finset.univ.filter (fun p : Fin n => ∃ l, (p, l) ∈ E)).card

theorem filters_tau (E : Finset (Fin n × Fin n))
    (hc4 : ∀ a b c d : Fin n, a ≠ b → c ≠ d → ¬((a, c) ∈ E ∧ (a, d) ∈ E ∧ (b, c) ∈ E ∧ (b, d) ∈ E))
    (hC : IsAO2 (n + n) C) (hP : Pure n C) (hSC : SliceCorrect E C) :
    ∃ P L : Finset (Fin n), IsCover E P L ∧ P.card + L.card ≤ ((Finset.range C.gates.length).filter
      (fun j => (gateAt C j).op = GateOp.and ∧ wv (n + n) C (rowR n) (n + n + j) = false)).card := by
  have hoR : wv (n + n) C (rowR n) C.output = false := hSC.2.1
  have hpt : ∀ p, wv (n + n) C (ptRow p) C.output = false := by
    intro p
    by_contra h
    have := mono hC _ _ (ptRow_le_neg E p) _ (by simpa using h)
    rw [hSC.2.2 p] at this; exact absurd this (by simp)
  have hedge_in : ∀ p l, wv (n + n) C (edgeRow p l) C.output = true → (p, l) ∈ E := by
    intro p l h
    by_contra hpl
    have := mono hC _ _ (edge_le_neg E p l hpl) _ h
    rw [hSC.2.2 p] at this; exact absurd this (by simp)
  
  have hex : ∀ e : Fin n × Fin n, ∃ j u A, e ∈ E → IsFilter n C j u A ∧ wv (n + n) C (ptRow e.1) u = true ∧
      wv (n + n) C (lnRow e.2) A = true ∧ wv (n + n) (force C j) (lnRow e.2) C.output = true := by
    intro e
    by_cases he : e ∈ E
    · rcases decomp hC hP e.1 e.2 C.output hoR (hSC.1 e.1 e.2 he) with h | ⟨j, u, A, h⟩
      · rw [hpt e.1] at h; exact absurd h (by simp)
      · exact ⟨j, u, A, fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => absurd h he⟩
  choose J U A hJ using hex
  
  have huniq : ∀ e f, e ∈ E → f ∈ E → J e = J f → U e = U f ∧ A e = A f := by
    intro e f he hf hef
    obtain ⟨_, _, h1, h2, h3⟩ := (hJ e he).1
    obtain ⟨_, _, h1', h2', h3'⟩ := (hJ f hf).1
    rw [← hef] at h1'
    rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases h1' with ⟨e1', e2'⟩ | ⟨e1', e2'⟩
    · exact ⟨e1.trans e1'.symm, e2.trans e2'.symm⟩
    · exfalso; rw [e1, ← e2'] at h2; rw [h2] at h3'; exact absurd h3' (by simp)
    · exfalso; rw [e1, ← e2'] at h2; rw [h2] at h3'; exact absurd h3' (by simp)
    · exact ⟨e1.trans e1'.symm, e2.trans e2'.symm⟩
  
  have hrect : ∀ e f, e ∈ E → f ∈ E → J e = J f → (e.1, f.2) ∈ E := by
    intro e f he hf hef
    obtain ⟨_, hA⟩ := huniq e f he hf hef
    have hff := hJ f hf
    rw [← hef] at hff
    exact hedge_in _ _ (decomp_conv hC hP (hJ e he).1 e.1 f.2 (hJ e he).2.1 (by rw [hA]; exact hff.2.2.1) hff.2.2.2)
  
  obtain ⟨c, hc⟩ : ∃ c : Fin n × Fin n → Fin n ⊕ Fin n, ∀ e, c e =
      if (∀ f ∈ E, J f = J e → f.1 = e.1) then Sum.inl e.1 else Sum.inr e.2 := ⟨_, fun _ => rfl⟩
  have hcJ : ∀ e f, e ∈ E → f ∈ E → J e = J f → c e = c f := by
    intro e f he hf hef
    rw [hc e, hc f]
    by_cases h : ∀ g ∈ E, J g = J e → g.1 = e.1
    · have h' : ∀ g ∈ E, J g = J f → g.1 = f.1 := fun g hg hgf =>
        (h g hg (hgf.trans hef.symm)).trans (h f hf hef.symm).symm
      rw [if_pos h, if_pos h', h f hf hef.symm]
    · have h' : ¬ ∀ g ∈ E, J g = J f → g.1 = f.1 := fun h' =>
        h (fun g hg hge => (h' g hg (hge.trans hef)).trans (h' e he hef).symm)
      rw [if_neg h, if_neg h']
      push_neg at h
      obtain ⟨g, hg, hge, hne⟩ := h
      by_contra hl
      have hl' : e.2 ≠ f.2 := fun h2 => hl (by rw [h2])
      exact hc4 e.1 g.1 e.2 f.2 (Ne.symm hne) hl' ⟨hrect e e he he rfl, hrect e f he hf hef,
        hrect g e hg he hge, hrect g f hg hf (hge.trans hef)⟩
  refine ⟨(E.image c).toLeft, (E.image c).toRight, ?_, ?_⟩
  · intro e he
    have hm : c e ∈ E.image c := Finset.mem_image_of_mem c he
    rw [hc e] at hm
    split_ifs at hm
    · left; exact Finset.mem_toLeft.2 hm
    · right; exact Finset.mem_toRight.2 hm
  · rw [Finset.card_toLeft_add_card_toRight]
    calc (E.image c).card ≤ (E.image J).card := by
          apply Finset.card_le_card_of_forall_subsingleton (fun x j => ∃ e ∈ E, J e = j ∧ c e = x)
          · intro x hx
            obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
            exact ⟨J e, Finset.mem_image_of_mem J he, e, he, rfl, rfl⟩
          · intro j _ x hx y hy
            simp only [Set.mem_setOf_eq] at hx hy
            obtain ⟨_, e, he, hej, rfl⟩ := hx
            obtain ⟨_, f, hf, hfj, rfl⟩ := hy
            exact hcJ e f he hf (hej.trans hfj.symm)
      _ ≤ _ := by
          apply Finset.card_le_card
          intro j hj
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hj
          obtain ⟨hj, ho, _, h4, _⟩ := (hJ e he).1
          simp only [Finset.mem_filter, Finset.mem_range]
          refine ⟨hj, ho, ?_⟩
          rw [filter_val hC (hJ e he).1, h4]; rfl

theorem live_dpos {N u : ℕ} (hl : Live N C u) (hne : u ≠ C.output) : 1 ≤ dpos N C u := by
  cases hl with
  | out => exact absurd rfl hne
  | op1 hk hl => exact dpos_pos hk hl (Or.inl rfl)
  | op2 hk hl => exact dpos_pos hk hl (Or.inr rfl)

theorem suf_dpos {y : Fin (n + n) → Bool} {u : ℕ} (hs : Suf n C y u) (hne : u ≠ C.output) :
    1 ≤ dpos (n + n) C u := by
  cases hs with
  | out => exact absurd rfl hne
  | viaOr hk hu' _ hsk => exact dpos_pos hk (suf_live hsk) hu'
  | viaAnd hk huv _ _ hsk =>
    exact dpos_pos hk (suf_live hsk) (by rcases huv with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h])

theorem count_tau (E : Finset (Fin n × Fin n)) (hC : IsAO2 (n + n) C) (hP : Pure n C) (hSC : SliceCorrect E C)
    (hout : C.output < n + n + C.gates.length) : nI E + Xc n C ≤ Alive n C + 1 := by
  set Lag := (Ag n C).filter (fun u => u = C.output ∨ 1 ≤ dpos (n + n) C u) with hLag
  have hs1 : ∑ u ∈ Lag, (dpos (n + n) C u - 1) = Xc n C := by
    unfold Xc; rw [hLag]
    apply Finset.sum_filter_of_ne
    intro u _ hne; right; omega
  have hs2 : ∑ u ∈ Lag, dpos (n + n) C u = ∑ u ∈ Ag n C, dpos (n + n) C u := by
    rw [hLag]
    apply Finset.sum_filter_of_ne
    intro u _ hne; right; omega
  have houtL : C.output ∈ Lag := by
    rw [hLag, Finset.mem_filter]
    exact ⟨by unfold Ag; exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hout, hSC.2.1⟩, Or.inl rfl⟩
  have hpos : ∀ u ∈ Lag, u ≠ C.output → 1 ≤ dpos (n + n) C u := by
    intro u hu hne
    rcases (Finset.mem_filter.1 hu).2 with h | h
    · exact absurd h hne
    · exact h
  have hid := sum_pred_card houtL (dpos_out hC) hpos
  have hsd := sum_dpos hC hP
  rw [hs1, hs2, hsd] at hid
  
  have hlow : nI E + (Alive n C + Flive n C) ≤ Lag.card := by
    set Pt := (Finset.univ.filter (fun p : Fin n => ∃ l, (p, l) ∈ E)).image (fun p : Fin n => p.val) with hPt'
    set Gt := ((Finset.range C.gates.length).filter (fun k => Live (n + n) C (n + n + k) ∧
      wv (n + n) C (rowR n) (n + n + k) = false)).image (n + n + ·) with hGt'
    have hPt : Pt.card = nI E := Finset.card_image_of_injective _ Fin.val_injective
    have hGt : Gt.card = Alive n C + Flive n C := by
      rw [hGt', Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
      rw [← Finset.card_filter_add_card_filter_not (fun k => (gateAt C k).op = GateOp.or)]
      unfold Alive Flive
      congr 1
      · congr 1; ext k; simp only [Finset.mem_filter]; tauto
      · congr 1; ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨⟨hk, hl, hR⟩, hno⟩
          exact ⟨hk, hl, (op_cases hC hk).resolve_right hno, hR⟩
        · rintro ⟨hk, hl, ho, hR⟩
          exact ⟨⟨hk, hl, hR⟩, by rw [ho]; simp⟩
    have hdisj : Disjoint Pt Gt := by
      rw [Finset.disjoint_left]
      intro u hu hu'
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨k, _, hk⟩ := Finset.mem_image.1 hu'
      have := p.isLt; omega
    have hsub : Pt ∪ Gt ⊆ Lag := by
      intro u hu
      rcases Finset.mem_union.1 hu with hu | hu
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hu
        obtain ⟨l, hpl⟩ := (Finset.mem_filter.1 hp).2
        have hpR : wv (n + n) C (rowR n) p.val = false := by
          rw [wv_input _ _ _ p.val (by omega)]
          have : (⟨p.val, by omega⟩ : Fin (n + n)) = Fin.castAdd n p := rfl
          rw [this, rowR_castAdd]
        simp only [hLag, Ag, Finset.mem_filter, Finset.mem_range]
        refine ⟨⟨by omega, hpR⟩, ?_⟩
        by_cases hne : p.val = C.output
        · exact Or.inl hne
        · exact Or.inr (suf_dpos (suf_edge hC hP E hSC p l hpl) hne)
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hu
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        obtain ⟨hk, hl, hR⟩ := hk
        simp only [hLag, Ag, Finset.mem_filter, Finset.mem_range]
        refine ⟨⟨by omega, hR⟩, ?_⟩
        by_cases hne : n + n + k = C.output
        · exact Or.inl hne
        · exact Or.inr (live_dpos hl hne)
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hPt, hGt] at this
    exact this
  omega

theorem trace_tau (hC : IsAO2 (n + n) C) (hP : Pure n C) (E : Finset (Fin n × Fin n)) (hSC : SliceCorrect E C)
    (hc4 : ∀ a b c d : Fin n, a ≠ b → c ≠ d → ¬((a, c) ∈ E ∧ (a, d) ∈ E ∧ (b, c) ∈ E ∧ (b, d) ∈ E)) :
    E.card ≤ nI E + ORr n C + Xc n C := by
  set M := n + n + C.gates.length
  set U := (Finset.range M).disjSum (Finset.range M)
  
  have hE : E.card = ∑ p : Fin n, (Finset.univ.filter (fun l => (p, l) ∈ E)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.card_bij (fun e _ => e.2)
    · intro e he; simp only [Finset.mem_filter] at he ⊢; obtain ⟨h1, rfl⟩ := he; simpa using h1
    · intro e1 he1 e2 he2 h
      simp only [Finset.mem_filter] at he1 he2
      exact Prod.ext (he1.2.trans he2.2.symm) h
    · intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      exact ⟨(p, l), by simp [hl], rfl⟩
  
  have hpp : ∀ p : Fin n, (Finset.univ.filter (fun l => (p, l) ∈ E)).card ≤
      (if ∃ l, (p, l) ∈ E then 1 else 0) + ∑ x ∈ U, chg n C E p x := by
    intro p
    by_cases hp : ∃ l, (p, l) ∈ E
    · rw [if_pos hp]
      have h := per_point hC hP E hSC p
      have hsum : ∑ x ∈ (Tset n C E p).filter (fun x => leafN n x = false), ((Kids n C E p x).card - 1) =
          ∑ x ∈ U, chg n C E p x := by
        unfold chg
        rw [← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hT, hl⟩
          exact ⟨(Finset.mem_filter.1 hT).1, hT, hl⟩
        · rintro ⟨_, hT, hl⟩; exact ⟨hT, hl⟩
      omega
    · rw [if_neg hp]
      have : Finset.univ.filter (fun l => (p, l) ∈ E) = ∅ :=
        Finset.filter_eq_empty_iff.2 (fun l _ hl => hp ⟨l, hl⟩)
      rw [this]; simp
  
  have hswap : ∑ p : Fin n, ∑ x ∈ U, chg n C E p x ≤ ∑ x ∈ U, bnd n C x := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro x _
    by_cases h : ∃ p, chg n C E p x ≠ 0
    · obtain ⟨p0, hp0⟩ := h
      rw [Finset.sum_eq_single p0]
      · exact (charge_facts hC hP E p0 x hp0).2.2
      · intro q _ hq
        by_contra hne
        exact hq (charge_unique hC hP E hc4 x q p0 hne hp0)
      · intro h'; exact absurd (Finset.mem_univ p0) h'
    · push_neg at h
      simp [h]
  
  have hbnd : ∑ x ∈ U, bnd n C x = ORr n C + Xc n C := by
    rw [Finset.sum_disjSum]
    congr 1
    · simp only [bnd]
      rw [Finset.sum_range_add]
      have h0 : ∑ x ∈ Finset.range (n + n), (if n + n ≤ x ∧ (gateAt C (x - (n + n))).op = GateOp.or ∧
          wv (n + n) C (rowR n) x = true then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x hx; rw [Finset.mem_range] at hx; rw [if_neg (by omega)]
      rw [h0, zero_add, ORr, Finset.card_filter]
      apply Finset.sum_congr rfl
      intro k _
      simp
    · simp only [bnd, Xc]
      rw [← Finset.sum_filter]
      congr 1
      ext u
      simp only [Finset.mem_filter, Ag, Finset.mem_range]
      tauto
  have hsum := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => hpp p)
  rw [Finset.sum_add_distrib] at hsum
  have hn : ∑ p : Fin n, (if ∃ l, (p, l) ∈ E then 1 else 0) = nI E := by
    unfold nI; rw [Finset.card_filter]
  omega

theorem core_tau (E : Finset (Fin n × Fin n))
    (hc4 : ∀ a b c d : Fin n, a ≠ b → c ≠ d → ¬((a, c) ∈ E ∧ (a, d) ∈ E ∧ (b, c) ∈ E ∧ (b, d) ∈ E))
    (C : Circuit) (hC : IsAO2 (n + n) C) (hSC : SliceCorrect E C)
    (hA : @AndOK n C) (hS : Safe E C) (hout : C.output < n + n + C.gates.length) :
    ∃ P L : Finset (Fin n), IsCover E P L ∧ E.card + (P.card + L.card) ≤ C.gates.length + 1 := by
  obtain ⟨D, hD, hlen, hDo, hDSC, hDA, hno⟩ := lift_all E _ C rfl hC hout hSC hA hS
  have hP : Pure n D := ⟨hDA, hno⟩
  obtain ⟨P, L, hcov, hF⟩ := filters_tau E hc4 hD hP hDSC
  have hb := count_tau E hD hP hDSC hDo
  have ht := trace_tau hD hP E hDSC hc4
  refine ⟨P, L, hcov, ?_⟩
  
  set S1 := (Finset.range D.gates.length).filter (fun k => (gateAt D k).op = GateOp.or ∧
    wv (n + n) D (rowR n) (n + n + k) = true) with hS1
  set S2 := (Finset.range D.gates.length).filter (fun k => Live (n + n) D (n + n + k) ∧
    (gateAt D k).op = GateOp.or ∧ wv (n + n) D (rowR n) (n + n + k) = false) with hS2
  set S3 := (Finset.range D.gates.length).filter
    (fun j => (gateAt D j).op = GateOp.and ∧ wv (n + n) D (rowR n) (n + n + j) = false) with hS3
  have d12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro k h1 h2
    rw [hS1, Finset.mem_filter] at h1; rw [hS2, Finset.mem_filter] at h2
    rw [h1.2.2] at h2; exact absurd h2.2.2.2 (by simp)
  have d123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro k h12 h3
    rw [hS3, Finset.mem_filter] at h3
    rcases Finset.mem_union.1 h12 with h | h
    · rw [hS1, Finset.mem_filter] at h; rw [h.2.1] at h3; exact absurd h3.2.1 (by simp)
    · rw [hS2, Finset.mem_filter] at h; rw [h.2.2.1] at h3; exact absurd h3.2.1 (by simp)
  have hsub : S1 ∪ S2 ∪ S3 ⊆ Finset.range D.gates.length := by
    intro k hk
    rcases Finset.mem_union.1 hk with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact (Finset.mem_filter.1 h).1
      · exact (Finset.mem_filter.1 h).1
    · exact (Finset.mem_filter.1 h).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint d123, Finset.card_union_of_disjoint d12, Finset.card_range] at hcard
  have e1 : ORr n D = S1.card := rfl
  have e2 : Alive n D = S2.card := rfl
  rw [e1] at ht; rw [e2] at hb
  omega

theorem hLift_tau_proof : ∀ (n : ℕ) (E : Finset (Fin n × Fin n)) (C : Circuit),
      (∀ a b c d : Fin n, a ≠ b → c ≠ d →
        ¬((a, c) ∈ E ∧ (a, d) ∈ E ∧ (b, c) ∈ E ∧ (b, d) ∈ E)) →
      PEqualNP.TopForm.IsAO2 (n + n) C →
      (∀ x : Fin (n + n) → Bool, PEqualNP.MetaComplexity.circuitFun (n + n) C x =
        decide (∃ p l : Fin n, (p, l) ∈ E ∧ x (Fin.castAdd n p) = true ∧
          x (Fin.natAdd n l) = true)) →
      (let val := fun (x : Fin (n + n) → Bool) (w : ℕ) => (C.wires (List.ofFn x)).getD w false
       let lift := fun (R : Fin (n + n) → Bool) (neg : List (Fin (n + n) → Bool)) =>
         (∀ j < C.size, ∀ a b : ℕ, (gateAt C j).inputs = [a, b] →
            (gateAt C j).op = GateOp.and → val R a = true ∨ val R b = true) ∧
         (∀ j < C.size, ∀ a b : ℕ, (gateAt C j).inputs = [a, b] →
            (gateAt C j).op = GateOp.or → ∀ u ∈ [a, b], val R u = false →
              (val R a = true ∨ val R b = true) → ∀ y ∈ neg, val y u = false)
       lift (Fin.addCases (motive := fun _ => Bool) (fun _ => false) (fun _ => true))
           (List.ofFn fun p : Fin n => Fin.addCases (motive := fun _ => Bool)
             (fun q => decide (q = p)) (fun l => decide ((p, l) ∉ E))) ∨
       lift (Fin.addCases (motive := fun _ => Bool) (fun _ => true) (fun _ => false))
           (List.ofFn fun l : Fin n => Fin.addCases (motive := fun _ => Bool)
             (fun q => decide ((q, l) ∉ E)) (fun l' => decide (l' = l)))) →
      E.card + tau E ≤ C.size + 1 := by
  intro n E C hc4 hC hfun hL
  rcases Finset.eq_empty_or_nonempty E with hE | ⟨⟨p0, l0⟩, he0⟩
  · have h0 : tau E ≤ 0 := by
      simpa using tau_le E (P := ∅) (L := ∅) (fun e he => by rw [hE] at he; simp at he)
    have : E.card = 0 := by rw [hE]; rfl
    omega
  have hSC := exact_slice E C hfun
  have hout := exact_out E C hSC p0 l0 he0
  dsimp only at hL
  rcases hL with hL | hL
  · obtain ⟨hA, hS⟩ := lift_points_conv E C hC hL
    obtain ⟨P, L, hcov, hb⟩ := core_tau E hc4 C hC hSC hA hS hout
    have := tau_le E hcov
    show _ ≤ C.gates.length + 1
    omega
  · obtain ⟨hA, hS⟩ := lift_lines_conv E C hC hL
    have hT := transpose_AO C hC
    have hfunT : ∀ x : Fin (n + n) → Bool, PEqualNP.MetaComplexity.circuitFun (n + n) (transpose n C) x =
        decide (∃ p l : Fin n, (p, l) ∈ E.image Prod.swap ∧ x (Fin.castAdd n p) = true ∧
          x (Fin.natAdd n l) = true) := by
      intro x
      rw [circuitFun_eq]
      have : (transpose n C).output = swapI n C.output := rfl
      rw [this, wv_transpose, ← circuitFun_eq, hfun]
      congr 1
      apply propext
      constructor
      · rintro ⟨p, l, hpl, hp, hl⟩
        rw [swapF_castAdd] at hp; rw [swapF_natAdd] at hl
        exact ⟨l, p, Finset.mem_image.2 ⟨(p, l), hpl, rfl⟩, hl, hp⟩
      · rintro ⟨a, b, hab, ha, hb⟩
        obtain ⟨⟨p, l⟩, hpl, he⟩ := Finset.mem_image.1 hab
        simp only [Prod.swap_prod_mk, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨p, l, hpl, by rw [swapF_castAdd]; exact hb, by rw [swapF_natAdd]; exact ha⟩
    have hSCT := exact_slice (E.image Prod.swap) (transpose n C) hfunT
    have hmem : ∀ a b, (a, b) ∈ E.image Prod.swap ↔ (b, a) ∈ E := by
      intro a b
      constructor
      · intro h
        obtain ⟨⟨p, l⟩, hpl, he⟩ := Finset.mem_image.1 h
        simp only [Prod.swap_prod_mk, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he; exact hpl
      · intro h; exact Finset.mem_image.2 ⟨(b, a), h, rfl⟩
    have hc4' : ∀ a b c d : Fin n, a ≠ b → c ≠ d → ¬((a, c) ∈ E.image Prod.swap ∧ (a, d) ∈ E.image Prod.swap ∧
        (b, c) ∈ E.image Prod.swap ∧ (b, d) ∈ E.image Prod.swap) := by
      intro a b c d hab hcd h
      rw [hmem, hmem, hmem, hmem] at h
      exact hc4 c d a b hcd hab ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩
    have hoT := exact_out (E.image Prod.swap) (transpose n C) hSCT l0 p0 ((hmem l0 p0).2 he0)
    obtain ⟨P, L, hcov, hb⟩ := core_tau (E.image Prod.swap) hc4' (transpose n C) hT hSCT hA hS hoT
    have hcov' : IsCover E L P := by
      intro e he
      rcases hcov (e.2, e.1) ((hmem e.2 e.1).2 he) with h | h
      · exact Or.inr h
      · exact Or.inl h
    have := tau_le E hcov'
    rw [Finset.card_image_of_injective _ Prod.swap_injective, transpose_len] at hb
    show _ ≤ C.gates.length + 1
    omega

theorem hLift_tau : ∀ (n : ℕ) (E : Finset (Fin n × Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit),
      (∀ a b c d : Fin n, a ≠ b → c ≠ d → ¬((a, c) ∈ E ∧ (a, d) ∈ E ∧ (b, c) ∈ E ∧ (b, d) ∈ E)) →
      PEqualNP.TopForm.IsAO2 (n + n) C →
      (∀ x : Fin (n + n) → Bool, PEqualNP.MetaComplexity.circuitFun (n + n) C x =
        decide (∃ p l : Fin n, (p, l) ∈ E ∧ x (Fin.castAdd n p) = true ∧ x (Fin.natAdd n l) = true)) →
      (∃ s : Bool, ∀ g ∈ C.gates, ∀ a b : ℕ, g.inputs = [a, b] →
        let v := fun (x : Fin (n + n) → Bool) (w : ℕ) => (C.wires (List.ofFn x)).getD w false
        let R := fun i : Fin (n + n) => decide (n ≤ i.val) == s
        (g.op.eval [false, true] || v R a || v R b) = true ∧
        (g.op.eval [false, true] = true → v R a ≠ v R b → ∀ q : Fin n,
          v (Fin.addCases (fun p => decide (if s then p = q else (p, q) ∉ E))
            (fun l => decide (if s then (q, l) ∉ E else l = q))) (if v R a then b else a) = false)) →
      E.card + tau E ≤ C.size + 1 := by
  intro n E C hc4 hC hfun hL
  apply hLift_tau_proof n E C hc4 hC hfun
  obtain ⟨s, hs⟩ := hL
  cases s
  · right
    have h := compact_to_old (n := n) C hC _
      (fun l : Fin n => Fin.addCases (motive := fun _ => Bool) (fun q => decide ((q, l) ∉ E)) (fun l' => decide (l' = l)))
      (by
        intro g hg a b hin
        have := hs g hg a b hin
        simp only [R_false] at this
        simpa using this)
    rw [← R_false] at h ⊢
    simpa [R_false] using h
  · left
    have h := compact_to_old (n := n) C hC _
      (fun p : Fin n => Fin.addCases (motive := fun _ => Bool) (fun q => decide (q = p)) (fun l => decide ((p, l) ∉ E)))
      (by
        intro g hg a b hin
        have := hs g hg a b hin
        simp only [R_true] at this
        simpa using this)
    simpa [R_true, rowR] using h

theorem repair_bound_tau (E : Finset (Fin n × Fin n))
    (hc4 : ∀ a b c d : Fin n, a ≠ b → c ≠ d → ¬((a, c) ∈ E ∧ (a, d) ∈ E ∧ (b, c) ∈ E ∧ (b, d) ∈ E))
    (C D : Circuit) (hC : IsAO2 (n + n) C) (hSC : SliceCorrect E C)
    (hsteps : Relation.ReflTransGen (SliceStep E) C D) (hA : @AndOK n D) (hS : Safe E D) :
    E.card + tau E ≤ C.gates.length + 1 := by
  rcases Finset.eq_empty_or_nonempty E with hE | ⟨⟨p0, l0⟩, he0⟩
  · have h0 : tau E ≤ 0 := by
      simpa using tau_le E (P := ∅) (L := ∅) (fun e he => by rw [hE] at he; simp at he)
    have : E.card = 0 := by rw [hE]; rfl
    omega
  obtain ⟨hD, hDSC, hlen⟩ := slice_steps_ok E hsteps hC hSC
  have hout := exact_out E D hDSC p0 l0 he0
  obtain ⟨P, L, hcov, hb⟩ := core_tau E hc4 D hD hDSC hA hS hout
  have := tau_le E hcov
  omega

theorem repair_bound_tau_exact (E : Finset (Fin n × Fin n))
    (hc4 : ∀ a b c d : Fin n, a ≠ b → c ≠ d → ¬((a, c) ∈ E ∧ (a, d) ∈ E ∧ (b, c) ∈ E ∧ (b, d) ∈ E))
    (C D : Circuit) (hC : IsAO2 (n + n) C)
    (hfun : ∀ x : Fin (n + n) → Bool, PEqualNP.MetaComplexity.circuitFun (n + n) C x =
      decide (∃ p l : Fin n, (p, l) ∈ E ∧ x (Fin.castAdd n p) = true ∧ x (Fin.natAdd n l) = true))
    (hsteps : Relation.ReflTransGen (SliceStep E) C D) (hA : @AndOK n D) (hS : Safe E D) :
    E.card + tau E ≤ C.gates.length + 1 :=
  repair_bound_tau E hc4 C D hC (exact_slice E C hfun) hsteps hA hS

end LiftLean

namespace LiftLean
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open Classical

variable {n m : ℕ}

def rowP (a b : ℕ) : Fin (a + b) → Bool := Fin.addCases (motive := fun _ => Bool) (fun _ => false) (fun _ => true)

def rowL (a b : ℕ) : Fin (a + b) → Bool := Fin.addCases (motive := fun _ => Bool) (fun _ => true) (fun _ => false)

def negPts {a b : ℕ} (E : Finset (Fin a × Fin b)) : List (Fin (a + b) → Bool) :=
  List.ofFn fun p : Fin a => Fin.addCases (motive := fun _ => Bool) (fun q => decide (q = p)) (fun l => decide ((p, l) ∉ E))

def negLns {a b : ℕ} (E : Finset (Fin a × Fin b)) : List (Fin (a + b) → Bool) :=
  List.ofFn fun l : Fin b => Fin.addCases (motive := fun _ => Bool) (fun q => decide ((q, l) ∉ E)) (fun l' => decide (l' = l))

def LiftAt (N : ℕ) (C : Circuit) (R : Fin N → Bool) (neg : List (Fin N → Bool)) : Prop :=
  (∀ j < C.size, ∀ a b : ℕ, (gateAt C j).inputs = [a, b] →
    (gateAt C j).op = GateOp.and →
      (C.wires (List.ofFn R)).getD a false = true ∨ (C.wires (List.ofFn R)).getD b false = true) ∧
  (∀ j < C.size, ∀ a b : ℕ, (gateAt C j).inputs = [a, b] →
    (gateAt C j).op = GateOp.or → ∀ u ∈ [a, b], (C.wires (List.ofFn R)).getD u false = false →
      ((C.wires (List.ofFn R)).getD a false = true ∨ (C.wires (List.ofFn R)).getD b false = true) →
      ∀ y ∈ neg, (C.wires (List.ofFn y)).getD u false = false)

def IsCoverR (E : Finset (Fin n × Fin m)) (P : Finset (Fin n)) (L : Finset (Fin m)) : Prop :=
  ∀ e ∈ E, e.1 ∈ P ∨ e.2 ∈ L

noncomputable def tauR (E : Finset (Fin n × Fin m)) : ℕ :=
  sInf {k | ∃ (P : Finset (Fin n)) (L : Finset (Fin m)), IsCoverR E P L ∧ P.card + L.card = k}

theorem tauR_le (E : Finset (Fin n × Fin m)) {P : Finset (Fin n)} {L : Finset (Fin m)} (h : IsCoverR E P L) :
    tauR E ≤ P.card + L.card :=
  Nat.sInf_le ⟨P, L, h, rfl⟩

theorem tauR_spec (E : Finset (Fin n × Fin m)) :
    ∃ (P : Finset (Fin n)) (L : Finset (Fin m)), IsCoverR E P L ∧ P.card + L.card = tauR E :=
  Nat.sInf_mem (s := {k | ∃ (P : Finset (Fin n)) (L : Finset (Fin m)), IsCoverR E P L ∧ P.card + L.card = k})
    ⟨_, Finset.univ, ∅, fun _ _ => Or.inl (Finset.mem_univ _), rfl⟩

def padI (n m : ℕ) (i : ℕ) : ℕ :=
  if i < n then i else if i < n + m then (n + m) + (i - n) else (n + m) + (n + m) + (i - (n + m))

theorem padI_lt (i : ℕ) (hi : i < n + m) : padI n m i < (n + m) + (n + m) := by
  unfold padI; split_ifs <;> omega

theorem padI_le (i k : ℕ) (hi : i < n + m + k) : padI n m i < (n + m) + (n + m) + k := by
  unfold padI; split_ifs <;> omega

def padF (n m : ℕ) (i : Fin (n + m)) : Fin ((n + m) + (n + m)) := ⟨padI n m i.val, padI_lt i.val i.isLt⟩

theorem padF_castAdd (p : Fin n) :
    padF n m (Fin.castAdd m p) = Fin.castAdd (n + m) (Fin.castLE (Nat.le_add_right n m) p) := by
  ext; simp [padF, padI]

theorem padF_natAdd (l : Fin m) :
    padF n m (Fin.natAdd n l) = Fin.natAdd (n + m) (Fin.castLE (Nat.le_add_left m n) l) := by
  ext; simp [padF, padI]; omega

def pgate (n m : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (padI n m)⟩

def pad (n m : ℕ) (C : Circuit) : Circuit := ⟨C.gates.map (pgate n m), padI n m C.output⟩

theorem pad_len (C : Circuit) : (pad n m C).gates.length = C.gates.length := by simp [pad]

theorem pad_size (C : Circuit) : (pad n m C).size = C.size := by simp [pad, Circuit.size]

theorem pad_gateAt (C : Circuit) {k : ℕ} (hk : k < C.gates.length) :
    gateAt (pad n m C) k = pgate n m (gateAt C k) := by
  unfold gateAt pad
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
  rfl

def PRel (n m : ℕ) (a b : List Bool) : Prop :=
  n + m ≤ a.length ∧ b.length + (n + m) = a.length + ((n + m) + (n + m)) ∧
    ∀ i, b.getD (padI n m i) false = a.getD i false

theorem prel_step (a b : List Bool) (g : Gate) (h : PRel n m a b) :
    PRel n m (LiftLean.Del.step a g) (LiftLean.Del.step b (pgate n m g)) := by
  obtain ⟨hN, hl, hv⟩ := h
  have hev : (pgate n m g).op.eval ((pgate n m g).inputs.map fun i => b.getD i false) =
      g.op.eval (g.inputs.map fun i => a.getD i false) := by
    simp only [pgate, List.map_map]
    congr 1; apply List.map_congr_left; intro i _; exact hv i
  unfold LiftLean.Del.step
  rw [hev]
  refine ⟨by simp; omega, by simp; omega, ?_⟩
  intro i
  rcases Nat.lt_trichotomy i a.length with h1 | h1 | h1
  · have hs : padI n m i < b.length := by unfold padI; split_ifs <;> omega
    rw [LiftLean.Del.getD_append_left _ _ _ hs, LiftLean.Del.getD_append_left _ _ _ h1, hv]
  · have hs : padI n m i = b.length := by unfold padI; split_ifs <;> omega
    rw [hs, LiftLean.Del.getD_append_singleton_last, h1, LiftLean.Del.getD_append_singleton_last]
  · have hs : padI n m i > b.length := by unfold padI; split_ifs <;> omega
    rw [LiftLean.Del.getD_oob _ _ (by simp; omega), LiftLean.Del.getD_oob _ _ (by simp; omega)]

theorem prel_fold (gs : List Gate) : ∀ a b : List Bool, PRel n m a b →
    PRel n m (gs.foldl LiftLean.Del.step a) ((gs.map (pgate n m)).foldl LiftLean.Del.step b) := by
  induction gs with
  | nil => intro a b h; simpa using h
  | cons g gs ih =>
    intro a b h
    simp only [List.foldl_cons, List.map_cons]
    exact ih _ _ (prel_step a b g h)

theorem wv_pad (C : Circuit) (x : Fin ((n + m) + (n + m)) → Bool) (w : ℕ) :
    wv ((n + m) + (n + m)) (pad n m C) x (padI n m w) = wv (n + m) C (fun i => x (padF n m i)) w := by
  have h0 : PRel n m (List.ofFn fun i => x (padF n m i)) (List.ofFn x) := by
    refine ⟨by simp, by simp; omega, ?_⟩
    intro i
    by_cases hi : i < n + m
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      rw [dif_pos (padI_lt i hi), dif_pos hi]
      rfl
    · have hp : padI n m i = (n + m) + (n + m) + (i - (n + m)) := by unfold padI; split_ifs <;> omega
      rw [hp, LiftLean.Del.getD_oob _ _ (by simp), LiftLean.Del.getD_oob _ _ (by simp; omega)]
  unfold wv
  rw [LiftLean.Del.wires_eq', LiftLean.Del.wires_eq']
  exact (prel_fold C.gates _ _ h0).2.2 w

theorem val_pad (C : Circuit) (x' : Fin ((n + m) + (n + m)) → Bool) (x : Fin (n + m) → Bool)
    (hx : ∀ i, x' (padF n m i) = x i) (w : ℕ) :
    ((pad n m C).wires (List.ofFn x')).getD (padI n m w) false = (C.wires (List.ofFn x)).getD w false := by
  have h := wv_pad C x' w
  have e : (fun i => x' (padF n m i)) = x := funext hx
  rw [e] at h
  exact h

theorem pad_AO (C : Circuit) (hC : IsAO2 (n + m) C) : IsAO2 ((n + m) + (n + m)) (pad n m C) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    simp only [pad, List.mem_map] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    exact hC.1 g0 hg0
  · intro k hk i hi
    rw [pad_len] at hk
    rw [pad_gateAt C hk] at hi
    simp only [pgate, List.mem_map] at hi
    obtain ⟨i0, hi0, rfl⟩ := hi
    exact padI_le i0 k (hC.2.1 k hk i0 hi0)
  · intro g hg
    simp only [pad, List.mem_map] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    simp [pgate, hC.2.2 g0 hg0]

def padE (E : Finset (Fin n × Fin m)) : Finset (Fin (n + m) × Fin (n + m)) :=
  E.image (fun e => (Fin.castLE (Nat.le_add_right n m) e.1, Fin.castLE (Nat.le_add_left m n) e.2))

theorem padE_mem (E : Finset (Fin n × Fin m)) (p : Fin n) (l : Fin m) :
    (Fin.castLE (Nat.le_add_right n m) p, Fin.castLE (Nat.le_add_left m n) l) ∈ padE E ↔ (p, l) ∈ E := by
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hab, he⟩ := Finset.mem_image.1 h
    simp only [Prod.mk.injEq] at he
    rw [← Fin.castLE_injective _ he.1, ← Fin.castLE_injective _ he.2]
    exact hab
  · intro h; exact Finset.mem_image.2 ⟨(p, l), h, rfl⟩

theorem padE_val (E : Finset (Fin n × Fin m)) {p' l' : Fin (n + m)} (h : (p', l') ∈ padE E) :
    ∃ p l, (p, l) ∈ E ∧ p' = Fin.castLE (Nat.le_add_right n m) p ∧ l' = Fin.castLE (Nat.le_add_left m n) l := by
  obtain ⟨⟨p, l⟩, hpl, he⟩ := Finset.mem_image.1 h
  simp only [Prod.mk.injEq] at he
  exact ⟨p, l, hpl, he.1.symm, he.2.symm⟩

theorem padE_card (E : Finset (Fin n × Fin m)) : (padE E).card = E.card := by
  apply Finset.card_image_of_injective
  intro a b h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (Fin.castLE_injective _ h.1) (Fin.castLE_injective _ h.2)

theorem padE_c4 (E : Finset (Fin n × Fin m))
    (hc4 : ∀ (a b : Fin n) (c d : Fin m), a ≠ b → c ≠ d → ¬((a, c) ∈ E ∧ (a, d) ∈ E ∧ (b, c) ∈ E ∧ (b, d) ∈ E)) :
    ∀ a b c d : Fin (n + m), a ≠ b → c ≠ d →
      ¬((a, c) ∈ padE E ∧ (a, d) ∈ padE E ∧ (b, c) ∈ padE E ∧ (b, d) ∈ padE E) := by
  rintro a b c d hab hcd ⟨h1, h2, h3, h4⟩
  obtain ⟨p, l, hpl, rfl, rfl⟩ := padE_val E h1
  obtain ⟨p2, l2, hpl2, e1, rfl⟩ := padE_val E h2
  obtain ⟨p3, l3, hpl3, rfl, e2⟩ := padE_val E h3
  rw [← Fin.castLE_injective _ e1] at hpl2
  rw [← Fin.castLE_injective _ e2] at hpl3
  exact hc4 p p3 l l2 (fun h => hab (by rw [h])) (fun h => hcd (by rw [h]))
    ⟨hpl, hpl2, hpl3, (padE_mem E p3 l2).1 h4⟩

theorem tauR_le_tau (E : Finset (Fin n × Fin m)) : tauR E ≤ tau (padE E) := by
  obtain ⟨P', L', hcov, hcard⟩ := tau_spec (padE E)
  have hP : (Finset.univ.filter (fun p : Fin n => Fin.castLE (Nat.le_add_right n m) p ∈ P')).card ≤ P'.card :=
    Finset.card_le_card_of_injOn _ (fun p hp => (Finset.mem_filter.1 hp).2)
      (fun a _ b _ h => Fin.castLE_injective _ h)
  have hL : (Finset.univ.filter (fun l : Fin m => Fin.castLE (Nat.le_add_left m n) l ∈ L')).card ≤ L'.card :=
    Finset.card_le_card_of_injOn _ (fun l hl => (Finset.mem_filter.1 hl).2)
      (fun a _ b _ h => Fin.castLE_injective _ h)
  have hcov' : IsCoverR E (Finset.univ.filter (fun p : Fin n => Fin.castLE (Nat.le_add_right n m) p ∈ P'))
      (Finset.univ.filter (fun l : Fin m => Fin.castLE (Nat.le_add_left m n) l ∈ L')) := by
    intro e he
    rcases hcov _ ((padE_mem E e.1 e.2).2 he) with h | h
    · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have := tauR_le E hcov'
  omega

theorem pad_exact (E : Finset (Fin n × Fin m)) (C : Circuit)
    (hfun : ∀ x : Fin (n + m) → Bool, PEqualNP.MetaComplexity.circuitFun (n + m) C x =
      decide (∃ (p : Fin n) (l : Fin m), (p, l) ∈ E ∧ x (Fin.castAdd m p) = true ∧ x (Fin.natAdd n l) = true)) :
    ∀ x : Fin ((n + m) + (n + m)) → Bool, PEqualNP.MetaComplexity.circuitFun ((n + m) + (n + m)) (pad n m C) x =
      decide (∃ p l : Fin (n + m), (p, l) ∈ padE E ∧ x (Fin.castAdd (n + m) p) = true ∧
        x (Fin.natAdd (n + m) l) = true) := by
  intro x
  rw [circuitFun_eq]
  have : (pad n m C).output = padI n m C.output := rfl
  rw [this, wv_pad, ← circuitFun_eq, hfun]
  congr 1
  apply propext
  constructor
  · rintro ⟨p, l, hpl, hp, hl⟩
    rw [padF_castAdd] at hp; rw [padF_natAdd] at hl
    exact ⟨_, _, (padE_mem E p l).2 hpl, hp, hl⟩
  · rintro ⟨p', l', h, hp, hl⟩
    obtain ⟨p, l, hpl, rfl, rfl⟩ := padE_val E h
    exact ⟨p, l, hpl, by rw [padF_castAdd]; exact hp, by rw [padF_natAdd]; exact hl⟩

theorem liftAt_pad (C : Circuit) (hC : IsAO2 (n + m) C) (R : Fin (n + m) → Bool) (neg : List (Fin (n + m) → Bool))
    (R' : Fin ((n + m) + (n + m)) → Bool) (neg' : List (Fin ((n + m) + (n + m)) → Bool))
    (hR : ∀ i, R' (padF n m i) = R i)
    (hneg : ∀ y' ∈ neg', (∀ i, y' (padF n m i) = R i) ∨ ∃ y ∈ neg, ∀ i, y' (padF n m i) = y i)
    (h : LiftAt (n + m) C R neg) : LiftAt ((n + m) + (n + m)) (pad n m C) R' neg' := by
  obtain ⟨h1, h2⟩ := h
  have hin : ∀ j < C.size, (gateAt (pad n m C) j).inputs = [padI n m (op1 C j), padI n m (op2 C j)] ∧
      (gateAt (pad n m C) j).op = (gateAt C j).op := by
    intro j hj
    rw [pad_gateAt C hj]
    refine ⟨?_, rfl⟩
    simp [pgate, inputs_eq hC hj]
  refine ⟨fun j hj a' b' hab ho => ?_, fun j hj a' b' hab ho u' hu' huR hone y' hy' => ?_⟩
  · rw [pad_size] at hj
    obtain ⟨hi, hop⟩ := hin j hj
    rw [hi] at hab
    obtain ⟨rfl, rfl⟩ : padI n m (op1 C j) = a' ∧ padI n m (op2 C j) = b' := by simpa using hab
    rw [hop] at ho
    rw [val_pad C R' R hR, val_pad C R' R hR]
    exact h1 j hj _ _ (inputs_eq hC hj) ho
  · rw [pad_size] at hj
    obtain ⟨hi, hop⟩ := hin j hj
    rw [hi] at hab
    obtain ⟨rfl, rfl⟩ : padI n m (op1 C j) = a' ∧ padI n m (op2 C j) = b' := by simpa using hab
    rw [hop] at ho
    have hu : ∃ u, u ∈ [op1 C j, op2 C j] ∧ u' = padI n m u := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu'
      rcases hu' with rfl | rfl
      · exact ⟨_, by simp, rfl⟩
      · exact ⟨_, by simp, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hu
    rw [val_pad C R' R hR] at huR
    rw [val_pad C R' R hR, val_pad C R' R hR] at hone
    rcases hneg y' hy' with hy | ⟨y, hy, hyy⟩
    · rw [val_pad C y' R hy]; exact huR
    · rw [val_pad C y' y hyy]; exact h2 j hj _ _ (inputs_eq hC hj) ho u hu huR hone y hy

theorem rowP_pad : ∀ i : Fin (n + m), rowP (n + m) (n + m) (padF n m i) = rowP n m i := by
  intro i
  induction i using Fin.addCases with
  | left p => rw [padF_castAdd]; simp only [rowP, Fin.addCases_left]
  | right l => rw [padF_natAdd]; simp only [rowP, Fin.addCases_right]

theorem rowL_pad : ∀ i : Fin (n + m), rowL (n + m) (n + m) (padF n m i) = rowL n m i := by
  intro i
  induction i using Fin.addCases with
  | left p => rw [padF_castAdd]; simp only [rowL, Fin.addCases_left]
  | right l => rw [padF_natAdd]; simp only [rowL, Fin.addCases_right]

theorem negPts_pad (E : Finset (Fin n × Fin m)) : ∀ y' ∈ negPts (padE E),
    (∀ i, y' (padF n m i) = rowP n m i) ∨ ∃ y ∈ negPts E, ∀ i, y' (padF n m i) = y i := by
  intro y' hy'
  obtain ⟨p', rfl⟩ := List.mem_ofFn.1 hy'
  by_cases hp : p'.val < n
  · right
    obtain ⟨p, rfl⟩ : ∃ p : Fin n, p' = Fin.castLE (Nat.le_add_right n m) p := ⟨⟨p'.val, hp⟩, Fin.ext rfl⟩
    refine ⟨_, List.mem_ofFn.2 ⟨p, rfl⟩, ?_⟩
    intro i
    induction i using Fin.addCases with
    | left q => rw [padF_castAdd]; simp
    | right l => rw [padF_natAdd]; simp only [Fin.addCases_right, padE_mem]
  · left
    intro i
    induction i using Fin.addCases with
    | left q =>
      rw [padF_castAdd]
      simp only [rowP, Fin.addCases_left, decide_eq_false_iff_not]
      intro h; apply hp; rw [← h]; simp
    | right l =>
      rw [padF_natAdd]
      simp only [rowP, Fin.addCases_right, decide_eq_true_eq]
      intro h
      obtain ⟨p, _, _, e, _⟩ := padE_val E h
      apply hp; rw [e]; simp

theorem negLns_pad (E : Finset (Fin n × Fin m)) : ∀ y' ∈ negLns (padE E),
    (∀ i, y' (padF n m i) = rowL n m i) ∨ ∃ y ∈ negLns E, ∀ i, y' (padF n m i) = y i := by
  intro y' hy'
  obtain ⟨l', rfl⟩ := List.mem_ofFn.1 hy'
  by_cases hl : l'.val < m
  · right
    obtain ⟨l, rfl⟩ : ∃ l : Fin m, l' = Fin.castLE (Nat.le_add_left m n) l := ⟨⟨l'.val, hl⟩, Fin.ext rfl⟩
    refine ⟨_, List.mem_ofFn.2 ⟨l, rfl⟩, ?_⟩
    intro i
    induction i using Fin.addCases with
    | left q => rw [padF_castAdd]; simp [padE_mem]
    | right l2 => rw [padF_natAdd]; simp only [Fin.addCases_right, Fin.castLE_inj]
  · left
    intro i
    induction i using Fin.addCases with
    | left q =>
      rw [padF_castAdd]
      simp only [rowL, Fin.addCases_left, decide_eq_true_eq]
      intro h
      obtain ⟨_, l2, _, _, e⟩ := padE_val E h
      apply hl; rw [e]; simp
    | right l2 =>
      rw [padF_natAdd]
      simp only [rowL, Fin.addCases_right, decide_eq_false_iff_not]
      intro h; apply hl; rw [← h]; simp

theorem hLift_rect : ∀ (n m : ℕ) (E : Finset (Fin n × Fin m)) (C : Circuit),
      (∀ (a b : Fin n) (c d : Fin m), a ≠ b → c ≠ d →
        ¬((a, c) ∈ E ∧ (a, d) ∈ E ∧ (b, c) ∈ E ∧ (b, d) ∈ E)) →
      PEqualNP.TopForm.IsAO2 (n + m) C →
      (∀ x : Fin (n + m) → Bool, PEqualNP.MetaComplexity.circuitFun (n + m) C x =
        decide (∃ (p : Fin n) (l : Fin m), (p, l) ∈ E ∧ x (Fin.castAdd m p) = true ∧
          x (Fin.natAdd n l) = true)) →
      (let val := fun (x : Fin (n + m) → Bool) (w : ℕ) => (C.wires (List.ofFn x)).getD w false
       let lift := fun (R : Fin (n + m) → Bool) (neg : List (Fin (n + m) → Bool)) =>
         (∀ j < C.size, ∀ a b : ℕ, (gateAt C j).inputs = [a, b] →
            (gateAt C j).op = GateOp.and → val R a = true ∨ val R b = true) ∧
         (∀ j < C.size, ∀ a b : ℕ, (gateAt C j).inputs = [a, b] →
            (gateAt C j).op = GateOp.or → ∀ u ∈ [a, b], val R u = false →
              (val R a = true ∨ val R b = true) → ∀ y ∈ neg, val y u = false)
       lift (Fin.addCases (motive := fun _ => Bool) (fun _ => false) (fun _ => true))
           (List.ofFn fun p : Fin n => Fin.addCases (motive := fun _ => Bool)
             (fun q => decide (q = p)) (fun l => decide ((p, l) ∉ E))) ∨
       lift (Fin.addCases (motive := fun _ => Bool) (fun _ => true) (fun _ => false))
           (List.ofFn fun l : Fin m => Fin.addCases (motive := fun _ => Bool)
             (fun q => decide ((q, l) ∉ E)) (fun l' => decide (l' = l)))) →
      E.card + tauR E ≤ C.size + 1 := by
  intro n m E C hc4 hC hfun hL
  have hL' : LiftAt (n + m) C (rowP n m) (negPts E) ∨ LiftAt (n + m) C (rowL n m) (negLns E) := hL
  have hP : LiftAt ((n + m) + (n + m)) (pad n m C) (rowP (n + m) (n + m)) (negPts (padE E)) ∨
      LiftAt ((n + m) + (n + m)) (pad n m C) (rowL (n + m) (n + m)) (negLns (padE E)) := by
    rcases hL' with h | h
    · exact Or.inl (liftAt_pad C hC _ _ _ _ rowP_pad (negPts_pad E) h)
    · exact Or.inr (liftAt_pad C hC _ _ _ _ rowL_pad (negLns_pad E) h)
  have key := hLift_tau_proof (n + m) (padE E) (pad n m C) (padE_c4 E hc4) (pad_AO C hC) (pad_exact E C hfun) hP
  rw [padE_card, pad_size] at key
  have := tauR_le_tau E
  omega

end LiftLean

namespace LiftLean
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm

private theorem liftAtFromRows {N d : ℕ} (C : Circuit) (row : Fin N → Bool)
    (slice : Fin d → Fin N → Bool)
    (hA : ∀ j a b : ℕ, C.gates[j]? = some ⟨GateOp.and,[a,b]⟩ →
      (C.wires (List.ofFn row)).getD a false = true ∨ (C.wires (List.ofFn row)).getD b false = true)
    (hO : ∀ j a b : ℕ, C.gates[j]? = some ⟨GateOp.or,[a,b]⟩ →
      ∀ c ∈ [a,b], ∀ e ∈ [a,b], (C.wires (List.ofFn row)).getD c false = false →
      (C.wires (List.ofFn row)).getD e false = true → ∀ q,
      (C.wires (List.ofFn (slice q))).getD c false = false) : LiftAt N C row (List.ofFn slice) := by
  constructor
  · intro j hj a b hin hop
    apply hA j a b
    rw [← hop, ← hin]
    exact Del.gateAt_some C j hj
  · intro j hj a b hin hop u hu hz hon y hy
    have hg : C.gates[j]? = some ⟨GateOp.or, [a,b]⟩ := by
      rw [← hop, ← hin]
      exact Del.gateAt_some C j hj
    obtain ⟨q,rfl⟩ := List.mem_ofFn.mp hy
    rcases hon with h | h
    · exact hO j a b hg u hu a (by simp) hz h q
    · exact hO j a b hg u hu b (by simp) hz h q

private theorem blocks_ne {n m : ℕ} (p : Fin n) (l : Fin m) : Fin.castAdd m p ≠ Fin.natAdd n l := by
  intro h
  have hv := congrArg Fin.val h
  simp at hv
  omega

theorem unit80479 : ∀ (Np Nl : ℕ) (I : Fin Np → Fin Nl → Prop) [DecidableRel I] (C : PEqualNP.CircuitLowerBounds.Circuit),
  (∀ p p' : Fin Np, ∀ l l' : Fin Nl, p ≠ p' → l ≠ l' → ¬ (I p l ∧ I p l' ∧ I p' l ∧ I p' l')) →
  PEqualNP.TopForm.IsAO2 (Np + Nl) C →
  (∀ z : Fin (Np + Nl) → Bool, PEqualNP.MetaComplexity.circuitFun (Np + Nl) C z =
    decide (∃ p : Fin Np, ∃ l : Fin Nl, I p l ∧ z (Fin.castAdd Nl p) = true ∧ z (Fin.natAdd Np l) = true)) →
  (((∀ j a b : ℕ, C.gates[j]? = some ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [a, b]⟩ →
        (C.wires (List.ofFn fun z : Fin (Np + Nl) => decide (Np ≤ (z : ℕ)))).getD a false = true ∨
        (C.wires (List.ofFn fun z : Fin (Np + Nl) => decide (Np ≤ (z : ℕ)))).getD b false = true) ∧
     (∀ j a b : ℕ, C.gates[j]? = some ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [a, b]⟩ →
        ∀ c ∈ [a, b], ∀ d ∈ [a, b],
        (C.wires (List.ofFn fun z : Fin (Np + Nl) => decide (Np ≤ (z : ℕ)))).getD c false = false →
        (C.wires (List.ofFn fun z : Fin (Np + Nl) => decide (Np ≤ (z : ℕ)))).getD d false = true →
        ∀ p : Fin Np, (C.wires (List.ofFn fun z : Fin (Np + Nl) =>
          decide (z = Fin.castAdd Nl p ∨ ∃ l : Fin Nl, z = Fin.natAdd Np l ∧ ¬ I p l))).getD c false = false)) ∨
    ((∀ j a b : ℕ, C.gates[j]? = some ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [a, b]⟩ →
        (C.wires (List.ofFn fun z : Fin (Np + Nl) => decide ((z : ℕ) < Np))).getD a false = true ∨
        (C.wires (List.ofFn fun z : Fin (Np + Nl) => decide ((z : ℕ) < Np))).getD b false = true) ∧
     (∀ j a b : ℕ, C.gates[j]? = some ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [a, b]⟩ →
        ∀ c ∈ [a, b], ∀ d ∈ [a, b],
        (C.wires (List.ofFn fun z : Fin (Np + Nl) => decide ((z : ℕ) < Np))).getD c false = false →
        (C.wires (List.ofFn fun z : Fin (Np + Nl) => decide ((z : ℕ) < Np))).getD d false = true →
        ∀ l : Fin Nl, (C.wires (List.ofFn fun z : Fin (Np + Nl) =>
          decide (z = Fin.natAdd Np l ∨ ∃ p : Fin Np, z = Fin.castAdd Nl p ∧ ¬ I p l))).getD c false = false))) →
  ∃ (TP : Finset (Fin Np)) (TL : Finset (Fin Nl)),
    (∀ (p : Fin Np) (l : Fin Nl), I p l → p ∈ TP ∨ l ∈ TL) ∧
    (Finset.univ.filter (fun f : Fin Np × Fin Nl => I f.1 f.2)).card + TP.card + TL.card ≤ C.size + 1 := by
  intro n m I _ C h4 hC hf hLift
  let E := Finset.univ.filter (fun e : Fin n × Fin m => I e.1 e.2)
  have hm (p : Fin n) (l : Fin m) : (p,l) ∈ E ↔ I p l := by simp [E]
  have hl : LiftAt (n+m) C (rowP n m) (negPts E) ∨ LiftAt (n+m) C (rowL n m) (negLns E) := by
    rcases hLift with ⟨ha,ho⟩ | ⟨ha,ho⟩
    · left
      have hr : rowP n m = fun z => decide (n ≤ z.val) := by
        funext z
        induction z using Fin.addCases with
        | left p => simp [rowP, Nat.not_le.mpr p.isLt]
        | right l => simp [rowP]
      have hs : negPts E = List.ofFn (fun p : Fin n => fun z : Fin (n+m) =>
          decide (z = Fin.castAdd m p ∨ ∃ l : Fin m, z = Fin.natAdd n l ∧ ¬ I p l)) := by
        unfold negPts
        congr 1
        funext p z
        induction z using Fin.addCases with
        | left q => simp [blocks_ne, Fin.castAdd_inj]
        | right l => simp [Ne.symm (blocks_ne p l), hm]
      rw [hr, hs]
      exact liftAtFromRows C _ _ ha ho
    · right
      have hr : rowL n m = fun z => decide (z.val < n) := by
        funext z
        induction z using Fin.addCases with
        | left p => simp [rowL, p.isLt]
        | right l => simp [rowL]
      have hs : negLns E = List.ofFn (fun l : Fin m => fun z : Fin (n+m) =>
          decide (z = Fin.natAdd n l ∨ ∃ p : Fin n, z = Fin.castAdd m p ∧ ¬ I p l)) := by
        unfold negLns
        congr 1
        funext l z
        induction z using Fin.addCases with
        | left q => simp [blocks_ne, hm]
        | right r => simp [Ne.symm (blocks_ne _ _)]
      rw [hr, hs]
      exact liftAtFromRows C _ _ ha ho
  have hb := hLift_rect n m E C (by simpa only [hm] using h4) hC (by simpa only [hm] using hf) hl
  obtain ⟨P,L,hcover,hcard⟩ := tauR_spec E
  refine ⟨P,L,fun p l h => hcover (p,l) ((hm p l).2 h), ?_⟩
  change E.card + P.card + L.card ≤ C.size + 1
  omega

end LiftLean

end PEqualNP.Outside.L_meta_80479

theorem PEqualNP.Outside.L_meta_80479 : ∀ (Np Nl : ℕ) (I : Fin Np → Fin Nl → Prop) [DecidableRel I] (C : PEqualNP.CircuitLowerBounds.Circuit),
  (∀ p p' : Fin Np, ∀ l l' : Fin Nl, p ≠ p' → l ≠ l' → ¬ (I p l ∧ I p l' ∧ I p' l ∧ I p' l')) →
  PEqualNP.TopForm.IsAO2 (Np + Nl) C →
  (∀ z : Fin (Np + Nl) → Bool, PEqualNP.MetaComplexity.circuitFun (Np + Nl) C z =
    decide (∃ p : Fin Np, ∃ l : Fin Nl, I p l ∧ z (Fin.castAdd Nl p) = true ∧ z (Fin.natAdd Np l) = true)) →
  (((∀ j a b : ℕ, C.gates[j]? = some ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [a, b]⟩ →
        (C.wires (List.ofFn fun z : Fin (Np + Nl) => decide (Np ≤ (z : ℕ)))).getD a false = true ∨
        (C.wires (List.ofFn fun z : Fin (Np + Nl) => decide (Np ≤ (z : ℕ)))).getD b false = true) ∧
     (∀ j a b : ℕ, C.gates[j]? = some ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [a, b]⟩ →
        ∀ c ∈ [a, b], ∀ d ∈ [a, b],
        (C.wires (List.ofFn fun z : Fin (Np + Nl) => decide (Np ≤ (z : ℕ)))).getD c false = false →
        (C.wires (List.ofFn fun z : Fin (Np + Nl) => decide (Np ≤ (z : ℕ)))).getD d false = true →
        ∀ p : Fin Np, (C.wires (List.ofFn fun z : Fin (Np + Nl) =>
          decide (z = Fin.castAdd Nl p ∨ ∃ l : Fin Nl, z = Fin.natAdd Np l ∧ ¬ I p l))).getD c false = false)) ∨
    ((∀ j a b : ℕ, C.gates[j]? = some ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [a, b]⟩ →
        (C.wires (List.ofFn fun z : Fin (Np + Nl) => decide ((z : ℕ) < Np))).getD a false = true ∨
        (C.wires (List.ofFn fun z : Fin (Np + Nl) => decide ((z : ℕ) < Np))).getD b false = true) ∧
     (∀ j a b : ℕ, C.gates[j]? = some ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [a, b]⟩ →
        ∀ c ∈ [a, b], ∀ d ∈ [a, b],
        (C.wires (List.ofFn fun z : Fin (Np + Nl) => decide ((z : ℕ) < Np))).getD c false = false →
        (C.wires (List.ofFn fun z : Fin (Np + Nl) => decide ((z : ℕ) < Np))).getD d false = true →
        ∀ l : Fin Nl, (C.wires (List.ofFn fun z : Fin (Np + Nl) =>
          decide (z = Fin.natAdd Np l ∨ ∃ p : Fin Np, z = Fin.castAdd Nl p ∧ ¬ I p l))).getD c false = false))) →
  ∃ (TP : Finset (Fin Np)) (TL : Finset (Fin Nl)),
    (∀ (p : Fin Np) (l : Fin Nl), I p l → p ∈ TP ∨ l ∈ TL) ∧
    (Finset.univ.filter (fun f : Fin Np × Fin Nl => I f.1 f.2)).card + TP.card + TL.card ≤ C.size + 1 :=
  PEqualNP.Outside.L_meta_80479.LiftLean.unit80479
