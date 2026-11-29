import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80482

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

namespace LiftLean.OneHot
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover Finset

variable (C : Circuit) {r : ℕ}

def wl (x : List Bool) (w : ℕ) : Bool := (C.wires x).getD w false

theorem wl_input {x : List Bool} {w : ℕ} (hw : w < x.length) : wl C x w = x.getD w false := by
  unfold wl
  rw [wires_eq, foldl_getD_lt _ _ _ hw]

theorem wl_ge {x : List Bool} {w : ℕ} (hw : x.length + C.gates.length ≤ w) : wl C x w = false := by
  unfold wl
  rw [wires_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  · rw [foldl_len]; exact hw

theorem wl_gate {x : List Bool} (hr : ReadsBack x.length C) {k : ℕ} (hk : k < C.gates.length) :
    wl C x (x.length + k) = (gateAt C k).op.eval ((gateAt C k).inputs.map (wl C x)) := by
  have h := foldl_char C.gates x k hk
  unfold wl
  rw [wires_eq, h]
  have hg : C.gates.getD k ⟨GateOp.or, []⟩ = gateAt C k := rfl
  rw [hg]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [if_pos (hr k hk i hi)]

theorem eval_mono {op : GateOp} (hop : op = GateOp.and ∨ op = GateOp.or) (l : List ℕ) (f g : ℕ → Bool)
    (hfg : ∀ i ∈ l, f i = true → g i = true) (h : op.eval (l.map f) = true) : op.eval (l.map g) = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp, id] at h ⊢
    exact fun i hi => hfg i hi (h i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp, id] at h ⊢
    obtain ⟨i, hi, hb⟩ := h
    exact ⟨i, hi, hfg i hi hb⟩

theorem wl_mono (hm : Monotone2 C) {x y : List Bool} (hlen : x.length = y.length) (hr : ReadsBack x.length C)
    (hxy : ∀ w, x.getD w false = true → y.getD w false = true) : ∀ w, wl C x w = true → wl C y w = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hx
    by_cases h1 : w < x.length
    · rw [wl_input C h1] at hx
      rw [wl_input C (hlen ▸ h1)]
      exact hxy w hx
    by_cases h2 : x.length + C.gates.length ≤ w
    · rw [wl_ge C h2] at hx
      exact absurd hx (by simp)
    obtain ⟨k, rfl⟩ : ∃ k, w = x.length + k := ⟨w - x.length, by omega⟩
    have hk : k < C.gates.length := by omega
    have hop : (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or := by
      have := (hm _ (gateAt_mem hk)).1
      simpa using this
    rw [wl_gate C hr hk] at hx
    have hr' : ReadsBack y.length C := hlen ▸ hr
    rw [hlen, wl_gate C hr' hk]
    exact eval_mono hop _ _ _ (fun i hi hb => ih i (by have := hr k hk i hi; omega) hb) hx

def cone (r N : ℕ) (j : ℕ) : Finset ℕ :=
  if j < C.gates.length then
    (if N + j ∈ cone r N (j + 1) then cone r N (j + 1) ∪ (gateAt C j).inputs.toFinset else cone r N (j + 1))
  else {r}
termination_by C.gates.length - j

theorem cone_of_ge {N j : ℕ} (hj : ¬ j < C.gates.length) : cone C r N j = {r} := by
  rw [cone, if_neg hj]

theorem cone_succ {N j : ℕ} (hj : j < C.gates.length) : cone C r N j =
    if N + j ∈ cone C r N (j + 1) then cone C r N (j + 1) ∪ (gateAt C j).inputs.toFinset else cone C r N (j + 1) := by
  rw [cone, if_pos hj]

theorem cone_sub (N j : ℕ) : cone C r N (j + 1) ⊆ cone C r N j := by
  by_cases hj : j < C.gates.length
  · rw [cone_succ C hj]
    split_ifs
    · exact subset_union_left
    · exact Subset.refl _
  · rw [cone_of_ge C hj, cone_of_ge C (by omega)]

theorem cone_sub0 (N : ℕ) : ∀ j, cone C r N j ⊆ cone C r N 0
  | 0 => Subset.refl _
  | j + 1 => (cone_sub C N j).trans (cone_sub0 N j)

theorem root_mem (N : ℕ) : r ∈ cone C r N 0 := by
  apply cone_sub0 C N C.gates.length
  rw [cone_of_ge C (lt_irrefl _)]
  exact mem_singleton_self _

theorem cone_step {N : ℕ} (hr : ReadsBack N C) {j w : ℕ} (hw : w ∈ cone C r N j) (hlt : N + j < w) :
    w ∈ cone C r N (j + 1) := by
  by_cases hj : j < C.gates.length
  · rw [cone_succ C hj] at hw
    split_ifs at hw with h
    · rcases mem_union.1 hw with h' | h'
      · exact h'
      · exact absurd (hr j hj w (List.mem_toFinset.1 h')) (by omega)
    · exact hw
  · rw [cone_of_ge C hj] at hw
    rw [cone_of_ge C (by omega)]
    exact hw

theorem cone_up {N : ℕ} (hr : ReadsBack N C) (d : ℕ) :
    ∀ j w, w ∈ cone C r N j → N + j + d ≤ w → w ∈ cone C r N (j + d) := by
  induction d with
  | zero => intro j w hw _; exact hw
  | succ d ih =>
    intro j w hw hle
    have h := ih j w hw (by omega)
    have h' := cone_step C hr h (by omega)
    rwa [show j + d + 1 = j + (d + 1) by omega] at h'

theorem cone_inputs {N : ℕ} (hr : ReadsBack N C) {k : ℕ} (hk : k < C.gates.length) (hin : N + k ∈ cone C r N 0) :
    ∀ i ∈ (gateAt C k).inputs, i ∈ cone C r N 0 := by
  have h1 := cone_up C hr k 0 (N + k) hin (by omega)
  rw [zero_add] at h1
  have h2 : N + k ∈ cone C r N (k + 1) := by
    rw [cone_succ C hk] at h1
    split_ifs at h1 with h
    · exact h
    · exact h1
  intro i hi
  apply cone_sub0 C N k
  rw [cone_succ C hk, if_pos h2]
  exact mem_union_right _ (List.mem_toFinset.2 hi)

theorem wl_agree {x y : List Bool} (hlen : x.length = y.length) (hr : ReadsBack x.length C)
    (hxy : ∀ w ∈ cone C r x.length 0, w < x.length → x.getD w false = y.getD w false) :
    ∀ w ∈ cone C r x.length 0, wl C x w = wl C y w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases h1 : w < x.length
    · rw [wl_input C h1, wl_input C (hlen ▸ h1)]
      exact hxy w hw h1
    by_cases h2 : x.length + C.gates.length ≤ w
    · rw [wl_ge C h2, wl_ge C (hlen ▸ h2)]
    obtain ⟨k, rfl⟩ : ∃ k, w = x.length + k := ⟨w - x.length, by omega⟩
    have hk : k < C.gates.length := by omega
    have hr' : ReadsBack y.length C := hlen ▸ hr
    rw [wl_gate C hr hk]
    conv_rhs => rw [hlen, wl_gate C hr' hk]
    congr 1
    apply List.map_congr_left
    intro i hi
    exact ih i (by have := hr k hk i hi; omega) (cone_inputs C hr hk hw i hi)

theorem cone_card_aux (hm : ∀ g ∈ C.gates, g.inputs.length ≤ 2) {N : ℕ} (hr : ReadsBack N C) :
    ∀ d j, j + d = C.gates.length → ((cone C r N j).filter (· < N + j)).card ≤ d + 1
  | 0, j, h => by
    rw [cone_of_ge C (by omega)]
    exact (card_filter_le _ _).trans (by simp)
  | d + 1, j, h => by
    have hj : j < C.gates.length := by omega
    have ih := cone_card_aux hm hr d (j + 1) (by omega)
    rw [cone_succ C hj]
    split_ifs with hin
    · have hsub : (cone C r N (j + 1) ∪ (gateAt C j).inputs.toFinset).filter (· < N + j) ⊆
          ((cone C r N (j + 1)).filter (· < N + (j + 1))).erase (N + j) ∪ (gateAt C j).inputs.toFinset := by
        intro w hw
        rw [mem_filter, mem_union] at hw
        rw [mem_union, mem_erase, mem_filter]
        rcases hw.1 with h' | h'
        · exact Or.inl ⟨by omega, h', by omega⟩
        · exact Or.inr h'
      have hmem : N + j ∈ (cone C r N (j + 1)).filter (· < N + (j + 1)) := mem_filter.2 ⟨hin, by omega⟩
      have he := card_erase_of_mem hmem
      have hl : (gateAt C j).inputs.toFinset.card ≤ 2 :=
        (List.toFinset_card_le _).trans (hm _ (gateAt_mem hj))
      have hu := card_union_le (((cone C r N (j + 1)).filter (· < N + (j + 1))).erase (N + j))
        (gateAt C j).inputs.toFinset
      have hpos : 0 < ((cone C r N (j + 1)).filter (· < N + (j + 1))).card := card_pos.2 ⟨_, hmem⟩
      have := card_le_card hsub
      omega
    · have : (cone C r N (j + 1)).filter (· < N + j) ⊆ (cone C r N (j + 1)).filter (· < N + (j + 1)) := by
        intro w hw
        rw [mem_filter] at hw ⊢
        exact ⟨hw.1, by omega⟩
      have := card_le_card this
      omega

theorem cone_card (hm : ∀ g ∈ C.gates, g.inputs.length ≤ 2) {N : ℕ} (hr : ReadsBack N C) :
    ((cone C r N 0).filter (· < N)).card ≤ C.gates.length + 1 := by
  have := cone_card_aux (r := r) C hm hr C.gates.length 0 (by omega)
  simpa using this

theorem getD_app {n m : ℕ} (f : Fin n → Bool) (g : Fin m → Bool) (k : ℕ) :
    (List.ofFn f ++ List.ofFn g).getD k false =
      if h : k < n then f ⟨k, h⟩ else if h' : k - n < m then g ⟨k - n, h'⟩ else false := by
  rw [List.getD_eq_getElem?_getD]
  split_ifs with h h'
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [h]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp [h']
  · rw [List.getElem?_eq_none (by simp; omega)]
    rfl

def essRows {n m : ℕ} (A : Fin n → Fin m → Bool) : Finset (Fin n) :=
  univ.filter (fun i => ∃ u v, A i v = true ∧ A u v = false)

def essCols {n m : ℕ} (A : Fin n → Fin m → Bool) : Finset (Fin m) :=
  univ.filter (fun j => ∃ u v, A u j = true ∧ A u v = false)

variable {n m : ℕ} (A : Fin n → Fin m → Bool)

theorem oneEach_length (u : Fin n) (v : Fin m) : (PEqualNP.Represents.oneEach u v).length = n + m := by
  simp [PEqualNP.Represents.oneEach]

theorem row_mem (hm : Monotone2 C) (hr : ReadsBack (n + m) C) (hrep : PEqualNP.Represents.Represents A C)
    (i : Fin n) (hi : i ∈ essRows A) : i.val ∈ cone C C.output (n + m) 0 := by
  obtain ⟨u, v, h1, h0⟩ := (mem_filter.1 hi).2
  by_contra hni
  let x := PEqualNP.Represents.oneEach i v
  let z := List.ofFn (fun _ : Fin n => false) ++ List.ofFn (fun j : Fin m => decide (j = v))
  let y := PEqualNP.Represents.oneEach u v
  have hx : x.length = n + m := oneEach_length i v
  have hz : z.length = n + m := by simp [z]
  have hy : y.length = n + m := oneEach_length u v
  have hrx : ReadsBack x.length C := hx ▸ hr
  have hrz : ReadsBack z.length C := hz ▸ hr
  have hagree := wl_agree C (hx.trans hz.symm) hrx (by
    intro w hw hwl
    rw [hx] at hw
    simp only [x, z, PEqualNP.Represents.oneEach, getD_app]
    split_ifs with h
    · have : (⟨w, h⟩ : Fin n) ≠ i := fun he => hni (by rw [← he]; exact hw)
      simp [this]
    all_goals rfl) C.output (by rw [hx]; exact root_mem C _)
  have hmono := wl_mono C hm (hz.trans hy.symm) hrz (by
    intro w hw
    simp only [z, y, PEqualNP.Represents.oneEach, getD_app] at hw ⊢
    split_ifs at hw ⊢ <;> simp_all) C.output
  have e1 : C.eval x = A i v := hrep i v
  have e2 : C.eval y = A u v := hrep u v
  have : C.eval y = true := hmono (by rw [← hagree]; exact e1.trans h1)
  rw [e2] at this
  exact absurd this (by rw [h0]; simp)

theorem col_mem (hm : Monotone2 C) (hr : ReadsBack (n + m) C) (hrep : PEqualNP.Represents.Represents A C)
    (j : Fin m) (hj : j ∈ essCols A) : n + j.val ∈ cone C C.output (n + m) 0 := by
  obtain ⟨u, v, h1, h0⟩ := (mem_filter.1 hj).2
  by_contra hnj
  let x := PEqualNP.Represents.oneEach u j
  let z := List.ofFn (fun i : Fin n => decide (i = u)) ++ List.ofFn (fun _ : Fin m => false)
  let y := PEqualNP.Represents.oneEach u v
  have hx : x.length = n + m := oneEach_length u j
  have hz : z.length = n + m := by simp [z]
  have hy : y.length = n + m := oneEach_length u v
  have hrx : ReadsBack x.length C := hx ▸ hr
  have hrz : ReadsBack z.length C := hz ▸ hr
  have hagree := wl_agree C (hx.trans hz.symm) hrx (by
    intro w hw hwl
    rw [hx] at hw hwl
    simp only [x, z, PEqualNP.Represents.oneEach, getD_app]
    split_ifs with h h'
    · rfl
    · have : (⟨w - n, h'⟩ : Fin m) ≠ j := fun he => hnj (by
        have : w = n + j.val := by rw [← he]; simp; omega
        rw [← this]; exact hw)
      simp [this]
    all_goals rfl) C.output (by rw [hx]; exact root_mem C _)
  have hmono := wl_mono C hm (hz.trans hy.symm) hrz (by
    intro w hw
    simp only [z, y, PEqualNP.Represents.oneEach, getD_app] at hw ⊢
    split_ifs at hw ⊢ <;> simp_all) C.output
  have e1 : C.eval x = A u j := hrep u j
  have e2 : C.eval y = A u v := hrep u v
  have : C.eval y = true := hmono (by rw [← hagree]; exact e1.trans h1)
  rw [e2] at this
  exact absurd this (by rw [h0]; simp)

theorem ess_le_cone (hm : Monotone2 C) (hr : ReadsBack (n + m) C) (hrep : PEqualNP.Represents.Represents A C) :
    (essRows A).card + (essCols A).card ≤ ((cone C C.output (n + m) 0).filter (· < n + m)).card := by
  have hd : Disjoint ((essRows A).image (fun i : Fin n => i.val)) ((essCols A).image (fun j : Fin m => n + j.val)) := by
    rw [disjoint_left]
    intro w h1 h2
    obtain ⟨i, -, rfl⟩ := mem_image.1 h1
    obtain ⟨j, -, hj⟩ := mem_image.1 h2
    have := i.isLt
    omega
  have hsub : (essRows A).image (fun i : Fin n => i.val) ∪ (essCols A).image (fun j : Fin m => n + j.val) ⊆
      (cone C C.output (n + m) 0).filter (· < n + m) := by
    intro w hw
    rw [mem_filter]
    rcases mem_union.1 hw with h | h
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 h
      exact ⟨row_mem C A hm hr hrep i hi, by have := i.isLt; omega⟩
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 h
      exact ⟨col_mem C A hm hr hrep j hj, by have := j.isLt; omega⟩
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hd, card_image_of_injective _ Fin.val_injective,
    card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h))] at h1
  exact h1

theorem bound (hm : Monotone2 C) (hr : ReadsBack (n + m) C) (hrep : PEqualNP.Represents.Represents A C) :
    (essRows A).card + (essCols A).card ≤ C.size + 1 := by
  have h1 := ess_le_cone C A hm hr hrep
  have h2 := cone_card (r := C.output) C (fun g hg => (hm g hg).2) hr
  unfold Circuit.size
  omega

theorem no_rep (K : ℕ) (hK : K + 2 ≤ (essRows A).card + (essCols A).card) :
    ¬ ∃ C : Circuit, Monotone2 C ∧ ReadsBack (n + m) C ∧ C.size ≤ K ∧ PEqualNP.Represents.Represents A C := by
  rintro ⟨C, hm, hr, hs, hrep⟩
  have := bound C A hm hr hrep
  omega

def rowClass (i : Fin n) : Finset (Fin n) := univ.filter (fun i' => ∀ v, A i' v = A i v)

def colClass (j : Fin m) : Finset (Fin m) := univ.filter (fun j' => ∀ u, A u j' = A u j)

def maxRowClass : ℕ := univ.sup (fun i => (rowClass A i).card)

def maxColClass : ℕ := univ.sup (fun j => (colClass A j).card)

theorem row_out (hr : ReadsBack (n + m) C) (i : Fin n) (hni : i.val ∉ cone C C.output (n + m) 0) (v : Fin m) :
    C.eval (PEqualNP.Represents.oneEach i v) =
      C.eval (List.ofFn (fun _ : Fin n => false) ++ List.ofFn (fun j : Fin m => decide (j = v))) := by
  have hx : (PEqualNP.Represents.oneEach i v).length = n + m := oneEach_length i v
  have hz : (List.ofFn (fun _ : Fin n => false) ++ List.ofFn (fun j : Fin m => decide (j = v))).length = n + m := by
    simp
  have hrx : ReadsBack (PEqualNP.Represents.oneEach i v).length C := hx ▸ hr
  refine wl_agree C (hx.trans hz.symm) hrx ?_ C.output (by rw [hx]; exact root_mem C _)
  intro w hw hwl
  rw [hx] at hw
  simp only [PEqualNP.Represents.oneEach, getD_app]
  split_ifs with h
  · have : (⟨w, h⟩ : Fin n) ≠ i := fun he => hni (by rw [← he]; exact hw)
    simp [this]
  all_goals rfl

theorem col_out (hr : ReadsBack (n + m) C) (j : Fin m) (hnj : n + j.val ∉ cone C C.output (n + m) 0) (u : Fin n) :
    C.eval (PEqualNP.Represents.oneEach u j) =
      C.eval (List.ofFn (fun i : Fin n => decide (i = u)) ++ List.ofFn (fun _ : Fin m => false)) := by
  have hx : (PEqualNP.Represents.oneEach u j).length = n + m := oneEach_length u j
  have hz : (List.ofFn (fun i : Fin n => decide (i = u)) ++ List.ofFn (fun _ : Fin m => false)).length = n + m := by
    simp
  have hrx : ReadsBack (PEqualNP.Represents.oneEach u j).length C := hx ▸ hr
  refine wl_agree C (hx.trans hz.symm) hrx ?_ C.output (by rw [hx]; exact root_mem C _)
  intro w hw hwl
  rw [hx] at hw hwl
  simp only [PEqualNP.Represents.oneEach, getD_app]
  split_ifs with h h'
  · rfl
  · have : (⟨w - n, h'⟩ : Fin m) ≠ j := fun he => hnj (by
      have : w = n + j.val := by rw [← he]; simp; omega
      rw [← this]; exact hw)
    simp [this]
  all_goals rfl

theorem bound_not (hl : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (hr : ReadsBack (n + m) C)
    (hrep : PEqualNP.Represents.Represents A C) :
    (n - maxRowClass A) + (m - maxColClass A) ≤ C.size + 1 := by
  obtain ⟨Rin, hRin⟩ : ∃ R, R = univ.filter (fun i : Fin n => i.val ∈ cone C C.output (n + m) 0) := ⟨_, rfl⟩
  obtain ⟨Cin, hCin⟩ : ∃ R, R = univ.filter (fun j : Fin m => n + j.val ∈ cone C C.output (n + m) 0) := ⟨_, rfl⟩
  have hR : n - maxRowClass A ≤ Rin.card := by
    subst hRin
    have hs := (univ : Finset (Fin n)).card_filter_add_card_filter_not (fun i : Fin n => i.val ∈ cone C C.output (n + m) 0)
    rw [card_univ, Fintype.card_fin] at hs
    have : (univ.filter (fun i : Fin n => ¬ i.val ∈ cone C C.output (n + m) 0)).card ≤ maxRowClass A := by
      rcases (univ.filter (fun i : Fin n => ¬ i.val ∈ cone C C.output (n + m) 0)).eq_empty_or_nonempty with h | ⟨i0, hi0⟩
      · rw [h]; exact Nat.zero_le _
      · refine le_trans (card_le_card ?_) (le_sup (f := fun i => (rowClass A i).card) (mem_univ i0))
        intro i hi
        refine mem_filter.2 ⟨mem_univ _, fun v => ?_⟩
        rw [← hrep i v, ← hrep i0 v, row_out C hr i (mem_filter.1 hi).2 v, row_out C hr i0 (mem_filter.1 hi0).2 v]
    have := Nat.sub_le_sub_left this n
    omega
  have hC : m - maxColClass A ≤ Cin.card := by
    subst hCin
    have hs := (univ : Finset (Fin m)).card_filter_add_card_filter_not
      (fun j : Fin m => n + j.val ∈ cone C C.output (n + m) 0)
    rw [card_univ, Fintype.card_fin] at hs
    have : (univ.filter (fun j : Fin m => ¬ n + j.val ∈ cone C C.output (n + m) 0)).card ≤ maxColClass A := by
      rcases (univ.filter (fun j : Fin m => ¬ n + j.val ∈ cone C C.output (n + m) 0)).eq_empty_or_nonempty with h | ⟨j0, hj0⟩
      · rw [h]; exact Nat.zero_le _
      · refine le_trans (card_le_card ?_) (le_sup (f := fun j => (colClass A j).card) (mem_univ j0))
        intro j hj
        refine mem_filter.2 ⟨mem_univ _, fun u => ?_⟩
        rw [← hrep u j, ← hrep u j0, col_out C hr j (mem_filter.1 hj).2 u, col_out C hr j0 (mem_filter.1 hj0).2 u]
    have := Nat.sub_le_sub_left this m
    omega
  have hd : Disjoint (Rin.image (fun i : Fin n => i.val)) (Cin.image (fun j : Fin m => n + j.val)) := by
    rw [disjoint_left]
    intro w h1 h2
    obtain ⟨i, -, rfl⟩ := mem_image.1 h1
    obtain ⟨j, -, hj⟩ := mem_image.1 h2
    have := i.isLt
    omega
  have hsub : Rin.image (fun i : Fin n => i.val) ∪ Cin.image (fun j : Fin m => n + j.val) ⊆
      (cone C C.output (n + m) 0).filter (· < n + m) := by
    intro w hw
    rw [mem_filter]
    rcases mem_union.1 hw with h | h
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 h
      rw [hRin, mem_filter] at hi
      exact ⟨hi.2, by have := i.isLt; omega⟩
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 h
      rw [hCin, mem_filter] at hj
      exact ⟨hj.2, by have := j.isLt; omega⟩
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hd, card_image_of_injective _ Fin.val_injective,
    card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h))] at h1
  have h2 := cone_card (r := C.output) C hl hr
  unfold Circuit.size
  omega

theorem no_rep_not (K : ℕ) (hK : K + 2 ≤ (n - maxRowClass A) + (m - maxColClass A)) :
    ¬ ∃ C : Circuit, FanInTwo C ∧ ReadsBack (n + m) C ∧ C.size ≤ K ∧ PEqualNP.Represents.Represents A C := by
  rintro ⟨C, hf, hr, hs, hrep⟩
  have := bound_not C A (fun g hg => (hf g hg).2) hr hrep
  omega

end LiftLean.OneHot

namespace LiftLean.OneHot
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover Finset

variable (C : Circuit) {r : ℕ}

def Good (r N j : ℕ) : Prop :=
  N + j ∈ cone C r N (j + 1) ∧ (gateAt C j).inputs.toFinset.card = 2 ∧
    ∀ w ∈ (gateAt C j).inputs, w ∉ cone C r N (j + 1)

theorem step_card (hm : ∀ g ∈ C.gates, g.inputs.length ≤ 2) {N : ℕ} (hr : ReadsBack N C) {j : ℕ}
    (hj : j < C.gates.length) :
    ((cone C r N j).filter (· < N + j)).card ≤ ((cone C r N (j + 1)).filter (· < N + (j + 1))).card + 1 ∧
    (¬ Good C r N j →
      ((cone C r N j).filter (· < N + j)).card ≤ ((cone C r N (j + 1)).filter (· < N + (j + 1))).card) := by
  rw [cone_succ C hj]
  set F := (cone C r N (j + 1)).filter (· < N + (j + 1)) with hF
  set I := (gateAt C j).inputs.toFinset with hI
  have hl : I.card ≤ 2 := (List.toFinset_card_le _).trans (hm _ (gateAt_mem hj))
  split_ifs with hin
  · have hsub : (cone C r N (j + 1) ∪ I).filter (· < N + j) ⊆ F.erase (N + j) ∪ I := by
      intro w hw
      rw [mem_filter, mem_union] at hw
      rw [mem_union, mem_erase, mem_filter]
      rcases hw.1 with h' | h'
      · exact Or.inl ⟨by omega, h', by omega⟩
      · exact Or.inr h'
    have hmem : N + j ∈ F := mem_filter.2 ⟨hin, by omega⟩
    have he := card_erase_of_mem hmem
    have hu := card_union_add_card_inter (F.erase (N + j)) I
    have hpos : 0 < F.card := card_pos.2 ⟨_, hmem⟩
    have hs := card_le_card hsub
    refine ⟨by omega, fun hb => ?_⟩
    by_cases h2 : I.card = 2
    · have : ∃ w ∈ (gateAt C j).inputs, w ∈ cone C r N (j + 1) := by
        by_contra hc
        push_neg at hc
        exact hb ⟨hin, h2, hc⟩
      obtain ⟨w, hw, hwc⟩ := this
      have hwI : w ∈ F.erase (N + j) ∩ I := by
        have := hr j hj w hw
        rw [mem_inter, mem_erase, mem_filter]
        exact ⟨⟨by omega, hwc, by omega⟩, List.mem_toFinset.2 hw⟩
      have := card_pos.2 ⟨w, hwI⟩
      omega
    · omega
  · have : (cone C r N (j + 1)).filter (· < N + j) ⊆ F := by
      intro w hw
      rw [mem_filter] at hw ⊢
      exact ⟨hw.1, by omega⟩
    have := card_le_card this
    exact ⟨by omega, fun _ => this⟩

theorem down_card (hm : ∀ g ∈ C.gates, g.inputs.length ≤ 2) {N : ℕ} (hr : ReadsBack N C) :
    ∀ d j, j + d ≤ C.gates.length →
      ((cone C r N j).filter (· < N + j)).card ≤ ((cone C r N (j + d)).filter (· < N + (j + d))).card + d
  | 0, j, _ => le_refl _
  | d + 1, j, h => by
    have h1 := (step_card (r := r) C hm hr (j := j) (by omega)).1
    have h2 := down_card hm hr d (j + 1) (by omega)
    rw [show j + 1 + d = j + (d + 1) by omega] at h2
    omega

theorem tight_good (hm : ∀ g ∈ C.gates, g.inputs.length ≤ 2) {N : ℕ} (hr : ReadsBack N C)
    (ht : C.gates.length + 1 ≤ ((cone C r N 0).filter (· < N)).card) :
    ∀ j < C.gates.length, Good C r N j := by
  intro j hj
  by_contra hb
  have h1 := down_card (r := r) C hm hr j 0 (by omega)
  have h2 := (step_card (r := r) C hm hr hj).2 hb
  have h3 := cone_card_aux (r := r) C hm hr (C.gates.length - (j + 1)) (j + 1) (by omega)
  simp only [zero_add, add_zero] at h1
  omega

theorem cone_mono (N : ℕ) : ∀ d j, cone C r N (j + d) ⊆ cone C r N j
  | 0, _ => Subset.refl _
  | d + 1, j => (cone_sub C N (j + d)).trans (cone_mono N d j)

theorem ins_mem {N k : ℕ} (hk : k < C.gates.length) (hin : N + k ∈ cone C r N (k + 1)) {w : ℕ}
    (hw : w ∈ (gateAt C k).inputs) : w ∈ cone C r N k := by
  rw [cone_succ C hk, if_pos hin]
  exact mem_union_right _ (List.mem_toFinset.2 hw)

def RO : Prop :=
  ∀ j k, j < C.gates.length → k < C.gates.length → ∀ w, w ∈ (gateAt C j).inputs → w ∈ (gateAt C k).inputs → j = k

theorem read_once {N : ℕ} (hg : ∀ j < C.gates.length, Good C r N j) : RO C := by
  have key : ∀ j k, j < k → k < C.gates.length → ∀ w, w ∈ (gateAt C j).inputs → w ∉ (gateAt C k).inputs := by
    intro j k hjk hk w hwj hwk
    have h1 := ins_mem C hk (hg k hk).1 hwk
    have h2 := cone_mono (r := r) C N (k - (j + 1)) (j + 1)
    rw [show j + 1 + (k - (j + 1)) = k by omega] at h2
    exact (hg j (by omega)).2.2 w hwj (h2 h1)
  intro j k hj hk w hwj hwk
  rcases lt_trichotomy j k with h | h | h
  · exact absurd hwk (key j k h hk w hwj)
  · exact h
  · exact absurd hwj (key k j h hj w hwk)

theorem cone_le {N : ℕ} (hr : ReadsBack N C) (a : ℕ) :
    ∀ d j, j + d = C.gates.length → ∀ w ∈ cone C a N j, w ≤ a
  | 0, j, h => by
    intro w hw
    rw [cone_of_ge C (by omega), mem_singleton] at hw
    omega
  | d + 1, j, h => by
    intro w hw
    have hj : j < C.gates.length := by omega
    have ih := cone_le hr a d (j + 1) (by omega)
    rw [cone_succ C hj] at hw
    split_ifs at hw with hin
    · rcases mem_union.1 hw with h' | h'
      · exact ih w h'
      · have := hr j hj w (List.mem_toFinset.1 h')
        have := ih _ hin
        omega
    · exact ih w hw

theorem cone_le0 {N : ℕ} (hr : ReadsBack N C) {a w : ℕ} (hw : w ∈ cone C a N 0) : w ≤ a :=
  cone_le C hr a C.gates.length 0 (by omega) w hw

theorem cone_reader (a : ℕ) {N : ℕ} :
    ∀ d j, j + d = C.gates.length → ∀ w ∈ cone C a N j, w ≠ a →
      ∃ k, j ≤ k ∧ k < C.gates.length ∧ N + k ∈ cone C a N (k + 1) ∧ w ∈ (gateAt C k).inputs
  | 0, j, h => by
    intro w hw hne
    rw [cone_of_ge C (by omega), mem_singleton] at hw
    exact absurd hw hne
  | d + 1, j, h => by
    intro w hw hne
    have hj : j < C.gates.length := by omega
    have ih := cone_reader a (N := N) d (j + 1) (by omega)
    rw [cone_succ C hj] at hw
    split_ifs at hw with hin
    · rcases mem_union.1 hw with h' | h'
      · obtain ⟨k, hk1, hk2, hk3, hk4⟩ := ih w h' hne
        exact ⟨k, by omega, hk2, hk3, hk4⟩
      · exact ⟨j, le_refl _, hj, hin, List.mem_toFinset.1 h'⟩
    · obtain ⟨k, hk1, hk2, hk3, hk4⟩ := ih w hw hne
      exact ⟨k, by omega, hk2, hk3, hk4⟩

theorem reader0 {N a w : ℕ} (hw : w ∈ cone C a N 0) (hne : w ≠ a) :
    ∃ k < C.gates.length, N + k ∈ cone C a N 0 ∧ w ∈ (gateAt C k).inputs := by
  obtain ⟨k, -, hk, hin, hwk⟩ := cone_reader C a C.gates.length 0 (by omega) w hw hne
  exact ⟨k, hk, cone_sub0 C N (k + 1) hin, hwk⟩

theorem climb {N : ℕ} (hr : ReadsBack N C) (hro : RO C) (a b : ℕ) :
    ∀ d c, a ≤ c + d → c ∈ cone C a N 0 → c ∈ cone C b N 0 → a ∈ cone C b N 0 ∨ b ∈ cone C a N 0
  | 0, c, h, ha, hb => by
    have := cone_le0 C hr ha
    rw [show a = c by omega]
    exact Or.inl hb
  | d + 1, c, h, ha, hb => by
    by_cases hca : c = a
    · subst hca; exact Or.inl hb
    by_cases hcb : c = b
    · subst hcb; exact Or.inr ha
    obtain ⟨k, hk, hka, hck⟩ := reader0 C ha hca
    obtain ⟨k', hk', hkb, hck'⟩ := reader0 C hb hcb
    obtain rfl := hro k k' hk hk' c hck hck'
    have := hr k hk c hck
    exact climb hr hro a b d (N + k) (by omega) hka hkb

theorem not_up {N : ℕ} (hr : ReadsBack N C) (hro : RO C) {j x y : ℕ} (hj : j < C.gates.length)
    (hx : x ∈ (gateAt C j).inputs) (hy : y ∈ (gateAt C j).inputs) (hxy : x ≠ y) : x ∉ cone C y N 0 := by
  intro h
  obtain ⟨k, hk, hky, hxk⟩ := reader0 C h hxy
  obtain rfl := hro k j hk hj x hxk hx
  have := cone_le0 C hr hky
  have := hr k hj y hy
  omega

theorem disj {N : ℕ} (hr : ReadsBack N C) (hro : RO C) {j x y : ℕ} (hj : j < C.gates.length)
    (hx : x ∈ (gateAt C j).inputs) (hy : y ∈ (gateAt C j).inputs) (hxy : x ≠ y) :
    ∀ c, c ∈ cone C x N 0 → c ∉ cone C y N 0 := by
  intro c hcx hcy
  rcases climb C hr hro x y x c (by omega) hcx hcy with h | h
  · exact not_up C hr hro hj hx hy hxy h
  · exact not_up C hr hro hj hy hx (Ne.symm hxy) h

theorem two_of_card {l : List ℕ} (hl : l.length ≤ 2) (hc : l.toFinset.card = 2) : ∃ a b, a ≠ b ∧ l = [a, b] := by
  match l, hl, hc with
  | [], _, hc => simp at hc
  | [a], _, hc => simp at hc
  | [a, b], _, hc =>
    refine ⟨a, b, fun h => ?_, rfl⟩
    subst h
    simp at hc
  | _ :: _ :: _ :: _, hl, _ => simp at hl

variable {n m : ℕ}

def inp (u : Option (Fin n)) (v : Option (Fin m)) : List Bool :=
  List.ofFn (fun i : Fin n => decide (some i = u)) ++ List.ofFn (fun j : Fin m => decide (some j = v))

theorem inp_length (u : Option (Fin n)) (v : Option (Fin m)) : (inp u v).length = n + m := by
  simp [inp]

def F (w : ℕ) (u : Option (Fin n)) (v : Option (Fin m)) : Bool := wl C (inp u v) w

def Inv (f : Option (Fin n) → Option (Fin m) → Bool) : Prop :=
  ∀ (u u' : Fin n) (v v' : Fin m), f (some u) (some v) = true → f (some u') (some v) = true →
    f (some u) (some v') = true → f (some u) none = false → f (some u') none = false →
    f none (some v) = false → f none (some v') = false → f (some u') (some v') = true

section Steps
variable (fa fb : Option (Fin n) → Option (Fin m) → Bool) (Ra Rb : Fin n → Prop) (Ca Cb : Fin m → Prop)
  (hRa : ∀ u, ¬ Ra u → ∀ v, fa (some u) v = fa none v) (hRb : ∀ u, ¬ Rb u → ∀ v, fb (some u) v = fb none v)
  (hCa : ∀ v, ¬ Ca v → ∀ u, fa u (some v) = fa u none) (hCb : ∀ v, ¬ Cb v → ∀ u, fb u (some v) = fb u none)
  (hdR : ∀ u, Ra u → ¬ Rb u) (hdC : ∀ v, Ca v → ¬ Cb v)
include hRa hRb hCa hCb hdR hdC

theorem or_half (ha : Inv fa) (u u' : Fin n) (v v' : Fin m) (h1 : fa (some u) (some v) = true)
    (h2 : (fa (some u') (some v) || fb (some u') (some v)) = true)
    (h3 : (fa (some u) (some v') || fb (some u) (some v')) = true)
    (h4 : (fa (some u) none || fb (some u) none) = false) (h5 : (fa (some u') none || fb (some u') none) = false)
    (h6 : (fa none (some v) || fb none (some v)) = false) (h7 : (fa none (some v') || fb none (some v')) = false) :
    (fa (some u') (some v') || fb (some u') (some v')) = true := by
  rw [Bool.or_eq_false_iff] at h4 h5 h6 h7
  have hu : Ra u := by
    by_contra hn
    rw [hRa u hn, h6.1] at h1
    exact absurd h1 (by simp)
  have hv : Ca v := by
    by_contra hn
    rw [hCa v hn, h4.1] at h1
    exact absurd h1 (by simp)
  have e2 : fb (some u') (some v) = false := by rw [hCb v (hdC v hv), h5.2]
  have e3 : fb (some u) (some v') = false := by rw [hRb u (hdR u hu), h7.2]
  rw [e2, Bool.or_false] at h2
  rw [e3, Bool.or_false] at h3
  rw [ha u u' v v' h1 h2 h3 h4.1 h5.1 h6.1 h7.1, Bool.true_or]

theorem and_half (za : fa none none = false) (zb : fb none none = false) (u u' : Fin n) (v v' : Fin m)
    (hu : Ra u) (hv : Cb v)
    (h2 : (fa (some u') (some v) && fb (some u') (some v)) = true)
    (h3 : (fa (some u) (some v') && fb (some u) (some v')) = true) :
    (fa (some u') (some v') && fb (some u') (some v')) = true := by
  rw [Bool.and_eq_true] at h2 h3 ⊢
  have hu' : Ra u' := by
    by_contra hn
    have := h2.1
    rw [hRa u' hn, hCa v (fun h => hdC v h hv), za] at this
    exact absurd this (by simp)
  have hv' : Cb v' := by
    by_contra hn
    have := h3.2
    rw [hCb v' hn, hRb u (hdR u hu), zb] at this
    exact absurd this (by simp)
  constructor
  · rw [hCa v' (fun h => hdC v' h hv'), ← hCa v (fun h => hdC v h hv)]
    exact h2.1
  · rw [hRb u' (hdR u' hu'), ← hRb u (hdR u hu)]
    exact h3.2

end Steps

theorem or_step (fa fb : Option (Fin n) → Option (Fin m) → Bool) (Ra Rb : Fin n → Prop) (Ca Cb : Fin m → Prop)
    (hRa : ∀ u, ¬ Ra u → ∀ v, fa (some u) v = fa none v) (hRb : ∀ u, ¬ Rb u → ∀ v, fb (some u) v = fb none v)
    (hCa : ∀ v, ¬ Ca v → ∀ u, fa u (some v) = fa u none) (hCb : ∀ v, ¬ Cb v → ∀ u, fb u (some v) = fb u none)
    (hdR : ∀ u, Ra u → ¬ Rb u) (hdC : ∀ v, Ca v → ¬ Cb v) (ha : Inv fa) (hb : Inv fb) :
    Inv (fun x y => fa x y || fb x y) := by
  intro u u' v v' h1 h2 h3 h4 h5 h6 h7
  simp only at h1 h2 h3 h4 h5 h6 h7 ⊢
  rcases Bool.or_eq_true_iff.1 h1 with h1 | h1
  · exact or_half fa fb Ra Rb Ca Cb hRa hRb hCa hCb hdR hdC ha u u' v v' h1 h2 h3 h4 h5 h6 h7
  · rw [Bool.or_comm] at h2 h3 h4 h5 h6 h7 ⊢
    exact or_half fb fa Rb Ra Cb Ca hRb hRa hCb hCa (fun u h h' => hdR u h' h) (fun v h h' => hdC v h' h) hb
      u u' v v' h1 h2 h3 h4 h5 h6 h7

theorem and_step (fa fb : Option (Fin n) → Option (Fin m) → Bool) (Ra Rb : Fin n → Prop) (Ca Cb : Fin m → Prop)
    (hRa : ∀ u, ¬ Ra u → ∀ v, fa (some u) v = fa none v) (hRb : ∀ u, ¬ Rb u → ∀ v, fb (some u) v = fb none v)
    (hCa : ∀ v, ¬ Ca v → ∀ u, fa u (some v) = fa u none) (hCb : ∀ v, ¬ Cb v → ∀ u, fb u (some v) = fb u none)
    (hdR : ∀ u, Ra u → ¬ Rb u) (hdC : ∀ v, Ca v → ¬ Cb v) (za : fa none none = false) (zb : fb none none = false) :
    Inv (fun x y => fa x y && fb x y) := by
  intro u u' v v' h1 h2 h3 _ _ _ _
  simp only at h1 h2 h3 ⊢
  have h1' := Bool.and_eq_true _ _ ▸ h1
  by_cases hu : Ra u
  · have hv : Cb v := by
      by_contra hn
      have := h1'.2
      rw [hRb u (hdR u hu), hCb v hn, zb] at this
      exact absurd this (by simp)
    exact and_half fa fb Ra Rb Ca Cb hRa hRb hCa hCb hdR hdC za zb u u' v v' hu hv h2 h3
  · have hv : Ca v := by
      by_contra hn
      have := h1'.1
      rw [hRa u hu, hCa v hn, za] at this
      exact absurd this (by simp)
    have hu' : Rb u := by
      by_contra hn
      have := h1'.2
      rw [hRb u hn, hCb v (hdC v hv), zb] at this
      exact absurd this (by simp)
    rw [Bool.and_comm] at h2 h3 ⊢
    exact and_half fb fa Rb Ra Cb Ca hRb hRa hCb hCa (fun u h h' => hdR u h' h) (fun v h h' => hdC v h' h) zb za
      u u' v v' hu' hv h2 h3

theorem oneEach_eq (u : Fin n) (v : Fin m) : PEqualNP.Represents.oneEach u v = inp (some u) (some v) := by
  simp [PEqualNP.Represents.oneEach, inp]

theorem inp_getD (u : Option (Fin n)) (v : Option (Fin m)) (k : ℕ) : (inp u v).getD k false =
    if h : k < n then decide (some ⟨k, h⟩ = u) else if h' : k - n < m then decide (some ⟨k - n, h'⟩ = v) else false :=
  getD_app _ _ k

theorem F_input {w : ℕ} (hw : w < n + m) (u : Option (Fin n)) (v : Option (Fin m)) :
    F C w u v = (inp u v).getD w false := by
  unfold F
  exact wl_input C (by rw [inp_length]; exact hw)

theorem F_gate (hr : ReadsBack (n + m) C) {k : ℕ} (hk : k < C.gates.length) (u : Option (Fin n))
    (v : Option (Fin m)) :
    F C (n + m + k) u v = (gateAt C k).op.eval ((gateAt C k).inputs.map (fun i => F C i u v)) := by
  unfold F
  have h := wl_gate C (x := inp u v) (by rw [inp_length]; exact hr) hk
  rw [inp_length] at h
  exact h

theorem agree_row (hr : ReadsBack (n + m) C) (a : ℕ) (u : Fin n) (hu : u.val ∉ cone C a (n + m) 0)
    (v : Option (Fin m)) : F C a (some u) v = F C a (none : Option (Fin n)) v := by
  have hx := inp_length (some u) v
  have hrx : ReadsBack (inp (some u) v).length C := hx ▸ hr
  refine wl_agree C (r := a) (hx.trans (inp_length _ _).symm) hrx ?_ a (by rw [hx]; exact root_mem C _)
  intro w hw hwl
  rw [hx] at hw hwl
  rw [inp_getD, inp_getD]
  split_ifs with h
  · have : (⟨w, h⟩ : Fin n) ≠ u := fun he => hu (by rw [← he]; exact hw)
    simp [this]
  all_goals rfl

theorem agree_col (hr : ReadsBack (n + m) C) (a : ℕ) (v : Fin m) (hv : n + v.val ∉ cone C a (n + m) 0)
    (u : Option (Fin n)) : F C a u (some v) = F C a u (none : Option (Fin m)) := by
  have hx := inp_length u (some v)
  have hrx : ReadsBack (inp u (some v)).length C := hx ▸ hr
  refine wl_agree C (r := a) (hx.trans (inp_length _ _).symm) hrx ?_ a (by rw [hx]; exact root_mem C _)
  intro w hw hwl
  rw [hx] at hw hwl
  rw [inp_getD, inp_getD]
  split_ifs with h h'
  · rfl
  · have : (⟨w - n, h'⟩ : Fin m) ≠ v := fun he => hv (by
      have : w = n + v.val := by rw [← he]; simp; omega
      rw [← this]; exact hw)
    simp [this]
  all_goals rfl

theorem inv_input {w : ℕ} (hw : w < n + m) : Inv (F C w (n := n) (m := m)) := by
  intro u u' v v' h1 _ _ h4 _ h6 _
  rw [F_input C hw, inp_getD] at h1 h4 h6
  split_ifs at h1 h4 h6 <;> simp_all

theorem inv_ge {w : ℕ} (hw : n + m + C.gates.length ≤ w) : Inv (F C w (n := n) (m := m)) := by
  intro u u' v v' h1 _ _ _ _ _ _
  unfold F at h1
  rw [wl_ge C (by rw [inp_length]; omega)] at h1
  exact absurd h1 (by simp)

theorem op_cases (hm : Monotone2 C) {k : ℕ} (hk : k < C.gates.length) :
    (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or := by
  have := (hm _ (gateAt_mem hk)).1
  simpa using this

theorem z_false (hm : Monotone2 C) (hr : ReadsBack (n + m) C)
    (h2 : ∀ k < C.gates.length, ∃ a b, (gateAt C k).inputs = [a, b]) :
    ∀ w, F C w (none : Option (Fin n)) (none : Option (Fin m)) = false := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    by_cases h1 : w < n + m
    · rw [F_input C h1, inp_getD]
      split_ifs <;> simp
    by_cases h3 : n + m + C.gates.length ≤ w
    · unfold F
      exact wl_ge C (by rw [inp_length]; omega)
    obtain ⟨k, rfl⟩ : ∃ k, w = n + m + k := ⟨w - (n + m), by omega⟩
    have hk : k < C.gates.length := by omega
    obtain ⟨a, b, hab⟩ := h2 k hk
    have ha := ih a (by have := hr k hk a (by rw [hab]; simp); omega)
    have hb := ih b (by have := hr k hk b (by rw [hab]; simp); omega)
    rw [F_gate C hr hk, hab]
    rcases op_cases C hm hk with h | h <;> simp [h, GateOp.eval, ha, hb]

theorem inv_all (hm : Monotone2 C) (hr : ReadsBack (n + m) C)
    (hg : ∀ j < C.gates.length, Good C C.output (n + m) j) : ∀ w, Inv (F C w (n := n) (m := m)) := by
  have hro := read_once C hg
  have h2 : ∀ k < C.gates.length, ∃ a b, a ≠ b ∧ (gateAt C k).inputs = [a, b] :=
    fun k hk => two_of_card ((hm _ (gateAt_mem hk)).2) (hg k hk).2.1
  have hz := z_false C hm hr (n := n) (m := m) (fun k hk => by
    obtain ⟨a, b, -, h⟩ := h2 k hk
    exact ⟨a, b, h⟩)
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    by_cases h1 : w < n + m
    · exact inv_input C h1
    by_cases h3 : n + m + C.gates.length ≤ w
    · exact inv_ge C h3
    obtain ⟨k, rfl⟩ : ∃ k, w = n + m + k := ⟨w - (n + m), by omega⟩
    have hk : k < C.gates.length := by omega
    obtain ⟨a, b, hne, hab⟩ := h2 k hk
    have hain : a ∈ (gateAt C k).inputs := by rw [hab]; simp
    have hbin : b ∈ (gateAt C k).inputs := by rw [hab]; simp
    have hia := ih a (by have := hr k hk a hain; omega)
    have hib := ih b (by have := hr k hk b hbin; omega)
    have hd := disj C hr hro hk hain hbin hne
    have hF : (F C (n + m + k) : Option (Fin n) → Option (Fin m) → Bool) = fun x y => (gateAt C k).op.eval [F C a x y, F C b x y] := by
      funext x y
      rw [F_gate C hr hk, hab]
      rfl
    rw [hF]
    rcases op_cases C hm hk with h | h
    · have e : (fun x y => (gateAt C k).op.eval [F C a x y, F C b x y]) =
          fun (x : Option (Fin n)) (y : Option (Fin m)) => F C a x y && F C b x y := by
        funext x y
        simp [h, GateOp.eval]
      rw [e]
      exact and_step (F C a) (F C b) (fun u => u.val ∈ cone C a (n + m) 0) (fun u => u.val ∈ cone C b (n + m) 0)
        (fun v => n + v.val ∈ cone C a (n + m) 0) (fun v => n + v.val ∈ cone C b (n + m) 0)
        (fun u hu v => agree_row C hr a u hu v) (fun u hu v => agree_row C hr b u hu v)
        (fun v hv u => agree_col C hr a v hv u) (fun v hv u => agree_col C hr b v hv u)
        (fun u hu => hd _ hu) (fun v hv => hd _ hv) (hz a) (hz b)
    · have e : (fun x y => (gateAt C k).op.eval [F C a x y, F C b x y]) =
          fun (x : Option (Fin n)) (y : Option (Fin m)) => F C a x y || F C b x y := by
        funext x y
        simp [h, GateOp.eval]
      rw [e]
      exact or_step (F C a) (F C b) (fun u => u.val ∈ cone C a (n + m) 0) (fun u => u.val ∈ cone C b (n + m) 0)
        (fun v => n + v.val ∈ cone C a (n + m) 0) (fun v => n + v.val ∈ cone C b (n + m) 0)
        (fun u hu v => agree_row C hr a u hu v) (fun u hu v => agree_row C hr b u hu v)
        (fun v hv u => agree_col C hr a v hv u) (fun v hv u => agree_col C hr b v hv u)
        (fun u hu => hd _ hu) (fun v hv => hd _ hv) hia hib

theorem mono_col (hm : Monotone2 C) (hr : ReadsBack (n + m) C) (w : ℕ) (u : Option (Fin n)) (v : Fin m)
    (h : F C w u (none : Option (Fin m)) = true) : F C w u (some v) = true :=
  wl_mono C hm (x := inp u none) (y := inp u (some v)) (by rw [inp_length, inp_length])
    (by rw [inp_length]; exact hr) (by
      intro k hk
      rw [inp_getD] at hk ⊢
      split_ifs at hk ⊢ <;> simp_all) w (by unfold F at h; exact h)

theorem mono_row (hm : Monotone2 C) (hr : ReadsBack (n + m) C) (w : ℕ) (u : Fin n) (v : Option (Fin m))
    (h : F C w (none : Option (Fin n)) v = true) : F C w (some u) v = true :=
  wl_mono C hm (x := inp none v) (y := inp (some u) v) (by rw [inp_length, inp_length])
    (by rw [inp_length]; exact hr) (by
      intro k hk
      rw [inp_getD] at hk ⊢
      split_ifs at hk ⊢ <;> simp_all) w (by unfold F at h; exact h)

theorem bound1 (A : Fin n → Fin m → Bool) (hm : Monotone2 C) (hr : ReadsBack (n + m) C)
    (hrep : PEqualNP.Represents.Represents A C) (u₁ u₂ u₃ : Fin n) (v₁ v₂ v₃ : Fin m)
    (h : A u₁ v₁ = true ∧ A u₂ v₁ = true ∧ A u₁ v₂ = true ∧ A u₂ v₂ = false ∧ A u₁ v₃ = false ∧ A u₃ v₁ = false) :
    (essRows A).card + (essCols A).card ≤ C.size := by
  by_contra hlt
  push Not at hlt
  have h1 := ess_le_cone C A hm hr hrep
  have hg := tight_good (r := C.output) C (fun g hg => (hm g hg).2) hr (by unfold Circuit.size at hlt; omega)
  have hI := inv_all C hm hr hg C.output
  have hA : ∀ u v, F C C.output (some u) (some v) = A u v := by
    intro u v
    rw [← hrep u v, oneEach_eq]
    rfl
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h
  have r1 : F C C.output (some u₁) (none : Option (Fin m)) = false := by
    by_contra hc
    have := mono_col C hm hr _ _ v₃ (by simpa using hc)
    rw [hA, e5] at this
    exact absurd this (by simp)
  have r2 : F C C.output (some u₂) (none : Option (Fin m)) = false := by
    by_contra hc
    have := mono_col C hm hr _ _ v₂ (by simpa using hc)
    rw [hA, e4] at this
    exact absurd this (by simp)
  have c1 : F C C.output (none : Option (Fin n)) (some v₁) = false := by
    by_contra hc
    have := mono_row C hm hr _ u₃ _ (by simpa using hc)
    rw [hA, e6] at this
    exact absurd this (by simp)
  have c2 : F C C.output (none : Option (Fin n)) (some v₂) = false := by
    by_contra hc
    have := mono_row C hm hr _ u₂ _ (by simpa using hc)
    rw [hA, e4] at this
    exact absurd this (by simp)
  have := hI u₁ u₂ v₁ v₂ (by rw [hA]; exact e1) (by rw [hA]; exact e2) (by rw [hA]; exact e3) r1 r2 c1 c2
  rw [hA, e4] at this
  exact absurd this (by simp)

theorem no_rep1 (A : Fin n → Fin m → Bool) (K : ℕ) (hK : K + 1 ≤ (essRows A).card + (essCols A).card)
    (u₁ u₂ u₃ : Fin n) (v₁ v₂ v₃ : Fin m)
    (h : A u₁ v₁ = true ∧ A u₂ v₁ = true ∧ A u₁ v₂ = true ∧ A u₂ v₂ = false ∧ A u₁ v₃ = false ∧ A u₃ v₁ = false) :
    ¬ ∃ C : Circuit, Monotone2 C ∧ ReadsBack (n + m) C ∧ C.size ≤ K ∧ PEqualNP.Represents.Represents A C := by
  rintro ⟨C, hm, hr, hs, hrep⟩
  have := bound1 C A hm hr hrep u₁ u₂ u₃ v₁ v₂ v₃ h
  omega

end LiftLean.OneHot

namespace LiftLean
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def fixGate (L : ℕ) (g : Gate) : Gate :=
  match g.op with
  | .or => ⟨.or, g.inputs.filter (· < L)⟩
  | .and => if g.inputs.all (· < L) then g else ⟨.or, []⟩
  | .not => match g.inputs with
    | [] => g
    | a :: _ => if a < L then ⟨.not, [a]⟩ else ⟨.and, []⟩
  | _ => g

def fixList : ℕ → List Gate → List Gate
  | _, [] => []
  | L, g :: gs => fixGate L g :: fixList (L + 1) gs

def okOp (g : Gate) : Prop := g.op = .and ∨ g.op = .or ∨ g.op = .not

theorem getD_ge {w : List Bool} {i : ℕ} (h : w.length ≤ i) : w.getD i false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem fix_step (w : List Bool) (g : Gate) (hg : okOp g) : stepW w (fixGate w.length g) = stepW w g := by
  rcases g with ⟨op, l⟩
  rcases hg with h | h | h <;> simp only at h <;> subst h
  · simp only [fixGate]
    split_ifs with hall
    · rfl
    · unfold stepW
      have hex : ∃ i ∈ l, ¬ i < w.length := by
        by_contra hc; push_neg at hc; exact hall (List.all_eq_true.2 (fun i hi => by simpa using hc i hi))
      obtain ⟨i0, hi0, hi0'⟩ := hex
      have hf : (l.map fun i => w.getD i false).all id = false := by
        rw [Bool.eq_false_iff]; intro ht
        have := List.all_eq_true.1 ht (w.getD i0 false) (List.mem_map.2 ⟨i0, hi0, rfl⟩)
        rw [getD_ge (by omega)] at this; exact absurd this (by simp)
      simp only [GateOp.eval, List.map_nil, List.any_nil]
      rw [hf]
  · simp only [fixGate, stepW]
    congr 2
    simp only [GateOp.eval, List.any_map]
    rw [List.any_filter]
    refine List.any_congr rfl (fun i => ?_)
    by_cases hi : i < w.length
    · simp [hi]
    · simp [hi, getD_ge (show w.length ≤ i by omega)]
  · cases l with
    | nil => rfl
    | cons a l =>
      simp only [fixGate]
      split_ifs with ha
      · simp [stepW, GateOp.eval]
      · simp only [stepW, GateOp.eval, List.map_cons, List.headD_cons]
        rw [getD_ge (show w.length ≤ a by omega)]
        rfl

theorem fix_fold : ∀ (gs : List Gate) (w : List Bool), (∀ g ∈ gs, okOp g) →
    (fixList w.length gs).foldl stepW w = gs.foldl stepW w
  | [], _, _ => rfl
  | g :: gs, w, h => by
    simp only [fixList, List.foldl_cons]
    rw [fix_step w g (h g (by simp))]
    have := fix_fold gs (stepW w g) (fun g' hg' => h g' (by simp [hg']))
    rw [show (stepW w g).length = w.length + 1 by simp [stepW]] at this
    exact this

theorem fixList_length : ∀ (L : ℕ) (gs : List Gate), (fixList L gs).length = gs.length
  | _, [] => rfl
  | L, _ :: gs => by simp [fixList, fixList_length (L + 1) gs]

theorem fixList_getD : ∀ (L : ℕ) (gs : List Gate) (j : ℕ), j < gs.length →
    (fixList L gs).getD j ⟨GateOp.or, []⟩ = fixGate (L + j) (gs.getD j ⟨GateOp.or, []⟩)
  | _, [], _, h => by simp at h
  | L, g :: gs, 0, _ => by simp [fixList]
  | L, g :: gs, j + 1, h => by
    simp only [fixList, List.getD_cons_succ]
    rw [fixList_getD (L + 1) gs j (by simpa using h)]
    congr 1; omega

theorem fixList_mem : ∀ (L : ℕ) (gs : List Gate) (g : Gate), g ∈ fixList L gs → ∃ L' g', g' ∈ gs ∧ g = fixGate L' g'
  | _, [], _, h => by simp [fixList] at h
  | L, g :: gs, g0, h => by
    simp only [fixList, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨L, g, by simp, rfl⟩
    · obtain ⟨L', g', hg', rfl⟩ := fixList_mem (L + 1) gs g0 h
      exact ⟨L', g', by simp [hg'], rfl⟩

theorem fixGate_inputs_lt (L : ℕ) (g : Gate) (hg : okOp g) : ∀ i ∈ (fixGate L g).inputs, i < L := by
  rcases g with ⟨op, l⟩
  rcases hg with h | h | h <;> simp only at h <;> subst h
  · intro i hi
    simp only [fixGate] at hi
    split_ifs at hi with hall
    · simpa using List.all_eq_true.1 hall i hi
    · simp at hi
  · intro i hi
    simp only [fixGate] at hi
    simpa using (List.mem_filter.1 hi).2
  · intro i hi
    cases l with
    | nil => simp [fixGate] at hi
    | cons a l =>
      simp only [fixGate] at hi
      split_ifs at hi with ha
      · simp at hi; omega
      · simp at hi

def fixC (N : ℕ) (C : Circuit) : Circuit := ⟨fixList N C.gates, C.output⟩

theorem fixC_size (N : ℕ) (C : Circuit) : (fixC N C).size = C.size := by
  simp [fixC, Circuit.size, fixList_length]

theorem fixC_wires (C : Circuit) (h : ∀ g ∈ C.gates, okOp g) (x : List Bool) :
    (fixC x.length C).wires x = C.wires x := by
  rw [wires_eq, wires_eq]
  exact fix_fold C.gates x h

theorem fixC_eval (C : Circuit) (h : ∀ g ∈ C.gates, okOp g) (x : List Bool) :
    (fixC x.length C).eval x = C.eval x := by
  unfold Circuit.eval
  rw [fixC_wires C h x]
  rfl

theorem fixC_readsBack (N : ℕ) (C : Circuit) (h : ∀ g ∈ C.gates, okOp g) : ReadsBack N (fixC N C) := by
  intro j hj i hi
  have hj' : j < C.gates.length := by simpa [fixC, fixList_length] using hj
  have : gateAt (fixC N C) j = fixGate (N + j) (gateAt C j) := fixList_getD N C.gates j hj'
  rw [this] at hi
  have hok : okOp (gateAt C j) := h (gateAt C j) (gateAt_mem hj')
  exact fixGate_inputs_lt _ _ hok i hi

theorem fixGate_op (L : ℕ) (g : Gate) (hg : g.op = .and ∨ g.op = .or) :
    (fixGate L g).op = .and ∨ (fixGate L g).op = .or := by
  rcases g with ⟨op, l⟩
  rcases hg with h | h <;> simp only at h <;> subst h
  · simp only [fixGate]; split_ifs <;> simp
  · simp [fixGate]

theorem fixGate_len (L : ℕ) (g : Gate) (hg : okOp g) : (fixGate L g).inputs.length ≤ max g.inputs.length 1 := by
  rcases g with ⟨op, l⟩
  rcases hg with h | h | h <;> simp only at h <;> subst h
  · simp only [fixGate]; split_ifs <;> simp
  · simp only [fixGate]; exact (List.length_filter_le _ _).trans (le_max_left _ _)
  · cases l with
    | nil => simp [fixGate]
    | cons a l => simp only [fixGate]; split_ifs <;> simp

theorem fixGate_okop (L : ℕ) (g : Gate) (hg : okOp g) : okOp (fixGate L g) := by
  rcases g with ⟨op, l⟩
  rcases hg with h | h | h <;> simp only at h <;> subst h
  · simp only [fixGate]; split_ifs <;> simp [okOp]
  · simp [fixGate, okOp]
  · cases l with
    | nil => simp [fixGate, okOp]
    | cons a l => simp only [fixGate]; split_ifs <;> simp [okOp]

theorem fixC_monotone2 (N : ℕ) (C : Circuit) (hm : Monotone2 C) : Monotone2 (fixC N C) := by
  intro g hg
  obtain ⟨L, g', hg', rfl⟩ := fixList_mem N C.gates g hg
  have h1 := hm g' hg'
  have hop : g'.op = .and ∨ g'.op = .or := by simpa using h1.1
  have hok : okOp g' := by rcases hop with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
  refine ⟨by rcases fixGate_op L g' hop with h | h <;> simp [h], ?_⟩
  have := fixGate_len L g' hok
  have h2 := h1.2
  omega

theorem fixC_fanInTwo (N : ℕ) (C : Circuit) (hf : FanInTwo C) : FanInTwo (fixC N C) := by
  intro g hg
  obtain ⟨L, g', hg', rfl⟩ := fixList_mem N C.gates g hg
  have h1 := hf g' hg'
  have hok : okOp g' := by simpa [okOp] using h1.1
  refine ⟨?_, ?_⟩
  · rcases fixGate_okop L g' hok with h | h | h <;> simp [h]
  · have := fixGate_len L g' hok
    have h2 := h1.2
    omega

theorem okOp_of_monotone2 {C : Circuit} (hm : Monotone2 C) : ∀ g ∈ C.gates, okOp g := by
  intro g hg
  have := (hm g hg).1
  simp at this
  rcases this with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem okOp_of_fanInTwo {C : Circuit} (hf : FanInTwo C) : ∀ g ∈ C.gates, okOp g := by
  intro g hg
  have := (hf g hg).1
  simpa [okOp] using this

theorem fixC_represents {n m : ℕ} (A : Fin n → Fin m → Bool) (C : Circuit) (h : ∀ g ∈ C.gates, okOp g)
    (hrep : PEqualNP.Represents.Represents A C) : PEqualNP.Represents.Represents A (fixC (n + m) C) := by
  intro u v
  have hl : (PEqualNP.Represents.oneEach u v).length = n + m := OneHot.oneEach_length u v
  have := fixC_eval C h (PEqualNP.Represents.oneEach u v)
  rw [hl] at this
  rw [this]
  exact hrep u v

end LiftLean

namespace LiftLean.OneHot
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover Finset

private def trimGate (g : Gate) : Gate :=
  match g.op with
  | .not => { g with inputs := g.inputs.take 1 }
  | _ => g

private def trim (C : Circuit) : Circuit := { C with gates := C.gates.map trimGate }

private theorem trim_step (w : List Bool) (g : Gate) : stepW w (trimGate g) = stepW w g := by
  rcases g with ⟨op, l⟩
  cases op <;> cases l <;> rfl

private theorem trim_fold (gs : List Gate) (w : List Bool) :
    (gs.map trimGate).foldl stepW w = gs.foldl stepW w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons, List.foldl_cons, ih, trim_step]

private theorem trim_eval (C : Circuit) (w : List Bool) : (trim C).eval w = C.eval w := by
  unfold Circuit.eval
  rw [wires_eq, wires_eq, show (trim C).gates = C.gates.map trimGate from rfl, trim_fold]
  rfl

private theorem trim_at (C : Circuit) (j : ℕ) (hj : j < C.gates.length) :
    gateAt (trim C) j = trimGate (gateAt C j) := by
  simp [gateAt, trim, List.getD_eq_getElem?_getD, hj]

private theorem trim_back (C : Circuit) {N : ℕ} (hr : ReadsBack N C) : ReadsBack N (trim C) := by
  intro j hj i hi
  have hj' : j < C.gates.length := by simpa [trim] using hj
  rw [trim_at C j hj'] at hi
  apply hr j hj' i
  unfold trimGate at hi
  split at hi
  · exact List.mem_of_mem_take hi
  · exact hi

private theorem trim_len (C : Circuit) (hf : FanInTwo C) :
    ∀ g ∈ (trim C).gates, g.inputs.length ≤ 2 := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  unfold trimGate
  split
  · simp
  · exact (hf g' hg').2

private theorem class_le_cone (C : Circuit) {n m : ℕ} (A : Fin n → Fin m → Bool)
    (hr : ReadsBack (n + m) C) (hrep : PEqualNP.Represents.Represents A C) :
    (n - maxRowClass A) + (m - maxColClass A) ≤ ((cone C C.output (n+m) 0).filter (· < n+m)).card := by
  obtain ⟨Rin, hRin⟩ : ∃ R, R = univ.filter (fun i : Fin n => i.val ∈ cone C C.output (n + m) 0) := ⟨_, rfl⟩
  obtain ⟨Cin, hCin⟩ : ∃ R, R = univ.filter (fun j : Fin m => n + j.val ∈ cone C C.output (n + m) 0) := ⟨_, rfl⟩
  have hR : n - maxRowClass A ≤ Rin.card := by
    subst hRin
    have hs := (univ : Finset (Fin n)).card_filter_add_card_filter_not (fun i : Fin n => i.val ∈ cone C C.output (n + m) 0)
    rw [card_univ, Fintype.card_fin] at hs
    have : (univ.filter (fun i : Fin n => ¬ i.val ∈ cone C C.output (n + m) 0)).card ≤ maxRowClass A := by
      rcases (univ.filter (fun i : Fin n => ¬ i.val ∈ cone C C.output (n + m) 0)).eq_empty_or_nonempty with h | ⟨i0, hi0⟩
      · rw [h]; exact Nat.zero_le _
      · refine le_trans (card_le_card ?_) (le_sup (f := fun i => (rowClass A i).card) (mem_univ i0))
        intro i hi
        refine mem_filter.2 ⟨mem_univ _, fun v => ?_⟩
        rw [← hrep i v, ← hrep i0 v, row_out C hr i (mem_filter.1 hi).2 v, row_out C hr i0 (mem_filter.1 hi0).2 v]
    have := Nat.sub_le_sub_left this n
    omega
  have hC : m - maxColClass A ≤ Cin.card := by
    subst hCin
    have hs := (univ : Finset (Fin m)).card_filter_add_card_filter_not
      (fun j : Fin m => n + j.val ∈ cone C C.output (n + m) 0)
    rw [card_univ, Fintype.card_fin] at hs
    have : (univ.filter (fun j : Fin m => ¬ n + j.val ∈ cone C C.output (n + m) 0)).card ≤ maxColClass A := by
      rcases (univ.filter (fun j : Fin m => ¬ n + j.val ∈ cone C C.output (n + m) 0)).eq_empty_or_nonempty with h | ⟨j0, hj0⟩
      · rw [h]; exact Nat.zero_le _
      · refine le_trans (card_le_card ?_) (le_sup (f := fun j => (colClass A j).card) (mem_univ j0))
        intro j hj
        refine mem_filter.2 ⟨mem_univ _, fun u => ?_⟩
        rw [← hrep u j, ← hrep u j0, col_out C hr j (mem_filter.1 hj).2 u, col_out C hr j0 (mem_filter.1 hj0).2 u]
    have := Nat.sub_le_sub_left this m
    omega
  have hd : Disjoint (Rin.image (fun i : Fin n => i.val)) (Cin.image (fun j : Fin m => n + j.val)) := by
    rw [disjoint_left]
    intro w h1 h2
    obtain ⟨i, -, rfl⟩ := mem_image.1 h1
    obtain ⟨j, -, hj⟩ := mem_image.1 h2
    have := i.isLt
    omega
  have hsub : Rin.image (fun i : Fin n => i.val) ∪ Cin.image (fun j : Fin m => n + j.val) ⊆
      (cone C C.output (n + m) 0).filter (· < n + m) := by
    intro w hw
    rw [mem_filter]
    rcases mem_union.1 hw with h | h
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 h
      rw [hRin, mem_filter] at hi
      exact ⟨hi.2, by have := i.isLt; omega⟩
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 h
      rw [hCin, mem_filter] at hj
      exact ⟨hj.2, by have := j.isLt; omega⟩
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hd, card_image_of_injective _ Fin.val_injective,
    card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h))] at h1
  omega

theorem mono_of_class_tight (C : Circuit) {n m : ℕ} (A : Fin n → Fin m → Bool)
    (hf : FanInTwo C) (hr : ReadsBack (n + m) C) (hrep : PEqualNP.Represents.Represents A C)
    (ht : C.size + 1 ≤ (n - maxRowClass A) + (m - maxColClass A)) : Monotone2 C := by
  have hrep' : PEqualNP.Represents.Represents A (trim C) :=
    fun i j => (trim_eval C _).trans (hrep i j)
  have hcone := class_le_cone (trim C) A (trim_back C hr) hrep'
  have hgood := tight_good (r := C.output) (trim C) (trim_len C hf) (trim_back C hr)
    (by simpa [trim, Circuit.size] using ht.trans hcone)
  intro g hg
  constructor
  · have hcases : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := (hf g hg).1
    rcases hcases with ha | ho | hn
    · exact Or.inl ha
    · exact Or.inr ho
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem hg
    have hj' : j < (trim C).gates.length := by simpa [trim] using hj
    have h2 := (hgood j hj').2.1
    have hgat : gateAt C j = g := by simpa [gateAt, List.getD_eq_getElem?_getD, hj] using he
    rw [trim_at C j hj, hgat] at h2
    have hle := List.toFinset_card_le (trimGate g).inputs
    simp [trimGate, hn] at hle h2
    omega
  · exact (hf g hg).2

theorem bound_not_of_mono_lb (C : Circuit) {n m : ℕ} (A : Fin n → Fin m → Bool)
    (hf : FanInTwo C) (hr : ReadsBack (n + m) C) (hrep : PEqualNP.Represents.Represents A C)
    (hmono : Monotone2 C → (n - maxRowClass A) + (m - maxColClass A) ≤ C.size) :
    (n - maxRowClass A) + (m - maxColClass A) ≤ C.size := by
  by_contra h
  exact h (hmono (mono_of_class_tight C A hf hr hrep (by omega)))

theorem bound_not_of_ess (C : Circuit) {n m : ℕ} (A : Fin n → Fin m → Bool)
    (hf : FanInTwo C) (hr : ReadsBack (n + m) C) (hrep : PEqualNP.Represents.Represents A C)
    (h : (n - maxRowClass A) + (m - maxColClass A) < (essRows A).card + (essCols A).card) :
    (n - maxRowClass A) + (m - maxColClass A) ≤ C.size := by
  apply bound_not_of_mono_lb C A hf hr hrep
  intro hm
  have := bound C A hm hr hrep
  omega

private theorem class_cost_le_essential {n m : ℕ} (A : Fin n → Fin m → Bool) :
    n - maxRowClass A ≤ (essRows A).card := by
  let missing := (univ : Finset (Fin n)).filter (fun i => i ∉ essRows A)
  have sum : (essRows A).card + missing.card = n := by
    simpa [missing] using univ.card_filter_add_card_filter_not (fun i : Fin n => i ∈ essRows A)
  suffices missing.card ≤ maxRowClass A by omega
  rcases missing.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · rw [h]; simp
  · refine (card_le_card (t := rowClass A i) ?_).trans
      (le_sup (f := fun j => (rowClass A j).card) (mem_univ i))
    intro u hu
    have hmin (a : Fin n) (ha : a ∈ missing) (b : Fin n) (v : Fin m) :
        A a v = true → A b v = true := by
      intro h1
      by_contra h0
      exact (mem_filter.1 ha).2 (mem_filter.2 ⟨mem_univ _, b, v, h1, by simpa using h0⟩)
    refine mem_filter.2 ⟨mem_univ _, fun v => ?_⟩
    have h1 := hmin u hu i v
    have h2 := hmin i hi u v
    cases h : A u v <;> cases h' : A i v <;> simp_all

theorem class_cost_le_ess {n m : ℕ} (A : Fin n → Fin m → Bool) :
    (n - maxRowClass A) + (m - maxColClass A) ≤ (essRows A).card + (essCols A).card := by
  have he : essRows (fun j i => A i j) = essCols A := by
    ext j
    simp only [essRows, essCols, mem_filter, mem_univ, true_and]
    constructor <;> rintro ⟨a, b, h⟩ <;> exact ⟨b, a, h⟩
  have h := class_cost_le_essential (fun j i => A i j)
  rw [he] at h
  exact Nat.add_le_add (class_cost_le_essential A) h

theorem bound_not_of_six (C : Circuit) {n m : ℕ} (A : Fin n → Fin m → Bool)
    (hf : FanInTwo C) (hr : ReadsBack (n+m) C) (hrep : PEqualNP.Represents.Represents A C)
    (u₁ u₂ u₃ : Fin n) (v₁ v₂ v₃ : Fin m)
    (h : A u₁ v₁ = true ∧ A u₂ v₁ = true ∧ A u₁ v₂ = true ∧ A u₂ v₂ = false ∧ A u₁ v₃ = false ∧ A u₃ v₁ = false) :
    (n - maxRowClass A) + (m - maxColClass A) ≤ C.size := by
  apply bound_not_of_mono_lb C A hf hr hrep
  intro hm
  exact (class_cost_le_ess A).trans (bound1 C A hm hr hrep u₁ u₂ u₃ v₁ v₂ v₃ h)

end LiftLean.OneHot

namespace LiftLean
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover Finset

theorem essRows_eq {n m : ℕ} (A : Fin n → Fin m → Bool) :
    (univ.filter (fun u : Fin n => ∃ (u' : Fin n) (v : Fin m), A u v = true ∧ A u' v = false)) = OneHot.essRows A := by
  ext u; simp [OneHot.essRows]

theorem essCols_eq {n m : ℕ} (A : Fin n → Fin m → Bool) :
    (univ.filter (fun v : Fin m => ∃ (v' : Fin m) (u : Fin n), A u v = true ∧ A u v' = false)) = OneHot.essCols A := by
  ext v; simp only [OneHot.essCols, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨v', u, h⟩; exact ⟨u, v', h⟩
  · rintro ⟨u, v', h⟩; exact ⟨v', u, h⟩

theorem unit80481 : ∀ (n m : ℕ) (A : Fin n → Fin m → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.Represents.Represents A C →
  (Finset.univ.filter (fun u : Fin n => ∃ (u' : Fin n) (v : Fin m), A u v = true ∧ A u' v = false)).card +
      (Finset.univ.filter (fun v : Fin m => ∃ (v' : Fin m) (u : Fin n), A u v = true ∧ A u v' = false)).card ≤
    C.size + 1 ∧
  ((∃ (u₁ u₂ u₃ : Fin n) (v₁ v₂ v₃ : Fin m), A u₁ v₁ = true ∧ A u₂ v₁ = true ∧ A u₁ v₂ = true ∧
      A u₂ v₂ = false ∧ A u₁ v₃ = false ∧ A u₃ v₁ = false) →
    (Finset.univ.filter (fun u : Fin n => ∃ (u' : Fin n) (v : Fin m), A u v = true ∧ A u' v = false)).card +
        (Finset.univ.filter (fun v : Fin m => ∃ (v' : Fin m) (u : Fin n), A u v = true ∧ A u v' = false)).card ≤
      C.size) := by
  intro n m A C hm hrep
  have hok := okOp_of_monotone2 hm
  have hm' := fixC_monotone2 (n + m) C hm
  have hr' := fixC_readsBack (n + m) C hok
  have hrep' := fixC_represents A C hok hrep
  rw [essRows_eq, essCols_eq, ← fixC_size (n + m) C]
  refine ⟨OneHot.bound _ A hm' hr' hrep', ?_⟩
  rintro ⟨u₁, u₂, u₃, v₁, v₂, v₃, h⟩
  exact OneHot.bound1 _ A hm' hr' hrep' u₁ u₂ u₃ v₁ v₂ v₃ h

theorem rowClass_max {n m : ℕ} (A : Fin n → Fin m → Bool) :
    ∃ R : Finset (Fin n), (∀ u ∈ R, ∀ u' ∈ R, ∀ v : Fin m, A u v = A u' v) ∧ OneHot.maxRowClass A ≤ R.card := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; exact ⟨∅, by simp, by simp [OneHot.maxRowClass]⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ (fun i => (OneHot.rowClass A i).card) ⟨⟨0, hn⟩, mem_univ _⟩
    refine ⟨OneHot.rowClass A i, ?_, Finset.sup_le (fun j _ => hi j (mem_univ _))⟩
    intro u hu u' hu' v
    simp only [OneHot.rowClass, mem_filter, mem_univ, true_and] at hu hu'
    rw [hu v, hu' v]

theorem colClass_max {n m : ℕ} (A : Fin n → Fin m → Bool) :
    ∃ K : Finset (Fin m), (∀ v ∈ K, ∀ v' ∈ K, ∀ u : Fin n, A u v = A u v') ∧ OneHot.maxColClass A ≤ K.card := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; exact ⟨∅, by simp, by simp [OneHot.maxColClass]⟩
  · obtain ⟨j, -, hj⟩ := Finset.exists_max_image univ (fun j => (OneHot.colClass A j).card) ⟨⟨0, hm⟩, mem_univ _⟩
    refine ⟨OneHot.colClass A j, ?_, Finset.sup_le (fun k _ => hj k (mem_univ _))⟩
    intro v hv v' hv' u
    simp only [OneHot.colClass, mem_filter, mem_univ, true_and] at hv hv'
    rw [hv u, hv' u]

theorem rowClass_le {n m : ℕ} (A : Fin n → Fin m → Bool) (R : Finset (Fin n))
    (hR : ∀ u ∈ R, ∀ u' ∈ R, ∀ v : Fin m, A u v = A u' v) : R.card ≤ OneHot.maxRowClass A := by
  rcases R.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · simp
  · refine (card_le_card (fun u' hu' => ?_)).trans (Finset.le_sup (f := fun i => (OneHot.rowClass A i).card) (mem_univ u))
    simp only [OneHot.rowClass, mem_filter, mem_univ, true_and]
    exact fun v => hR u' hu' u hu v

theorem colClass_le {n m : ℕ} (A : Fin n → Fin m → Bool) (K : Finset (Fin m))
    (hK : ∀ v ∈ K, ∀ v' ∈ K, ∀ u : Fin n, A u v = A u v') : K.card ≤ OneHot.maxColClass A := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp
  · refine (card_le_card (fun v' hv' => ?_)).trans (Finset.le_sup (f := fun j => (OneHot.colClass A j).card) (mem_univ v))
    simp only [OneHot.colClass, mem_filter, mem_univ, true_and]
    exact fun u => hK v' hv' v hv u

theorem maxRow_le {n m : ℕ} (A : Fin n → Fin m → Bool) : OneHot.maxRowClass A ≤ n :=
  Finset.sup_le (fun i _ => (card_le_univ _).trans (by simp))

theorem maxCol_le {n m : ℕ} (A : Fin n → Fin m → Bool) : OneHot.maxColClass A ≤ m :=
  Finset.sup_le (fun j _ => (card_le_univ _).trans (by simp))

theorem unit80482 : ∀ (n m : ℕ) (A : Fin n → Fin m → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.Represents.Represents A C →
  (∃ (R : Finset (Fin n)) (K : Finset (Fin m)),
    (∀ u ∈ R, ∀ u' ∈ R, ∀ v : Fin m, A u v = A u' v) ∧
    (∀ v ∈ K, ∀ v' ∈ K, ∀ u : Fin n, A u v = A u v') ∧
    n + m ≤ C.size + 1 + R.card + K.card) ∧
  (((∃ (R : Finset (Fin n)) (K : Finset (Fin m)),
      (∀ u ∈ R, ∀ u' ∈ R, ∀ v : Fin m, A u v = A u' v) ∧
      (∀ v ∈ K, ∀ v' ∈ K, ∀ u : Fin n, A u v = A u v') ∧
      n + m < (Finset.univ.filter (fun u : Fin n => ∃ (u' : Fin n) (v : Fin m), A u v = true ∧ A u' v = false)).card +
        (Finset.univ.filter (fun v : Fin m => ∃ (v' : Fin m) (u : Fin n), A u v = true ∧ A u v' = false)).card +
        R.card + K.card) ∨
    (∃ (u₁ u₂ u₃ : Fin n) (v₁ v₂ v₃ : Fin m), A u₁ v₁ = true ∧ A u₂ v₁ = true ∧ A u₁ v₂ = true ∧
      A u₂ v₂ = false ∧ A u₁ v₃ = false ∧ A u₃ v₁ = false)) →
    ∃ (R : Finset (Fin n)) (K : Finset (Fin m)),
      (∀ u ∈ R, ∀ u' ∈ R, ∀ v : Fin m, A u v = A u' v) ∧
      (∀ v ∈ K, ∀ v' ∈ K, ∀ u : Fin n, A u v = A u v') ∧
      n + m ≤ C.size + R.card + K.card) := by
  intro n m A C hf hrep
  have hok := okOp_of_fanInTwo hf
  have hf' := fixC_fanInTwo (n + m) C hf
  have hr' := fixC_readsBack (n + m) C hok
  have hrep' := fixC_represents A C hok hrep
  have hsz := fixC_size (n + m) C
  obtain ⟨R0, hR0, hR0c⟩ := rowClass_max A
  obtain ⟨K0, hK0, hK0c⟩ := colClass_max A
  have hmr := maxRow_le A
  have hmc := maxCol_le A
  refine ⟨⟨R0, K0, hR0, hK0, ?_⟩, ?_⟩
  · have := OneHot.bound_not (fixC (n + m) C) A (fun g hg => (hf' g hg).2) hr' hrep'
    omega
  · intro hyp
    refine ⟨R0, K0, hR0, hK0, ?_⟩
    rcases hyp with ⟨R, K, hR, hK, hlt⟩ | ⟨u₁, u₂, u₃, v₁, v₂, v₃, h⟩
    · have h1 := rowClass_le A R hR
      have h2 := colClass_le A K hK
      rw [essRows_eq, essCols_eq] at hlt
      have := OneHot.bound_not_of_ess (fixC (n + m) C) A hf' hr' hrep' (by omega)
      omega
    · have := OneHot.bound_not_of_six (fixC (n + m) C) A hf' hr' hrep' u₁ u₂ u₃ v₁ v₂ v₃ h
      omega

end LiftLean

end PEqualNP.Outside.L_meta_80482

theorem PEqualNP.Outside.L_meta_80482 : ∀ (n m : ℕ) (A : Fin n → Fin m → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.Represents.Represents A C →
  (∃ (R : Finset (Fin n)) (K : Finset (Fin m)),
    (∀ u ∈ R, ∀ u' ∈ R, ∀ v : Fin m, A u v = A u' v) ∧
    (∀ v ∈ K, ∀ v' ∈ K, ∀ u : Fin n, A u v = A u v') ∧
    n + m ≤ C.size + 1 + R.card + K.card) ∧
  (((∃ (R : Finset (Fin n)) (K : Finset (Fin m)),
      (∀ u ∈ R, ∀ u' ∈ R, ∀ v : Fin m, A u v = A u' v) ∧
      (∀ v ∈ K, ∀ v' ∈ K, ∀ u : Fin n, A u v = A u v') ∧
      n + m < (Finset.univ.filter (fun u : Fin n => ∃ (u' : Fin n) (v : Fin m), A u v = true ∧ A u' v = false)).card +
        (Finset.univ.filter (fun v : Fin m => ∃ (v' : Fin m) (u : Fin n), A u v = true ∧ A u v' = false)).card +
        R.card + K.card) ∨
    (∃ (u₁ u₂ u₃ : Fin n) (v₁ v₂ v₃ : Fin m), A u₁ v₁ = true ∧ A u₂ v₁ = true ∧ A u₁ v₂ = true ∧
      A u₂ v₂ = false ∧ A u₁ v₃ = false ∧ A u₃ v₁ = false)) →
    ∃ (R : Finset (Fin n)) (K : Finset (Fin m)),
      (∀ u ∈ R, ∀ u' ∈ R, ∀ v : Fin m, A u v = A u' v) ∧
      (∀ v ∈ K, ∀ v' ∈ K, ∀ u : Fin n, A u v = A u v') ∧
      n + m ≤ C.size + R.card + K.card) :=
  PEqualNP.Outside.L_meta_80482.LiftLean.unit80482
