import Mathlib
import PEqualNP.Defs
import PEqualNP.MetaComplexity.Helpers.Elim
import PEqualNP.MetaComplexity.Helpers.Shannon
import PEqualNP.MetaComplexity.Helpers.Support
import PEqualNP.MetaComplexity.L014
import PEqualNP.Outside.L_meta_94760
import PEqualNP.Outside.L_meta_94765
import PEqualNP.Outside.L_meta_567

namespace PEqualNP.Outside.L_lib_7482_aux

namespace W3

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem getD_app_lt {α : Type*} (l l2 : List α) (d : α) (i : ℕ) (h : i < l.length) :
    (l ++ l2).getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_right {α : Type*} (l l2 : List α) (d : α) (i : ℕ) (h : l.length ≤ i) :
    (l ++ l2).getD i d = l2.getD (i - l.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem getD_ge {α : Type*} (l : List α) (d : α) (i : ℕ) (h : l.length ≤ i) :
    l.getD i d = d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

theorem getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) (i : ℕ) :
    (List.ofFn f).getD i d = if h : i < n then f ⟨i, h⟩ else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> rfl

theorem lt_of_getElem_some {α : Type*} {l : List α} {k : ℕ} {a : α} (h : l[k]? = some a) :
    k < l.length := by
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

def cstep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem foldl_len (gs : List Gate) (w : List Bool) :
    (gs.foldl cstep w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [cstep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem foldl_stable (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl cstep w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have hlen : i < (cstep w g).length := by
      simp only [cstep, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [List.foldl_cons, ih (cstep w g) hlen]
    exact getD_app_lt _ _ _ _ hi

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl cstep x := rfl

theorem wires_len (C : Circuit) (x : List Bool) : (C.wires x).length = x.length + C.size := by
  rw [wires_eq, foldl_len]; rfl

theorem wires_input (C : Circuit) (x : List Bool) (j : ℕ) (hj : j < x.length) :
    (C.wires x).getD j false = x.getD j false := by
  rw [wires_eq]; exact foldl_stable _ _ _ hj

theorem wires_gate (C : Circuit) (x : List Bool) (k : ℕ) (g : Gate) (hg : C.gates[k]? = some g) :
    (C.wires x).getD (x.length + k) false =
      g.op.eval (g.inputs.map fun j => if j < x.length + k then (C.wires x).getD j false
        else false) := by
  obtain ⟨l1, l2, hl, hl1⟩ : ∃ l1 l2 : List Gate, C.gates = l1 ++ g :: l2 ∧ l1.length = k := by
    have hk : k < C.gates.length := lt_of_getElem_some hg
    refine ⟨C.gates.take k, C.gates.drop (k + 1), ?_, by simp only [List.length_take]; omega⟩
    have h1 : C.gates[k] = g := by
      rw [List.getElem?_eq_getElem hk] at hg; exact Option.some.inj hg
    conv_lhs => rw [← List.take_append_drop k C.gates]
    rw [List.drop_eq_getElem_cons hk, h1]
  have hw : C.wires x = l2.foldl cstep (cstep (l1.foldl cstep x) g) := by
    rw [wires_eq, hl, List.foldl_append, List.foldl_cons]
  have hW : (l1.foldl cstep x).length = x.length + k := by rw [foldl_len, hl1]
  have key : ∀ j, j < x.length + k → (C.wires x).getD j false = (l1.foldl cstep x).getD j false := by
    intro j hj
    rw [hw, foldl_stable _ _ _ (by simp only [cstep, List.length_append, List.length_singleton, hW]; omega)]
    exact getD_app_lt _ _ _ _ (by omega)
  have hL : (C.wires x).getD (x.length + k) false =
      g.op.eval (g.inputs.map fun i => (l1.foldl cstep x).getD i false) := by
    rw [hw, foldl_stable _ _ _ (by simp only [cstep, List.length_append, List.length_singleton, hW]; omega)]
    simp only [cstep]
    rw [getD_app_right _ _ _ _ (by omega), hW, Nat.sub_self, List.getD_cons_zero]
  rw [hL]
  congr 1
  apply List.map_congr_left
  intro j _
  split_ifs with h
  · exact (key j h).symm
  · exact getD_ge _ _ _ (by omega)

def gv (g : Gate) (j : ℕ) (val : ℕ → Bool) : Bool :=
  g.op.eval (g.inputs.map fun i => if i < j then val i else false)

def V (gs : List Gate) (n : ℕ) (x : ℕ → Bool) (ov : ℕ → Option Bool) (j : ℕ) : Bool :=
  match ov j with
  | some b => b
  | none =>
    if j < n then x j else
      match gs[j - n]? with
      | none => false
      | some g => g.op.eval (g.inputs.map fun i => if h : i < j then V gs n x ov i else false)
termination_by j

theorem V_eq (gs : List Gate) (n : ℕ) (x : ℕ → Bool) (ov : ℕ → Option Bool) (j : ℕ) :
    V gs n x ov j = match ov j with
      | some b => b
      | none => if j < n then x j else
          match gs[j - n]? with
          | none => false
          | some g => gv g j (V gs n x ov) := by
  rw [V]
  rcases ov j with _ | b
  · simp only
    split_ifs
    · rfl
    · rcases gs[j - n]? with _ | g
      · rfl
      · simp only [gv]
        congr 1
  · rfl

theorem V_forced {gs : List Gate} {n : ℕ} {x : ℕ → Bool} {ov : ℕ → Option Bool} {j : ℕ} {b : Bool}
    (h : ov j = some b) : V gs n x ov j = b := by
  rw [V_eq, h]

theorem V_input {gs : List Gate} {n : ℕ} {x : ℕ → Bool} {ov : ℕ → Option Bool} {j : ℕ}
    (h : ov j = none) (hj : j < n) : V gs n x ov j = x j := by
  rw [V_eq, h]; simp [hj]

theorem V_gate {gs : List Gate} {n : ℕ} {x : ℕ → Bool} {ov : ℕ → Option Bool} {j : ℕ} {g : Gate}
    (h : ov j = none) (hj : n ≤ j) (hg : gs[j - n]? = some g) : V gs n x ov j = gv g j (V gs n x ov) := by
  rw [V_eq, h]; simp [hg, show ¬ j < n by omega]

theorem V_none {gs : List Gate} {n : ℕ} {x : ℕ → Bool} {ov : ℕ → Option Bool} {j : ℕ}
    (h : ov j = none) (hj : n ≤ j) (hg : gs[j - n]? = none) : V gs n x ov j = false := by
  rw [V_eq, h]; simp [hg, show ¬ j < n by omega]

theorem gv_congr (g : Gate) (j : ℕ) (val val' : ℕ → Bool) (h : ∀ i, i < j → val i = val' i) :
    gv g j val = gv g j val' := by
  simp only [gv]
  congr 1
  apply List.map_congr_left
  intro i _
  split_ifs with hi
  · exact h i hi
  · rfl

def ext {n : ℕ} (x : Fin n → Bool) : ℕ → Bool := fun i => if h : i < n then x ⟨i, h⟩ else false

theorem eval_eq_V (C : Circuit) (n : ℕ) (x : Fin n → Bool) :
    C.eval (List.ofFn x) = V C.gates n (ext x) (fun _ => none) C.output := by
  have hlen : (List.ofFn x).length = n := List.length_ofFn
  have key : ∀ j, (C.wires (List.ofFn x)).getD j false = V C.gates n (ext x) (fun _ => none) j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    by_cases hj : j < n
    · rw [wires_input _ _ _ (by omega), V_input rfl hj, getD_ofFn]
      simp [ext, hj]
    · obtain ⟨k, rfl⟩ : ∃ k, j = n + k := ⟨j - n, by omega⟩
      cases hg : C.gates[k]? with
      | none =>
        have hk : C.gates.length ≤ k := List.getElem?_eq_none_iff.mp hg
        rw [getD_ge _ _ _ (by rw [wires_len, hlen]; exact Nat.add_le_add_left hk n),
          V_none rfl (by omega) (by simpa using hg)]
      | some g =>
        have e := wires_gate C (List.ofFn x) k g hg
        rw [hlen] at e
        rw [e, V_gate rfl (by omega) (by simpa using hg)]
        simp only [gv]
        congr 1
        apply List.map_congr_left
        intro i _
        split_ifs with hi
        · exact ih i hi
        · rfl
  exact key C.output

def frc (ov : ℕ → Option Bool) (b : ℕ) (c : Bool) : ℕ → Option Bool := Function.update ov b (some c)

theorem V_frc_self (gs : List Gate) (n : ℕ) (x : ℕ → Bool) (ov : ℕ → Option Bool) (b : ℕ) :
    ∀ j, V gs n x (frc ov b (V gs n x ov b)) j = V gs n x ov j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hjb : j = b
  · subst hjb; exact V_forced (by simp [frc])
  · have hov : frc ov b (V gs n x ov b) j = ov j := by simp [frc, hjb]
    rw [V_eq gs n x _ j, V_eq gs n x ov j, hov]
    rcases ov j with _ | c
    · simp only
      split_ifs
      · rfl
      · rcases gs[j - n]? with _ | g
        · rfl
        · exact gv_congr g j _ _ ih
    · rfl

def RS (gs : List Gate) (n v p j : ℕ) : Prop :=
  n ≤ v ∧ ∃ g, gs[v - n]? = some g ∧ g.inputs[p]? = some j ∧ j < v ∧ (p = 0 ∨ g.op ≠ GateOp.not)

inductive RB (gs : List Gate) (n : ℕ) (B : ℕ → Prop) (v : ℕ) : ℕ → Prop
  | refl : RB gs n B v v
  | step {y p j : ℕ} : RB gs n B v y → ¬ B y → RS gs n y p j → RB gs n B v j

theorem RS_lt {gs : List Gate} {n v p j : ℕ} (h : RS gs n v p j) : j < v := by
  obtain ⟨_, g, _, _, h, _⟩ := h; exact h

theorem RB_le {gs : List Gate} {n : ℕ} {B : ℕ → Prop} {v j : ℕ} (h : RB gs n B v j) : j ≤ v := by
  induction h with
  | refl => exact le_rfl
  | step _ _ hs ih => exact le_trans (le_of_lt (RS_lt hs)) ih

theorem RB_trans {gs : List Gate} {n : ℕ} {B : ℕ → Prop} {v y j : ℕ} (h1 : RB gs n B v y)
    (h2 : RB gs n B y j) : RB gs n B v j := by
  induction h2 with
  | refl => exact h1
  | step _ hb hs ih => exact RB.step ih hb hs

theorem RB_one {gs : List Gate} {n : ℕ} {B : ℕ → Prop} {v p j : ℕ} (hb : ¬ B v) (hs : RS gs n v p j) :
    RB gs n B v j := RB.step RB.refl hb hs

theorem RB_mono {gs : List Gate} {n : ℕ} {B B' : ℕ → Prop} (hBB : ∀ y, B' y → B y) {v j : ℕ}
    (h : RB gs n B v j) : RB gs n B' v j := by
  induction h with
  | refl => exact RB.refl
  | step _ hb hs ih => exact RB.step ih (fun h => hb (hBB _ h)) hs

theorem RB_of_B {gs : List Gate} {n : ℕ} {B : ℕ → Prop} {v j : ℕ} (hv : B v) (h : RB gs n B v j) :
    j = v := by
  induction h with
  | refl => rfl
  | step _ hb _ ih => subst ih; exact absurd hv hb

theorem RB_head {gs : List Gate} {n : ℕ} {B : ℕ → Prop} {v j : ℕ} (h : RB gs n B v j) :
    j = v ∨ ∃ p c, ¬ B v ∧ RS gs n v p c ∧ RB gs n B c j := by
  induction h with
  | refl => exact Or.inl rfl
  | @step y p j _ hb hs ih =>
    rcases ih with rfl | ⟨p', c, hbv, hsc, hcy⟩
    · exact Or.inr ⟨p, j, hb, hs, RB.refl⟩
    · exact Or.inr ⟨p', c, hbv, hsc, RB.step hcy hb hs⟩

theorem gv_congr_reads (gs : List Gate) (n j : ℕ) (g : Gate) (hj : n ≤ j) (hg : gs[j - n]? = some g)
    (val val' : ℕ → Bool) (h : ∀ p i, RS gs n j p i → val i = val' i) : gv g j val = gv g j val' := by
  simp only [gv]
  by_cases hnot : g.op = GateOp.not
  · rw [hnot]
    simp only [GateOp.eval]
    cases hi : g.inputs with
    | nil => rfl
    | cons i rest =>
      simp only [List.map_cons, List.headD_cons]
      split_ifs with hij
      · rw [h 0 i ⟨hj, g, hg, by simp [hi], hij, Or.inl rfl⟩]
      · rfl
  · congr 1
    apply List.map_congr_left
    intro i him
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp him
    split_ifs with hij
    · exact h p i ⟨hj, g, hg, hp, hij, Or.inr hnot⟩
    · rfl

theorem V_indep (gs : List Gate) (n : ℕ) (x x' : ℕ → Bool) (ov ov' : ℕ → Option Bool) (B : ℕ → Prop) :
    ∀ j, (∀ y, RB gs n B j y → (B y → ov y ≠ none) ∧ ov y = ov' y ∧ (ov y = none → y < n → x y = x' y)) →
      V gs n x ov j = V gs n x' ov' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro H
  obtain ⟨hB, hov, hx⟩ := H j RB.refl
  rw [V_eq gs n x ov j, V_eq gs n x' ov' j, ← hov]
  rcases hoj : ov j with _ | b
  · simp only
    have hBj : ¬ B j := fun h => hB h hoj
    split_ifs with hjn
    · exact hx hoj hjn
    · rcases hg : gs[j - n]? with _ | g
      · rfl
      · apply gv_congr_reads gs n j g (by omega) hg
        intro p i hs
        exact ih i (RS_lt hs) (fun y hy => H y (RB_trans (RB_one hBj hs) hy))
  · rfl

theorem and_mono_map (l : List ℕ) (f f' : ℕ → Bool) (h : ∀ i ∈ l, f i ≤ f' i) :
    (l.map f).all id ≤ (l.map f').all id := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.all_cons, id]
    have h1 := h a (by simp)
    have h2 := ih (fun i hi => h i (by simp [hi]))
    revert h1 h2
    cases f a <;> cases f' a <;> cases (l.map f).all id <;> cases (l.map f').all id <;> decide

theorem or_mono_map (l : List ℕ) (f f' : ℕ → Bool) (h : ∀ i ∈ l, f i ≤ f' i) :
    (l.map f).any id ≤ (l.map f').any id := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.any_cons, id]
    have h1 := h a (by simp)
    have h2 := ih (fun i hi => h i (by simp [hi]))
    revert h1 h2
    cases f a <;> cases f' a <;> cases (l.map f).any id <;> cases (l.map f').any id <;> decide

theorem V_mono (gs : List Gate) (n : ℕ) (hops : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨
      g.op = GateOp.not) (x x' : ℕ → Bool) (ov ov' : ℕ → Option Bool) (hx : ∀ i, x i ≤ x' i)
    (hdom : ∀ y, ov y = none ↔ ov' y = none)
    (hle : ∀ y b b', ov y = some b → ov' y = some b' → b ≤ b') :
    ∀ j, (∀ y, RB gs n (fun y => ov y ≠ none) j y → ∀ g, n ≤ y → gs[y - n]? = some g →
        g.op = GateOp.not → ov y = none → V gs n x ov y = V gs n x' ov' y) →
      V gs n x ov j ≤ V gs n x' ov' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro H
  rcases hoj : ov j with _ | b
  · have hoj' : ov' j = none := (hdom j).1 hoj
    by_cases hjn : j < n
    · rw [V_input hoj hjn, V_input hoj' hjn]; exact hx j
    · rcases hg : gs[j - n]? with _ | g
      · rw [V_none hoj (by omega) hg]; exact Bool.false_le _
      · have hgm : g ∈ gs := List.mem_of_getElem? hg
        by_cases hnot : g.op = GateOp.not
        · exact le_of_eq (H j RB.refl g (by omega) hg hnot hoj)
        · have hBj : ¬ (ov j ≠ none) := fun h => h hoj
          have hch : ∀ i ∈ g.inputs, (if i < j then V gs n x ov i else false) ≤
              (if i < j then V gs n x' ov' i else false) := by
            intro i him
            split_ifs with hij
            · obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp him
              have hs : RS gs n j p i := ⟨by omega, g, hg, hp, hij, Or.inr hnot⟩
              exact ih i hij (fun y hy => H y (RB_trans (RB_one hBj hs) hy))
            · exact le_rfl
          rw [V_gate hoj (by omega) hg, V_gate hoj' (by omega) hg]
          simp only [gv]
          rcases hops g hgm with h | h | h
          · rw [h]; exact and_mono_map _ _ _ hch
          · rw [h]; exact or_mono_map _ _ _ hch
          · exact absurd h hnot
  · obtain ⟨b', hb'⟩ : ∃ b', ov' j = some b' := by
      rcases h' : ov' j with _ | b'
      · exact absurd ((hdom j).2 h') (by simp [hoj])
      · exact ⟨b', rfl⟩
    rw [V_forced hoj, V_forced hb']
    exact hle j b b' hoj hb'

def setGate (C : Circuit) (k : ℕ) (g' : Gate) : Circuit := ⟨C.gates.set k g', C.output⟩

theorem setGate_size (C : Circuit) (k : ℕ) (g' : Gate) : (setGate C k g').size = C.size := by
  simp [setGate, Circuit.size]

theorem V_set_forced (gs : List Gate) (n : ℕ) (x : ℕ → Bool) (ov : ℕ → Option Bool) (k : ℕ) (g' : Gate)
    (hk : ov (n + k) ≠ none) : ∀ j, V (gs.set k g') n x ov j = V gs n x ov j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  rw [V_eq (gs.set k g') n x ov j, V_eq gs n x ov j]
  rcases hoj : ov j with _ | b
  · simp only
    split_ifs with hjn
    · rfl
    · have hjk : j - n ≠ k := by
        intro h; apply hk; rw [show n + k = j by omega]; exact hoj
      rw [List.getElem?_set_ne (Ne.symm hjk)]
      rcases gs[j - n]? with _ | g
      · rfl
      · exact gv_congr g j _ _ ih
  · rfl

def constGate (c : Bool) : Gate := if c then ⟨GateOp.and, []⟩ else ⟨GateOp.or, []⟩

theorem gv_constGate (c : Bool) (j : ℕ) (val : ℕ → Bool) : gv (constGate c) j val = c := by
  cases c <;> rfl

theorem V_set_const (gs : List Gate) (n : ℕ) (x : ℕ → Bool) (k : ℕ) (c : Bool) (hk : k < gs.length) :
    ∀ j, V (gs.set k (constGate c)) n x (fun _ => none) j = V gs n x (frc (fun _ => none) (n + k) c) j := by
  intro j
  have h1 := V_set_forced gs n x (frc (fun _ => none) (n + k) c) k (constGate c) (by simp [frc]) j
  have h2 : V (gs.set k (constGate c)) n x (fun _ => none) (n + k) = c := by
    rw [V_gate (g := constGate c) rfl (by omega) (by simp [hk])]; exact gv_constGate c _ _
  calc V (gs.set k (constGate c)) n x (fun _ => none) j
      = V (gs.set k (constGate c)) n x (frc (fun _ => none) (n + k)
          (V (gs.set k (constGate c)) n x (fun _ => none) (n + k))) j := (V_frc_self _ n x _ (n + k) j).symm
    _ = V (gs.set k (constGate c)) n x (frc (fun _ => none) (n + k) c) j := by rw [h2]
    _ = _ := h1

theorem V_set_same (gs : List Gate) (n : ℕ) (k : ℕ) (g g' : Gate) (hg : gs[k]? = some g)
    (hsame : ∀ x, gv g' (n + k) (V gs n x (fun _ => none)) = gv g (n + k) (V gs n x (fun _ => none))) :
    ∀ x j, V (gs.set k g') n x (fun _ => none) j = V gs n x (fun _ => none) j := by
  intro x j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hjn : j < n
  · rw [V_input rfl hjn, V_input rfl hjn]
  · by_cases hjk : j = n + k
    · subst hjk
      have hk : k < gs.length := lt_of_getElem_some hg
      rw [V_gate (g := g') rfl (by omega) (by simp [hk]), V_gate rfl (by omega) (by simpa using hg)]
      rw [gv_congr g' (n + k) _ _ ih]
      exact hsame x
    · have hjk' : j - n ≠ k := by omega
      rw [V_eq (gs.set k g') n x _ j, V_eq gs n x _ j]
      simp only [hjn, ite_false]
      rw [List.getElem?_set_ne (Ne.symm hjk')]
      rcases gs[j - n]? with _ | g0
      · rfl
      · exact gv_congr g0 j _ _ ih

end W3

namespace W3

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Rch (gs : List Gate) (n v j : ℕ) : Prop := RB gs n (fun _ => False) v j

def LS (gs : List Gate) (n out j v p : ℕ) : Prop := Rch gs n out v ∧ RS gs n v p j

def Uniq (gs : List Gate) (n out j : ℕ) : Prop :=
  ∀ v p v' p', LS gs n out j v p → LS gs n out j v' p' → v = v' ∧ p = p'

theorem RB_rch {gs : List Gate} {n : ℕ} {B : ℕ → Prop} {v j : ℕ} (h : RB gs n B v j) : Rch gs n v j :=
  RB_mono (fun _ h => h.elim) h

theorem rch_one {gs : List Gate} {n v p j : ℕ} (hs : RS gs n v p j) : Rch gs n v j :=
  RB_one (fun h => h) hs

theorem live_reader {gs : List Gate} {n out j : ℕ} (h : Rch gs n out j) (hj : j ≠ out) :
    ∃ v p, LS gs n out j v p := by
  cases h with
  | refl => exact absurd rfl hj
  | step hy _ hs => exact ⟨_, _, hy, hs⟩

theorem not_reach_of_closed {gs : List Gate} {n out : ℕ} (B A : ℕ → Prop) (hout : ¬ A out)
    (hcl : ∀ y p j, Rch gs n out y → ¬ B y → RS gs n y p j → A j → A y) :
    ∀ j, RB gs n B out j → ¬ A j := by
  intro j h
  induction h with
  | refl => exact hout
  | step hy hb hs ih => exact fun hA => ih (hcl _ _ _ (RB_rch hy) hb hs hA)

theorem RS_fun {gs : List Gate} {n v p j j' : ℕ} (h : RS gs n v p j) (h' : RS gs n v p j') : j = j' := by
  obtain ⟨_, g, hg, hp, _⟩ := h
  obtain ⟨_, g', hg', hp', _⟩ := h'
  rw [hg] at hg'
  cases hg'
  rw [hp] at hp'
  exact Option.some.inj hp'

theorem chain {gs : List Gate} {n out j : ℕ}
    (hU : ∀ z, Rch gs n z j → Rch gs n out z → z ≠ out → Uniq gs n out z) :
    ∀ z1 z2, Rch gs n out z1 → Rch gs n out z2 → Rch gs n z1 j → Rch gs n z2 j →
      Rch gs n z1 z2 ∨ Rch gs n z2 z1 := by
  intro z1 z2 hl1 hl2 h1 h2
  induction h1 generalizing z2 with
  | refl => exact Or.inr h2
  | @step y p j' hy _ hs ih =>
    have hyl : Rch gs n out y := RB_trans hl1 hy
    cases h2 with
    | refl => exact Or.inl (RB.step hy (fun h => h) hs)
    | @step y' p' _ hy' _ hs' =>
      have hj'out : j' ≠ out := by
        have := RB_le hyl; have := RS_lt hs; omega
      have hu := hU j' RB.refl (RB.step hyl (fun h => h) hs) hj'out y p y' p' ⟨hyl, hs⟩
        ⟨RB_trans hl2 hy', hs'⟩
      obtain ⟨rfl, rfl⟩ := hu
      exact ih (fun z hz hzl hzo => hU z (RB.step hz (fun h => h) hs) hzl hzo) z2 hl2 hy'

theorem sibling {gs : List Gate} {n out j v p1 p2 c1 c2 : ℕ}
    (hU : ∀ z, Rch gs n z j → Rch gs n out z → z ≠ out → Uniq gs n out z)
    (hv : Rch gs n out v) (h1 : RS gs n v p1 c1) (h2 : RS gs n v p2 c2)
    (r1 : Rch gs n c1 j) (r2 : Rch gs n c2 j) : p1 = p2 := by
  have hl1 : Rch gs n out c1 := RB.step hv (fun h => h) h1
  have hl2 : Rch gs n out c2 := RB.step hv (fun h => h) h2
  have hvo := RB_le hv
  have hc1 := RS_lt h1
  have hc2 := RS_lt h2

  have key : ∀ a b pa pb, RS gs n v pa a → RS gs n v pb b → Rch gs n out b → Rch gs n b j →
      Rch gs n a b → pa = pb := by
    intro a b pa pb ha hb hlb rbj hab
    cases hab with
    | refl =>
      exact (hU a rbj hlb (by have := RS_lt ha; omega) v pa v pb ⟨hv, ha⟩ ⟨hv, hb⟩).2
    | @step y p _ hy _ hs =>
      have hyl : Rch gs n out y := RB_trans (RB.step hv (fun h => h) ha) hy
      have := (hU b rbj hlb (by have := RS_lt hb; omega) y p v pb ⟨hyl, hs⟩ ⟨hv, hb⟩).1
      have hya := RB_le hy
      have := RS_lt ha
      omega
  rcases chain hU c1 c2 hl1 hl2 r1 r2 with h | h
  · exact key c1 c2 p1 p2 h1 h2 hl2 r2 h
  · exact (key c2 c1 p2 p1 h2 h1 hl1 r1 h).symm

theorem reaches_input {gs : List Gate} {n out : ℕ}
    (hrd : ∀ v, Rch gs n out v → n ≤ v → ∃ p j, RS gs n v p j) :
    ∀ v, Rch gs n out v → ∃ i, i < n ∧ Rch gs n v i := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro hv
  by_cases hvn : v < n
  · exact ⟨v, hvn, RB.refl⟩
  · obtain ⟨p, j, hs⟩ := hrd v hv (by omega)
    obtain ⟨i, hi, hji⟩ := ih j (RS_lt hs) (RB.step hv (fun h => h) hs)
    exact ⟨i, hi, RB_trans (rch_one hs) hji⟩

end W3

namespace W3

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

open Classical

section
variable (gs : List Gate) (n out : ℕ)

def isNotG (k : ℕ) : Prop := ∃ g, gs[k]? = some g ∧ g.op = GateOp.not

noncomputable def Lg : Finset ℕ := (Finset.range gs.length).filter (fun k => Rch gs n out (n + k))
noncomputable def Lw : Finset ℕ := (Finset.range (n + gs.length)).filter (fun j => Rch gs n out j)
noncomputable def NT : Finset ℕ := (Finset.range gs.length).filter (isNotG gs)
noncomputable def E : Finset (ℕ × ℕ) :=
  (Lg gs n out ×ˢ Finset.range 2).filter (fun e => ∃ j, RS gs n (n + e.1) e.2 j)
noncomputable def sIn (j : ℕ) : Finset (ℕ × ℕ) := (E gs n out).filter (fun e => RS gs n (n + e.1) e.2 j)
noncomputable def sOut (k : ℕ) : Finset ℕ := (Finset.range 2).filter (fun p => ∃ j, RS gs n (n + k) p j)
noncomputable def cap (k : ℕ) : ℕ := if isNotG gs k then 1 else 2
def tgt (e : ℕ × ℕ) : ℕ := ((gs[e.1]?).bind (fun g => g.inputs[e.2]?)).getD 0

end

theorem RS_gate {gs : List Gate} {n k p j : ℕ} (h : RS gs n (n + k) p j) :
    ∃ g, gs[k]? = some g ∧ g.inputs[p]? = some j ∧ j < n + k ∧ (p = 0 ∨ g.op ≠ GateOp.not) := by
  obtain ⟨_, g, hg, hp⟩ := h
  rw [show n + k - n = k by omega] at hg
  exact ⟨g, hg, hp⟩

theorem RS_p_lt {gs : List Gate} {n v p j : ℕ} (hlen : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (h : RS gs n v p j) : p < 2 := by
  obtain ⟨_, g, hg, hp, _⟩ := h
  have := lt_of_getElem_some hp
  have := hlen g (List.mem_of_getElem? hg)
  omega

theorem RS_k_lt {gs : List Gate} {n v p j : ℕ} (h : RS gs n v p j) : v - n < gs.length := by
  obtain ⟨_, g, hg, _⟩ := h
  exact lt_of_getElem_some hg

theorem mem_sIn {gs : List Gate} {n out : ℕ} (hlen : ∀ g ∈ gs, g.inputs.length ≤ 2) (j k p : ℕ) :
    (k, p) ∈ sIn gs n out j ↔ LS gs n out j (n + k) p := by
  simp only [sIn, E, Lg, Finset.mem_filter, Finset.mem_product, Finset.mem_range, LS]
  constructor
  · rintro ⟨⟨⟨⟨_, h1⟩, _⟩, _⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have := RS_k_lt h2
    simp only [show n + k - n = k by omega] at this
    exact ⟨⟨⟨⟨this, h1⟩, RS_p_lt hlen h2⟩, j, h2⟩, h2⟩

theorem card_Lw {gs : List Gate} {n out : ℕ} (hin : ∀ i < n, Rch gs n out i) :
    (Lw gs n out).card = n + (Lg gs n out).card := by
  have : Lw gs n out = Finset.range n ∪ (Lg gs n out).image (fun k => n + k) := by
    ext j
    simp only [Lw, Lg, Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hj : j < n
      · exact Or.inl hj
      · exact Or.inr ⟨j - n, ⟨by omega, by rw [show n + (j - n) = j by omega]; exact h2⟩, by omega⟩
    · rintro (h | ⟨k, ⟨hk, hr⟩, rfl⟩)
      · exact ⟨by omega, hin j h⟩
      · exact ⟨by omega, hr⟩
  rw [this, Finset.card_union_of_disjoint, Finset.card_range,
    Finset.card_image_of_injective _ (add_right_injective n)]
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [Finset.mem_range, Finset.mem_image] at ha hb
  obtain ⟨k, _, rfl⟩ := hb
  omega

theorem card_E_out (gs : List Gate) (n out : ℕ) :
    (E gs n out).card = ∑ k ∈ Lg gs n out, (sOut gs n k).card := by
  simp only [E, sOut, Finset.card_filter]
  rw [Finset.sum_product]

theorem card_E_in {gs : List Gate} {n out : ℕ} (hlen : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    (E gs n out).card = ∑ j ∈ (Lw gs n out).erase out, (sIn gs n out j).card := by
  have hmap : ∀ e ∈ E gs n out, tgt gs e ∈ (Lw gs n out).erase out := by
    intro e he
    simp only [E, Lg, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at he
    obtain ⟨⟨⟨hk, hl⟩, _⟩, j, hs⟩ := he
    obtain ⟨g, hg, hp, hj, _⟩ := RS_gate hs
    have ht : tgt gs e = j := by simp [tgt, hg, hp]
    rw [ht]
    have hl2 : Rch gs n out j := RB.step hl (fun h => h) hs
    have := RB_le hl
    simp only [Finset.mem_erase, Lw, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, by omega, hl2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply Finset.filter_congr
  intro e he
  simp only [E, Finset.mem_filter] at he
  obtain ⟨_, j0, hs⟩ := he
  obtain ⟨g, hg, hp, _⟩ := RS_gate hs
  have ht : tgt gs e = j0 := by simp [tgt, hg, hp]
  rw [ht]
  constructor
  · rintro rfl; exact hs
  · intro h; exact RS_fun hs h

theorem sOut_le_cap (gs : List Gate) (n k : ℕ) : (sOut gs n k).card ≤ cap gs k := by
  unfold cap
  split_ifs with h
  · obtain ⟨g, hg, hop⟩ := h
    have : sOut gs n k ⊆ {0} := by
      intro p hp
      simp only [sOut, Finset.mem_filter, Finset.mem_range] at hp
      obtain ⟨_, j, hs⟩ := hp
      obtain ⟨g', hg', _, _, h0⟩ := RS_gate hs
      rw [hg] at hg'
      cases hg'
      rcases h0 with h0 | h0
      · simp [h0]
      · exact absurd hop h0
    exact le_trans (Finset.card_le_card this) (by simp)
  · exact le_trans (Finset.card_filter_le _ _) (by simp)

theorem sum_cap {gs : List Gate} {n out : ℕ} (hNl : NT gs ⊆ Lg gs n out) :
    ∑ k ∈ Lg gs n out, cap gs k + (NT gs).card = 2 * (Lg gs n out).card := by
  have h1 : NT gs = (Lg gs n out).filter (isNotG gs) := by
    ext k
    constructor
    · intro hk
      have := hNl hk
      simp only [NT, Finset.mem_filter] at hk
      exact Finset.mem_filter.2 ⟨this, hk.2⟩
    · intro hk
      simp only [Lg, Finset.mem_filter] at hk
      exact Finset.mem_filter.2 ⟨hk.1.1, hk.2⟩
  rw [h1, Finset.card_filter, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun k _ => show cap gs k + (if isNotG gs k then 1 else 0) = 2 by
    unfold cap; split_ifs <;> rfl)]
  simp [mul_comm]

theorem count_XY {gs : List Gate} {n out : ℕ} (hlen : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (hs : gs.length ≤ n + 1) (hin : ∀ i < n, Rch gs n out i) (hNl : NT gs ⊆ Lg gs n out)
    (hout : out < n + gs.length) :
    (∑ j ∈ (Lw gs n out).erase out, ((sIn gs n out j).card - 1)) +
      (∑ k ∈ Lg gs n out, (cap gs k - (sOut gs n k).card)) + (NT gs).card ≤ 2 := by
  have hpos : ∀ j ∈ (Lw gs n out).erase out, 1 ≤ (sIn gs n out j).card := by
    intro j hj
    simp only [Finset.mem_erase, Lw, Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨v, p, hl, hs⟩ := live_reader hj.2.2 hj.1
    have hv : n ≤ v := hs.1
    have hm : (v - n, p) ∈ sIn gs n out j := by
      rw [mem_sIn hlen, show n + (v - n) = v by omega]; exact ⟨hl, hs⟩
    exact Finset.card_pos.2 ⟨_, hm⟩
  have hX : (∑ j ∈ (Lw gs n out).erase out, ((sIn gs n out j).card - 1)) + ((Lw gs n out).erase out).card
      = ∑ j ∈ (Lw gs n out).erase out, (sIn gs n out j).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j hj => by have := hpos j hj; omega)
  have hY : (∑ k ∈ Lg gs n out, (cap gs k - (sOut gs n k).card)) + ∑ k ∈ Lg gs n out, (sOut gs n k).card
      = ∑ k ∈ Lg gs n out, cap gs k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => by have := sOut_le_cap gs n k; omega)
  have hE1 := card_E_out gs n out
  have hE2 := card_E_in (n := n) (out := out) hlen
  have hc := sum_cap hNl
  have hLw := card_Lw hin
  have hmem : out ∈ Lw gs n out := by
    simp only [Lw, Finset.mem_filter, Finset.mem_range]; exact ⟨hout, RB.refl⟩
  have her := Finset.card_erase_of_mem hmem
  have hLg : (Lg gs n out).card ≤ gs.length := by
    simp only [Lg]; exact le_trans (Finset.card_filter_le _ _) (by simp)
  have hLw1 : 1 ≤ (Lw gs n out).card := Finset.card_pos.2 ⟨_, hmem⟩
  omega

theorem uniq_of_card {gs : List Gate} {n out j : ℕ} (hlen : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (h : (sIn gs n out j).card ≤ 1) : Uniq gs n out j := by
  intro v p v' p' h1 h2
  have hv : n ≤ v := h1.2.1
  have hv' : n ≤ v' := h2.2.1
  have m1 : (v - n, p) ∈ sIn gs n out j := by
    rw [mem_sIn hlen, show n + (v - n) = v by omega]; exact h1
  have m2 : (v' - n, p') ∈ sIn gs n out j := by
    rw [mem_sIn hlen, show n + (v' - n) = v' by omega]; exact h2
  have := Finset.card_le_one.1 h _ m1 _ m2
  simp only [Prod.mk.injEq] at this
  exact ⟨by omega, this.2⟩

theorem count_struct {gs : List Gate} {n out : ℕ} (hlen : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (hs : gs.length ≤ n + 1) (hin : ∀ i < n, Rch gs n out i)
    (hNl : ∀ k g, gs[k]? = some g → g.op = GateOp.not → Rch gs n out (n + k))
    (hout : out < n + gs.length) :
    ∃ X Y : ℕ, X + Y + (NT gs).card ≤ 2 ∧
      (∀ j, Rch gs n out j → j ≠ out → X = 0 → Uniq gs n out j) ∧
      (∀ j, Rch gs n out j → j ≠ out → X ≤ 1 → ∀ a b c : ℕ × ℕ, LS gs n out j a.1 a.2 →
        LS gs n out j b.1 b.2 → LS gs n out j c.1 c.2 → a = b ∨ a = c ∨ b = c) ∧
      (∀ j1 j2, Rch gs n out j1 → j1 ≠ out → Rch gs n out j2 → j2 ≠ out → j1 ≠ j2 → X ≤ 1 →
        Uniq gs n out j1 ∨ Uniq gs n out j2) ∧
      (∀ j, Rch gs n out j → j ≠ out → ¬ Uniq gs n out j → 1 ≤ X) ∧
      (∀ v g, Rch gs n out v → n ≤ v → gs[v - n]? = some g → g.op ≠ GateOp.not → Y = 0 →
        (∃ j, RS gs n v 0 j) ∧ (∃ j, RS gs n v 1 j)) ∧
      (∀ v g, Rch gs n out v → n ≤ v → gs[v - n]? = some g → g.op ≠ GateOp.not → Y ≤ 1 →
        ∃ p j, RS gs n v p j) := by
  have hNl' : NT gs ⊆ Lg gs n out := by
    intro k hk
    simp only [NT, Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hk1, g, hg, hop⟩ := hk
    simp only [Lg, Finset.mem_filter, Finset.mem_range]
    exact ⟨hk1, hNl k g hg hop⟩
  have hc := count_XY hlen hs hin hNl' hout
  refine ⟨_, _, hc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    have hmemL : ∀ j, Rch gs n out j → j ≠ out → j ∈ (Lw gs n out).erase out := by
      intro j hj hjo
      simp only [Finset.mem_erase, Lw, Finset.mem_filter, Finset.mem_range]
      have := RB_le hj
      exact ⟨hjo, by omega, hj⟩
    have hsingle : ∀ j, Rch gs n out j → j ≠ out →
        (sIn gs n out j).card - 1 ≤ ∑ j ∈ (Lw gs n out).erase out, ((sIn gs n out j).card - 1) :=
      fun j hj hjo => Finset.single_le_sum (f := fun j => (sIn gs n out j).card - 1)
        (fun _ _ => Nat.zero_le _) (hmemL j hj hjo)
  · intro j hj hjo hX
    apply uniq_of_card hlen
    have := hsingle j hj hjo
    omega
  · intro j hj hjo hX a b c ha hb hc'
    by_contra hne
    push Not at hne
    have m : ∀ e : ℕ × ℕ, LS gs n out j e.1 e.2 → (e.1 - n, e.2) ∈ sIn gs n out j := by
      intro e he
      have : n ≤ e.1 := he.2.1
      rw [mem_sIn hlen, show n + (e.1 - n) = e.1 by omega]; exact he
    have inj : ∀ e e' : ℕ × ℕ, LS gs n out j e.1 e.2 → LS gs n out j e'.1 e'.2 → e ≠ e' →
        (e.1 - n, e.2) ≠ (e'.1 - n, e'.2) := by
      intro e e' he he' hne' heq
      have h1 : n ≤ e.1 := he.2.1
      have h2 : n ≤ e'.1 := he'.2.1
      simp only [Prod.mk.injEq] at heq
      exact hne' (Prod.ext (by omega) heq.2)
    have h3 : 2 < (sIn gs n out j).card :=
      Finset.two_lt_card.2 ⟨_, m a ha, _, m b hb, _, m c hc', inj a b ha hb hne.1,
        inj a c ha hc' hne.2.1, inj b c hb hc' hne.2.2⟩
    have := hsingle j hj hjo
    omega
  · intro j1 j2 h1 h1o h2 h2o hne hX
    by_contra hU
    push Not at hU
    have k1 : 2 ≤ (sIn gs n out j1).card := by
      by_contra hk; exact hU.1 (uniq_of_card hlen (by omega))
    have k2 : 2 ≤ (sIn gs n out j2).card := by
      by_contra hk; exact hU.2 (uniq_of_card hlen (by omega))
    have hsub : ({j1, j2} : Finset ℕ) ⊆ (Lw gs n out).erase out := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact hmemL _ h1 h1o
      · exact hmemL _ h2 h2o
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => (sIn gs n out j).card - 1) hsub
      (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair hne] at this
    omega
  · intro j hj hjo hU
    have := hsingle j hj hjo
    have : 2 ≤ (sIn gs n out j).card := by
      by_contra hk; exact hU (uniq_of_card hlen (by omega))
    omega
  · intro v g hv hvn hg hop hY
    have hk : v - n ∈ Lg gs n out := by
      simp only [Lg, Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_of_getElem_some hg, by rw [show n + (v - n) = v by omega]; exact hv⟩
    have hcap : cap gs (v - n) = 2 := by
      unfold cap
      rw [ite_eq_right_iff.2 (fun h => absurd h ?_)]
      rintro ⟨g', hg', hop'⟩
      rw [hg] at hg'; cases hg'; exact hop hop'
    have := Finset.single_le_sum (f := fun k => cap gs k - (sOut gs n k).card)
      (fun _ _ => Nat.zero_le _) hk
    have hle : (sOut gs n (v - n)).card ≤ 2 := le_trans (Finset.card_filter_le _ _) (by simp)
    have h2 : (sOut gs n (v - n)).card = 2 := by omega
    have heq : sOut gs n (v - n) = Finset.range 2 :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp [h2])
    have m0 : 0 ∈ sOut gs n (v - n) := by rw [heq]; simp
    have m1 : 1 ∈ sOut gs n (v - n) := by rw [heq]; simp
    simp only [sOut, Finset.mem_filter, show n + (v - n) = v by omega] at m0 m1
    exact ⟨m0.2, m1.2⟩
  · intro v g hv hvn hg hop hY
    have hk : v - n ∈ Lg gs n out := by
      simp only [Lg, Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_of_getElem_some hg, by rw [show n + (v - n) = v by omega]; exact hv⟩
    have hcap : cap gs (v - n) = 2 := by
      unfold cap
      rw [ite_eq_right_iff.2 (fun h => absurd h ?_)]
      rintro ⟨g', hg', hop'⟩
      rw [hg] at hg'; cases hg'; exact hop hop'
    have := Finset.single_le_sum (f := fun k => cap gs k - (sOut gs n k).card)
      (fun _ _ => Nat.zero_le _) hk
    have h1 : 1 ≤ (sOut gs n (v - n)).card := by omega
    obtain ⟨p, hp⟩ := Finset.card_pos.1 h1
    simp only [sOut, Finset.mem_filter, show n + (v - n) = v by omega] at hp
    exact ⟨p, hp.2⟩

end W3

namespace W3

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem ext_update {n : ℕ} (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    ext (Function.update x i b) = Function.update (ext x) i.val b := by
  funext j
  by_cases hj : j < n
  · simp only [ext, hj, dif_pos, Function.update_apply, Fin.ext_iff]
  · have : j ≠ i.val := by have := i.isLt; omega
    simp [ext, hj, Function.update_apply, this]

theorem ext_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n) : ext x i.val = x i := by
  simp [ext, i.isLt]

theorem V_not {gs : List Gate} {n : ℕ} {x : ℕ → Bool} {ov : ℕ → Option Bool} {k : ℕ} {g : Gate} {w : ℕ}
    (hg : gs[k]? = some g) (hop : g.op = GateOp.not) (hw : RS gs n (n + k) 0 w) (ho : ov (n + k) = none) :
    V gs n x ov (n + k) = !(V gs n x ov w) := by
  obtain ⟨g', hg', hp, hwlt, _⟩ := RS_gate hw
  rw [hg] at hg'
  cases hg'
  rw [V_gate (g := g) ho (by omega) (by simpa using hg)]
  simp only [gv, hop, GateOp.eval]
  cases hi : g.inputs with
  | nil => rw [hi] at hp; simp at hp
  | cons a rest =>
    rw [hi] at hp
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
    subst hp
    simp [hwlt]

theorem frc_none_ne {N y : ℕ} {c : Bool} (h : y ≠ N) : frc (fun _ => none) N c y = none := by
  simp [frc, h]

theorem frc_none_iff {N y : ℕ} {c : Bool} : frc (fun _ => none) N c y = none ↔ y ≠ N := by
  by_cases h : y = N
  · subst h; simp [frc]
  · simp [frc, h]

theorem V_frc_above (gs : List Gate) (n : ℕ) (x : ℕ → Bool) (N : ℕ) (c : Bool) (j : ℕ) (hj : j < N) :
    V gs n x (frc (fun _ => none) N c) j = V gs n x (fun _ => none) j := by
  apply V_indep gs n x x _ _ (fun _ => False)
  intro y hy
  have := RB_le hy
  exact ⟨fun h => h.elim, frc_none_ne (by omega), fun _ _ => rfl⟩

theorem parity {gs : List Gate} {n out : ℕ}
    (hops : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (f : (Fin n → Bool) → Bool) (hf : ∀ x, V gs n (ext x) (fun _ => none) out = f x)
    (hmono : Monotone f) (i : Fin n) (hess : ∃ x, f x ≠ f (Function.update x i (!x i)))
    (k : ℕ) (g : Gate) (hg : gs[k]? = some g) (hop : g.op = GateOp.not)
    (htop : ∀ k' g', gs[k']? = some g' → g'.op = GateOp.not → k' ≤ k)
    (w : ℕ) (hw : RS gs n (n + k) 0 w)
    (hcut : ¬ RB gs n (fun y => y = n + k) out i.val)
    (hfree : ∀ y g', Rch gs n w y → n ≤ y → gs[y - n]? = some g' → g'.op = GateOp.not →
      ¬ Rch gs n y i.val) : False := by
  have key : ∀ x : Fin n → Bool, x i = false → f (Function.update x i true) ≤ f x := by
    intro x hxi
    have hX1 : ext (Function.update x i true) = Function.update (ext x) i.val true := ext_update x i true
    have hXle : ∀ j, ext x j ≤ ext (Function.update x i true) j := by
      intro j
      rw [hX1]
      by_cases hj : j = i.val
      · subst hj; simp [Function.update_apply]
      · simp [Function.update_apply, hj]
    have hagree : ∀ j, j ≠ i.val → ext (Function.update x i true) j = ext x j := by
      intro j hj; rw [hX1]; simp [Function.update_apply, hj]
    set X := ext x
    set X1 := ext (Function.update x i true)

    have hw_le : V gs n X (fun _ => none) w ≤ V gs n X1 (fun _ => none) w := by
      apply V_mono gs n hops X X1 _ _ hXle (fun _ => Iff.rfl) (fun _ _ _ h => by cases h)
      intro y hy g' hyn hg' hop' _
      apply V_indep gs n X X1 _ _ (fun _ => False)
      intro z hz
      refine ⟨fun h => h.elim, rfl, fun _ _ => ?_⟩
      have hzi : z ≠ i.val := by
        rintro rfl; exact hfree y g' (RB_rch hy) hyn hg' hop' hz
      exact (hagree z hzi).symm
    have hN : ∀ Y, V gs n Y (fun _ => none) (n + k) = !(V gs n Y (fun _ => none) w) :=
      fun Y => V_not hg hop hw rfl
    set z := V gs n X (fun _ => none) (n + k)
    set z1 := V gs n X1 (fun _ => none) (n + k)
    have hz : z1 ≤ z := by
      simp only [z, z1, hN]
      revert hw_le
      cases V gs n X (fun _ => none) w <;> cases V gs n X1 (fun _ => none) w <;> decide
    have s1 : f (Function.update x i true) = V gs n X1 (frc (fun _ => none) (n + k) z1) out := by
      rw [← hf, V_frc_self]
    have s2 : V gs n X1 (frc (fun _ => none) (n + k) z1) out = V gs n X (frc (fun _ => none) (n + k) z1) out := by
      apply V_indep gs n X1 X _ _ (fun y => y = n + k)
      intro y hy
      refine ⟨fun h => by subst h; simp [frc], rfl, fun _ hyn => ?_⟩
      have hyi : y ≠ i.val := by rintro rfl; exact hcut hy
      exact hagree y hyi
    have s3 : V gs n X (frc (fun _ => none) (n + k) z1) out ≤ V gs n X (frc (fun _ => none) (n + k) z) out := by
      apply V_mono gs n hops X X _ _ (fun _ => le_rfl)
      · intro y; rw [frc_none_iff, frc_none_iff]
      · intro y b b' h h'
        by_cases hy : y = n + k
        · subst hy; simp [frc] at h h'; rw [← h, ← h']; exact hz
        · rw [frc_none_ne hy] at h; cases h
      · intro y _ g' hyn hg' hop' hyo
        have hyN : y ≠ n + k := frc_none_iff.1 hyo
        have hle := htop (y - n) g' hg' hop'
        rw [V_frc_above gs n X _ _ y (by omega), V_frc_above gs n X _ _ y (by omega)]
    have s4 : V gs n X (frc (fun _ => none) (n + k) z) out = f x := by
      rw [V_frc_self, hf]
    rw [s1, s2]
    exact le_trans s3 (le_of_eq s4)
  obtain ⟨x, hx⟩ := hess
  cases hxi : x i
  · rw [hxi] at hx
    exact hx (le_antisymm (hmono (by
      intro j; by_cases hj : j = i
      · subst hj; simp [hxi]
      · simp [Function.update_apply, hj])) (key x hxi))
  · rw [hxi] at hx
    set x0 := Function.update x i false
    have hx0 : x0 i = false := by simp [x0]
    have hup : Function.update x0 i true = x := by
      funext j; by_cases hj : j = i
      · subst hj; simp [x0, hxi]
      · simp [x0, Function.update_apply, hj]
    have h1 := key x0 hx0
    rw [hup] at h1
    have h2 : f x0 ≤ f x := hmono (by
      intro j; by_cases hj : j = i
      · subst hj; simp [x0]
      · simp [x0, Function.update_apply, hj])
    exact hx (le_antisymm h1 h2)

end W3

namespace W3

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ORp (g : Bool → Bool → Bool) : Prop := g false false = false ∧ g false true = true ∧ g true false = true
def ANDp (g : Bool → Bool → Bool) : Prop := g true true = true ∧ g true false = false ∧ g false true = false

theorem ign_a {g : Bool → Bool → Bool} (h : ∀ z, g false z = g true z) : ¬ ORp g ∧ ¬ ANDp g := by
  constructor
  · rintro ⟨h1, _, h3⟩; rw [h false] at h1; rw [h1] at h3; cases h3
  · rintro ⟨h1, _, h3⟩; rw [h true] at h3; rw [h1] at h3; cases h3

theorem ign_z {g : Bool → Bool → Bool} (h : ∀ a, g a false = g a true) : ¬ ORp g ∧ ¬ ANDp g := by
  constructor
  · rintro ⟨h1, h2, _⟩; rw [h false] at h1; rw [h1] at h2; cases h2
  · rintro ⟨h1, h2, _⟩; rw [h true] at h2; rw [h1] at h2; cases h2

theorem eval_and2 (b0 b1 : Bool) : GateOp.and.eval [b0, b1] = (b0 && b1) := by
  simp [GateOp.eval]
theorem eval_or2 (b0 b1 : Bool) : GateOp.or.eval [b0, b1] = (b0 || b1) := by
  simp [GateOp.eval]

theorem pat_inh (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (g : Bool → Bool → Bool) (h : Bool) :
    (ORp (fun a z => op.eval [g a z, h]) → ORp g) ∧ (ANDp (fun a z => op.eval [g a z, h]) → ANDp g) ∧
    (ORp (fun a z => op.eval [h, g a z]) → ORp g) ∧ (ANDp (fun a z => op.eval [h, g a z]) → ANDp g) := by
  rcases hop with rfl | rfl <;> simp only [eval_and2, eval_or2, ORp, ANDp] <;> cases h <;> simp

theorem pat_split (g0 g1 : Bool → Bool → Bool) (h0 : ∀ a, g0 a false = g0 a true)
    (h1 : ∀ z, g1 false z = g1 true z) :
    ¬ ORp (fun a z => GateOp.and.eval [g0 a z, g1 a z]) ∧ ¬ ANDp (fun a z => GateOp.or.eval [g0 a z, g1 a z]) ∧
    ¬ ORp (fun a z => GateOp.and.eval [g1 a z, g0 a z]) ∧ ¬ ANDp (fun a z => GateOp.or.eval [g1 a z, g0 a z]) := by
  simp only [eval_and2, eval_or2, ORp, ANDp]
  have a0 := h0 false; have a1 := h0 true; have b0 := h1 false; have b1 := h1 true
  revert a0 a1 b0 b1
  cases g0 false false <;> cases g0 false true <;> cases g0 true false <;> cases g0 true true <;>
    cases g1 false false <;> cases g1 false true <;> cases g1 true false <;> cases g1 true true <;> simp

theorem bool_le_ne {p q : Bool} (h : p ≤ q) (hne : p ≠ q) : p = false ∧ q = true := by
  revert h hne; cases p <;> cases q <;> decide

theorem inputs_two {g : Gate} {c0 c1 : ℕ} (hlen : g.inputs.length ≤ 2) (h0 : g.inputs[0]? = some c0)
    (h1 : g.inputs[1]? = some c1) : g.inputs = [c0, c1] := by
  match hi : g.inputs, hlen, h0, h1 with
  | [a, b], _, h0, h1 => simp at h0 h1; rw [h0, h1]
  | [], _, h0, _ => simp at h0
  | [_], _, _, h1 => simp at h1
  | _ :: _ :: _ :: _, hl, _, _ => simp at hl

theorem lca {gs : List Gate} {n out : ℕ}
    (hops : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (hlen : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (f : (Fin n → Bool) → Bool) (hf : ∀ x, V gs n (ext x) (fun _ => none) out = f x)
    (hmono : Monotone f)
    (k : ℕ) (g : Gate) (hg : gs[k]? = some g) (hop : g.op = GateOp.not)
    (honly : ∀ k' g', gs[k']? = some g' → g'.op = GateOp.not → k' = k)
    (u : ℕ) (hw : RS gs n (n + k) 0 u) (hNl : Rch gs n out (n + k))
    (hU : ∀ j, Rch gs n out j → j ≠ out → j ≠ u → Uniq gs n out j)
    (g1 p1 : ℕ) (hslots : ∀ v p, LS gs n out u v p → (v = n + k ∧ p = 0) ∨ (v = g1 ∧ p = p1))
    (hg1 : LS gs n out u g1 p1)
    (htwo : ∀ v g', Rch gs n out v → n ≤ v → gs[v - n]? = some g' → g'.op ≠ GateOp.not →
      (∃ j, RS gs n v 0 j) ∧ (∃ j, RS gs n v 1 j))
    (h1 : ∀ c, ∃ x, V gs n (ext x) (frc (fun _ => none) (n + k) c) out ≠ f x) : False := by
  classical
  set N := n + k with hNdef
  have huN : u < N := RS_lt hw
  have hNo : N ≤ out := RB_le hNl
  have hul : Rch gs n out u := RB.step hNl (fun h => h) hw
  have hg1u : u < g1 := RS_lt hg1.2

  let ov : Bool → Bool → ℕ → Option Bool := fun a z => frc (frc (fun _ => none) N z) u a
  let B : ℕ → Prop := fun y => y = u ∨ y = N
  have ov_u : ∀ a z, ov a z u = some a := by intro a z; simp [ov, frc]
  have ov_N : ∀ a z, ov a z N = some z := by intro a z; simp [ov, frc, show N ≠ u by omega]
  have ov_o : ∀ a z y, ¬ B y → ov a z y = none := by
    intro a z y hy
    simp only [B, not_or] at hy
    simp [ov, frc, hy.1, hy.2]
  have ov_B : ∀ a z y, B y → ov a z y ≠ none := by
    intro a z y hy
    rcases hy with rfl | rfl
    · rw [ov_u]; simp
    · rw [ov_N]; simp
  have ov_dom : ∀ a z a' z' y, ov a z y = none ↔ ov a' z' y = none := by
    intro a z a' z' y
    by_cases hy : B y
    · exact ⟨fun h => absurd h (ov_B a z y hy), fun h => absurd h (ov_B a' z' y hy)⟩
    · rw [ov_o a z y hy, ov_o a' z' y hy]
  have ovB_iff : ∀ a z y, ov a z y ≠ none ↔ B y := by
    intro a z y
    exact ⟨fun h => by by_contra hb; exact h (ov_o a z y hb), ov_B a z y⟩
  let Gv : ℕ → (ℕ → Bool) → Bool → Bool → Bool := fun v X a z => V gs n X (ov a z) v

  have ignA : ∀ v, ¬ RB gs n B v u → ∀ X z, Gv v X false z = Gv v X true z := by
    intro v hv X z
    apply V_indep gs n X X _ _ B
    intro y hy
    refine ⟨ov_B false z y, ?_, fun _ _ => rfl⟩
    have hyu : y ≠ u := by rintro rfl; exact hv hy
    by_cases hyN : y = N
    · subst hyN; rw [ov_N, ov_N]
    · rw [ov_o _ _ _ (by simp [B, hyu, hyN]), ov_o _ _ _ (by simp [B, hyu, hyN])]
  have ignZ : ∀ v, ¬ RB gs n B v N → ∀ X a, Gv v X a false = Gv v X a true := by
    intro v hv X a
    apply V_indep gs n X X _ _ B
    intro y hy
    refine ⟨ov_B a false y, ?_, fun _ _ => rfl⟩
    have hyN : y ≠ N := by rintro rfl; exact hv hy
    by_cases hyu : y = u
    · subst hyu; rw [ov_u, ov_u]
    · rw [ov_o _ _ _ (by simp [B, hyu, hyN]), ov_o _ _ _ (by simp [B, hyu, hyN])]

  have hUabove : ∀ j, u < j → ∀ z, Rch gs n z j → Rch gs n out z → z ≠ out → Uniq gs n out z := by
    intro j hj z hz hzl hzo
    exact hU z hzl hzo (by have := RB_le hz; omega)

  have safe : ∀ v, Rch gs n out v → (∀ X, ¬ ORp (Gv v X)) ∨ (∀ X, ¬ ANDp (Gv v X)) := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
    intro hv
    by_cases hPa : RB gs n B v u
    swap
    · exact Or.inl (fun X => (ign_a (fun z => ignA v hPa X z)).1)
    by_cases hPz : RB gs n B v N
    swap
    · exact Or.inl (fun X => (ign_z (fun a => ignZ v hPz X a)).1)
    have hvB : ¬ B v := by
      rintro (rfl | rfl)
      · have := RB_of_B (Or.inl rfl) hPz; omega
      · have := RB_of_B (Or.inr rfl) hPa; omega
    have hvu : v ≠ u := fun h => hvB (Or.inl h)
    have hvN : v ≠ N := fun h => hvB (Or.inr h)
    obtain ⟨p, c, _, hsc, _⟩ : ∃ p c, ¬ B v ∧ RS gs n v p c ∧ RB gs n B c u := by
      rcases RB_head hPa with h | h
      · exact absurd h.symm hvu
      · exact h
    have hvn : n ≤ v := hsc.1
    obtain ⟨gv', hgv, _⟩ := hsc.2
    have hgvm : gv' ∈ gs := List.mem_of_getElem? hgv
    have hopv : gv'.op ≠ GateOp.not := by
      intro h
      have := honly (v - n) gv' hgv h
      exact hvN (by omega)
    obtain ⟨⟨c0, hc0⟩, ⟨c1, hc1⟩⟩ := htwo v gv' hv hvn hgv hopv
    have hin : gv'.inputs = [c0, c1] := by
      obtain ⟨_, g0, hg0, hp0, _⟩ := hc0
      obtain ⟨_, g1', hg1', hp1, _⟩ := hc1
      rw [hgv] at hg0 hg1'
      cases hg0; cases hg1'
      exact inputs_two (hlen _ hgvm) hp0 hp1
    have hc0v := RS_lt hc0
    have hc1v := RS_lt hc1
    have hval : ∀ X a z, Gv v X a z = gv'.op.eval [Gv c0 X a z, Gv c1 X a z] := by
      intro X a z
      simp only [Gv]
      rw [V_gate (ov_o a z v hvB) hvn hgv]
      simp [gv, hin, hc0v, hc1v]
    have hopao : gv'.op = GateOp.and ∨ gv'.op = GateOp.or := by
      rcases hops gv' hgvm with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hopv

    have hchild : ∀ q c, RS gs n v q c → (q = 0 ∧ c = c0) ∨ (q = 1 ∧ c = c1) := by
      intro q c hq
      have := RS_p_lt hlen hq
      rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
      · exact Or.inl ⟨rfl, RS_fun hq hc0⟩
      · exact Or.inr ⟨rfl, RS_fun hq hc1⟩
    have hl0 : Rch gs n out c0 := RB.step hv (fun h => h) hc0
    have hl1 : Rch gs n out c1 := RB.step hv (fun h => h) hc1
    have hvo := RB_le hv

    have Pa_cases : ∀ q c, RS gs n v q c → RB gs n B c u → (c = u ∧ v = g1 ∧ q = p1) ∨ Rch gs n c g1 := by
      intro q c hq hcu
      cases hcu with
      | refl =>
        rcases hslots v q ⟨hv, hq⟩ with h | h
        · exact absurd h.1 hvN
        · exact Or.inl ⟨rfl, h.1, h.2⟩
      | @step y q' _ hy hyB hs =>
        have hyl : Rch gs n out y := RB_trans (RB.step hv (fun h => h) hq) (RB_rch hy)
        rcases hslots y q' ⟨hyl, hs⟩ with h | h
        · exact absurd (Or.inr h.1) hyB
        · rw [← h.1]; exact Or.inr (RB_rch hy)
    have noPa2 : ¬ (RB gs n B c0 u ∧ RB gs n B c1 u) := by
      rintro ⟨h0, h1'⟩
      rcases Pa_cases 0 c0 hc0 h0 with ⟨_, hv1, hq0⟩ | r0 <;>
        rcases Pa_cases 1 c1 hc1 h1' with ⟨_, _, hq1⟩ | r1
      · omega
      · have := RB_le r1; omega
      · have := RB_le r0; omega
      · have := sibling (hUabove g1 hg1u) hv hc0 hc1 r0 r1; omega
    have noPz2 : ¬ (RB gs n B c0 N ∧ RB gs n B c1 N) := by
      rintro ⟨h0, h1'⟩
      have := sibling (hUabove N huN) hv hc0 hc1 (RB_rch h0) (RB_rch h1'); omega
    have hPa' : RB gs n B c0 u ∨ RB gs n B c1 u := by
      rcases RB_head hPa with h | ⟨q, c, _, hq, hcu⟩
      · exact absurd h.symm hvu
      · rcases hchild q c hq with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inl hcu
        · exact Or.inr hcu
    have hPz' : RB gs n B c0 N ∨ RB gs n B c1 N := by
      rcases RB_head hPz with h | ⟨q, c, _, hq, hcu⟩
      · exact absurd h.symm hvN
      · rcases hchild q c hq with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inl hcu
        · exact Or.inr hcu

    have inhR : ∀ (c c' : ℕ), c < v → Rch gs n out c → ¬ RB gs n B c' u → ¬ RB gs n B c' N →
        (∀ X a z, Gv v X a z = gv'.op.eval [Gv c X a z, Gv c' X a z]) →
        (∀ X, ¬ ORp (Gv v X)) ∨ (∀ X, ¬ ANDp (Gv v X)) := by
      intro c c' hcv hcl ha hz hvv
      have hconst : ∀ X a z, Gv c' X a z = Gv c' X false false := by
        intro X a z
        have e1 : Gv c' X a z = Gv c' X a false := by
          cases z
          · rfl
          · exact (ignZ c' hz X a).symm
        rw [e1]
        cases a
        · rfl
        · exact (ignA c' ha X false).symm
      rcases ih c hcv hcl with h | h
      · left; intro X hX
        apply h X
        apply (pat_inh _ hopao (Gv c X) (Gv c' X false false)).1
        have : Gv v X = fun a z => gv'.op.eval [Gv c X a z, Gv c' X false false] := by
          funext a z; rw [hvv, hconst]
        rw [← this]; exact hX
      · right; intro X hX
        apply h X
        apply (pat_inh _ hopao (Gv c X) (Gv c' X false false)).2.1
        have : Gv v X = fun a z => gv'.op.eval [Gv c X a z, Gv c' X false false] := by
          funext a z; rw [hvv, hconst]
        rw [← this]; exact hX
    have inhL : ∀ (c c' : ℕ), c < v → Rch gs n out c → ¬ RB gs n B c' u → ¬ RB gs n B c' N →
        (∀ X a z, Gv v X a z = gv'.op.eval [Gv c' X a z, Gv c X a z]) →
        (∀ X, ¬ ORp (Gv v X)) ∨ (∀ X, ¬ ANDp (Gv v X)) := by
      intro c c' hcv hcl ha hz hvv
      have hconst : ∀ X a z, Gv c' X a z = Gv c' X false false := by
        intro X a z
        have e1 : Gv c' X a z = Gv c' X a false := by
          cases z
          · rfl
          · exact (ignZ c' hz X a).symm
        rw [e1]
        cases a
        · rfl
        · exact (ignA c' ha X false).symm
      rcases ih c hcv hcl with h | h
      · left; intro X hX
        apply h X
        apply (pat_inh _ hopao (Gv c X) (Gv c' X false false)).2.2.1
        have : Gv v X = fun a z => gv'.op.eval [Gv c' X false false, Gv c X a z] := by
          funext a z; rw [hvv, hconst]
        rw [← this]; exact hX
      · right; intro X hX
        apply h X
        apply (pat_inh _ hopao (Gv c X) (Gv c' X false false)).2.2.2
        have : Gv v X = fun a z => gv'.op.eval [Gv c' X false false, Gv c X a z] := by
          funext a z; rw [hvv, hconst]
        rw [← this]; exact hX
    have splitS : ∀ (ga gz : ℕ), (∀ X a, Gv ga X a false = Gv ga X a true) →
        (∀ X z, Gv gz X false z = Gv gz X true z) →
        ((∀ X a z, Gv v X a z = gv'.op.eval [Gv ga X a z, Gv gz X a z]) ∨
          (∀ X a z, Gv v X a z = gv'.op.eval [Gv gz X a z, Gv ga X a z])) →
        (∀ X, ¬ ORp (Gv v X)) ∨ (∀ X, ¬ ANDp (Gv v X)) := by
      intro ga gz hga hgz hform
      rcases hopao with hand | hor
      · left; intro X hX
        have ps := pat_split (Gv ga X) (Gv gz X) (hga X) (hgz X)
        rcases hform with hf' | hf'
        · apply ps.1
          have : Gv v X = fun a z => GateOp.and.eval [Gv ga X a z, Gv gz X a z] := by
            funext a z; rw [hf', hand]
          rw [← this]; exact hX
        · apply ps.2.2.1
          have : Gv v X = fun a z => GateOp.and.eval [Gv gz X a z, Gv ga X a z] := by
            funext a z; rw [hf', hand]
          rw [← this]; exact hX
      · right; intro X hX
        have ps := pat_split (Gv ga X) (Gv gz X) (hga X) (hgz X)
        rcases hform with hf' | hf'
        · apply ps.2.1
          have : Gv v X = fun a z => GateOp.or.eval [Gv ga X a z, Gv gz X a z] := by
            funext a z; rw [hf', hor]
          rw [← this]; exact hX
        · apply ps.2.2.2
          have : Gv v X = fun a z => GateOp.or.eval [Gv gz X a z, Gv ga X a z] := by
            funext a z; rw [hf', hor]
          rw [← this]; exact hX
    by_cases ha0 : RB gs n B c0 u
    · have ha1 : ¬ RB gs n B c1 u := fun h => noPa2 ⟨ha0, h⟩
      by_cases hz0 : RB gs n B c0 N
      · have hz1 : ¬ RB gs n B c1 N := fun h => noPz2 ⟨hz0, h⟩
        exact inhR c0 c1 hc0v hl0 ha1 hz1 hval
      · have hz1 : RB gs n B c1 N := hPz'.resolve_left hz0
        exact splitS c0 c1 (fun X a => ignZ c0 hz0 X a) (fun X z => ignA c1 ha1 X z) (Or.inl hval)
    · have ha1 : RB gs n B c1 u := hPa'.resolve_left ha0
      by_cases hz1 : RB gs n B c1 N
      · have hz0 : ¬ RB gs n B c0 N := fun h => noPz2 ⟨h, hz1⟩
        exact inhL c1 c0 hc1v hl1 ha0 hz0 hval
      · exact splitS c1 c0 (fun X a => ignZ c1 hz1 X a) (fun X z => ignA c0 ha0 X z) (Or.inr hval)

  let U : (ℕ → Bool) → Bool := fun X => V gs n X (fun _ => none) u
  let G : (ℕ → Bool) → Bool → Bool → Bool := fun X a z => Gv out X a z
  have L1 : ∀ X c, V gs n X (frc (fun _ => none) N c) out = G X (U X) c := by
    intro X c
    have e1 := V_frc_self gs n X (frc (fun _ => none) N c) u out
    rw [V_frc_above gs n X N c u huN] at e1
    exact e1.symm
  have L1' : ∀ x, f x = G (ext x) (U (ext x)) (!U (ext x)) := by
    intro x
    rw [← hf, ← V_frc_self gs n (ext x) (fun _ => none) N, V_not hg hop hw rfl]
    exact L1 _ _
  have hcl : ∀ y, RB gs n B out y → y < n → ¬ B y → ¬ Rch gs n u y := by
    intro y hy _ hyB hyu
    have hyu' : y ≠ u := fun h => hyB (Or.inl h)
    refine not_reach_of_closed B (fun y => Rch gs n u y ∧ y ≠ u) ?_ ?_ y hy ⟨hyu, hyu'⟩
    · rintro ⟨h, _⟩; have := RB_le h; omega
    · rintro y' p j hy'l hy'B hs ⟨hju, hjne⟩
      cases hju with
      | refl => exact absurd rfl hjne
      | @step y'' p'' _ hy'' _ hs'' =>
        have hjl : Rch gs n out j := RB.step hy'l (fun h => h) hs
        have hjo : j ≠ out := by have := RS_lt hs; have := RB_le hy'l; omega
        have := hU j hjl hjo hjne y' p y'' p'' ⟨hy'l, hs⟩ ⟨RB_trans hul hy'', hs''⟩
        rw [this.1]
        exact ⟨hy'', fun h => hy'B (Or.inl (this.1.trans h))⟩
  have L2 : ∀ X X' a z, (∀ j, ¬ Rch gs n u j → X j = X' j) → G X a z = G X' a z := by
    intro X X' a z hXX
    apply V_indep gs n X X' _ _ B
    intro y hy
    refine ⟨ov_B a z y, rfl, fun hyo hyn => hXX y (hcl y hy hyn ?_)⟩
    exact fun hb => ov_B a z y hb hyo
  have L3 : ∀ X X', (∀ j, X j ≤ X' j) → U X ≤ U X' := by
    intro X X' hle
    apply V_mono gs n hops X X' _ _ hle (fun _ => Iff.rfl) (fun _ _ _ h => by cases h)
    intro y hy g' hyn hg' hop' _
    have := honly (y - n) g' hg' hop'
    have := RB_le hy
    omega
  have L3' : ∀ X X', (∀ j, Rch gs n u j → X j = X' j) → U X = U X' := by
    intro X X' hXX
    apply V_indep gs n X X' _ _ (fun _ => False)
    intro y hy
    exact ⟨fun h => h.elim, rfl, fun _ _ => hXX y (RB_rch hy)⟩
  have L4 : ∀ X a, G X a false ≤ G X a true := by
    intro X a
    apply V_mono gs n hops X X _ _ (fun _ => le_rfl) (fun y => ov_dom a false a true y)
    · intro y b b' h h'
      by_cases hyu : y = u
      · subst hyu; rw [ov_u] at h h'; cases h; cases h'; exact le_rfl
      · by_cases hyN : y = N
        · subst hyN; rw [ov_N] at h h'; cases h; cases h'; decide
        · rw [ov_o _ _ _ (by simp [B, hyu, hyN])] at h; cases h
    · intro y _ g' hyn hg' hop' hyo
      have := honly (y - n) g' hg' hop'
      exact absurd (ov_N a false) (by rw [show N = y by omega]; rw [hyo]; simp)

  have const_ok : ∀ b, (∀ x : Fin n → Bool, U (ext x) = b) → ∀ x : Fin n → Bool, V gs n (ext x) (frc (fun _ => none) N (!b)) out = f x := by
    intro b hb x
    have : V gs n (ext x) (fun _ => none) N = !b := by rw [V_not hg hop hw rfl]; exact congrArg _ (hb x)
    rw [← this, V_frc_self, hf]

  have ext_lt : ∀ (z : Fin n → Bool) (j : ℕ) (h : j < n), ext z j = z ⟨j, h⟩ := by
    intro z j h; simp [ext, h]
  have ext_ge : ∀ (z : Fin n → Bool) (j : ℕ), ¬ j < n → ext z j = false := by
    intro z j h; simp [ext, h]

  let mix : (Fin n → Bool) → (Fin n → Bool) → Fin n → Bool :=
    fun y x j => if Rch gs n u j.val then y j else x j
  have mix_below : ∀ y x, ∀ j, Rch gs n u j → ext (mix y x) j = ext y j := by
    intro y x j hj
    by_cases h : j < n
    · rw [ext_lt _ _ h, ext_lt _ _ h]; show (if Rch gs n u j then _ else _) = _; rw [if_pos hj]
    · rw [ext_ge _ _ h, ext_ge _ _ h]
  have mix_off : ∀ y x, ∀ j, ¬ Rch gs n u j → ext (mix y x) j = ext x j := by
    intro y x j hj
    by_cases h : j < n
    · rw [ext_lt _ _ h, ext_lt _ _ h]; show (if Rch gs n u j then _ else _) = _; rw [if_neg hj]
    · rw [ext_ge _ _ h, ext_ge _ _ h]
  have ext_le : ∀ y y' : Fin n → Bool, y ≤ y' → ∀ j, ext y j ≤ ext y' j := by
    intro y y' hle j
    by_cases h : j < n
    · rw [ext_lt _ _ h, ext_lt _ _ h]; exact hle _
    · rw [ext_ge _ _ h, ext_ge _ _ h]

  have U_top : ∀ x0 : Fin n → Bool, U (ext (mix (fun _ => true) x0)) = false →
      ∀ y : Fin n → Bool, U (ext y) = false := by
    intro x0 h0 y
    have e1 : U (ext y) = U (ext (mix y x0)) :=
      L3' _ _ (fun j hj => (mix_below y x0 j hj).symm)
    have e2 : U (ext (mix y x0)) ≤ U (ext (mix (fun _ => true) x0)) := by
      apply L3; apply ext_le; intro j
      show (if Rch gs n u j.val then y j else x0 j) ≤ (if Rch gs n u j.val then true else x0 j)
      split_ifs <;> simp
    rw [e1]; rw [h0] at e2; revert e2; cases U (ext (mix y x0)) <;> decide
  have U_bot : ∀ x0 : Fin n → Bool, U (ext (mix (fun _ => false) x0)) = true →
      ∀ y : Fin n → Bool, U (ext y) = true := by
    intro x0 h0 y
    have e1 : U (ext y) = U (ext (mix y x0)) :=
      L3' _ _ (fun j hj => (mix_below y x0 j hj).symm)
    have e2 : U (ext (mix (fun _ => false) x0)) ≤ U (ext (mix y x0)) := by
      apply L3; apply ext_le; intro j
      show (if Rch gs n u j.val then false else x0 j) ≤ (if Rch gs n u j.val then y j else x0 j)
      split_ifs <;> simp
    rw [e1]; rw [h0] at e2; revert e2; cases U (ext (mix y x0)) <;> decide
  obtain ⟨x, hx⟩ := h1 false
  rw [L1, L1'] at hx
  have hUx : U (ext x) = false := by
    by_contra h; simp only [Bool.not_eq_false] at h; rw [h] at hx; exact hx rfl
  rw [hUx] at hx
  obtain ⟨g00, g01⟩ := bool_le_ne (L4 (ext x) false) hx
  set xp := mix (fun _ => true) x with hxpdef
  have hxp : x ≤ xp := by
    intro j; show x j ≤ (if Rch gs n u j.val then true else x j); split_ifs <;> simp
  have hfx : f x = true := by rw [L1', hUx]; exact g01
  have hfxp : f xp = true := by have := hmono hxp; rw [hfx] at this; revert this; cases f xp <;> decide
  have hUxp : U (ext xp) = true := by
    by_contra hne
    simp only [Bool.not_eq_true] at hne
    obtain ⟨x', hx'⟩ := h1 true
    exact hx' (const_ok false (U_top x hne) x')
  have g10 : G (ext x) true false = true := by
    rw [L1', hUxp, Bool.not_true] at hfxp
    rw [L2 (ext x) (ext xp) true false (fun j hj => (mix_off _ x j hj).symm)]
    exact hfxp

  obtain ⟨x', hx'⟩ := h1 true
  rw [L1, L1'] at hx'
  have hUx' : U (ext x') = true := by
    by_contra h; simp only [Bool.not_eq_true] at h; rw [h] at hx'; exact hx' rfl
  rw [hUx'] at hx'
  obtain ⟨g10', g11⟩ := bool_le_ne (L4 (ext x') true) (Ne.symm hx')
  set xm := mix (fun _ => false) x' with hxmdef
  have hxm : xm ≤ x' := by
    intro j; show (if Rch gs n u j.val then false else x' j) ≤ x' j; split_ifs <;> simp
  have hfx' : f x' = false := by rw [L1', hUx']; exact g10'
  have hfxm : f xm = false := by have := hmono hxm; rw [hfx'] at this; revert this; cases f xm <;> decide
  have hUxm : U (ext xm) = false := by
    by_contra hne
    simp only [Bool.not_eq_false] at hne
    obtain ⟨x'', hx''⟩ := h1 false
    exact hx'' (const_ok true (U_bot x' hne) x'')
  have g01' : G (ext x') false true = false := by
    rw [L1', hUxm, Bool.not_false] at hfxm
    rw [L2 (ext x') (ext xm) false true (fun j hj => (mix_off _ x' j hj).symm)]
    exact hfxm
  rcases safe out RB.refl with h | h
  · exact h (ext x) ⟨g00, g01, g10⟩
  · exact h (ext x') ⟨g11, g10', g01'⟩

end W3

namespace W3

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem reader_in {gs : List Gate} {n out w z y p : ℕ} (hwl : Rch gs n out w) (hz : Uniq gs n out z)
    (hwz : Rch gs n w z) (hzw : z ≠ w) (hy : Rch gs n out y) (hs : RS gs n y p z) : Rch gs n w y := by
  cases hwz with
  | refl => exact absurd rfl hzw
  | @step y' p' _ hy' _ hs' =>
    have := hz y p y' p' ⟨hy, hs⟩ ⟨RB_trans hwl hy', hs'⟩
    rw [this.1]; exact hy'

theorem qlemma {gs : List Gate} {n out w u : ℕ} (hlen : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (hwl : Rch gs n out w) (hwo : w ≠ out)
    (hu2 : ¬ Uniq gs n out u) (hUo : ∀ j, Rch gs n out j → j ≠ out → j ≠ u → Uniq gs n out j)
    (hthree : ∀ a b c : ℕ × ℕ, LS gs n out u a.1 a.2 → LS gs n out u b.1 b.2 → LS gs n out u c.1 c.2 →
      a = b ∨ a = c ∨ b = c)
    (htwo : ∀ v g', Rch gs n out v → n ≤ v → gs[v - n]? = some g' → g'.op ≠ GateOp.not →
      (∃ j, RS gs n v 0 j) ∧ (∃ j, RS gs n v 1 j))
    (hgate : ∀ v, Rch gs n w v → n ≤ v → ∃ g', gs[v - n]? = some g' ∧ g'.op ≠ GateOp.not) :
    ∀ v, Rch gs n w v → ¬ Rch gs n u v →
      (∃ i, i < n ∧ Rch gs n v i ∧ ¬ Rch gs n u i) ∨ (∀ y p, LS gs n out u y p → y = v) := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro hwv huv
  by_cases hvn : v < n
  · exact Or.inl ⟨v, hvn, RB.refl, huv⟩
  have hvl : Rch gs n out v := RB_trans hwl hwv
  have hvw := RB_le hwv
  have hwout := RB_le hwl
  obtain ⟨g', hg', hop'⟩ := hgate v hwv (by omega)
  obtain ⟨⟨c0, hc0⟩, ⟨c1, hc1⟩⟩ := htwo v g' hvl (by omega) hg' hop'
  have hc0v := RS_lt hc0
  have hc1v := RS_lt hc1

  have hch : ∀ q c, RS gs n v q c → c = u ∨ ¬ Rch gs n u c := by
    intro q c hq
    by_cases hcu : c = u
    · exact Or.inl hcu
    · right
      intro hrc
      cases hrc with
      | refl => exact hcu rfl
      | @step y' p' _ hy' _ hs' =>
        have hcl : Rch gs n out c := RB.step hvl (fun h => h) hq
        have hco : c ≠ out := by have := RS_lt hq; omega
        have hul : Rch gs n out u := by
          by_contra hn

          obtain ⟨y, p, hy, hs⟩ : ∃ y p, LS gs n out u y p := by
            by_contra hne
            push Not at hne
            exact hu2 (fun a b c d h1 _ => absurd h1 (hne a b))
          exact hn (RB.step hy (fun h => h) hs)
        have := hUo c hcl hco hcu v q y' p' ⟨hvl, hq⟩ ⟨RB_trans hul hy', hs'⟩
        rw [this.1] at huv
        exact huv hy'
  have hwc0 : Rch gs n w c0 := RB_trans hwv (rch_one hc0)
  have hwc1 : Rch gs n w c1 := RB_trans hwv (rch_one hc1)
  have liftL : ∀ q c, RS gs n v q c → (∃ i, i < n ∧ Rch gs n c i ∧ ¬ Rch gs n u i) →
      (∃ i, i < n ∧ Rch gs n v i ∧ ¬ Rch gs n u i) := by
    rintro q c hq ⟨i, hi, hci, hui⟩
    exact ⟨i, hi, RB_trans (rch_one hq) hci, hui⟩
  rcases hch 0 c0 hc0 with h0 | h0 <;> rcases hch 1 c1 hc1 with h1 | h1
  · right
    intro y p hyp
    subst h0
    rcases hthree (v, 0) (v, 1) (y, p) ⟨hvl, hc0⟩ ⟨hvl, by rw [← h1]; exact hc1⟩ hyp with h | h | h
    · simp at h
    · simp only [Prod.mk.injEq] at h; exact h.1.symm
    · simp only [Prod.mk.injEq] at h; exact h.1.symm
  · rcases ih c1 hc1v hwc1 h1 with h | h
    · exact Or.inl (liftL 1 c1 hc1 h)
    · have := h v 0 ⟨hvl, by rw [← h0]; exact hc0⟩; omega
  · rcases ih c0 hc0v hwc0 h0 with h | h
    · exact Or.inl (liftL 0 c0 hc0 h)
    · have := h v 1 ⟨hvl, by rw [← h1]; exact hc1⟩; omega
  · rcases ih c0 hc0v hwc0 h0 with h | h
    · exact Or.inl (liftL 0 c0 hc0 h)
    rcases ih c1 hc1v hwc1 h1 with h' | h'
    · exact Or.inl (liftL 1 c1 hc1 h')
    obtain ⟨y, p, hy⟩ : ∃ y p, LS gs n out u y p := by
      by_contra hne
      push Not at hne
      exact hu2 (fun a b c d h1 _ => absurd h1 (hne a b))
    have e : c0 = c1 := (h y p hy).symm.trans (h' y p hy)
    subst e
    have hc0u : c0 ≠ u := by rintro rfl; exact h0 RB.refl
    have hcl : Rch gs n out c0 := RB.step hvl (fun h => h) hc0
    have := hUo c0 hcl (by omega) hc0u v 0 v 1 ⟨hvl, hc0⟩ ⟨hvl, hc1⟩
    omega

theorem no_red {gs : List Gate} {n out : ℕ}
    (hops : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (hlen : ∀ g ∈ gs, g.inputs.length ≤ 2) (hs : gs.length ≤ n + 1)
    (f : (Fin n → Bool) → Bool) (hf : ∀ x, V gs n (ext x) (fun _ => none) out = f x)
    (hmono : Monotone f) (hess : ∀ i : Fin n, ∃ x, f x ≠ f (Function.update x i (!x i)))
    (hnot : ∃ (k : ℕ) (g : Gate), gs[k]? = some g ∧ g.op = GateOp.not)
    (h0 : ∀ k (g : Gate), gs[k]? = some g → g.op = GateOp.not → ∃ w, RS gs n (n + k) 0 w)
    (h1 : ∀ k (g : Gate), gs[k]? = some g → g.op = GateOp.not → ∀ c,
      ∃ x, V gs n (ext x) (frc (fun _ => none) (n + k) c) out ≠ f x)
    (h2 : ∀ k (g : Gate) w, gs[k]? = some g → g.op = GateOp.not → RS gs n (n + k) 0 w →
      ∀ g', n ≤ w → gs[w - n]? = some g' → g'.op ≠ GateOp.not) : False := by
  classical

  have hNl : ∀ k (g : Gate), gs[k]? = some g → g.op = GateOp.not → Rch gs n out (n + k) := by
    intro k g hg hop
    by_contra hn
    obtain ⟨x, hx⟩ := h1 k g hg hop false
    apply hx
    rw [← hf]
    apply V_indep gs n _ _ _ _ (fun _ => False)
    intro y hy
    have hyk : y ≠ n + k := by rintro rfl; exact hn hy
    exact ⟨fun h => h.elim, frc_none_ne hyk, fun _ _ => rfl⟩

  have hin : ∀ i < n, Rch gs n out i := by
    intro i hi
    by_contra hn
    obtain ⟨x, hx⟩ := hess ⟨i, hi⟩
    apply hx
    rw [← hf, ← hf]
    apply V_indep gs n _ _ _ _ (fun _ => False)
    intro y hy
    have hyi : y ≠ i := by rintro rfl; exact hn hy
    refine ⟨fun h => h.elim, rfl, fun _ _ => ?_⟩
    rw [ext_update]
    simp [Function.update_apply, hyi]
  obtain ⟨k0, g0, hg0, hop0⟩ := hnot
  have hout : out < n + gs.length := by
    have h := hNl k0 g0 hg0 hop0
    have hk0 := lt_of_getElem_some hg0
    by_contra hc
    rcases RB_head h with h' | ⟨p, c, _, hs', _⟩
    · omega
    · have := RS_k_lt hs'
      have := hs'.1
      omega

  let P : ℕ → Prop := fun k => ∃ g, gs[k]? = some g ∧ g.op = GateOp.not
  have hk0len : k0 ≤ gs.length := le_of_lt (lt_of_getElem_some hg0)
  set kt := Nat.findGreatest P gs.length with hktdef
  have hkt : P kt := Nat.findGreatest_spec hk0len ⟨g0, hg0, hop0⟩
  have htop : ∀ k' (g' : Gate), gs[k']? = some g' → g'.op = GateOp.not → k' ≤ kt := by
    intro k' g' hg' hop'
    exact Nat.le_findGreatest (le_of_lt (lt_of_getElem_some hg')) ⟨g', hg', hop'⟩
  obtain ⟨gt, hgt, hopt⟩ := hkt
  obtain ⟨w, hw⟩ := h0 kt gt hgt hopt
  have hwN : w < n + kt := RS_lt hw
  have hwnot := h2 kt gt w hgt hopt hw
  have hNtl := hNl kt gt hgt hopt
  have hwl : Rch gs n out w := RB.step hNtl (fun h => h) hw
  have hNo : n + kt ≤ out := RB_le hNtl
  have hwo : w ≠ out := by omega
  obtain ⟨X, Y, hc, hX0, hthree, hpair, hnonu, htwo, hone⟩ :=
    count_struct (out := out) hlen hs hin hNl hout
  have hktNT : kt ∈ NT gs := by
    simp only [NT, Finset.mem_filter, Finset.mem_range]
    exact ⟨lt_of_getElem_some hgt, gt, hgt, hopt⟩
  have ht1 : 1 ≤ (NT gs).card := Finset.card_pos.2 ⟨_, hktNT⟩

  have hgate_ex : ∀ v, Rch gs n out v → n ≤ v → ∃ g', gs[v - n]? = some g' := by
    intro v hv hvn
    have := RB_le hv
    exact ⟨gs[v - n], List.getElem?_eq_getElem (by omega)⟩
  have hrd : ∀ v, Rch gs n out v → n ≤ v → ∃ p j, RS gs n v p j := by
    intro v hv hvn
    obtain ⟨g', hg'⟩ := hgate_ex v hv hvn
    by_cases hop' : g'.op = GateOp.not
    · obtain ⟨j, hj⟩ := h0 (v - n) g' hg' hop'
      rw [show n + (v - n) = v by omega] at hj
      exact ⟨0, j, hj⟩
    · exact hone v g' hv hvn hg' hop' (by omega)
  have hreach := reaches_input hrd

  have cut : ∀ A : ℕ → Prop, ¬ A out →
      (∀ y p j, Rch gs n out y → y ≠ n + kt → RS gs n y p j → A j → A y) →
      ∀ i, A i → ¬ RB gs n (fun y => y = n + kt) out i := by
    intro A hA hcl i hi hr
    exact not_reach_of_closed (fun y => y = n + kt) A hA (fun y p j hy hyB hs hj => hcl y p j hy hyB hs hj)
      i hr hi

  have cutW : Uniq gs n out w →
      (∀ z y p, Rch gs n w z → z ≠ w → Rch gs n out y → RS gs n y p z → Rch gs n w y) →
      ∀ i, Rch gs n w i → ¬ RB gs n (fun y => y = n + kt) out i := by
    intro hwu hcl
    apply cut (fun j => Rch gs n w j)
    · intro h; have := RB_le h; omega
    · intro y p j hy hyN hs hj
      by_cases hjw : j = w
      · subst hjw
        exact absurd (hwu y p (n + kt) 0 ⟨hy, hs⟩ ⟨hNtl, hw⟩).1 hyN
      · exact hcl j y p hj hjw hy hs
  have hpar := fun i hi hcut hfree => parity hops f hf hmono ⟨i, hi⟩ (hess ⟨i, hi⟩) kt gt hgt hopt htop w hw
    hcut hfree

  have below_ne_out : ∀ z, Rch gs n w z → z ≠ out := by
    intro z hz; have := RB_le hz; omega
  by_cases hA : ∃ k1 g1, gs[k1]? = some g1 ∧ g1.op = GateOp.not ∧ k1 ≠ kt
  ·
    obtain ⟨k1, g1, hg1, hop1, hk1⟩ := hA
    have hk1NT : k1 ∈ NT gs := by
      simp only [NT, Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_of_getElem_some hg1, g1, hg1, hop1⟩
    have ht2 : 2 ≤ (NT gs).card := by
      have : ({kt, k1} : Finset ℕ) ⊆ NT gs := by
        intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact hktNT
        · exact hk1NT
      have := Finset.card_le_card this
      rw [Finset.card_pair (Ne.symm hk1)] at this
      exact this
    have hX : X = 0 := by omega
    have hY : Y = 0 := by omega
    have hU : ∀ j, Rch gs n out j → j ≠ out → Uniq gs n out j := fun j hj hjo => hX0 j hj hjo hX
    have hnots : ∀ k' (g' : Gate), gs[k']? = some g' → g'.op = GateOp.not → k' = kt ∨ k' = k1 := by
      intro k' g' hg' hop'
      by_contra hne
      push Not at hne
      have hk'NT : k' ∈ NT gs := by
        simp only [NT, Finset.mem_filter, Finset.mem_range]
        exact ⟨lt_of_getElem_some hg', g', hg', hop'⟩
      have : ({kt, k1, k'} : Finset ℕ) ⊆ NT gs := by
        intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact hktNT
        · exact hk1NT
        · exact hk'NT
      have h3 := Finset.card_le_card this
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm hk1, Ne.symm hne.1]),
        Finset.card_pair (Ne.symm hne.2)] at h3
      omega
    have hcl : ∀ z y p, Rch gs n w z → z ≠ w → Rch gs n out y → RS gs n y p z → Rch gs n w y :=
      fun z y p hz hzw hy hs => reader_in hwl (hU z (RB_trans hwl hz) (below_ne_out z hz)) hz hzw hy hs
    have hcutW := cutW (hU w hwl hwo) hcl
    by_cases hr : Rch gs n w (n + k1)
    · have hwne : w ≠ n + k1 := by
        intro h
        exact hwnot g1 (by omega) (by rw [h, show n + k1 - n = k1 by omega]; exact hg1) hop1
      obtain ⟨p, c, _, hpc, hcr⟩ : ∃ p c, ¬ False ∧ RS gs n w p c ∧ Rch gs n c (n + k1) := by
        rcases RB_head hr with h | h
        · exact absurd h.symm hwne
        · exact h
      have hwn : n ≤ w := hpc.1
      obtain ⟨gw, hgw⟩ := hgate_ex w hwl hwn
      have hopw : gw.op ≠ GateOp.not := hwnot gw hwn hgw
      obtain ⟨⟨c0, hc0⟩, ⟨c1, hc1⟩⟩ := htwo w gw hwl hwn hgw hopw hY
      obtain ⟨p', c', hpc', hpp'⟩ : ∃ p' c', RS gs n w p' c' ∧ p' ≠ p := by
        have := RS_p_lt hlen hpc
        rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
        · exact ⟨1, c1, hc1, by omega⟩
        · exact ⟨0, c0, hc0, by omega⟩
      obtain ⟨i, hi, hci⟩ := hreach c' (RB.step hwl (fun h => h) hpc')
      apply hpar i hi (hcutW i (RB_trans (rch_one hpc') hci))
      intro y g' hwy hyn hg' hop' hyi
      rcases hnots (y - n) g' hg' hop' with h | h
      · have := RB_le hwy; omega
      · rw [show y = n + k1 by omega] at hyi
        exact hpp' (sibling (j := i) (fun z hz hzl hzo => hU z hzl hzo) hwl hpc' hpc hci
          (RB_trans hcr hyi))
    · obtain ⟨i, hi, hwi⟩ := hreach w hwl
      apply hpar i hi (hcutW i hwi)
      intro y g' hwy hyn hg' hop' _
      rcases hnots (y - n) g' hg' hop' with h | h
      · have := RB_le hwy; omega
      · exact hr (by rw [show n + k1 = y by omega]; exact hwy)
  ·
    push Not at hA
    have honly : ∀ k' (g' : Gate), gs[k']? = some g' → g'.op = GateOp.not → k' = kt :=
      fun k' g' hg' hop' => by_contra fun h => h (hA k' g' hg' hop')
    have hfree : ∀ i, ∀ y (g' : Gate), Rch gs n w y → n ≤ y → gs[y - n]? = some g' → g'.op = GateOp.not →
        ¬ Rch gs n y i := by
      intro i y g' hwy hyn hg' hop' _
      have := honly (y - n) g' hg' hop'
      have := RB_le hwy
      omega
    by_cases hwu : Uniq gs n out w
    · by_cases hbelow : ∃ u, Rch gs n w u ∧ u ≠ w ∧ ¬ Uniq gs n out u
      · obtain ⟨u, hwu', huw, hu2⟩ := hbelow
        have hul : Rch gs n out u := RB_trans hwl hwu'
        have hX1 : 1 ≤ X := hnonu u hul (below_ne_out u hwu') hu2
        have hY : Y = 0 := by omega
        have hUo : ∀ j, Rch gs n out j → j ≠ out → j ≠ u → Uniq gs n out j := by
          intro j hj hjo hju
          rcases hpair j u hj hjo hul (below_ne_out u hwu') hju (by omega) with h | h
          · exact h
          · exact absurd h hu2
        have hth := hthree u hul (below_ne_out u hwu') (by omega)
        have hgate : ∀ v, Rch gs n w v → n ≤ v → ∃ g', gs[v - n]? = some g' ∧ g'.op ≠ GateOp.not := by
          intro v hwv hvn
          obtain ⟨g', hg'⟩ := hgate_ex v (RB_trans hwl hwv) hvn
          refine ⟨g', hg', fun hop' => ?_⟩
          have := honly (v - n) g' hg' hop'
          have := RB_le hwv
          omega
        have huw' : ¬ Rch gs n u w := by
          intro h; have := RB_le h; have := RB_le hwu'; omega
        rcases qlemma hlen hwl hwo hu2 hUo hth (fun v g' hv hvn hg' hop' => htwo v g' hv hvn hg' hop' hY)
          hgate w RB.refl huw' with ⟨i, hi, hwi, hui⟩ | hall
        ·
          apply hpar i hi _ (hfree i)
          apply cut (fun j => Rch gs n w j ∧ ¬ Rch gs n u j)
          · rintro ⟨h, _⟩; have := RB_le h; omega
          · rintro y p j hy hyN hs ⟨hj, hju⟩
            by_cases hjw : j = w
            · subst hjw
              exact absurd (hwu y p (n + kt) 0 ⟨hy, hs⟩ ⟨hNtl, hw⟩).1 hyN
            · have hjne : j ≠ u := by rintro rfl; exact hju RB.refl
              have hjl : Rch gs n out j := RB.step hy (fun h => h) hs
              refine ⟨reader_in hwl (hUo j hjl (below_ne_out j hj) hjne) hj hjw hy hs, fun h => ?_⟩
              exact hju (RB.step h (fun h => h) hs)
          · exact ⟨hwi, hui⟩
        ·
          obtain ⟨i, hi, hui⟩ := hreach u hul
          apply hpar i hi _ (hfree i)
          apply cutW hwu _ i (RB_trans hwu' hui)
          intro z y p hz hzw hy hs
          by_cases hzu : z = u
          · subst hzu; rw [hall y p ⟨hy, hs⟩]; exact RB.refl
          · exact reader_in hwl (hUo z (RB_trans hwl hz) (below_ne_out z hz) hzu) hz hzw hy hs
      · push Not at hbelow
        obtain ⟨i, hi, hwi⟩ := hreach w hwl
        apply hpar i hi _ (hfree i)
        apply cutW hwu _ i hwi
        intro z y p hz hzw hy hs
        exact reader_in hwl (hbelow z hz hzw) hz hzw hy hs
    ·
      have hX1 : 1 ≤ X := hnonu w hwl hwo hwu
      have hY : Y = 0 := by omega
      have hUo : ∀ j, Rch gs n out j → j ≠ out → j ≠ w → Uniq gs n out j := by
        intro j hj hjo hjw
        rcases hpair j w hj hjo hwl hwo hjw (by omega) with h | h
        · exact h
        · exact absurd h hwu
      have hth := hthree w hwl hwo (by omega)
      obtain ⟨g1, p1, hg1, hne1⟩ : ∃ g1 p1, LS gs n out w g1 p1 ∧ ¬ (g1 = n + kt ∧ p1 = 0) := by
        by_contra hne
        push Not at hne
        apply hwu
        intro a b c d h1' h2'
        have e1 := hne a b h1'
        have e2 := hne c d h2'
        exact ⟨e1.1.trans e2.1.symm, e1.2.trans e2.2.symm⟩
      have hslots : ∀ v p, LS gs n out w v p → (v = n + kt ∧ p = 0) ∨ (v = g1 ∧ p = p1) := by
        intro v p hvp
        rcases hth (n + kt, 0) (g1, p1) (v, p) ⟨hNtl, hw⟩ hg1 hvp with h | h | h
        · simp only [Prod.mk.injEq] at h; exact absurd ⟨h.1.symm, h.2.symm⟩ hne1
        · simp only [Prod.mk.injEq] at h; exact Or.inl ⟨h.1.symm, h.2.symm⟩
        · simp only [Prod.mk.injEq] at h; exact Or.inr ⟨h.1.symm, h.2.symm⟩
      exact lca hops hlen f hf hmono kt gt hgt hopt honly w hw hNtl hUo g1 p1 hslots hg1
        (fun v g' hv hvn hg' hop' => htwo v g' hv hvn hg' hop' hY) (h1 kt gt hgt hopt)

def isNotOp : GateOp → Bool
  | .not => true
  | _ => false

theorem isNotOp_iff (op : GateOp) : isNotOp op = true ↔ op = GateOp.not := by
  cases op <;> simp [isNotOp]

def nn (gs : List Gate) : ℕ := gs.countP (fun g => isNotOp g.op)

theorem nn_set : ∀ (gs : List Gate) (k : ℕ) (g g' : Gate), gs[k]? = some g → isNotOp g.op = true →
    isNotOp g'.op = false → nn (gs.set k g') + 1 = nn gs
  | [], _, _, _, h, _, _ => by simp at h
  | a :: gs, 0, g, g', h, hg, hg' => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [nn, List.countP_cons, hg, hg']
  | a :: gs, k + 1, g, g', h, hg, hg' => by
    simp only [List.getElem?_cons_succ] at h
    have := nn_set gs k g g' h hg hg'
    simp only [nn, List.set_cons_succ, List.countP_cons] at this ⊢
    omega

theorem hops_of_fan {C : Circuit} (hC : FanInTwo C) :
    ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by
  intro g hg
  have := (hC g hg).1
  simpa using this

theorem hlen_of_fan {C : Circuit} (hC : FanInTwo C) : ∀ g ∈ C.gates, g.inputs.length ≤ 2 :=
  fun g hg => (hC g hg).2

theorem replace {n : ℕ} (f : (Fin n → Bool) → Bool) (hmono : Monotone f)
    (hess : ∀ i : Fin n, ∃ x, f x ≠ f (Function.update x i (!x i)))
    (C : Circuit) (hC : FanInTwo C) (hsz : C.size ≤ n + 1) (hev : ∀ x, C.eval (List.ofFn x) = f x)
    (hnot : ∃ (k : ℕ) (g : Gate), C.gates[k]? = some g ∧ g.op = GateOp.not) :
    ∃ (k : ℕ) (g g' : Gate), C.gates[k]? = some g ∧ g.op = GateOp.not ∧ (g'.op = GateOp.and ∨ g'.op = GateOp.or) ∧
      g'.inputs.length ≤ 1 ∧ ∀ x, (setGate C k g').eval (List.ofFn x) = f x := by
  classical
  have hf : ∀ x, V C.gates n (ext x) (fun _ => none) C.output = f x := fun x => by
    rw [← eval_eq_V]; exact hev x
  by_contra H
  push Not at H

  have evset : ∀ k g', ∀ x, (setGate C k g').eval (List.ofFn x) =
      V (C.gates.set k g') n (ext x) (fun _ => none) C.output := fun k g' x => by
    rw [eval_eq_V]; rfl
  apply no_red (hops_of_fan hC) (hlen_of_fan hC) hsz f hf hmono hess hnot
  ·
    intro k g hg hop
    by_contra hno
    push Not at hno
    obtain ⟨x, hx⟩ := H k g ⟨GateOp.and, []⟩ hg hop (Or.inl rfl) (by simp)
    apply hx
    rw [evset, V_set_same C.gates n k g _ hg, hf]
    intro X
    simp only [gv, hop, GateOp.eval]
    cases hi : g.inputs with
    | nil => simp
    | cons a rest =>
      simp only [List.map_cons, List.headD_cons]
      split_ifs with ha
      · exact absurd ⟨by omega, g, by simpa using hg, by simp [hi], ha, Or.inl rfl⟩ (hno a)
      · simp
  ·
    intro k g hg hop c
    by_contra hall
    push Not at hall
    have hk := lt_of_getElem_some hg
    obtain ⟨x, hx⟩ := H k g (constGate c) hg hop (by cases c <;> simp [constGate])
      (by cases c <;> simp [constGate])
    apply hx
    rw [evset, V_set_const C.gates n _ k c hk]
    exact hall x
  ·
    intro k g w hg hop hw g' hwn hg' hop2
    obtain ⟨j, hj⟩ : ∃ j, RS C.gates n (n + (w - n)) 0 j := by
      by_contra hno
      push Not at hno

      obtain ⟨x, hx⟩ := H k g (constGate false) hg hop (Or.inr rfl) (by simp [constGate])
      apply hx
      rw [evset, V_set_const C.gates n _ k false (lt_of_getElem_some hg), ← hf]
      have hnat : V C.gates n (ext x) (fun _ => none) (n + k) = false := by
        rw [V_not hg hop hw rfl, show w = n + (w - n) by omega]
        rw [V_gate (g := g') rfl (by omega) (by simpa using hg')]
        simp only [gv, hop2, GateOp.eval]
        cases hi : g'.inputs with
        | nil => simp
        | cons a rest =>
          simp only [List.map_cons, List.headD_cons]
          split_ifs with ha
          · exact absurd ⟨by omega, g', by simpa using hg', by simp [hi], ha, Or.inl rfl⟩ (hno a)
          · simp
      rw [← hnat, V_frc_self]
    have hjw : j < w := by have := RS_lt hj; omega
    have hwk : w < n + k := RS_lt hw
    obtain ⟨x, hx⟩ := H k g ⟨GateOp.and, [j]⟩ hg hop (Or.inl rfl) (by simp)
    apply hx
    rw [evset, V_set_same C.gates n k g _ hg, hf]
    intro X
    have e1 : gv g (n + k) (V C.gates n X (fun _ => none)) = V C.gates n X (fun _ => none) (n + k) := by
      rw [V_gate (g := g) rfl (by omega) (by simpa using hg)]
    rw [e1, V_not hg hop hw rfl]
    have e2 : V C.gates n X (fun _ => none) w = !(V C.gates n X (fun _ => none) j) := by
      have := V_not (x := X) (ov := fun _ => none) hg' hop2 hj rfl
      rw [show n + (w - n) = w by omega] at this
      exact this
    rw [e2, Bool.not_not]
    simp [gv, GateOp.eval, show j < n + k by omega]

theorem w3_induct {n : ℕ} (f : (Fin n → Bool) → Bool) (hmono : Monotone f)
    (hess : ∀ i : Fin n, ∃ x, f x ≠ f (Function.update x i (!x i))) :
    ∀ m, ∀ C : Circuit, nn C.gates = m → FanInTwo C → C.size ≤ n + 1 →
      (∀ x, C.eval (List.ofFn x) = f x) →
      ∃ C' : Circuit, Monotone2 C' ∧ C'.size = C.size ∧ ∀ x, C'.eval (List.ofFn x) = f x := by
  intro m
  induction m with
  | zero =>
    intro C hm hC _ hev
    refine ⟨C, ?_, rfl, hev⟩
    intro g hg
    refine ⟨?_, (hC g hg).2⟩
    have h0 : isNotOp g.op = false := by
      have := List.countP_eq_zero.1 hm g hg
      simpa using this
    rcases hops_of_fan hC g hg with h | h | h
    · simp [h]
    · simp [h]
    · rw [h] at h0; simp [isNotOp] at h0
  | succ m ih =>
    intro C hm hC hsz hev
    have hnot : ∃ (k : ℕ) (g : Gate), C.gates[k]? = some g ∧ g.op = GateOp.not := by
      obtain ⟨g, hg, hp⟩ := List.countP_pos_iff.1 (show 0 < nn C.gates by omega)
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hg
      exact ⟨k, g, hk, (isNotOp_iff _).1 hp⟩
    obtain ⟨k, g, g', hg, hop, hop', hlen', hev'⟩ := replace f hmono hess C hC hsz hev hnot
    have hnn := nn_set C.gates k g g' hg ((isNotOp_iff _).2 hop)
      (by rcases hop' with h | h <;> simp [h, isNotOp])
    have hC' : FanInTwo (setGate C k g') := by
      intro g2 hg2
      simp only [setGate] at hg2
      rcases List.mem_or_eq_of_mem_set hg2 with h | h
      · exact hC g2 h
      · subst h
        refine ⟨?_, by omega⟩
        rcases hop' with h | h <;> simp [h]
    obtain ⟨C'', h1, h2, h3⟩ := ih (setGate C k g') (by simp only [setGate]; omega) hC'
      (by rw [setGate_size]; exact hsz) hev'
    exact ⟨C'', h1, by rw [h2, setGate_size], h3⟩

theorem w3_general (n : ℕ) (f : (Fin n → Bool) → Bool) (hmono : Monotone f)
    (hess : ∀ i : Fin n, ∃ x, f x ≠ f (Function.update x i (!x i)))
    (C : Circuit) (hC : FanInTwo C) (hev : ∀ x, C.eval (List.ofFn x) = f x) (hsz : C.size ≤ n + 1) :
    ∃ C' : Circuit, Monotone2 C' ∧ C'.size ≤ C.size ∧ ∀ x, C'.eval (List.ofFn x) = f x := by
  obtain ⟨C', h1, h2, h3⟩ := w3_induct f hmono hess _ C rfl hC hsz hev
  exact ⟨C', h1, le_of_eq h2, h3⟩

theorem w3_has (n : ℕ) (f : (Fin n → Bool) → Bool) (hmono : Monotone f)
    (hess : ∀ i : Fin n, ∃ x, f x ≠ f (Function.update x i (!x i)))
    (s : ℕ) (hs : HasCircuitSize n f s) (hsn : s ≤ n + 1) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x, C.eval (List.ofFn x) = f x := by
  obtain ⟨C, hC, hCs, hev⟩ := hs
  obtain ⟨C', h1, h2, h3⟩ := w3_general n f hmono hess C hC hev (by omega)
  exact ⟨C', h1, by omega, h3⟩

theorem mono_of_monotone2 {n : ℕ} (f : (Fin n → Bool) → Bool) (D : Circuit) (hD : Monotone2 D)
    (hev : ∀ x, D.eval (List.ofFn x) = f x) : Monotone f := by
  intro x x' hle
  rw [← hev, ← hev, eval_eq_V, eval_eq_V]
  have hops : ∀ g ∈ D.gates, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by
    intro g hg
    have := (hD g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  apply V_mono D.gates n hops _ _ _ _ _ (fun _ => Iff.rfl) (fun _ _ _ h => by cases h)
  · intro y _ g hyn hg hop _
    have := (hD g (List.mem_of_getElem? hg)).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with h | h <;> rw [h] at hop <;> cases hop
  · intro j
    by_cases h : j < n
    · simp only [ext, h, dite_true]; exact hle _
    · simp [ext, h]

def Row (m : ℕ) (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ s : ℕ, HasCircuitSize m f s → ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧
    ∀ x : Fin m → Bool, C.eval (List.ofFn x) = f x

theorem w3_row (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hess : ∀ i : Fin n, ∃ x, f x ≠ f (Function.update x i (!x i)))
    (D : Circuit) (hD : Monotone2 D) (hDs : D.size ≤ n + 2) (hev : ∀ x, D.eval (List.ofFn x) = f x) :
    Row n f := by
  intro s hs
  by_cases hsn : s ≤ n + 1
  · exact w3_has n f (mono_of_monotone2 f D hD hev) hess s hs hsn
  · exact ⟨D, hD, by omega, hev⟩

end W3

namespace W4

open Classical

variable {n : ℕ}

def Conn (Z : (Fin n → Bool) → Prop) : Prop :=
  ∀ c : (Fin n → Bool) → Bool, (∀ p q, Z p → Z q → p ≤ q → c p = c q) → ∀ a b, Z a → Z b → c a = c b

def DepOn (P : (Fin n → Bool) → Prop) (I : Fin n → Prop) : Prop :=
  ∀ x y, (∀ i, I i → x i = y i) → (P x ↔ P y)

noncomputable def mix (I : Fin n → Prop) (a b : Fin n → Bool) : Fin n → Bool := fun i => if I i then a i else b i

theorem mix_le {I : Fin n → Prop} {a a' b b' : Fin n → Bool} (ha : a ≤ a') (hb : b ≤ b') : mix I a b ≤ mix I a' b' := by
  intro i; simp only [mix]; split_ifs
  · exact ha i
  · exact hb i

theorem mix_self (I : Fin n → Prop) (a : Fin n → Bool) : mix I a a = a := by
  funext i; simp [mix]

theorem mix_on {I : Fin n → Prop} (a b : Fin n → Bool) : ∀ i, I i → mix I a b i = a i := by
  intro i hi; simp [mix, hi]

theorem mix_off {I : Fin n → Prop} (a b : Fin n → Bool) : ∀ i, ¬ I i → mix I a b i = b i := by
  intro i hi; simp [mix, hi]

theorem conn_empty {Z : (Fin n → Bool) → Prop} (h : ∀ x, ¬ Z x) : Conn Z :=
  fun _ _ a _ ha _ => absurd ha (h a)

theorem conn_congr {Z Z' : (Fin n → Bool) → Prop} (h : ∀ x, Z x ↔ Z' x) (hc : Conn Z) : Conn Z' := by
  intro c hc' a b ha hb
  exact hc c (fun p q hp hq hpq => hc' p q ((h p).1 hp) ((h q).1 hq) hpq) a b ((h a).2 ha) ((h b).2 hb)

theorem conn_up {Z : (Fin n → Bool) → Prop} (h : ∀ x y, x ≤ y → Z x → Z y) : Conn Z := by
  intro c hc a b ha hb
  have ht : ∀ x : Fin n → Bool, x ≤ (fun _ => true) := fun x i => Bool.le_true (x i)
  exact (hc a _ ha (h a _ (ht a) ha) (ht a)).trans (hc b _ hb (h b _ (ht b) hb) (ht b)).symm

theorem conn_down {Z : (Fin n → Bool) → Prop} (h : ∀ x y, x ≤ y → Z y → Z x) : Conn Z := by
  intro c hc a b ha hb
  have hf : ∀ x : Fin n → Bool, (fun _ => false) ≤ x := fun x i => Bool.false_le (x i)
  exact (hc _ a (h _ a (hf a) ha) ha (hf a)).symm.trans (hc _ b (h _ b (hf b) hb) hb (hf b))

theorem conn_univ : Conn (fun _ : Fin n → Bool => True) := conn_up (fun _ _ _ _ => trivial)

theorem conn_and {P Q : (Fin n → Bool) → Prop} {I : Fin n → Prop} (hP : DepOn P I)
    (hQ : DepOn Q (fun i => ¬ I i)) (cP : Conn P) (cQ : Conn Q) : Conn (fun x => P x ∧ Q x) := by
  intro c hc a b ha hb
  have hPm : ∀ x y, P (mix I x y) ↔ P x := fun x y => hP _ _ (fun i hi => mix_on x y i hi)
  have hQm : ∀ x y, Q (mix I x y) ↔ Q y := fun x y => hQ _ _ (fun i hi => mix_off x y i hi)
  have s1 : c (mix I a a) = c (mix I a b) := by
    apply cQ (fun y => c (mix I a y)) _ a b ha.2 hb.2
    intro p q hp hq hpq
    exact hc _ _ ⟨(hPm a p).2 ha.1, (hQm a p).2 hp⟩ ⟨(hPm a q).2 ha.1, (hQm a q).2 hq⟩ (mix_le le_rfl hpq)
  have s2 : c (mix I a b) = c (mix I b b) := by
    apply cP (fun y => c (mix I y b)) _ a b ha.1 hb.1
    intro p q hp hq hpq
    exact hc _ _ ⟨(hPm p b).2 hp, (hQm p b).2 hb.2⟩ ⟨(hPm q b).2 hq, (hQm q b).2 hb.2⟩ (mix_le hpq le_rfl)
  rw [mix_self] at s1 s2
  exact s1.trans s2

theorem conn_or {A B : (Fin n → Bool) → Prop} (cA : Conn A) (cB : Conn B)
    (hbr : (∃ x, A x) → (∃ y, B y) → ∃ p q, A p ∧ B q ∧ (p ≤ q ∨ q ≤ p)) :
    Conn (fun x => A x ∨ B x) := by
  intro c hc a b ha hb
  have eA : ∀ x y, A x → A y → c x = c y :=
    cA c (fun p q hp hq hpq => hc p q (Or.inl hp) (Or.inl hq) hpq)
  have eB : ∀ x y, B x → B y → c x = c y :=
    cB c (fun p q hp hq hpq => hc p q (Or.inr hp) (Or.inr hq) hpq)
  have cross : ∀ x y, A x → B y → c x = c y := by
    intro x y hx hy
    obtain ⟨p, q, hp, hq, hpq⟩ := hbr ⟨x, hx⟩ ⟨y, hy⟩
    have : c p = c q := by
      rcases hpq with h | h
      · exact hc p q (Or.inl hp) (Or.inr hq) h
      · exact (hc q p (Or.inr hq) (Or.inl hp) h).symm
    rw [eA x p hx hp, this, eB q y hq hy]
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact eA a b ha hb
  · exact cross a b ha hb
  · exact (cross b a hb ha).symm
  · exact eB a b ha hb

theorem conn_proj {P Q : (Fin n → Bool) → Prop} {I : Fin n → Prop} (hP : DepOn P I)
    (hQ : DepOn Q (fun i => ¬ I i)) (cPQ : Conn (fun x => P x ∧ Q x)) (hne : ∃ y, Q y) : Conn P := by
  obtain ⟨y0, hy0⟩ := hne
  intro c hc a b ha hb
  have hPm : ∀ x y, P (mix I x y) ↔ P x := fun x y => hP _ _ (fun i hi => mix_on x y i hi)
  have hQm : ∀ x y, Q (mix I x y) ↔ Q y := fun x y => hQ _ _ (fun i hi => mix_off x y i hi)
  have hPQ : ∀ x, P x → P (mix I x y0) ∧ Q (mix I x y0) := fun x hx => ⟨(hPm x y0).2 hx, (hQm x y0).2 hy0⟩
  have e := cPQ c (fun p q hp hq hpq => hc p q hp.1 hq.1 hpq) _ _ (hPQ a ha) (hPQ b hb)

  have link : ∀ x, P x → c x = c (mix I x y0) := by
    intro x hx
    have hm : P (x ⊓ mix I x y0) := by
      apply (hP _ _ _).2 hx
      intro i hi
      simp [mix, hi]
    rw [← hc _ x hm hx inf_le_left, hc _ _ hm (hPQ x hx).1 inf_le_right]
  rw [link a ha, e, ← link b hb]

end W4

namespace W4

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity W3

open Classical

theorem count_XYc {gs : List Gate} {n out c : ℕ} (hlen : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (hs : gs.length ≤ n + c) (hin : ∀ i < n, Rch gs n out i) (hNl : NT gs ⊆ Lg gs n out)
    (hout : out < n + gs.length) :
    (∑ j ∈ (Lw gs n out).erase out, ((sIn gs n out j).card - 1)) +
      (∑ k ∈ Lg gs n out, (cap gs k - (sOut gs n k).card)) + (NT gs).card ≤ c + 1 := by
  have hpos : ∀ j ∈ (Lw gs n out).erase out, 1 ≤ (sIn gs n out j).card := by
    intro j hj
    simp only [Finset.mem_erase, Lw, Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨v, p, hl, hs⟩ := live_reader hj.2.2 hj.1
    have hv : n ≤ v := hs.1
    have hm : (v - n, p) ∈ sIn gs n out j := by
      rw [mem_sIn hlen, show n + (v - n) = v by omega]; exact ⟨hl, hs⟩
    exact Finset.card_pos.2 ⟨_, hm⟩
  have hX : (∑ j ∈ (Lw gs n out).erase out, ((sIn gs n out j).card - 1)) + ((Lw gs n out).erase out).card
      = ∑ j ∈ (Lw gs n out).erase out, (sIn gs n out j).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j hj => by have := hpos j hj; omega)
  have hY : (∑ k ∈ Lg gs n out, (cap gs k - (sOut gs n k).card)) + ∑ k ∈ Lg gs n out, (sOut gs n k).card
      = ∑ k ∈ Lg gs n out, cap gs k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => by have := sOut_le_cap gs n k; omega)
  have hE1 := card_E_out gs n out
  have hE2 := card_E_in (n := n) (out := out) hlen
  have hc := sum_cap hNl
  have hLw := card_Lw hin
  have hmem : out ∈ Lw gs n out := by
    simp only [Lw, Finset.mem_filter, Finset.mem_range]; exact ⟨hout, RB.refl⟩
  have her := Finset.card_erase_of_mem hmem
  have hLg : (Lg gs n out).card ≤ gs.length := by
    simp only [Lg]; exact le_trans (Finset.card_filter_le _ _) (by simp)
  have hLw1 : 1 ≤ (Lw gs n out).card := Finset.card_pos.2 ⟨_, hmem⟩
  omega

noncomputable def Xs (gs : List Gate) (n out : ℕ) : ℕ := ∑ j ∈ (Lw gs n out).erase out, ((sIn gs n out j).card - 1)
noncomputable def Ys (gs : List Gate) (n out : ℕ) : ℕ := ∑ k ∈ Lg gs n out, (cap gs k - (sOut gs n k).card)

theorem count_structc {gs : List Gate} {n out c : ℕ} (hlen : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (hs : gs.length ≤ n + c) (hin : ∀ i < n, Rch gs n out i)
    (hNl : ∀ k g, gs[k]? = some g → g.op = GateOp.not → Rch gs n out (n + k))
    (hout : out < n + gs.length) :
    ∃ X Y : ℕ, X = Xs gs n out ∧ Y = Ys gs n out ∧ X + Y + (NT gs).card ≤ c + 1 ∧
      (∀ j, Rch gs n out j → j ≠ out → X = 0 → Uniq gs n out j) ∧
      (∀ j, Rch gs n out j → j ≠ out → X ≤ 1 → ∀ a b c : ℕ × ℕ, LS gs n out j a.1 a.2 →
        LS gs n out j b.1 b.2 → LS gs n out j c.1 c.2 → a = b ∨ a = c ∨ b = c) ∧
      (∀ j1 j2, Rch gs n out j1 → j1 ≠ out → Rch gs n out j2 → j2 ≠ out → j1 ≠ j2 → X ≤ 1 →
        Uniq gs n out j1 ∨ Uniq gs n out j2) ∧
      (∀ j, Rch gs n out j → j ≠ out → ¬ Uniq gs n out j → 1 ≤ X) ∧
      (∀ v g, Rch gs n out v → n ≤ v → gs[v - n]? = some g → g.op ≠ GateOp.not → Y = 0 →
        (∃ j, RS gs n v 0 j) ∧ (∃ j, RS gs n v 1 j)) ∧
      (∀ v g, Rch gs n out v → n ≤ v → gs[v - n]? = some g → g.op ≠ GateOp.not → Y ≤ 1 →
        ∃ p j, RS gs n v p j) := by
  have hNl' : NT gs ⊆ Lg gs n out := by
    intro k hk
    simp only [NT, Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hk1, g, hg, hop⟩ := hk
    simp only [Lg, Finset.mem_filter, Finset.mem_range]
    exact ⟨hk1, hNl k g hg hop⟩
  have hc := count_XYc hlen hs hin hNl' hout
  refine ⟨_, _, rfl, rfl, hc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    (try unfold Xs); (try unfold Ys)
    have hmemL : ∀ j, Rch gs n out j → j ≠ out → j ∈ (Lw gs n out).erase out := by
      intro j hj hjo
      simp only [Finset.mem_erase, Lw, Finset.mem_filter, Finset.mem_range]
      have := RB_le hj
      exact ⟨hjo, by omega, hj⟩
    have hsingle : ∀ j, Rch gs n out j → j ≠ out →
        (sIn gs n out j).card - 1 ≤ ∑ j ∈ (Lw gs n out).erase out, ((sIn gs n out j).card - 1) :=
      fun j hj hjo => Finset.single_le_sum (f := fun j => (sIn gs n out j).card - 1)
        (fun _ _ => Nat.zero_le _) (hmemL j hj hjo)
  · intro j hj hjo hX
    apply uniq_of_card hlen
    have := hsingle j hj hjo
    omega
  · intro j hj hjo hX a b c ha hb hc'
    by_contra hne
    push Not at hne
    have m : ∀ e : ℕ × ℕ, LS gs n out j e.1 e.2 → (e.1 - n, e.2) ∈ sIn gs n out j := by
      intro e he
      have : n ≤ e.1 := he.2.1
      rw [mem_sIn hlen, show n + (e.1 - n) = e.1 by omega]; exact he
    have inj : ∀ e e' : ℕ × ℕ, LS gs n out j e.1 e.2 → LS gs n out j e'.1 e'.2 → e ≠ e' →
        (e.1 - n, e.2) ≠ (e'.1 - n, e'.2) := by
      intro e e' he he' hne' heq
      have h1 : n ≤ e.1 := he.2.1
      have h2 : n ≤ e'.1 := he'.2.1
      simp only [Prod.mk.injEq] at heq
      exact hne' (Prod.ext (by omega) heq.2)
    have h3 : 2 < (sIn gs n out j).card :=
      Finset.two_lt_card.2 ⟨_, m a ha, _, m b hb, _, m c hc', inj a b ha hb hne.1,
        inj a c ha hc' hne.2.1, inj b c hb hc' hne.2.2⟩
    have := hsingle j hj hjo
    omega
  · intro j1 j2 h1 h1o h2 h2o hne hX
    by_contra hU
    push Not at hU
    have k1 : 2 ≤ (sIn gs n out j1).card := by
      by_contra hk; exact hU.1 (uniq_of_card hlen (by omega))
    have k2 : 2 ≤ (sIn gs n out j2).card := by
      by_contra hk; exact hU.2 (uniq_of_card hlen (by omega))
    have hsub : ({j1, j2} : Finset ℕ) ⊆ (Lw gs n out).erase out := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact hmemL _ h1 h1o
      · exact hmemL _ h2 h2o
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => (sIn gs n out j).card - 1) hsub
      (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair hne] at this
    omega
  · intro j hj hjo hU
    have := hsingle j hj hjo
    have : 2 ≤ (sIn gs n out j).card := by
      by_contra hk; exact hU (uniq_of_card hlen (by omega))
    omega
  · intro v g hv hvn hg hop hY
    have hk : v - n ∈ Lg gs n out := by
      simp only [Lg, Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_of_getElem_some hg, by rw [show n + (v - n) = v by omega]; exact hv⟩
    have hcap : cap gs (v - n) = 2 := by
      unfold cap
      rw [ite_eq_right_iff.2 (fun h => absurd h ?_)]
      rintro ⟨g', hg', hop'⟩
      rw [hg] at hg'; cases hg'; exact hop hop'
    have := Finset.single_le_sum (f := fun k => cap gs k - (sOut gs n k).card)
      (fun _ _ => Nat.zero_le _) hk
    have hle : (sOut gs n (v - n)).card ≤ 2 := le_trans (Finset.card_filter_le _ _) (by simp)
    have h2 : (sOut gs n (v - n)).card = 2 := by omega
    have heq : sOut gs n (v - n) = Finset.range 2 :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp [h2])
    have m0 : 0 ∈ sOut gs n (v - n) := by rw [heq]; simp
    have m1 : 1 ∈ sOut gs n (v - n) := by rw [heq]; simp
    simp only [sOut, Finset.mem_filter, show n + (v - n) = v by omega] at m0 m1
    exact ⟨m0.2, m1.2⟩
  · intro v g hv hvn hg hop hY
    have hk : v - n ∈ Lg gs n out := by
      simp only [Lg, Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_of_getElem_some hg, by rw [show n + (v - n) = v by omega]; exact hv⟩
    have hcap : cap gs (v - n) = 2 := by
      unfold cap
      rw [ite_eq_right_iff.2 (fun h => absurd h ?_)]
      rintro ⟨g', hg', hop'⟩
      rw [hg] at hg'; cases hg'; exact hop hop'
    have := Finset.single_le_sum (f := fun k => cap gs k - (sOut gs n k).card)
      (fun _ _ => Nat.zero_le _) hk
    have h1 : 1 ≤ (sOut gs n (v - n)).card := by omega
    obtain ⟨p, hp⟩ := Finset.card_pos.1 h1
    simp only [sOut, Finset.mem_filter, show n + (v - n) = v by omega] at hp
    exact ⟨p, hp.2⟩

end W4

namespace W4

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity W3

open Classical

def sv (val : ℕ → Bool) : Option ℕ × Bool → Bool
  | (some c, _) => val c
  | (none, d) => d

def neut : GateOp → Bool
  | .and => true
  | _ => false

theorem eval_one (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (b : Bool) :
    op.eval [b] = op.eval [b, neut op] := by
  rcases hop with rfl | rfl <;> cases b <;> simp [GateOp.eval, neut]

theorem eval_nil (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) :
    op.eval [] = op.eval [neut op, neut op] := by
  rcases hop with rfl | rfl <;> simp [GateOp.eval, neut]

theorem gate_form {gs : List Gate} {n j : ℕ} {g : Gate} (hj : n ≤ j) (hg : gs[j - n]? = some g)
    (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (hlen : g.inputs.length ≤ 2) :
    ∃ s0 s1 : Option ℕ × Bool, (∀ c, s0.1 = some c → RS gs n j 0 c) ∧ (∀ c, s1.1 = some c → RS gs n j 1 c) ∧
      (∀ p c, RS gs n j p c → s0.1 = some c ∨ s1.1 = some c) ∧
      ∀ val, gv g j val = g.op.eval [sv val s0, sv val s1] := by
  have hnot : g.op ≠ GateOp.not := by rcases hop with h | h <;> rw [h] <;> simp
  let sl : ℕ → ℕ → Option ℕ × Bool := fun p a => if a < j then (some a, false) else (none, false)
  have hsl : ∀ p a, g.inputs[p]? = some a → ∀ c, (sl p a).1 = some c → RS gs n j p c := by
    intro p a ha c hc
    simp only [sl] at hc
    split_ifs at hc with h
    · cases hc; exact ⟨hj, g, hg, ha, h, Or.inr hnot⟩
  have hslv : ∀ p a val, sv val (sl p a) = if a < j then val a else false := by
    intro p a val; simp only [sl]; split_ifs <;> rfl
  have hrd : ∀ p c, RS gs n j p c → g.inputs[p]? = some c ∧ c < j := by
    intro p c h
    obtain ⟨_, g', hg', hp, hc, _⟩ := h
    rw [hg] at hg'; cases hg'; exact ⟨hp, hc⟩
  have hsl1 : ∀ p a, a < j → (sl p a).1 = some a := by intro p a h; simp [sl, h]
  match hi : g.inputs, hlen with
  | [], _ =>
    refine ⟨(none, neut g.op), (none, neut g.op), ?_, ?_, ?_, ?_⟩
    · intro c h; simp at h
    · intro c h; simp at h
    · intro p c h; have := (hrd p c h).1; rw [hi] at this; simp at this
    intro val; simp only [gv, hi, List.map_nil, sv]; exact eval_nil _ hop
  | [a], _ =>
    refine ⟨sl 0 a, (none, neut g.op), hsl 0 a (by simp [hi]), ?_, ?_, ?_⟩
    · intro c h; simp at h
    · intro p c h
      obtain ⟨h1, h2⟩ := hrd p c h
      rw [hi] at h1
      match p, h1 with
      | 0, h1 => simp at h1; subst h1; exact Or.inl (hsl1 0 _ h2)
    intro val; simp only [gv, hi, List.map_cons, List.map_nil]; rw [hslv 0]; exact eval_one _ hop _
  | [a, b], _ =>
    refine ⟨sl 0 a, sl 1 b, hsl 0 a (by simp [hi]), hsl 1 b (by simp [hi]), ?_, ?_⟩
    · intro p c h
      obtain ⟨h1, h2⟩ := hrd p c h
      rw [hi] at h1
      match p, h1 with
      | 0, h1 => simp at h1; subst h1; exact Or.inl (hsl1 0 _ h2)
      | 1, h1 => simp at h1; subst h1; exact Or.inr (hsl1 1 _ h2)
    intro val; simp only [gv, hi, List.map_cons, List.map_nil, hslv]
  | _ :: _ :: _ :: _, hl => simp at hl

def Bf (ov : ℕ → Option Bool) : ℕ → Prop := fun y => ov y ≠ none

def Vz (gs : List Gate) (n : ℕ) (ov : ℕ → Option Bool) (N : ℕ) (z : Bool) (j : ℕ) (x : Fin n → Bool) : Bool :=
  V gs n (ext x) (frc ov N z) j

def Zs (gs : List Gate) (n : ℕ) (ov : ℕ → Option Bool) (N j : ℕ) (x : Fin n → Bool) : Prop :=
  Vz gs n ov N false j x = false ∧ Vz gs n ov N true j x = true

def Inp (gs : List Gate) (n : ℕ) (ov : ℕ → Option Bool) (c : ℕ) (i : Fin n) : Prop :=
  RB gs n (Bf ov) c i.val ∧ ov i.val = none

theorem V_dep (gs : List Gate) (n : ℕ) (ov ov' : ℕ → Option Bool) (j : ℕ) (x x' : Fin n → Bool)
    (hov : ∀ y, RB gs n (Bf ov) j y → ov' y = ov y)
    (hB : ∀ y, ov y ≠ none → ov' y ≠ none)
    (hx : ∀ i : Fin n, Inp gs n ov j i → x i = x' i) :
    V gs n (ext x) ov' j = V gs n (ext x') ov' j := by
  apply V_indep gs n _ _ _ _ (fun y => ov' y ≠ none)
  intro y hy
  refine ⟨id, rfl, fun hno hyn => ?_⟩
  have hy' : RB gs n (Bf ov) j y := RB_mono (fun y h => hB y h) hy
  have hoy : ov y = none := by rw [← hov y hy']; exact hno
  have := hx ⟨y, hyn⟩ ⟨hy', hoy⟩
  simp [ext, hyn, this]

theorem Vz_dep (gs : List Gate) (n : ℕ) (ov : ℕ → Option Bool) (N : ℕ) (z : Bool) (j : ℕ)
    (x x' : Fin n → Bool) (hx : ∀ i : Fin n, Inp gs n ov j i → x i = x' i) :
    Vz gs n ov N z j x = Vz gs n ov N z j x' := by
  simp only [Vz]
  by_cases hN : RB gs n (Bf ov) j N
  ·
    apply V_indep gs n _ _ _ _ (fun y => frc ov N z y ≠ none)
    intro y hy
    refine ⟨id, rfl, fun hno hyn => ?_⟩
    have hyN : y ≠ N := by intro h; subst h; simp [frc] at hno
    have hoy : ov y = none := by simpa [frc, hyN] using hno
    have hy' : RB gs n (Bf ov) j y := RB_mono (fun y h => by simp [frc, Bf] at h ⊢; by_cases hy : y = N <;> simp_all) hy
    have := hx ⟨y, hyn⟩ ⟨hy', hoy⟩
    simp [ext, hyn, this]
  · apply V_dep gs n ov _ j x x'
    · intro y hy
      have : y ≠ N := by rintro rfl; exact hN hy
      simp [frc, this]
    · intro y h; simp [frc]; by_cases hy : y = N <;> simp_all
    · exact hx

theorem Zs_dep (gs : List Gate) (n : ℕ) (ov : ℕ → Option Bool) (N j : ℕ) :
    DepOn (Zs gs n ov N j) (Inp gs n ov j) := by
  intro x y h
  simp only [Zs, Vz_dep gs n ov N _ j x y h]

theorem Vz_noN (gs : List Gate) (n : ℕ) (ov : ℕ → Option Bool) (N : ℕ) (z : Bool) (j : ℕ) (x : Fin n → Bool)
    (hN : ¬ RB gs n (Bf ov) j N) : Vz gs n ov N z j x = V gs n (ext x) ov j := by
  simp only [Vz]
  apply V_indep gs n _ _ _ _ (Bf ov)
  intro y hy
  have : y ≠ N := by rintro rfl; exact hN hy
  refine ⟨fun h => by simpa [Bf, frc, this] using h, by simp [frc, this], fun _ _ => rfl⟩

theorem V_mono_all {gs : List Gate} {n : ℕ} (hops : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (x x' : ℕ → Bool) (ov ov' : ℕ → Option Bool) (hx : ∀ i, x i ≤ x' i)
    (hdom : ∀ y, ov y = none ↔ ov' y = none) (hle : ∀ y b b', ov y = some b → ov' y = some b' → b ≤ b')
    (j : ℕ) : V gs n x ov j ≤ V gs n x' ov' j := by
  apply V_mono gs n (fun g hg => by rcases hops g hg with h | h <;> simp [h]) x x' ov ov' hx hdom hle
  intro y _ g _ hg hop _
  rcases hops g (List.mem_of_getElem? hg) with h | h <;> rw [h] at hop <;> cases hop

theorem ext_le {n : ℕ} {x x' : Fin n → Bool} (h : x ≤ x') : ∀ i, ext x i ≤ ext x' i := by
  intro i; simp only [ext]; split_ifs
  · exact h _
  · exact le_rfl

theorem frc_dom (ov : ℕ → Option Bool) (N : ℕ) (b b' : Bool) :
    ∀ y, frc ov N b y = none ↔ frc ov N b' y = none := by
  intro y; by_cases h : y = N
  · subst h; simp [frc]
  · simp [frc, h]

theorem Vz_mono_x {gs : List Gate} {n : ℕ} (hops : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (ov : ℕ → Option Bool) (N : ℕ) (z : Bool) (j : ℕ) {x x' : Fin n → Bool} (h : x ≤ x') :
    Vz gs n ov N z j x ≤ Vz gs n ov N z j x' :=
  V_mono_all hops _ _ _ _ (ext_le h) (fun _ => Iff.rfl) (fun _ b b' h1 h2 => by rw [h1] at h2; cases h2; exact le_rfl) j

theorem V_mono_frc {gs : List Gate} {n : ℕ} (hops : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (x : ℕ → Bool) (ov : ℕ → Option Bool) (N j : ℕ) {b b' : Bool} (h : b ≤ b') :
    V gs n x (frc ov N b) j ≤ V gs n x (frc ov N b') j := by
  apply V_mono_all hops _ _ _ _ (fun _ => le_rfl) (frc_dom ov N b b')
  intro y c c' h1 h2
  by_cases hy : y = N
  · subst hy; simp [frc] at h1 h2; rw [← h1, ← h2]; exact h
  · simp [frc, hy] at h1 h2; rw [h1] at h2; cases h2; exact le_rfl

section graph
variable {gs : List Gate} {n out v : ℕ}

def UExc (gs : List Gate) (n out v : ℕ) : Prop := ∀ j, Rch gs n out j → j ≠ out → j ≠ v → Uniq gs n out j

theorem chainB (hU : UExc gs n out v) {y : ℕ} :
    ∀ a, RB gs n (fun t => t = v) a y → y ≠ v → ∀ b, Rch gs n out a → Rch gs n out b →
      RB gs n (fun t => t = v) b y → Rch gs n a b ∨ Rch gs n b a := by
  intro a h1
  induction h1 with
  | refl => intro _ b _ _ h2; exact Or.inr (RB_rch h2)
  | @step y' p j' hy hyv hs ih =>
    intro hj'v b hla hlb h2
    have hyl : Rch gs n out y' := RB_trans hla (RB_rch hy)
    cases h2 with
    | refl => exact Or.inl (RB.step (RB_rch hy) (fun h => h) hs)
    | @step y'' p' _ hy' hy'v hs' =>
      have hj'out : j' ≠ out := by have := RB_le hyl; have := RS_lt hs; omega
      have hu := hU j' (RB.step hyl (fun h => h) hs) hj'out hj'v y' p y'' p' ⟨hyl, hs⟩
        ⟨RB_trans hlb (RB_rch hy'), hs'⟩
      obtain ⟨rfl, rfl⟩ := hu
      exact ih hyv b hla hlb hy'

theorem sepL (hU : UExc gs n out v) (hvl : Rch gs n out v) {a y : ℕ} (hal : Rch gs n out a)
    (h : RB gs n (fun t => t = v) a y) (hyv : y ≠ v) (hvy : Rch gs n v y) : Rch gs n v a := by
  induction h with
  | refl => exact hvy
  | @step y' p j hy hy'v hs ih =>
    apply ih hy'v
    cases hvy with
    | refl => exact absurd rfl hyv
    | @step r p' _ hr _ hrs =>
      have hjo : j ≠ out := by have := RB_le hvl; have := RB_le (RB_rch hr); have := RS_lt hrs; omega
      have hjl : Rch gs n out j := RB.step (RB_trans hvl hr) (fun h => h) hrs
      have hy'l : Rch gs n out y' := RB_trans hal (RB_rch hy)
      obtain ⟨rfl, _⟩ := hU j hjl hjo hyv y' p r p' ⟨hy'l, hs⟩ ⟨RB_trans hvl hr, hrs⟩
      exact hr

theorem via {B : ℕ → Prop} {c y : ℕ} (h : RB gs n B c y) (hno : ¬ RB gs n (fun t => B t ∨ t = v) c y) :
    ¬ B v ∧ RB gs n B c v ∧ RB gs n B v y := by
  induction h with
  | refl => exact absurd RB.refl hno
  | @step y' p j hy hb hs ih =>
    by_cases h2 : RB gs n (fun t => B t ∨ t = v) c y'
    · by_cases hy'v : y' = v
      · subst hy'v; exact ⟨hb, hy, RB_one hb hs⟩
      · exact absurd (RB.step h2 (by rintro (h | h); exacts [hb h, hy'v h]) hs) hno
    · obtain ⟨h1, h2', h3⟩ := ih h2
      exact ⟨h1, h2', RB.step h3 hb hs⟩

theorem rch_antisymm {a b : ℕ} (h1 : Rch gs n a b) (h2 : Rch gs n b a) : a = b := by
  have := RB_le h1; have := RB_le h2; omega

theorem child_reach (hU : UExc gs n out v) {j p1 p2 c1 c2 : ℕ} (hj : Rch gs n out j)
    (h1 : RS gs n j p1 c1) (h2 : RS gs n j p2 c2) (hne : c1 ≠ c2) (hr : Rch gs n c1 c2) : c2 = v := by
  by_contra hc2
  have hl1 : Rch gs n out c1 := RB.step hj (fun h => h) h1
  have hc2o : c2 ≠ out := by have := RB_le hj; have := RS_lt h2; omega
  cases hr with
  | refl => exact hne rfl
  | @step r p _ hr' _ hrs =>
    have := hU c2 (RB.step hj (fun h => h) h2) hc2o hc2 j p2 r p ⟨hj, h2⟩ ⟨RB_trans hl1 hr', hrs⟩
    have := RB_le hr'; have := RS_lt h1; omega

theorem disj_children (hU : UExc gs n out v) {j p1 p2 c1 c2 y : ℕ} (hj : Rch gs n out j)
    (h1 : RS gs n j p1 c1) (h2 : RS gs n j p2 c2) (hne : c1 ≠ c2) (hyv : y ≠ v)
    (r1 : RB gs n (fun t => t = v) c1 y) (r2 : RB gs n (fun t => t = v) c2 y) : False := by
  have hl1 : Rch gs n out c1 := RB.step hj (fun h => h) h1
  have hl2 : Rch gs n out c2 := RB.step hj (fun h => h) h2
  rcases chainB hU c1 r1 hyv c2 hl1 hl2 r2 with h | h
  · have := child_reach hU hj h1 h2 hne h; subst this
    exact hyv (RB_of_B (B := fun t => t = c2) rfl r2)
  · have := child_reach hU hj h2 h1 (Ne.symm hne) h; subst this
    exact hyv (RB_of_B (B := fun t => t = c1) rfl r1)

end graph

end W4

namespace W4

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity W3

open Classical

theorem op_sens (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (a0 a1 t : Bool) :
    (op.eval [a0, t] = false ∧ op.eval [a1, t] = true) ↔ ((a0 = false ∧ a1 = true) ∧ t = neut op) := by
  rcases hop with rfl | rfl <;> cases a0 <;> cases a1 <;> cases t <;> simp [GateOp.eval, neut]

theorem op_comm (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (a b : Bool) :
    op.eval [a, b] = op.eval [b, a] := by
  rcases hop with rfl | rfl <;> cases a <;> cases b <;> simp [GateOp.eval]

theorem op_self (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (a : Bool) : op.eval [a, a] = a := by
  rcases hop with rfl | rfl <;> cases a <;> simp [GateOp.eval]

theorem op_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) {a b a' b' : Bool} (ha : a ≤ a')
    (hb : b ≤ b') : op.eval [a, b] ≤ op.eval [a', b'] := by
  revert ha hb; rcases hop with rfl | rfl <;> cases a <;> cases b <;> cases a' <;> cases b' <;> simp [GateOp.eval]

theorem depOn_mono {n : ℕ} {P : (Fin n → Bool) → Prop} {I I' : Fin n → Prop} (h : DepOn P I)
    (hI : ∀ i, I i → I' i) : DepOn P I' :=
  fun x y hxy => h x y (fun i hi => hxy i (hI i hi))

theorem conn_neut {n : ℕ} (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (T : (Fin n → Bool) → Bool)
    (hT : ∀ x y, x ≤ y → T x ≤ T y) : Conn (fun x => T x = neut op) := by
  rcases hop with rfl | rfl
  · apply conn_up; intro x y hxy hx
    have := hT x y hxy; simp only [neut] at hx ⊢; rw [hx] at this; revert this; cases T y <;> simp
  · apply conn_down; intro x y hxy hy
    have := hT x y hxy; simp only [neut] at hy ⊢; rw [hy] at this; revert this; cases T x <;> simp

theorem bool_comp (K : Bool → Bool) (h0 h1 : Bool) (hK : K false ≤ K true) (hh : h0 ≤ h1) :
    (K h0 = false ∧ K h1 = true) ↔ ((K false = false ∧ K true = true) ∧ (h0 = false ∧ h1 = true)) := by
  revert hK hh; cases h0 <;> cases h1 <;> cases hf : K false <;> cases ht : K true <;> simp

section
variable {gs : List Gate} {n : ℕ}

theorem sv_noN (ov : ℕ → Option Bool) (N : ℕ) (z : Bool) (sb : Option ℕ × Bool)
    (hb : ∀ c, sb.1 = some c → ¬ RB gs n (Bf ov) c N) (x : Fin n → Bool) :
    sv (fun c => Vz gs n ov N z c x) sb = sv (fun c => V gs n (ext x) ov c) sb := by
  obtain ⟨o, d⟩ := sb
  cases o with
  | none => rfl
  | some c => exact Vz_noN gs n ov N z c x (hb c rfl)

theorem gen_core (hops : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) (ov : ℕ → Option Bool) (N j : ℕ)
    (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (ca : ℕ) (sb : Option ℕ × Bool)
    (hval : ∀ z x, Vz gs n ov N z j x = op.eval [Vz gs n ov N z ca x, sv (fun c => Vz gs n ov N z c x) sb])
    (hb : ∀ c, sb.1 = some c → ¬ RB gs n (Bf ov) c N)
    (hdisj : ∀ c, sb.1 = some c → ∀ i, Inp gs n ov ca i → Inp gs n ov c i → False)
    (ih : Conn (Zs gs n ov N ca)) : Conn (Zs gs n ov N j) := by
  let T : (Fin n → Bool) → Bool := fun x => sv (fun c => V gs n (ext x) ov c) sb
  have hZ : ∀ x, Zs gs n ov N j x ↔ (Zs gs n ov N ca x ∧ T x = neut op) := by
    intro x
    simp only [Zs, hval, sv_noN ov N _ sb hb x]
    exact op_sens op hop _ _ _
  apply conn_congr (fun x => (hZ x).symm)
  apply conn_and (I := Inp gs n ov ca) (Zs_dep gs n ov N ca)
  · intro x y hxy
    obtain ⟨o, d⟩ := sb
    cases o with
    | none => exact Iff.rfl
    | some c =>
      have : V gs n (ext x) ov c = V gs n (ext y) ov c := by
        apply V_dep gs n ov ov c x y (fun _ _ => rfl) (fun _ h => h)
        intro i hi
        exact hxy i (fun h => hdisj c rfl i h hi)
      show (V gs n (ext x) ov c = neut op ↔ V gs n (ext y) ov c = neut op)
      rw [this]
  · exact ih
  · apply conn_neut op hop T
    intro x y hxy
    obtain ⟨o, d⟩ := sb
    cases o with
    | none => exact le_rfl
    | some c =>
      exact V_mono_all hops _ _ _ _ (ext_le hxy) (fun _ => Iff.rfl)
        (fun _ b b' h1 h2 => by rw [h1] at h2; cases h2; exact le_rfl) c

theorem gen_step (hops : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) (ov : ℕ → Option Bool) (N j : ℕ)
    (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (s0 s1 : Option ℕ × Bool)
    (hval : ∀ z x, Vz gs n ov N z j x =
      op.eval [sv (fun c => Vz gs n ov N z c x) s0, sv (fun c => Vz gs n ov N z c x) s1])
    (hd : ∀ c0 c1, s0.1 = some c0 → s1.1 = some c1 → c0 ≠ c1 →
      (∀ i, Inp gs n ov c0 i → Inp gs n ov c1 i → False) ∧
        ¬ (RB gs n (Bf ov) c0 N ∧ RB gs n (Bf ov) c1 N))
    (ih0 : ∀ c, s0.1 = some c → Conn (Zs gs n ov N c)) (ih1 : ∀ c, s1.1 = some c → Conn (Zs gs n ov N c)) :
    Conn (Zs gs n ov N j) := by
  obtain ⟨o0, d0⟩ := s0
  obtain ⟨o1, d1⟩ := s1

  by_cases hsame : ∃ c, o0 = some c ∧ o1 = some c
  · obtain ⟨c, rfl, rfl⟩ := hsame
    apply conn_congr _ (ih0 c rfl)
    intro x; simp only [Zs, hval, sv, op_self op hop]
  have see : ∀ (o : Option ℕ), (∃ c, o = some c ∧ RB gs n (Bf ov) c N) ∨
      (∀ c, o = some c → ¬ RB gs n (Bf ov) c N) := by
    intro o
    by_cases h : ∃ c, o = some c ∧ RB gs n (Bf ov) c N
    · exact Or.inl h
    · exact Or.inr (fun c hc hr => h ⟨c, hc, hr⟩)
  rcases see o0 with ⟨c0, rfl, r0⟩ | h0 <;> rcases see o1 with ⟨c1, rfl, r1⟩ | h1
  · have hne : c0 ≠ c1 := fun h => hsame ⟨c0, rfl, by rw [h]⟩
    exact absurd ⟨r0, r1⟩ (hd c0 c1 rfl rfl hne).2
  · apply gen_core hops ov N j op hop c0 (o1, d1) (fun z x => hval z x) h1 _ (ih0 c0 rfl)
    intro c hc i hi1 hi2
    have hne : c0 ≠ c := fun h => hsame ⟨c0, rfl, by simp only at hc; rw [hc, h]⟩
    exact (hd c0 c rfl hc hne).1 i hi1 hi2
  · apply gen_core hops ov N j op hop c1 (o0, d0) (fun z x => by rw [hval z x, op_comm op hop]; rfl) h0 _
      (ih1 c1 rfl)
    intro c hc i hi1 hi2
    have hne : c ≠ c1 := fun h => hsame ⟨c1, by simp only at hc; rw [hc, h], rfl⟩
    exact (hd c c1 hc rfl hne).1 i hi2 hi1
  · apply conn_empty
    intro x hx
    obtain ⟨hx0, hx1⟩ := hx
    rw [hval, sv_noN ov N _ (o0, d0) h0 x, sv_noN ov N _ (o1, d1) h1 x] at hx0 hx1
    rw [hx0] at hx1; cases hx1

end

end W4

namespace W4

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity W3

open Classical

section
variable {gs : List Gate} {n : ℕ}

theorem frc_Bf (ov : ℕ → Option Bool) (v : ℕ) (b : Bool) (y : ℕ) : Bf (frc ov v b) y ↔ (y = v ∨ Bf ov y) := by
  by_cases h : y = v
  · subst h; simp [Bf, frc]
  · simp [Bf, frc, h]

theorem Inp_frc (ov : ℕ → Option Bool) (v c : ℕ) (b b' : Bool) (i : Fin n) :
    Inp gs n (frc ov v b) c i ↔ Inp gs n (frc ov v b') c i := by
  have hB : Bf (frc ov v b) = Bf (frc ov v b') := by funext y; exact propext ((frc_Bf ov v b y).trans (frc_Bf ov v b' y).symm)
  simp only [Inp, hB]
  have : frc ov v b i.val = none ↔ frc ov v b' i.val = none := frc_dom ov v b b' i.val
  rw [this]

theorem Inp_frc_avoid {ov : ℕ → Option Bool} {v c : ℕ} {b : Bool} {i : Fin n} (h : Inp gs n (frc ov v b) c i) :
    RB gs n (fun t => t = v) c i.val ∧ i.val ≠ v := by
  refine ⟨RB_mono (fun y hy => (frc_Bf ov v b y).2 (Or.inl hy)) h.1, ?_⟩
  intro hv; have := h.2; rw [hv] at this; simp [frc] at this

theorem V_dep_self (ov : ℕ → Option Bool) (c : ℕ) (x x' : Fin n → Bool)
    (hx : ∀ i : Fin n, Inp gs n ov c i → x i = x' i) : V gs n (ext x) ov c = V gs n (ext x') ov c :=
  V_dep gs n ov ov c x x' (fun _ _ => rfl) (fun _ h => h) hx

theorem conn_eqb (T : (Fin n → Bool) → Bool) (hT : ∀ x y, x ≤ y → T x ≤ T y) (b : Bool) :
    Conn (fun x => T x = b) := by
  cases b
  · apply conn_down; intro x y hxy hy; have := hT x y hxy; rw [hy] at this; revert this; cases T x <;> simp
  · apply conn_up; intro x y hxy hx; have := hT x y hxy; rw [hx] at this; revert this; cases T y <;> simp

theorem V_mono_x_ov (hops : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) (ov : ℕ → Option Bool) (c : ℕ)
    {x y : Fin n → Bool} (h : x ≤ y) : V gs n (ext x) ov c ≤ V gs n (ext y) ov c :=
  V_mono_all hops _ _ _ _ (ext_le h) (fun _ => Iff.rfl) (fun _ b b' h1 h2 => by rw [h1] at h2; cases h2; exact le_rfl) c

theorem op_merge (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (a0 a1 b0 b1 : Bool) (ha : a0 ≤ a1)
    (hb : b0 ≤ b1) :
    (op.eval [a0, b0] = false ∧ op.eval [a1, b1] = true) ↔
      (((a0 = false ∧ a1 = true) ∧ (if neut op then b1 else b0) = neut op) ∨
        ((if neut op then a1 else a0) = neut op ∧ (b0 = false ∧ b1 = true))) := by
  revert ha hb
  rcases hop with rfl | rfl <;> cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> simp [GateOp.eval, neut]

variable {out v N : ℕ} (hU : UExc gs n out v)
include hU

theorem below_child {j p c : ℕ} (hj : Rch gs n out j) (hs : RS gs n j p c) (hvj : v < j) (hvc : Rch gs n v c)
    (hvl : Rch gs n out v) : c = v := by
  by_contra hcv
  have hco : c ≠ out := by have := RB_le hj; have := RS_lt hs; omega
  cases hvc with
  | refl => exact hcv rfl
  | @step r p' _ hr _ hrs =>
    have := hU c (RB.step hj (fun h => h) hs) hco hcv j p r p' ⟨hj, hs⟩ ⟨RB_trans hvl hr, hrs⟩
    have := RB_le hr; omega

theorem share {ov : ℕ → Option Bool} {j p1 p2 c1 c2 y : ℕ} (hj : Rch gs n out j) (h1 : RS gs n j p1 c1)
    (h2 : RS gs n j p2 c2) (hne : c1 ≠ c2) (hy1 : RB gs n (Bf ov) c1 y) (hy2 : RB gs n (Bf ov) c2 y)
    (hyB : ov y = none) : ov v = none ∧ RB gs n (Bf ov) c1 v ∧ RB gs n (Bf ov) c2 v := by
  have hl1 : Rch gs n out c1 := RB.step hj (fun h => h) h1
  have hl2 : Rch gs n out c2 := RB.step hj (fun h => h) h2
  have avoid : ∀ c, RB gs n (fun t => Bf ov t ∨ t = v) c y → RB gs n (fun t => t = v) c y :=
    fun c h => RB_mono (fun t ht => Or.inr ht) h

  have other : ∀ {pa pb ca cb}, RS gs n j pa ca → RS gs n j pb cb → RB gs n (Bf ov) ca v →
      RB gs n (Bf ov) v y → RB gs n (Bf ov) cb y → RB gs n (Bf ov) cb v := by
    intro pa pb ca cb ha hb rav rvy rby
    by_cases hb2 : RB gs n (fun t => Bf ov t ∨ t = v) cb y
    · by_cases hyv : y = v
      · subst hyv; exact rby
      · have hlb : Rch gs n out cb := RB.step hj (fun h => h) hb
        have hvl : Rch gs n out v := RB_trans (RB.step hj (fun h => h) ha) (RB_rch rav)
        have hvc := sepL hU hvl hlb (avoid cb hb2) hyv (RB_rch rvy)
        have hvj : v < j := by have := RB_le (RB_rch rav); have := RS_lt ha; omega
        have := below_child hU hj hb hvj hvc hvl
        subst this; exact RB.refl
    · exact (via rby hb2).2.1
  by_cases a1 : RB gs n (fun t => Bf ov t ∨ t = v) c1 y <;>
    by_cases a2 : RB gs n (fun t => Bf ov t ∨ t = v) c2 y
  · by_cases hyv : y = v
    · subst hyv; exact ⟨hyB, hy1, hy2⟩
    · exact (disj_children hU hj h1 h2 hne hyv (avoid c1 a1) (avoid c2 a2)).elim
  · obtain ⟨hvB, r2, rvy⟩ := via hy2 a2
    exact ⟨by simpa [Bf] using hvB, other h2 h1 r2 rvy hy1, r2⟩
  · obtain ⟨hvB, r1, rvy⟩ := via hy1 a1
    exact ⟨by simpa [Bf] using hvB, r1, other h1 h2 r1 rvy hy2⟩
  · obtain ⟨hvB, r1, _⟩ := via hy1 a1
    obtain ⟨_, r2, _⟩ := via hy2 a2
    exact ⟨by simpa [Bf] using hvB, r1, r2⟩

omit hU in
theorem ite_bool (f : Bool → Bool) (b : Bool) : (if b = true then f true else f false) = f b := by cases b <;> rfl

omit hU in
theorem E_Q (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (k0 k1 : Bool) (h : k0 = false ∧ k1 = true) :
    (if neut op = true then k1 else k0) = neut op := by
  rcases hop with rfl | rfl <;> simp [neut, h.1, h.2]

omit hU in

theorem factor_v {ov : ℕ → Option Bool} {c : ℕ} (havoid : N = v ∨ ¬ RB gs n (fun t => t = v) c N) (z : Bool)
    (x : Fin n → Bool) :
    Vz gs n ov N z c x = V gs n (ext x) (frc ov v (Vz gs n ov N z v x)) c := by
  simp only [Vz]
  rw [← V_frc_self gs n (ext x) (frc ov N z) v c]
  rcases havoid with hNv | hav
  · subst hNv; simp [frc]
  · by_cases hNv : N = v
    · subst hNv; simp [frc]
    apply V_indep gs n _ _ _ _ (fun y => frc (frc ov N z) v (V gs n (ext x) (frc ov N z) v) y ≠ none)
    intro y hy
    have hyN : y ≠ N := by
      rintro rfl
      exact hav (RB_mono (fun t ht => by subst ht; simp [frc]) hy)
    refine ⟨id, ?_, fun _ _ => rfl⟩
    by_cases hyv : y = v
    · subst hyv; simp [frc]
    · simp [frc, hyv, hyN]

variable (hops : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
include hops

theorem merge2 {ov : ℕ → Option Bool} {j p1 p2 c1 c2 : ℕ} (hj : Rch gs n out j)
    (h1 : RS gs n j p1 c1) (h2 : RS gs n j p2 c2) (hne : c1 ≠ c2) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or)
    (hval : ∀ (F : ℕ → Option Bool) (X : ℕ → Bool), F j = none →
      V gs n X F j = op.eval [V gs n X F c1, V gs n X F c2])
    (hovj : ov j = none) (r1 : RB gs n (Bf ov) c1 v) (r2 : RB gs n (Bf ov) c2 v)
    (hvN : RB gs n (Bf ov) v N)
    (ih1 : Conn (Zs gs n ov N c1)) (ih2 : Conn (Zs gs n ov N c2)) (ihv : Conn (Zs gs n ov N v)) :
    Conn (Zs gs n ov N j) := by
  have hl1 : Rch gs n out c1 := RB.step hj (fun h => h) h1
  have hl2 : Rch gs n out c2 := RB.step hj (fun h => h) h2
  have hvl : Rch gs n out v := RB_trans hl1 (RB_rch r1)
  have hvj : v < j := by have := RB_le (RB_rch r1); have := RS_lt h1; omega
  have hjv : j ≠ v := by omega
  have rj : RB gs n (Bf ov) j v := RB_trans (RB_one (by simp [Bf, hovj]) h1) r1

  have L1 : ∀ c, RB gs n (Bf ov) c v → Rch gs n out c → N = v ∨ ¬ RB gs n (fun t => t = v) c N := by
    intro c rc hcl
    by_cases hNv : N = v
    · exact Or.inl hNv
    · refine Or.inr (fun h => ?_)
      have hvc := sepL hU hvl hcl h hNv (RB_rch hvN)
      have hcv := rch_antisymm hvc (RB_rch rc); rw [hcv] at h
      exact hNv ((RB_of_B (B := fun t => t = c) rfl h).trans hcv.symm)
  let K : ℕ → Bool → (Fin n → Bool) → Bool := fun c b x => V gs n (ext x) (frc ov v b) c
  let E : ℕ → (Fin n → Bool) → Prop := fun c x => K c false x = false ∧ K c true x = true
  let Q : ℕ → (Fin n → Bool) → Prop := fun c x => K c (neut op) x = neut op
  let I : ℕ → Fin n → Prop := fun c => Inp gs n (frc ov v false) c
  have L3 : ∀ c, RB gs n (Bf ov) c v → Rch gs n out c → ∀ x,
      (Zs gs n ov N c x ↔ E c x ∧ Zs gs n ov N v x) := by
    intro c rc hcl x
    simp only [Zs, factor_v (L1 c rc hcl)]
    exact bool_comp (fun b => K c b x) _ _ (V_mono_frc hops _ _ _ _ (Bool.false_le _))
      (V_mono_frc hops _ _ _ _ (Bool.false_le _))
  have dK : ∀ c b x y, (∀ i, I c i → x i = y i) → K c b x = K c b y := by
    intro c b x y h
    exact V_dep_self (frc ov v b) c x y (fun i hi => h i ((Inp_frc ov v c b false i).1 hi))
  have dE : ∀ c, DepOn (E c) (I c) := by
    intro c x y h; simp only [E, dK c false x y h, dK c true x y h]
  have dQ : ∀ c, DepOn (Q c) (I c) := by
    intro c x y h; simp only [Q, dK c (neut op) x y h]
  have cQ : ∀ c, Conn (Q c) := fun c => conn_eqb (K c (neut op)) (fun x y h => V_mono_x_ov hops _ c h) _
  have L5a : ∀ i, I c1 i → I c2 i → False := by
    intro i hi1 hi2
    obtain ⟨a1, hiv⟩ := Inp_frc_avoid hi1
    exact disj_children hU hj h1 h2 hne hiv a1 (Inp_frc_avoid hi2).1
  have L5b : ∀ c, RB gs n (Bf ov) c v → Rch gs n out c → ∀ i, I c i → Inp gs n ov v i → False := by
    intro c rc hcl i hi hv
    obtain ⟨a, hiv⟩ := Inp_frc_avoid hi
    have hvc := sepL hU hvl hcl a hiv (RB_rch hv.1)
    have hcv := rch_antisymm hvc (RB_rch rc); rw [hcv] at a
    exact hiv ((RB_of_B (B := fun t => t = c) rfl a).trans hcv.symm)
  have EQ : ∀ c x, E c x → Q c x := fun c x h => by
    show K c (neut op) x = neut op
    rw [← ite_bool (fun b => K c b x)]; exact E_Q op hop _ _ h
  by_cases hne' : ∃ y, Zs gs n ov N v y
  swap
  · exact conn_empty (fun x hx => hne' ⟨x, ((L3 j rj hj x).1 hx).2⟩)
  have dZv : ∀ c, RB gs n (Bf ov) c v → Rch gs n out c → DepOn (Zs gs n ov N v) (fun i => ¬ I c i) :=
    fun c rc hcl => depOn_mono (Zs_dep gs n ov N v) (fun i hv hi => L5b c rc hcl i hi hv)
  have cE : ∀ c, RB gs n (Bf ov) c v → Rch gs n out c → Conn (Zs gs n ov N c) → Conn (E c) := by
    intro c rc hcl ihc
    exact conn_proj (dE c) (dZv c rc hcl) (conn_congr (L3 c rc hcl) ihc) hne'
  have cE1 := cE c1 r1 hl1 ih1
  have cE2 := cE c2 r2 hl2 ih2
  have hEj : ∀ x, E j x ↔ ((E c1 x ∧ Q c2 x) ∨ (Q c1 x ∧ E c2 x)) := by
    intro x
    have g0 := hval (frc ov v false) (ext x) (by simp [frc, hjv, hovj])
    have g1 := hval (frc ov v true) (ext x) (by simp [frc, hjv, hovj])
    simp only [E, Q, K, g0, g1]
    rw [op_merge op hop _ _ _ _ (V_mono_frc hops _ _ _ _ (Bool.false_le _))
      (V_mono_frc hops _ _ _ _ (Bool.false_le _))]
    rw [ite_bool (fun b => V gs n (ext x) (frc ov v b) c2), ite_bool (fun b => V gs n (ext x) (frc ov v b) c1)]
  have dQ2 : DepOn (Q c2) (fun i => ¬ I c1 i) := depOn_mono (dQ c2) (fun i h2 h1 => L5a i h1 h2)
  have dE2 : DepOn (E c2) (fun i => ¬ I c1 i) := depOn_mono (dE c2) (fun i h2 h1 => L5a i h1 h2)
  have cP1 : Conn (fun x => E c1 x ∧ Q c2 x) := conn_and (dE c1) dQ2 cE1 (cQ c2)
  have cP2 : Conn (fun x => Q c1 x ∧ E c2 x) := conn_and (dQ c1) dE2 (cQ c1) cE2
  have cEj : Conn (E j) := by
    apply conn_congr (fun x => (hEj x).symm)
    apply conn_or cP1 cP2
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    let m := mix (I c1) a b
    have hon : ∀ i, I c1 i → m i = a i := mix_on a b
    have hoff : ∀ i, I c2 i → m i = b i := fun i hi => mix_off a b i (fun h => L5a i h hi)
    have m1 : E c1 m := (dE c1 m a hon).2 ha.1
    have m2 : Q c2 m := (dQ c2 m b hoff).2 (EQ c2 b hb.2)
    have m3 : Q c1 m := (dQ c1 m a hon).2 (EQ c1 a ha.1)
    have m4 : E c2 m := (dE c2 m b hoff).2 hb.2
    exact ⟨m, m, ⟨m1, m2⟩, ⟨m3, m4⟩, Or.inl le_rfl⟩
  apply conn_congr (fun x => (L3 j rj hj x).symm)
  apply conn_and (I := fun i => ¬ Inp gs n ov v i)
  · exact depOn_mono (dE j) (fun i hi hv => L5b j rj hj i hi hv)
  · exact depOn_mono (Zs_dep gs n ov N v) (fun i h hn => hn h)
  · exact cEj
  · exact ihv

omit hU hops in
theorem bool_lt {p q : Bool} (h : p ≤ q) (hne : p ≠ q) : p = false ∧ q = true := by
  revert h hne; cases p <;> cases q <;> decide

theorem merge3 {ov : ℕ → Option Bool} (hovN : ov N = none) {j p1 p2 c1 c2 : ℕ} (hj : Rch gs n out j)
    (h1 : RS gs n j p1 c1) (h2 : RS gs n j p2 c2) (hne : c1 ≠ c2) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or)
    (hval : ∀ (F : ℕ → Option Bool) (X : ℕ → Bool), F j = none →
      V gs n X F j = op.eval [V gs n X F c1, V gs n X F c2])
    (hovj : ov j = none) (hjN : j ≠ N) (r1 : RB gs n (Bf ov) c1 v) (r2 : RB gs n (Bf ov) c2 v)
    (hvN : ¬ RB gs n (Bf ov) v N) (hN2 : ¬ RB gs n (Bf ov) c2 N)
    (ih1 : ∀ ov', ov' N = none → Conn (Zs gs n ov' N c1)) (ih2 : ∀ ov', ov' N = none → Conn (Zs gs n ov' N c2)) :
    Conn (Zs gs n ov N j) := by
  have hl1 : Rch gs n out c1 := RB.step hj (fun h => h) h1
  have hl2 : Rch gs n out c2 := RB.step hj (fun h => h) h2
  have hvl : Rch gs n out v := RB_trans hl1 (RB_rch r1)
  have hvj : v < j := by have := RB_le (RB_rch r1); have := RS_lt h1; omega
  have hjv : j ≠ v := by omega
  have hNv : N ≠ v := by rintro rfl; exact hvN RB.refl
  have rj : RB gs n (Bf ov) j v := RB_trans (RB_one (by simp [Bf, hovj]) h1) r1
  let hv : (Fin n → Bool) → Bool := fun x => V gs n (ext x) ov v
  let T2 : (Fin n → Bool) → Bool := fun x => V gs n (ext x) ov c2
  let K2 : Bool → (Fin n → Bool) → Bool := fun b x => V gs n (ext x) (frc ov v b) c2
  have hvz : ∀ z x, Vz gs n ov N z v x = hv x := fun z x => Vz_noN gs n ov N z v x hvN
  have gz : ∀ (o : ℕ → Option Bool) z x, o j = none →
      Vz gs n o N z j x = op.eval [Vz gs n o N z c1 x, Vz gs n o N z c2 x] := by
    intro o z x ho
    exact hval (frc o N z) (ext x) (by simp [frc, hjN, ho])
  have Id1 : ∀ x, Zs gs n ov N j x ↔ (Zs gs n ov N c1 x ∧ T2 x = neut op) := by
    intro x
    simp only [Zs, gz ov _ x hovj, Vz_noN gs n ov N _ c2 x hN2]
    exact op_sens op hop _ _ _
  have Id2 : ∀ (b : Bool) x, hv x = b → (Zs gs n ov N j x ↔ Zs gs n (frc ov v b) N j x) := by
    intro b x hb
    have e : ∀ z, Vz gs n ov N z j x = Vz gs n (frc ov v b) N z j x := by
      intro z
      simp only [Vz]
      rw [← V_frc_self gs n (ext x) (frc ov N z) v j]
      have : V gs n (ext x) (frc ov N z) v = b := by rw [← hb]; exact hvz z x
      rw [this]
      simp only [frc]
      rw [Function.update_comm hNv]
    simp only [Zs, e]
  have ovbN : ∀ b, frc ov v b N = none := fun b => by simp [frc, hNv, hovN]
  have cZb : ∀ b, Conn (Zs gs n (frc ov v b) N j) := by
    intro b
    apply gen_step hops (frc ov v b) N j op hop (some c1, false) (some c2, false)
    · intro z x; exact gz _ z x (by simp [frc, hjv, hovj])
    · intro c0 c1' hc0 hc1 _
      simp only [Option.some.injEq] at hc0 hc1; subst hc0; subst hc1
      refine ⟨fun i hi1 hi2 => ?_, fun ⟨_, hb2⟩ => hN2 (RB_mono (fun y hy => (frc_Bf ov v b y).2 (Or.inr hy)) hb2)⟩
      obtain ⟨a1, hiv⟩ := Inp_frc_avoid hi1
      exact disj_children hU hj h1 h2 hne hiv a1 (Inp_frc_avoid hi2).1
    · intro c hc; simp only [Option.some.injEq] at hc; subst hc; exact ih1 _ (ovbN b)
    · intro c hc; simp only [Option.some.injEq] at hc; subst hc; exact ih2 _ (ovbN b)
  have hvmono : ∀ x y, x ≤ y → hv x ≤ hv y := fun x y h => V_mono_x_ov hops ov v h
  let S : Bool → (Fin n → Bool) → Prop := fun b x => hv x = b ∧ Zs gs n ov N j x
  have cS : ∀ b, Conn (S b) := by
    intro b
    have : Conn (fun x => hv x = b ∧ Zs gs n (frc ov v b) N j x) := by
      apply conn_and (I := Inp gs n ov v)
      · intro x y h; have e : hv x = hv y := V_dep_self ov v x y h
        show hv x = b ↔ hv y = b
        rw [e]
      · apply depOn_mono (Zs_dep gs n (frc ov v b) N j)
        intro i hi hvi
        obtain ⟨a, hiv⟩ := Inp_frc_avoid hi
        have hvj' := sepL hU hvl hj a hiv (RB_rch hvi.1)
        exact hjv (rch_antisymm (RB_rch rj) hvj').symm.symm
      · exact conn_eqb hv hvmono b
      · exact cZb b
    apply conn_congr _ this
    intro x
    exact ⟨fun ⟨h, hz⟩ => ⟨h, (Id2 b x h).2 hz⟩, fun ⟨h, hz⟩ => ⟨h, (Id2 b x h).1 hz⟩⟩
  have hsplit : ∀ x, (S false x ∨ S true x) ↔ Zs gs n ov N j x := by
    intro x
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h; cases hb : hv x
      · exact Or.inl ⟨hb, h⟩
      · exact Or.inr ⟨hb, h⟩
  apply conn_congr hsplit
  apply conn_or (cS false) (cS true)
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  have za := (Id1 a).1 ha.2
  have zb := (Id1 b).1 hb.2

  obtain ⟨p, q, hp, hq, hpq, hpf, hqt⟩ : ∃ p q, Zs gs n ov N c1 p ∧ Zs gs n ov N c1 q ∧ p ≤ q ∧
      hv p = false ∧ hv q = true := by
    by_contra H
    push Not at H
    have e := ih1 ov hovN hv (fun p q hp hq hpq => by
      by_contra hne'
      obtain ⟨h1', h2'⟩ := bool_lt (hvmono p q hpq) hne'
      exact H p q hp hq hpq h1' h2') a b za.1 zb.1
    have : hv a = hv b := e
    rw [ha.1, hb.1] at this; cases this
  let r := if neut op = true then a else b
  let J := Inp gs n ov c1
  let p' := mix J p r
  let q' := mix J q r
  have hvJ : ∀ i, Inp gs n ov v i → J i := fun i hi => ⟨RB_trans r1 hi.1, hi.2⟩
  have hvp : hv p' = hv p := V_dep_self ov v p' p (fun i hi => mix_on p r i (hvJ i hi))
  have hvq : hv q' = hv q := V_dep_self ov v q' q (fun i hi => mix_on q r i (hvJ i hi))
  have disjJ : ∀ (b : Bool) i, J i → Inp gs n (frc ov v b) c2 i → False := by
    intro b i hJ hi
    obtain ⟨a2, hiv⟩ := Inp_frc_avoid hi
    by_cases a1 : RB gs n (fun t => Bf ov t ∨ t = v) c1 i
    · exact disj_children hU hj h1 h2 hne hiv (RB_mono (fun t ht => Or.inr ht) a1) a2
    · obtain ⟨_, _, rvi⟩ := via hJ.1 a1
      have hvc := sepL hU hvl hl2 a2 hiv (RB_rch rvi)
      have hcv := rch_antisymm hvc (RB_rch r2)
      rw [← hcv] at a2
      exact hiv (RB_of_B (B := fun t => t = v) rfl a2)
  have hT2K : ∀ x, T2 x = K2 (hv x) x := fun x => (V_frc_self gs n (ext x) ov v c2).symm
  have dK2 : ∀ (b : Bool) (s : Fin n → Bool), K2 b (mix J s r) = K2 b r := fun b s =>
    V_dep_self (frc ov v b) c2 _ _ (fun i hi => mix_off s r i (fun hJ => disjJ b i hJ hi))
  have hK : ∀ x, K2 false x ≤ K2 true x := fun x => V_mono_frc hops _ _ _ _ (Bool.false_le _)
  have tp : T2 p' = K2 false r := by rw [hT2K, hvp, hpf]; exact dK2 false p
  have tq : T2 q' = K2 true r := by rw [hT2K, hvq, hqt]; exact dK2 true q
  have hTs : T2 p' = neut op ∧ T2 q' = neut op := by
    rw [tp, tq]
    cases hn : neut op
    · have hr : r = b := by simp [r, hn]
      rw [hr]
      have e1 : K2 true b = false := by rw [← hb.1, ← hT2K]; rw [← hn]; exact zb.2
      exact ⟨by have := hK b; rw [e1] at this; revert this; cases K2 false b <;> simp, e1⟩
    · have hr : r = a := by simp [r, hn]
      rw [hr]
      have e0 : K2 false a = true := by rw [← ha.1, ← hT2K]; rw [← hn]; exact za.2
      exact ⟨e0, by have := hK a; rw [e0] at this; revert this; cases K2 true a <;> simp⟩
  have zp : Zs gs n ov N c1 p' := (Zs_dep gs n ov N c1 p' p (mix_on p r)).2 hp
  have zq : Zs gs n ov N c1 q' := (Zs_dep gs n ov N c1 q' q (mix_on q r)).2 hq
  exact ⟨p', q', ⟨hvp.trans hpf, (Id1 p').2 ⟨zp, hTs.1⟩⟩, ⟨hvq.trans hqt, (Id1 q').2 ⟨zq, hTs.2⟩⟩,
    Or.inl (mix_le hpq le_rfl)⟩

end
end W4

namespace W4

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity W3

open Classical

theorem gconn {gs : List Gate} {n : ℕ} (hops : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (hlen : ∀ g ∈ gs, g.inputs.length ≤ 2) {N out v : ℕ} (hNn : n ≤ N) (hU : UExc gs n out v) :
    ∀ j, Rch gs n out j → ∀ ov : ℕ → Option Bool, ov N = none → Conn (Zs gs n ov N j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj ov hovN
  by_cases hjN : j = N
  · subst hjN
    apply conn_congr _ conn_univ
    intro x; simp [Zs, Vz, V_forced (show frc ov j false j = some false by simp [frc]),
      V_forced (show frc ov j true j = some true by simp [frc])]
  have frj : ∀ z, frc ov N z j = ov j := fun z => by simp [frc, hjN]
  rcases hoj : ov j with _ | b
  swap
  · apply conn_empty; intro x hx
    obtain ⟨h0, h1⟩ := hx
    simp only [Vz] at h0 h1
    rw [V_forced (by rw [frj, hoj])] at h0 h1
    rw [h0] at h1; cases h1
  have hfn : ∀ z, frc ov N z j = none := fun z => by rw [frj, hoj]
  by_cases hjn : j < n
  · apply conn_empty; intro x hx
    obtain ⟨h0, h1⟩ := hx
    simp only [Vz] at h0 h1
    rw [V_input (hfn _) hjn] at h0 h1
    rw [h0] at h1; cases h1
  rcases hg : gs[j - n]? with _ | g
  · apply conn_empty; intro x hx
    obtain ⟨_, h1⟩ := hx
    simp only [Vz] at h1
    rw [V_none (hfn _) (by omega) hg] at h1; cases h1
  have hgm : g ∈ gs := List.mem_of_getElem? hg
  obtain ⟨s0, s1, hs0, hs1, hrd, hgv⟩ := gate_form (by omega) hg (hops g hgm) (hlen g hgm)
  have hvalF : ∀ (F : ℕ → Option Bool) (X : ℕ → Bool), F j = none →
      V gs n X F j = g.op.eval [sv (V gs n X F) s0, sv (V gs n X F) s1] := by
    intro F X hF; rw [V_gate hF (by omega) hg, hgv]
  have hvalZ : ∀ z x, Vz gs n ov N z j x =
      g.op.eval [sv (fun c => Vz gs n ov N z c x) s0, sv (fun c => Vz gs n ov N z c x) s1] :=
    fun z x => hvalF _ _ (hfn z)
  have ihc : ∀ p c, RS gs n j p c → ∀ ov', ov' N = none → Conn (Zs gs n ov' N c) :=
    fun p c hs ov' h => ih c (RS_lt hs) (RB.step hj (fun h => h) hs) ov' h
  by_cases hM : ∃ c1 c2, s0.1 = some c1 ∧ s1.1 = some c2 ∧ c1 ≠ c2 ∧
      ((∃ i, Inp gs n ov c1 i ∧ Inp gs n ov c2 i) ∨ (RB gs n (Bf ov) c1 N ∧ RB gs n (Bf ov) c2 N))
  swap
  · apply gen_step hops ov N j g.op (hops g hgm) s0 s1 hvalZ
    · intro c0 c1 h0 h1 hne
      exact ⟨fun i a b => hM ⟨c0, c1, h0, h1, hne, Or.inl ⟨i, a, b⟩⟩,
        fun h => hM ⟨c0, c1, h0, h1, hne, Or.inr h⟩⟩
    · intro c hc; exact ihc 0 c (hs0 c hc) ov hovN
    · intro c hc; exact ihc 1 c (hs1 c hc) ov hovN
  obtain ⟨c1, c2, hc1, hc2, hne, hsh⟩ := hM
  obtain ⟨o0, d0⟩ := s0
  obtain ⟨o1, d1⟩ := s1
  simp only at hc1 hc2
  subst hc1; subst hc2
  have h1 : RS gs n j 0 c1 := hs0 c1 rfl
  have h2 : RS gs n j 1 c2 := hs1 c2 rfl
  have hval : ∀ (F : ℕ → Option Bool) (X : ℕ → Bool), F j = none →
      V gs n X F j = g.op.eval [V gs n X F c1, V gs n X F c2] := fun F X hF => hvalF F X hF
  obtain ⟨y, hy1, hy2, hyB⟩ : ∃ y, RB gs n (Bf ov) c1 y ∧ RB gs n (Bf ov) c2 y ∧ ov y = none := by
    rcases hsh with ⟨i, a, b⟩ | ⟨a, b⟩
    · exact ⟨i.val, a.1, b.1, a.2⟩
    · exact ⟨N, a, b, hovN⟩
  obtain ⟨_, r1, r2⟩ := share hU hj h1 h2 hne hy1 hy2 hyB
  have hl1 : Rch gs n out c1 := RB.step hj (fun h => h) h1
  have hvl : Rch gs n out v := RB_trans hl1 (RB_rch r1)
  have hvj : v < j := by have := RB_le (RB_rch r1); have := RS_lt h1; omega
  have hop := hops g hgm
  by_cases hvN : RB gs n (Bf ov) v N
  · exact merge2 hU hops hj h1 h2 hne g.op hop hval hoj r1 r2 hvN (ihc 0 c1 h1 ov hovN) (ihc 1 c2 h2 ov hovN)
      (ih v hvj hvl ov hovN)
  have hNv : N ≠ v := by rintro rfl; exact hvN RB.refl
  by_cases e1 : RB gs n (Bf ov) c1 N <;> by_cases e2 : RB gs n (Bf ov) c2 N
  · exfalso
    have avoid : ∀ c, RB gs n (Bf ov) c N → RB gs n (fun t => t = v) c N := by
      intro c hc
      by_cases a : RB gs n (fun t => Bf ov t ∨ t = v) c N
      · exact RB_mono (fun t ht => Or.inr ht) a
      · exact absurd (via hc a).2.2 hvN
    exact disj_children hU hj h1 h2 hne hNv (avoid c1 e1) (avoid c2 e2)
  · exact merge3 hU hops hovN hj h1 h2 hne g.op hop hval hoj hjN r1 r2 hvN e2 (ihc 0 c1 h1) (ihc 1 c2 h2)
  · exact merge3 hU hops hovN hj h2 h1 (Ne.symm hne) g.op hop
      (fun F X hF => by rw [hval F X hF, op_comm g.op hop]) hoj hjN r2 r1 hvN e1 (ihc 1 c2 h2) (ihc 0 c1 h1)
  · apply conn_empty; intro x hx
    obtain ⟨h0, h1'⟩ := hx
    simp only [Vz] at h0 h1'
    rw [hval _ _ (hfn _)] at h0 h1'
    have a1 := Vz_noN gs n ov N false c1 x e1
    have a2 := Vz_noN gs n ov N false c2 x e2
    have b1 := Vz_noN gs n ov N true c1 x e1
    have b2 := Vz_noN gs n ov N true c2 x e2
    simp only [Vz] at a1 a2 b1 b2
    rw [a1, a2] at h0; rw [b1, b2] at h1'
    rw [h0] at h1'; cases h1'

end W4

namespace W4

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity W3

open Classical

section
variable (gs : List Gate) (n : ℕ)

noncomputable def slotsTo (S : Finset ℕ) (j : ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ Finset.range 2).filter (fun e => RS gs n e.1 e.2 j)

noncomputable def slotsS (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ Finset.range 2).filter (fun e => ∃ j, RS gs n e.1 e.2 j)

def tgtW (e : ℕ × ℕ) : ℕ := ((gs[e.1 - n]?).bind (fun g => g.inputs[e.2]?)).getD 0

end

theorem tgtW_eq {gs : List Gate} {n v p j : ℕ} (h : RS gs n v p j) : tgtW gs n (v, p) = j := by
  obtain ⟨_, g, hg, hp, _⟩ := h
  simp [tgtW, hg, hp]

theorem card_slotsS (gs : List Gate) (n : ℕ) (S : Finset ℕ) (hSn : ∀ y ∈ S, n ≤ y) :
    (slotsS gs n S).card = ∑ y ∈ S, (sOut gs n (y - n)).card := by
  simp only [slotsS, Finset.card_filter]
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro y hy
  simp only [sOut, Finset.card_filter]
  rw [show n + (y - n) = y by have := hSn y hy; omega]

theorem sOut_le_two (gs : List Gate) (n k : ℕ) : (sOut gs n k).card ≤ 2 :=
  le_trans (Finset.card_filter_le _ _) (by simp)

theorem sc_abs {gs : List Gate} {n : ℕ} (S T : Finset ℕ) (w : ℕ) (b : ℕ → ℕ) (hSn : ∀ y ∈ S, n ≤ y)
    (hSw : ∀ y ∈ S, y ≤ w)
    (hU : ∀ j ∈ S, j ≠ w → (slotsTo gs n S j).card ≤ 1)
    (hT : ∀ s ∈ S, ∀ p j, RS gs n s p j → j ∉ S → j ∈ T)
    (hb : ∀ j ∈ T, (slotsTo gs n S j).card ≤ b j) :
    2 * S.card ≤ (∑ y ∈ S, (2 - (sOut gs n (y - n)).card)) + (S.erase w).card + ∑ j ∈ T, b j := by
  have hmap : ∀ e ∈ slotsS gs n S, tgtW gs n e ∈ S.erase w ∪ T := by
    intro e he
    simp only [slotsS, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at he
    obtain ⟨⟨hs, _⟩, j, hj⟩ := he
    have ht : tgtW gs n e = j := tgtW_eq (v := e.1) (p := e.2) hj
    rw [ht]
    by_cases hjS : j ∈ S
    · have := RS_lt hj; have := hSw e.1 hs
      exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨by omega, hjS⟩)
    · exact Finset.mem_union_right _ (hT e.1 hs e.2 j hj hjS)
  have hfib : ∀ j, (slotsS gs n S).filter (fun e => tgtW gs n e = j) = slotsTo gs n S j := by
    intro j
    ext e
    simp only [slotsS, slotsTo, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, j', hj'⟩, ht⟩
      have := tgtW_eq (v := e.1) (p := e.2) hj'
      rw [ht] at this; subst this; exact ⟨h1, hj'⟩
    · rintro ⟨h1, hj⟩
      exact ⟨⟨h1, j, hj⟩, tgtW_eq (v := e.1) (p := e.2) hj⟩
  have h1 := Finset.card_eq_sum_card_fiberwise hmap
  simp only [hfib] at h1
  have h2 := Finset.sum_union_inter (s₁ := S.erase w) (s₂ := T) (f := fun j => (slotsTo gs n S j).card)
  have h3 : ∑ j ∈ S.erase w, (slotsTo gs n S j).card ≤ (S.erase w).card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (fun j hj => hU j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
  have h4 : ∑ j ∈ T, (slotsTo gs n S j).card ≤ ∑ j ∈ T, b j := Finset.sum_le_sum hb
  have h5 := card_slotsS gs n S hSn
  have h6 : (∑ y ∈ S, (2 - (sOut gs n (y - n)).card)) + ∑ y ∈ S, (sOut gs n (y - n)).card = 2 * S.card := by
    rw [← Finset.sum_add_distrib, mul_comm, Finset.card_eq_sum_ones, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun y _ => by have := sOut_le_two gs n (y - n); omega)
  omega

theorem sc_abs2 {gs : List Gate} {n : ℕ} (S T : Finset ℕ) (w : ℕ) (b bS : ℕ → ℕ) (hSn : ∀ y ∈ S, n ≤ y)
    (hSw : ∀ y ∈ S, y ≤ w)
    (hU : ∀ j ∈ S, j ≠ w → (slotsTo gs n S j).card ≤ bS j)
    (hT : ∀ s ∈ S, ∀ p j, RS gs n s p j → j ∉ S → j ∈ T)
    (hb : ∀ j ∈ T, (slotsTo gs n S j).card ≤ b j) :
    2 * S.card ≤ (∑ y ∈ S, (2 - (sOut gs n (y - n)).card)) + (∑ j ∈ S.erase w, bS j) + ∑ j ∈ T, b j := by
  have hmap : ∀ e ∈ slotsS gs n S, tgtW gs n e ∈ S.erase w ∪ T := by
    intro e he
    simp only [slotsS, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at he
    obtain ⟨⟨hs, _⟩, j, hj⟩ := he
    have ht : tgtW gs n e = j := tgtW_eq (v := e.1) (p := e.2) hj
    rw [ht]
    by_cases hjS : j ∈ S
    · have := RS_lt hj; have := hSw e.1 hs
      exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨by omega, hjS⟩)
    · exact Finset.mem_union_right _ (hT e.1 hs e.2 j hj hjS)
  have hfib : ∀ j, (slotsS gs n S).filter (fun e => tgtW gs n e = j) = slotsTo gs n S j := by
    intro j
    ext e
    simp only [slotsS, slotsTo, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, j', hj'⟩, ht⟩
      have := tgtW_eq (v := e.1) (p := e.2) hj'
      rw [ht] at this; subst this; exact ⟨h1, hj'⟩
    · rintro ⟨h1, hj⟩
      exact ⟨⟨h1, j, hj⟩, tgtW_eq (v := e.1) (p := e.2) hj⟩
  have h1 := Finset.card_eq_sum_card_fiberwise hmap
  simp only [hfib] at h1
  have h2 := Finset.sum_union_inter (s₁ := S.erase w) (s₂ := T) (f := fun j => (slotsTo gs n S j).card)
  have h3 : ∑ j ∈ S.erase w, (slotsTo gs n S j).card ≤ ∑ j ∈ S.erase w, bS j :=
    Finset.sum_le_sum (fun j hj => hU j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
  have h4 : ∑ j ∈ T, (slotsTo gs n S j).card ≤ ∑ j ∈ T, b j := Finset.sum_le_sum hb
  have h5 := card_slotsS gs n S hSn
  have h6 : (∑ y ∈ S, (2 - (sOut gs n (y - n)).card)) + ∑ y ∈ S, (sOut gs n (y - n)).card = 2 * S.card := by
    rw [← Finset.sum_add_distrib, mul_comm, Finset.card_eq_sum_ones, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun y _ => by have := sOut_le_two gs n (y - n); omega)
  omega

theorem defS_le {gs : List Gate} {n out : ℕ} (S : Finset ℕ)
    (hS : ∀ y ∈ S, Rch gs n out y ∧ n ≤ y ∧ y < n + gs.length ∧ ¬ isNotG gs (y - n)) :
    (∑ y ∈ S, (2 - (sOut gs n (y - n)).card)) ≤ Ys gs n out := by
  have hinj : Set.InjOn (fun y => y - n) (S : Set ℕ) := by
    intro a ha b hb h
    have := (hS a ha).2.1; have := (hS b hb).2.1
    simp only at h; omega
  have e : (∑ y ∈ S, (2 - (sOut gs n (y - n)).card)) =
      ∑ k ∈ S.image (fun y => y - n), (cap gs k - (sOut gs n k).card) := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro y hy
    unfold cap
    rw [if_neg (hS y hy).2.2.2]
  rw [e]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    simp only [Finset.mem_image] at hk
    obtain ⟨y, hy, rfl⟩ := hk
    obtain ⟨hl, hn, hlt, _⟩ := hS y hy
    simp only [Lg, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by rw [show n + (y - n) = y by omega]; exact hl⟩
  · intro _ _ _; exact Nat.zero_le _

theorem sc {gs : List Gate} {n out : ℕ} (S T : Finset ℕ) (w : ℕ) (b : ℕ → ℕ) (hwS : w ∈ S)
    (hS : ∀ y ∈ S, Rch gs n out y ∧ n ≤ y ∧ y < n + gs.length ∧ ¬ isNotG gs (y - n))
    (hSw : ∀ y ∈ S, y ≤ w)
    (hU : ∀ j ∈ S, j ≠ w → (slotsTo gs n S j).card ≤ 1)
    (hT : ∀ s ∈ S, ∀ p j, RS gs n s p j → j ∉ S → j ∈ T)
    (hb : ∀ j ∈ T, (slotsTo gs n S j).card ≤ b j) :
    S.card + 1 ≤ Ys gs n out + ∑ j ∈ T, b j := by
  have h := sc_abs S T w b (fun y hy => (hS y hy).2.1) hSw hU hT hb
  have h2 := defS_le S hS
  have h3 := Finset.card_erase_of_mem hwS
  have h4 : 1 ≤ S.card := Finset.card_pos.2 ⟨w, hwS⟩
  omega

theorem sc_u {gs : List Gate} {n out : ℕ} (S T : Finset ℕ) (w u : ℕ) (b : ℕ → ℕ) (hwS : w ∈ S)
    (hS : ∀ y ∈ S, Rch gs n out y ∧ n ≤ y ∧ y < n + gs.length ∧ ¬ isNotG gs (y - n))
    (hSw : ∀ y ∈ S, y ≤ w)
    (hU : ∀ j ∈ S, j ≠ w → j ≠ u → (slotsTo gs n S j).card ≤ 1)
    (hu : (slotsTo gs n S u).card ≤ 2)
    (hT : ∀ s ∈ S, ∀ p j, RS gs n s p j → j ∉ S → j ∈ T)
    (hb : ∀ j ∈ T, (slotsTo gs n S j).card ≤ b j) :
    S.card ≤ Ys gs n out + ∑ j ∈ T, b j := by
  have h := sc_abs2 S T w b (fun j => 1 + if j = u then 1 else 0) (fun y hy => (hS y hy).2.1) hSw
    (fun j hj hjw => by
      by_cases hju : j = u
      · subst hju; simp; exact hu
      · simp [hju]; exact hU j hj hjw hju) hT hb
  have h2 := defS_le S hS
  have h3 := Finset.card_erase_of_mem hwS
  have h4 : 1 ≤ S.card := Finset.card_pos.2 ⟨w, hwS⟩
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at h
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  have h5 : (if u ∈ S.erase w then 1 else 0) ≤ 1 := by split_ifs <;> omega
  omega

theorem slotsTo_mem {gs : List Gate} {n : ℕ} (hlen : ∀ g ∈ gs, g.inputs.length ≤ 2) {S : Finset ℕ} {j : ℕ}
    {e : ℕ × ℕ} : e ∈ slotsTo gs n S j ↔ e.1 ∈ S ∧ RS gs n e.1 e.2 j := by
  simp only [slotsTo, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, RS_p_lt hlen h2⟩, h2⟩

theorem slotsTo_uniq {gs : List Gate} {n out : ℕ} (hlen : ∀ g ∈ gs, g.inputs.length ≤ 2) {S : Finset ℕ}
    (hSl : ∀ y ∈ S, Rch gs n out y) {j : ℕ} (hu : Uniq gs n out j) : (slotsTo gs n S j).card ≤ 1 := by
  apply Finset.card_le_one.2
  intro a ha b hb
  rw [slotsTo_mem hlen] at ha hb
  obtain ⟨e1, e2⟩ := hu a.1 a.2 b.1 b.2 ⟨hSl _ ha.1, ha.2⟩ ⟨hSl _ hb.1, hb.2⟩
  exact Prod.ext e1 e2

theorem slotsTo_out {gs : List Gate} {n out : ℕ} (hlen : ∀ g ∈ gs, g.inputs.length ≤ 2) {S : Finset ℕ}
    (hSl : ∀ y ∈ S, Rch gs n out y) {j : ℕ}
    (hthree : ∀ a b c : ℕ × ℕ, LS gs n out j a.1 a.2 → LS gs n out j b.1 b.2 → LS gs n out j c.1 c.2 →
      a = b ∨ a = c ∨ b = c)
    {v p : ℕ} (hv : LS gs n out j v p) (hvS : v ∉ S) : (slotsTo gs n S j).card ≤ 1 := by
  apply Finset.card_le_one.2
  intro a ha b hb
  rw [slotsTo_mem hlen] at ha hb
  have hva : (v, p) ≠ a := fun h => hvS (by rw [show v = a.1 by rw [← h]]; exact ha.1)
  have hvb : (v, p) ≠ b := fun h => hvS (by rw [show v = b.1 by rw [← h]]; exact hb.1)
  rcases hthree (v, p) a b hv ⟨hSl _ ha.1, ha.2⟩ ⟨hSl _ hb.1, hb.2⟩ with h | h | h
  · exact absurd h hva
  · exact absurd h hvb
  · exact h

theorem slotsTo_two {gs : List Gate} {n out : ℕ} (hlen : ∀ g ∈ gs, g.inputs.length ≤ 2) {S : Finset ℕ}
    (hSl : ∀ y ∈ S, Rch gs n out y) {j : ℕ}
    (hthree : ∀ a b c : ℕ × ℕ, LS gs n out j a.1 a.2 → LS gs n out j b.1 b.2 → LS gs n out j c.1 c.2 →
      a = b ∨ a = c ∨ b = c) : (slotsTo gs n S j).card ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 h
  rw [slotsTo_mem hlen] at ha hb hc
  rcases hthree a b c ⟨hSl _ ha.1, ha.2⟩ ⟨hSl _ hb.1, hb.2⟩ ⟨hSl _ hc.1, hc.2⟩ with h | h | h
  · exact hab h
  · exact hac h
  · exact hbc h

end W4

namespace W4

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity W3

def dop : GateOp → GateOp
  | .and => .or
  | .or => .and
  | o => o

theorem demorgan (gs : List Gate) (n k w m1 m2 a b : ℕ) (g gw g1 g2 : Gate)
    (hg : gs[k]? = some g) (hop : g.op = GateOp.not) (hw : RS gs n (n + k) 0 w)
    (hwn : n ≤ w) (hgw : gs[w - n]? = some gw) (hopw : gw.op = GateOp.and ∨ gw.op = GateOp.or)
    (hin : gw.inputs = [m1, m2]) (hm1w : m1 < w) (hm2w : m2 < w)
    (hm1 : n ≤ m1) (hg1 : gs[m1 - n]? = some g1) (hop1 : g1.op = GateOp.not) (ha : RS gs n m1 0 a)
    (hm2 : n ≤ m2) (hg2 : gs[m2 - n]? = some g2) (hop2 : g2.op = GateOp.not) (hb : RS gs n m2 0 b) :
    ∀ x j, V (gs.set k ⟨dop gw.op, [a, b]⟩) n x (fun _ => none) j = V gs n x (fun _ => none) j := by
  apply V_set_same gs n k g _ hg
  intro X
  have hwk : w < n + k := RS_lt hw
  have hak : a < n + k := by have := RS_lt ha; omega
  have hbk : b < n + k := by have := RS_lt hb; omega
  have e0 : gv g (n + k) (V gs n X (fun _ => none)) = V gs n X (fun _ => none) (n + k) := by
    rw [V_gate (g := g) rfl (by omega) (by simpa using hg)]
  rw [e0, V_not hg hop hw rfl]
  have ew : V gs n X (fun _ => none) w = gw.op.eval [V gs n X (fun _ => none) m1, V gs n X (fun _ => none) m2] := by
    rw [V_gate (g := gw) rfl (by omega) hgw]
    simp [gv, hin, hm1w, hm2w]
  have e1 : V gs n X (fun _ => none) m1 = !(V gs n X (fun _ => none) a) := by
    have := V_not (x := X) (ov := fun _ => none) hg1 hop1 (by rwa [show n + (m1 - n) = m1 by omega]) rfl
    rwa [show n + (m1 - n) = m1 by omega] at this
  have e2 : V gs n X (fun _ => none) m2 = !(V gs n X (fun _ => none) b) := by
    have := V_not (x := X) (ov := fun _ => none) hg2 hop2 (by rwa [show n + (m2 - n) = m2 by omega]) rfl
    rwa [show n + (m2 - n) = m2 by omega] at this
  rw [ew, e1, e2]
  simp only [gv, List.map_cons, List.map_nil, hak, hbk, ite_true]
  rcases hopw with h | h <;> rw [h] <;>
    cases V gs n X (fun _ => none) a <;> cases V gs n X (fun _ => none) b <;> rfl

theorem demorgan_step (C : Circuit) (n k w m1 m2 a b : ℕ) (g gw g1 g2 : Gate)
    (hg : C.gates[k]? = some g) (hop : g.op = GateOp.not) (hw : RS C.gates n (n + k) 0 w)
    (hwn : n ≤ w) (hgw : C.gates[w - n]? = some gw) (hopw : gw.op = GateOp.and ∨ gw.op = GateOp.or)
    (hin : gw.inputs = [m1, m2]) (hm1w : m1 < w) (hm2w : m2 < w)
    (hm1 : n ≤ m1) (hg1 : C.gates[m1 - n]? = some g1) (hop1 : g1.op = GateOp.not) (ha : RS C.gates n m1 0 a)
    (hm2 : n ≤ m2) (hg2 : C.gates[m2 - n]? = some g2) (hop2 : g2.op = GateOp.not) (hb : RS C.gates n m2 0 b) :
    (setGate C k ⟨dop gw.op, [a, b]⟩).size = C.size ∧
    nn (setGate C k ⟨dop gw.op, [a, b]⟩).gates + 1 = nn C.gates ∧
    (dop gw.op = GateOp.and ∨ dop gw.op = GateOp.or) ∧
    ∀ x : Fin n → Bool, (setGate C k ⟨dop gw.op, [a, b]⟩).eval (List.ofFn x) = C.eval (List.ofFn x) := by
  have hd : dop gw.op = GateOp.and ∨ dop gw.op = GateOp.or := by
    rcases hopw with h | h <;> rw [h] <;> simp [dop]
  refine ⟨setGate_size _ _ _, ?_, hd, ?_⟩
  · exact nn_set C.gates k g _ hg (by simp [hop, isNotOp]) (by rcases hd with h | h <;> simp [h, isNotOp])
  · intro x
    rw [eval_eq_V, eval_eq_V]
    exact demorgan C.gates n k w m1 m2 a b g gw g1 g2 hg hop hw hwn hgw hopw hin hm1w hm2w hm1 hg1 hop1 ha
      hm2 hg2 hop2 hb (ext x) C.output

end W4

namespace W4

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity W3

open Classical

theorem ess_false {n : ℕ} {f : (Fin n → Bool) → Bool} {i : Fin n}
    (hess : ∃ x, f x ≠ f (Function.update x i (!x i))) :
    ∃ x, x i = false ∧ f x ≠ f (Function.update x i true) := by
  obtain ⟨x, hx⟩ := hess
  cases hxi : x i
  · rw [hxi] at hx; exact ⟨x, hxi, hx⟩
  · rw [hxi] at hx
    refine ⟨Function.update x i false, by simp, ?_⟩
    have hup : Function.update (Function.update x i false) i true = x := by
      funext j; by_cases hj : j = i
      · subst hj; simp [hxi]
      · simp [Function.update_apply, hj]
    rw [hup]; exact fun h => hx h.symm

theorem le_update {n : ℕ} (x : Fin n → Bool) (i : Fin n) : x ≤ Function.update x i true := by
  intro j; by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_apply, hj]

theorem anti_false {n : ℕ} (f : (Fin n → Bool) → Bool) (hmono : Monotone f) (i : Fin n)
    (hess : ∃ x, f x ≠ f (Function.update x i (!x i)))
    (key : ∀ x : Fin n → Bool, x i = false → f (Function.update x i true) ≤ f x) : False := by
  obtain ⟨x, hxi, hx⟩ := ess_false hess
  exact hx (le_antisymm (hmono (le_update x i)) (key x hxi))

theorem up_i {gs : List Gate} {n : ℕ}
    (hops : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (x : Fin n → Bool) (i : Fin n) (w : ℕ)
    (hfree : ∀ y g', Rch gs n w y → n ≤ y → gs[y - n]? = some g' → g'.op = GateOp.not →
      ¬ Rch gs n y i.val) :
    V gs n (ext x) (fun _ => none) w ≤ V gs n (ext (Function.update x i true)) (fun _ => none) w := by
  have hX1 : ext (Function.update x i true) = Function.update (ext x) i.val true := ext_update x i true
  have hXle : ∀ j, ext x j ≤ ext (Function.update x i true) j := by
    intro j
    rw [hX1]
    by_cases hj : j = i.val
    · subst hj; simp [Function.update_apply]
    · simp [Function.update_apply, hj]
  have hagree : ∀ j, j ≠ i.val → ext (Function.update x i true) j = ext x j := by
    intro j hj; rw [hX1]; simp [Function.update_apply, hj]
  apply V_mono gs n hops _ _ _ _ hXle (fun _ => Iff.rfl) (fun _ _ _ h => by cases h)
  intro y hy g' hyn hg' hop' _
  apply V_indep gs n _ _ _ _ (fun _ => False)
  intro z hz
  refine ⟨fun h => h.elim, rfl, fun _ _ => ?_⟩
  have hzi : z ≠ i.val := by
    rintro rfl; exact hfree y g' (RB_rch hy) hyn hg' hop' hz
  exact (hagree z hzi).symm

theorem frc2_apply (A B : ℕ) (a b : Bool) (y : ℕ) (hAB : A ≠ B) :
    frc (frc (fun _ => none) A a) B b y =
      if y = B then some b else if y = A then some a else none := by
  by_cases h1 : y = B
  · subst h1; simp [frc]
  · by_cases h2 : y = A
    · subst h2; simp [frc, h1]
    · simp [frc, h1, h2]

theorem par2 {gs : List Gate} {n out : ℕ}
    (hops : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (f : (Fin n → Bool) → Bool) (hf : ∀ x, V gs n (ext x) (fun _ => none) out = f x)
    (hmono : Monotone f) (i : Fin n) (hess : ∃ x, f x ≠ f (Function.update x i (!x i)))
    (kN kM : ℕ) (gN gM : Gate) (hgN : gs[kN]? = some gN) (hopN : gN.op = GateOp.not)
    (hgM : gs[kM]? = some gM) (hopM : gM.op = GateOp.not)
    (honly : ∀ k g, gs[k]? = some g → g.op = GateOp.not → k = kN ∨ k = kM) (hMN : kM < kN)
    (w m : ℕ) (hw : RS gs n (n + kN) 0 w) (hm : RS gs n (n + kM) 0 m)
    (hcut : ¬ RB gs n (fun y => y = n + kN ∨ y = n + kM) out i.val)
    (hfw : ∀ y g', Rch gs n w y → n ≤ y → gs[y - n]? = some g' → g'.op = GateOp.not → ¬ Rch gs n y i.val)
    (hfm : ∀ y g', Rch gs n m y → n ≤ y → gs[y - n]? = some g' → g'.op = GateOp.not → ¬ Rch gs n y i.val) :
    False := by
  apply anti_false f hmono i hess
  intro x hxi
  have hX1 : ext (Function.update x i true) = Function.update (ext x) i.val true := ext_update x i true
  have hagree : ∀ j, j ≠ i.val → ext (Function.update x i true) j = ext x j := by
    intro j hj; rw [hX1]; simp [Function.update_apply, hj]
  set X := ext x
  set X1 := ext (Function.update x i true)
  have hwl := up_i hops x i w hfw
  have hml := up_i hops x i m hfm
  have hAB : n + kM ≠ n + kN := by omega
  let ov : Bool → Bool → ℕ → Option Bool := fun a b => frc (frc (fun _ => none) (n + kN) a) (n + kM) b
  have E : ∀ Y, V gs n Y (fun _ => none) out =
      V gs n Y (ov (!V gs n Y (fun _ => none) w) (!V gs n Y (fun _ => none) m)) out := by
    intro Y
    have e1 : V gs n Y (fun _ => none) (n + kN) = !V gs n Y (fun _ => none) w := V_not hgN hopN hw rfl
    have e2 : V gs n Y (fun _ => none) (n + kM) = !V gs n Y (fun _ => none) m := V_not hgM hopM hm rfl
    have e3 : V gs n Y (frc (fun _ => none) (n + kN) (V gs n Y (fun _ => none) (n + kN))) (n + kM) =
        V gs n Y (fun _ => none) (n + kM) := V_frc_above gs n Y _ _ _ (by omega)
    rw [← e1, ← e2, ← V_frc_self gs n Y (fun _ => none) (n + kN) out, ← e3,
      V_frc_self gs n Y _ (n + kM) out]
  have hNle : (!V gs n X1 (fun _ => none) w) ≤ (!V gs n X (fun _ => none) w) := by
    revert hwl; cases V gs n X (fun _ => none) w <;> cases V gs n X1 (fun _ => none) w <;> decide
  have hMle : (!V gs n X1 (fun _ => none) m) ≤ (!V gs n X (fun _ => none) m) := by
    revert hml; cases V gs n X (fun _ => none) m <;> cases V gs n X1 (fun _ => none) m <;> decide
  have hov : ∀ a b y, ov a b y = if y = n + kM then some b else if y = n + kN then some a else none :=
    fun a b y => frc2_apply _ _ a b y (by omega)
  rw [← hf, ← hf, E X1, E X]
  set a1 := !V gs n X1 (fun _ => none) w
  set b1 := !V gs n X1 (fun _ => none) m
  set a0 := !V gs n X (fun _ => none) w
  set b0 := !V gs n X (fun _ => none) m
  have s2 : V gs n X1 (ov a1 b1) out = V gs n X (ov a1 b1) out := by
    apply V_indep gs n X1 X _ _ (fun y => y = n + kN ∨ y = n + kM)
    intro y hy
    refine ⟨fun h => ?_, rfl, fun hno _ => ?_⟩
    · rw [hov]; rcases h with rfl | rfl
      · simp [show n + kN ≠ n + kM by omega]; split_ifs <;> simp
      · simp
    · have hyi : y ≠ i.val := by rintro rfl; exact hcut hy
      exact hagree y hyi
  rw [s2]
  apply V_mono gs n hops X X _ _ (fun _ => le_rfl)
  · intro y; rw [hov, hov]; split_ifs <;> simp
  · intro y b b' h h'
    rw [hov] at h h'
    split_ifs at h h' with h1 h2
    · cases h; cases h'; exact hMle
    · cases h; cases h'; exact hNle
  · intro y _ g' hyn hg' hop' hyo
    rw [hov] at hyo
    rcases honly (y - n) g' hg' hop' with h | h
    · rw [if_neg (by omega), if_pos (by omega)] at hyo; cases hyo
    · rw [if_pos (by omega)] at hyo; cases hyo

theorem bc {gs : List Gate} {n out : ℕ}
    (f : (Fin n → Bool) → Bool) (hf : ∀ x, V gs n (ext x) (fun _ => none) out = f x)
    (hmono : Monotone f) (w : ℕ) (i k : Fin n)
    (hessi : ∃ x, f x ≠ f (Function.update x i (!x i))) (hessk : ∃ x, f x ≠ f (Function.update x k (!x k)))
    (hiw : Rch gs n w i.val) (hkw : Rch gs n w k.val)
    (hcut : ∀ j, j < n → Rch gs n w j → ¬ RB gs n (fun y => y = w) out j)
    (hup : ∀ x : Fin n → Bool, x i = false →
      V gs n (ext x) (fun _ => none) w ≤ V gs n (ext (Function.update x i true)) (fun _ => none) w)
    (hdn : ∀ x : Fin n → Bool, x k = false →
      V gs n (ext (Function.update x k true)) (fun _ => none) w ≤ V gs n (ext x) (fun _ => none) w) :
    False := by
  let Φ : Bool → (Fin n → Bool) → Bool := fun β x => V gs n (ext x) (frc (fun _ => none) w β) out
  let wv : (Fin n → Bool) → Bool := fun x => V gs n (ext x) (fun _ => none) w
  have hfΦ : ∀ x, f x = Φ (wv x) x := fun x => by
    simp only [Φ, wv]; rw [V_frc_self, hf]
  have hΦ : ∀ β x y, (∀ j : Fin n, ¬ Rch gs n w j.val → x j = y j) → Φ β x = Φ β y := by
    intro β x y h
    apply V_indep gs n _ _ _ _ (fun t => t = w)
    intro t ht
    refine ⟨fun h' => by subst h'; simp [frc], rfl, fun hno htn => ?_⟩
    have htw : t ≠ w := by rintro rfl; simp [frc] at hno
    have : ¬ Rch gs n w t := fun hr => hcut t htn hr ht
    simp only [ext, htn, dif_pos]
    exact h ⟨t, htn⟩ this
  have hW : ∀ x y, (∀ j : Fin n, Rch gs n w j.val → x j = y j) → wv x = wv y := by
    intro x y h
    apply V_indep gs n _ _ _ _ (fun _ => False)
    intro t ht
    refine ⟨fun h' => h'.elim, rfl, fun _ htn => ?_⟩
    simp only [ext, htn, dif_pos]
    exact h ⟨t, htn⟩ (RB_rch ht)
  have hupd : ∀ (x : Fin n → Bool) (j : Fin n), j ≠ i → Function.update x i true j = x j :=
    fun x j hj => by simp [Function.update_apply, hj]

  obtain ⟨x, hxi, hx⟩ := ess_false hessi
  have hxx : ∀ β, Φ β (Function.update x i true) = Φ β x := fun β =>
    hΦ β _ _ (fun j hj => hupd x j (by rintro rfl; exact hj hiw))
  have w1 : wv x ≠ wv (Function.update x i true) := by
    intro h; apply hx; rw [hfΦ, hfΦ, ← h, hxx]
  have hwx := hup x hxi
  have wx0 : wv x = false ∧ wv (Function.update x i true) = true := by
    revert w1 hwx; simp only [wv]; cases V gs n (ext x) (fun _ => none) w <;>
      cases V gs n (ext (Function.update x i true)) (fun _ => none) w <;> decide
  have fx := hmono (le_update x i)
  rw [hfΦ, hfΦ, wx0.1, wx0.2, hxx] at fx
  have hx' := hx
  rw [hfΦ, hfΦ, wx0.1, wx0.2, hxx] at hx'
  have Φx : Φ false x = false ∧ Φ true x = true := by
    revert fx hx'; cases Φ false x <;> cases Φ true x <;> decide

  obtain ⟨y, hyk, hy⟩ := ess_false hessk
  have hupk : ∀ (j : Fin n), j ≠ k → Function.update y k true j = y j :=
    fun j hj => by simp [Function.update_apply, hj]
  have hdy := hdn y hyk
  have hyy : ∀ β, Φ β (Function.update y k true) = Φ β y := fun β =>
    hΦ β _ _ (fun j hj => hupk j (by rintro rfl; exact hj hkw))
  have w2 : wv y ≠ wv (Function.update y k true) := by
    intro h; apply hy; rw [hfΦ, hfΦ, ← h, hyy]
  have wy : wv y = true ∧ wv (Function.update y k true) = false := by
    revert w2 hdy; simp only [wv]; cases V gs n (ext y) (fun _ => none) w <;>
      cases V gs n (ext (Function.update y k true)) (fun _ => none) w <;> decide
  have fy := hmono (le_update y k)
  rw [hfΦ, hfΦ, wy.1, wy.2, hyy] at fy
  have hy' := hy
  rw [hfΦ, hfΦ, wy.1, wy.2, hyy] at hy'
  have Φy : Φ true y = false ∧ Φ false y = true := by
    revert fy hy'; cases Φ false y <;> cases Φ true y <;> decide

  let z : Fin n → Bool := fun j => if Rch gs n w j.val then x j else y j
  have hzi : z i = false := by simp only [z, if_pos hiw]; exact hxi
  have wz : wv z = false := (hW _ _ (fun j hj => by simp only [z, if_pos hj])).trans wx0.1
  have wzi : wv (Function.update z i true) = true := by
    refine (hW _ (Function.update x i true) ?_).trans wx0.2
    intro j hj
    by_cases hji : j = i
    · subst hji; simp
    · rw [hupd z j hji, hupd x j hji]; simp only [z, if_pos hj]
  have Φz : ∀ β, Φ β z = Φ β y := fun β => hΦ β _ _ (fun j hj => by simp only [z, if_neg hj])
  have Φzi : ∀ β, Φ β (Function.update z i true) = Φ β y := fun β =>
    hΦ β _ _ (fun j hj => by
      rw [hupd z j (by rintro rfl; exact hj hiw)]; simp only [z, if_neg hj])
  have := hmono (le_update z i)
  rw [hfΦ, hfΦ, wz, wzi, Φz, Φzi, Φy.1, Φy.2] at this
  exact absurd this (by decide)

theorem RS_congr {gs gs' : List Gate} {n y p j : ℕ} (h : gs'[y - n]? = gs[y - n]?) :
    RS gs' n y p j ↔ RS gs n y p j := by
  simp only [RS, h]

theorem RB_congr {gs gs' : List Gate} {n : ℕ} {B : ℕ → Prop}
    (hs : ∀ y, ¬ B y → n ≤ y → gs'[y - n]? = gs[y - n]?) {v j : ℕ} (h : RB gs n B v j) : RB gs' n B v j := by
  induction h with
  | refl => exact RB.refl
  | step _ hb hs' ih => exact RB.step ih hb ((RS_congr (hs _ hb hs'.1)).2 hs')

theorem V_congr_gs {gs gs' : List Gate} {n : ℕ} (X : ℕ → Bool) (ov : ℕ → Option Bool) (B : ℕ → Prop)
    (hB : ∀ y, B y → ov y ≠ none) :
    ∀ j, (∀ y, RB gs n B j y → ov y = none → n ≤ y → gs'[y - n]? = gs[y - n]?) →
      V gs' n X ov j = V gs n X ov j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro H
  rw [V_eq gs' n X ov j, V_eq gs n X ov j]
  rcases hoj : ov j with _ | b
  · simp only
    split_ifs with hjn
    · rfl
    · have hgj := H j RB.refl hoj (by omega)
      rw [hgj]
      rcases hg : gs[j - n]? with _ | g
      · rfl
      · apply gv_congr_reads gs n j g (by omega) hg
        intro p i hs
        have hBj : ¬ B j := fun h => hB j h hoj
        exact ih i (RS_lt hs) (fun y hy => H y (RB_trans (RB_one hBj hs) hy))
  · rfl

theorem first_hit {gs : List Gate} {n : ℕ} (B : ℕ → Prop) {out j : ℕ} (h : Rch gs n out j) :
    RB gs n B out j ∨ ∃ b, B b ∧ RB gs n B out b ∧ Rch gs n b j := by
  induction h with
  | refl => exact Or.inl RB.refl
  | @step y p j _ _ hs ih =>
    rcases ih with h | ⟨b, hb, h1, h2⟩
    · by_cases hy : B y
      · exact Or.inr ⟨y, hy, h, rch_one hs⟩
      · exact Or.inl (RB.step h hy hs)
    · exact Or.inr ⟨b, hb, h1, RB.step h2 (fun h => h) hs⟩

theorem rch_top {gs : List Gate} {n : ℕ} (B : ℕ → Prop) {out N : ℕ} (h : Rch gs n out N)
    (hB : ∀ b, B b → b ≠ N → ¬ Rch gs n b N) : RB gs n B out N := by
  rcases first_hit B h with h | ⟨b, hb, h1, h2⟩
  · exact h
  · by_cases hbN : b = N
    · subst hbN; exact h1
    · exact absurd h2 (hB b hb hbN)

theorem set_ne {gs : List Gate} {n k y : ℕ} (g' : Gate) (hy : y ≠ n + k) (hyn : n ≤ y) :
    (gs.set k g')[y - n]? = gs[y - n]? :=
  List.getElem?_set_ne (by omega)

theorem RB_set {gs : List Gate} {n k : ℕ} (g' : Gate) {B : ℕ → Prop} (hB : B (n + k)) {v j : ℕ}
    (h : RB gs n B v j) : RB (gs.set k g') n B v j :=
  RB_congr (fun y hy hyn => set_ne g' (fun e => hy (e ▸ hB)) hyn) h

theorem RB_unset {gs : List Gate} {n k : ℕ} (g' : Gate) {B : ℕ → Prop} (hB : B (n + k)) {v j : ℕ}
    (h : RB (gs.set k g') n B v j) : RB gs n B v j :=
  RB_congr (fun y hy hyn => (set_ne g' (fun e => hy (e ▸ hB)) hyn).symm) h

end W4

namespace W4

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity W3

open Classical

def Better (n : ℕ) (C C' : Circuit) : Prop :=
  FanInTwo C' ∧ C'.size = C.size ∧ nn C'.gates < nn C.gates ∧
    ∀ x : Fin n → Bool, C'.eval (List.ofFn x) = C.eval (List.ofFn x)

theorem nn_set_up : ∀ (gs : List Gate) (k : ℕ) (g g' : Gate), gs[k]? = some g → isNotOp g.op = false →
    isNotOp g'.op = true → nn (gs.set k g') = nn gs + 1
  | [], _, _, _, h, _, _ => by simp at h
  | a :: gs, 0, g, g', h, hg, hg' => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [nn, List.countP_cons, hg, hg']
  | a :: gs, k + 1, g, g', h, hg, hg' => by
    simp only [List.getElem?_cons_succ] at h
    have := nn_set_up gs k g g' h hg hg'
    simp only [nn, List.set_cons_succ, List.countP_cons] at this ⊢
    omega

theorem fan_set {C : Circuit} (hC : FanInTwo C) (k : ℕ) (g' : Gate)
    (hg' : g'.op = GateOp.and ∨ g'.op = GateOp.or ∨ g'.op = GateOp.not) (hl : g'.inputs.length ≤ 2) :
    FanInTwo (setGate C k g') := by
  intro g2 hg2
  simp only [setGate] at hg2
  rcases List.mem_or_eq_of_mem_set hg2 with h | h
  · exact hC g2 h
  · subst h
    refine ⟨?_, hl⟩
    rcases hg' with h | h | h <;> simp [h]

theorem const_step {n : ℕ} (C : Circuit) (hC : FanInTwo C) (k : ℕ) (g : Gate) (hg : C.gates[k]? = some g)
    (hop : g.op = GateOp.not) (c : Bool)
    (h : ∀ x : Fin n → Bool, V C.gates n (ext x) (frc (fun _ => none) (n + k) c) C.output =
      V C.gates n (ext x) (fun _ => none) C.output) :
    Better n C (setGate C k (constGate c)) := by
  refine ⟨fan_set hC k _ (by cases c <;> simp [constGate]) (by cases c <;> simp [constGate]),
    setGate_size _ _ _, ?_, ?_⟩
  · have := nn_set C.gates k g (constGate c) hg ((isNotOp_iff _).2 hop) (by cases c <;> rfl)
    simp only [setGate]; omega
  · intro x
    rw [eval_eq_V, eval_eq_V]
    simp only [setGate]
    rw [V_set_const C.gates n _ k c (lt_of_getElem_some hg)]
    exact h x

theorem copy_step {n : ℕ} (C : Circuit) (hC : FanInTwo C) (k : ℕ) (g : Gate) (hg : C.gates[k]? = some g)
    (hop : g.op = GateOp.not) (j : ℕ) (hj : j < n + k)
    (h : ∀ X : ℕ → Bool, V C.gates n X (fun _ => none) (n + k) = V C.gates n X (fun _ => none) j) :
    Better n C (setGate C k ⟨GateOp.and, [j]⟩) := by
  refine ⟨fan_set hC k _ (by simp) (by simp), setGate_size _ _ _, ?_, ?_⟩
  · have := nn_set C.gates k g ⟨GateOp.and, [j]⟩ hg ((isNotOp_iff _).2 hop) rfl
    simp only [setGate]; omega
  · intro x
    rw [eval_eq_V, eval_eq_V]
    simp only [setGate]
    apply V_set_same C.gates n k g _ hg
    intro X
    have e0 : gv g (n + k) (V C.gates n X (fun _ => none)) = V C.gates n X (fun _ => none) (n + k) := by
      rw [V_gate (g := g) rfl (by omega) (by simpa using hg)]
    rw [e0, h X]
    simp [gv, GateOp.eval, hj]

theorem dm_step {n : ℕ} (C : Circuit) (hC : FanInTwo C) (k w m1 m2 a b : ℕ) (g gw g1 g2 : Gate)
    (hg : C.gates[k]? = some g) (hop : g.op = GateOp.not) (hw : RS C.gates n (n + k) 0 w)
    (hwn : n ≤ w) (hgw : C.gates[w - n]? = some gw) (hopw : gw.op = GateOp.and ∨ gw.op = GateOp.or)
    (hin : gw.inputs = [m1, m2]) (hm1w : m1 < w) (hm2w : m2 < w)
    (hm1 : n ≤ m1) (hg1 : C.gates[m1 - n]? = some g1) (hop1 : g1.op = GateOp.not) (ha : RS C.gates n m1 0 a)
    (hm2 : n ≤ m2) (hg2 : C.gates[m2 - n]? = some g2) (hop2 : g2.op = GateOp.not) (hb : RS C.gates n m2 0 b) :
    ∃ C', Better n C C' := by
  obtain ⟨h1, h2, h3, h4⟩ := demorgan_step C n k w m1 m2 a b g gw g1 g2 hg hop hw hwn hgw hopw hin hm1w hm2w
    hm1 hg1 hop1 ha hm2 hg2 hop2 hb
  refine ⟨_, fan_set hC k _ (by rcases h3 with h | h <;> simp [h]) (by simp), h1, by omega, h4⟩

theorem dop_and_or (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) :
    dop op = GateOp.and ∨ dop op = GateOp.or := by
  rcases hop with h | h <;> subst h <;> simp [dop]

theorem push_V (gs : List Gate) (n out kN kw kM c m : ℕ) (gN gw gM : Gate)
    (hgN : gs[kN]? = some gN) (hopN : gN.op = GateOp.not) (hw : RS gs n (n + kN) 0 (n + kw))
    (hgw : gs[kw]? = some gw) (hopw : gw.op = GateOp.and ∨ gw.op = GateOp.or)
    (hin : gw.inputs = [c, n + kM] ∨ gw.inputs = [n + kM, c])
    (hgM : gs[kM]? = some gM) (hopM : gM.op = GateOp.not) (hm : RS gs n (n + kM) 0 m)
    (hcw : c < n + kw) (hMw : kM < kw)
    (hNl : Rch gs n out (n + kN)) (hwu : Uniq gs n out (n + kw)) (hMu : Uniq gs n out (n + kM)) :
    ∀ X, V (((gs.set kw ⟨GateOp.not, [c]⟩).set kN ⟨dop gw.op, [n + kw, m]⟩).set kM ⟨GateOp.or, []⟩) n X
      (fun _ => none) out = V gs n X (fun _ => none) out := by
  intro X
  set gs3 := ((gs.set kw ⟨GateOp.not, [c]⟩).set kN ⟨dop gw.op, [n + kw, m]⟩).set kM ⟨GateOp.or, []⟩
  have hwN : n + kw < n + kN := RS_lt hw
  have hmM : m < n + kM := RS_lt hm
  have hkN : kN < gs.length := lt_of_getElem_some hgN
  have hkw : kw < gs.length := lt_of_getElem_some hgw
  have hwl : Rch gs n out (n + kw) := RB.step hNl (fun h => h) hw
  have hNo : n + kN ≤ out := RB_le hNl

  obtain ⟨pM, hpM, pc, hpc, hpne⟩ : ∃ pM, RS gs n (n + kw) pM (n + kM) ∧ ∃ pc, RS gs n (n + kw) pc c ∧ pM ≠ pc := by
    have base : ∀ p j, gw.inputs[p]? = some j → j < n + kw → RS gs n (n + kw) p j := by
      intro p j hp hj
      refine ⟨by omega, gw, by simpa using hgw, hp, hj, Or.inr ?_⟩
      rcases hopw with h | h <;> rw [h] <;> simp
    rcases hin with h | h
    · exact ⟨1, base 1 _ (by simp [h]) (by omega), 0, base 0 _ (by simp [h]) hcw, by omega⟩
    · exact ⟨0, base 0 _ (by simp [h]) (by omega), 1, base 1 _ (by simp [h]) hcw, by omega⟩
  have hMl : Rch gs n out (n + kM) := RB.step hwl (fun h => h) hpM

  have hcM : ¬ Rch gs n c (n + kM) := by
    intro h
    cases h with
    | refl =>
      have := hMu _ _ _ _ ⟨hwl, hpM⟩ ⟨hwl, hpc⟩
      exact hpne this.2
    | @step y p _ hy _ hs =>
      have hyl : Rch gs n out y := RB_trans (RB.step hwl (fun h => h) hpc) hy
      have := (hMu _ _ _ _ ⟨hyl, hs⟩ ⟨hwl, hpM⟩).1
      have := RB_le hy
      omega

  have hnw : ¬ RB gs n (fun y => y = n + kN) out (n + kw) := by
    intro h
    cases h with
    | refl => omega
    | @step y p _ hy hyN hs =>
      exact hyN (hwu _ _ _ _ ⟨RB_rch hy, hs⟩ ⟨hNl, hw⟩).1
  have hnM : ¬ RB gs n (fun y => y = n + kN) out (n + kM) := by
    intro h
    cases h with
    | refl => omega
    | @step y p _ hy hyN hs =>
      have := (hMu _ _ _ _ ⟨RB_rch hy, hs⟩ ⟨hwl, hpM⟩).1
      subst this
      exact hnw hy
  have hset : ∀ y, n ≤ y → y ≠ n + kw → y ≠ n + kN → y ≠ n + kM → gs3[y - n]? = gs[y - n]? := by
    intro y hyn h1 h2 h3
    simp only [gs3]
    rw [set_ne _ h3 hyn, set_ne _ h2 hyn, set_ne _ h1 hyn]

  have e5 : ∀ b, V gs3 n X (frc (fun _ => none) (n + kN) b) out = V gs n X (frc (fun _ => none) (n + kN) b) out := by
    intro b
    apply V_congr_gs X _ (fun y => y = n + kN) (fun y hy => by subst hy; simp [frc])
    intro y hy hno hyn
    have hyN : y ≠ n + kN := by rintro rfl; simp [frc] at hno
    exact hset y hyn (by rintro rfl; exact hnw hy) hyN (by rintro rfl; exact hnM hy)

  have ec : V gs3 n X (fun _ => none) c = V gs n X (fun _ => none) c := by
    apply V_congr_gs X _ (fun _ => False) (fun _ h => h.elim)
    intro y hy _ hyn
    have := RB_le hy
    exact hset y hyn (by omega) (by omega) (by rintro rfl; exact hcM (RB_rch hy))
  have em : V gs3 n X (fun _ => none) m = V gs n X (fun _ => none) m := by
    apply V_congr_gs X _ (fun _ => False) (fun _ h => h.elim)
    intro y hy _ hyn
    have := RB_le hy
    exact hset y hyn (by omega) (by omega) (by omega)
  have g3N : gs3[kN]? = some ⟨dop gw.op, [n + kw, m]⟩ := by
    simp only [gs3]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp; omega)]
  have g3w : gs3[kw]? = some ⟨GateOp.not, [c]⟩ := by
    simp only [gs3]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_self hkw]
  have vw : V gs3 n X (fun _ => none) (n + kw) = !V gs n X (fun _ => none) c := by
    rw [V_gate (g := ⟨GateOp.not, [c]⟩) rfl (by omega) (by simpa using g3w), ← ec]
    simp [gv, GateOp.eval, hcw]
  have vN3 : V gs3 n X (fun _ => none) (n + kN) =
      (dop gw.op).eval [!V gs n X (fun _ => none) c, V gs n X (fun _ => none) m] := by
    rw [V_gate (g := ⟨dop gw.op, [n + kw, m]⟩) rfl (by omega) (by simpa using g3N), ← vw, ← em]
    simp [gv, hwN, show m < n + kN by omega]
  have vN : V gs n X (fun _ => none) (n + kN) = !(V gs n X (fun _ => none) (n + kw)) := V_not hgN hopN hw rfl
  have vM : V gs n X (fun _ => none) (n + kM) = !(V gs n X (fun _ => none) m) := V_not hgM hopM hm rfl
  have vW : V gs n X (fun _ => none) (n + kw) =
      gw.op.eval (gw.inputs.map fun i => if i < n + kw then V gs n X (fun _ => none) i else false) := by
    rw [V_gate (g := gw) rfl (by omega) (by simpa using hgw)]; rfl
  have eN : V gs3 n X (fun _ => none) (n + kN) = V gs n X (fun _ => none) (n + kN) := by
    rw [vN3, vN, vW]
    rcases hin with h | h <;> rw [h] <;>
      simp only [List.map_cons, List.map_nil, hcw, show n + kM < n + kw by omega, ite_true, vM] <;>
      rcases hopw with h' | h' <;> rw [h'] <;> simp only [dop] <;>
      cases V gs n X (fun _ => none) c <;> cases V gs n X (fun _ => none) m <;> rfl
  rw [← V_frc_self gs3 n X _ (n + kN) out, eN, e5, V_frc_self]

theorem push_step {n : ℕ} (C : Circuit) (hC : FanInTwo C) (kN kw kM c m : ℕ) (gN gw gM : Gate)
    (hgN : C.gates[kN]? = some gN) (hopN : gN.op = GateOp.not) (hw : RS C.gates n (n + kN) 0 (n + kw))
    (hgw : C.gates[kw]? = some gw) (hopw : gw.op = GateOp.and ∨ gw.op = GateOp.or)
    (hin : gw.inputs = [c, n + kM] ∨ gw.inputs = [n + kM, c])
    (hgM : C.gates[kM]? = some gM) (hopM : gM.op = GateOp.not) (hm : RS C.gates n (n + kM) 0 m)
    (hcw : c < n + kw) (hMw : kM < kw)
    (hNl : Rch C.gates n C.output (n + kN)) (hwu : Uniq C.gates n C.output (n + kw))
    (hMu : Uniq C.gates n C.output (n + kM)) : ∃ C', Better n C C' := by
  have hwN : n + kw < n + kN := RS_lt hw
  have hkN : kN < C.gates.length := lt_of_getElem_some hgN
  have hkw : kw < C.gates.length := lt_of_getElem_some hgw
  have hkM : kM < C.gates.length := lt_of_getElem_some hgM
  set C1 := setGate C kw ⟨GateOp.not, [c]⟩
  set C2 := setGate C1 kN ⟨dop gw.op, [n + kw, m]⟩
  set C3 := setGate C2 kM ⟨GateOp.or, []⟩
  refine ⟨C3, ?_, ?_, ?_, ?_⟩
  · exact fan_set (fan_set (fan_set hC _ _ (by simp) (by simp)) _ _
      (by rcases dop_and_or _ hopw with h | h <;> simp [h]) (by simp)) _ _ (by simp) (by simp)
  · simp only [C3, C2, C1, setGate_size]
  · have h1 := nn_set_up C.gates kw gw ⟨GateOp.not, [c]⟩ hgw
      (by rcases hopw with h | h <;> simp [h, isNotOp]) rfl
    have g1N : C1.gates[kN]? = some gN := by
      simp only [C1, setGate]; rw [List.getElem?_set_ne (by omega)]; exact hgN
    have h2 := nn_set C1.gates kN gN ⟨dop gw.op, [n + kw, m]⟩ g1N ((isNotOp_iff _).2 hopN)
      (by rcases dop_and_or _ hopw with h | h <;> simp [h, isNotOp])
    have g2M : C2.gates[kM]? = some gM := by
      simp only [C2, C1, setGate]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact hgM
    have h3 := nn_set C2.gates kM gM ⟨GateOp.or, []⟩ g2M ((isNotOp_iff _).2 hopM) rfl
    simp only [C3, C2, C1, setGate] at h1 h2 h3 ⊢
    omega
  · intro x
    rw [eval_eq_V, eval_eq_V]
    exact push_V C.gates n C.output kN kw kM c m gN gw gM hgN hopN hw hgw hopw hin hgM hopM hm hcw hMw
      hNl hwu hMu (ext x)

end W4

namespace W4

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity W3

open Classical

def andNil : Gate := ⟨GateOp.and, []⟩

theorem sOut_nil {gs : List Gate} {n k : ℕ} (h : gs[k]? = some andNil) : sOut gs n k = ∅ := by
  ext p
  simp only [sOut, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
  rintro _ ⟨j, hj⟩
  obtain ⟨g, hg, hp, _⟩ := RS_gate hj
  rw [h] at hg; cases hg; simp [andNil] at hp

theorem getElem_set_cases {gs : List Gate} {k j : ℕ} {g' g : Gate} (h : (gs.set k g')[j]? = some g) :
    (j = k ∧ g = g') ∨ (j ≠ k ∧ gs[j]? = some g) := by
  by_cases hjk : j = k
  · subst hjk
    left
    have hl : j < gs.length := by
      have := lt_of_getElem_some h; simpa using this
    rw [List.getElem?_set_self hl] at h
    exact ⟨rfl, (Option.some.inj h).symm⟩
  · right; rw [List.getElem?_set_ne (Ne.symm hjk)] at h; exact ⟨hjk, h⟩

theorem mem_getElem {gs : List Gate} {g : Gate} (h : g ∈ gs) : ∃ k : ℕ, gs[k]? = some g := by
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 h
  exact ⟨k, by rw [List.getElem?_eq_getElem hk, e]⟩

theorem out_lt {gs : List Gate} {n out y : ℕ} (h : Rch gs n out y) (hy : y < n + gs.length) :
    out < n + gs.length := by
  rcases RB_head h with h' | ⟨p, c, _, hs', _⟩
  · omega
  · have := RS_k_lt hs'; have := hs'.1; omega

theorem pick_bool (c p q0 q1 : Bool) (hx : (if c then q1 else q0) ≠ (if !p then q1 else q0))
    (hm : q0 ≤ q1) : p = c ∧ q0 = false ∧ q1 = true := by
  revert hx hm; cases c <;> cases p <;> cases q0 <;> cases q1 <;> decide

theorem t1 {gs : List Gate} {n out : ℕ}
    (hops : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (hlen : ∀ g ∈ gs, g.inputs.length ≤ 2) (hs : gs.length ≤ n + 2)
    (f : (Fin n → Bool) → Bool) (hf : ∀ x, V gs n (ext x) (fun _ => none) out = f x)
    (hmono : Monotone f) (hess : ∀ i : Fin n, ∃ x, f x ≠ f (Function.update x i (!x i)))
    (kt : ℕ) (gt : Gate) (hgt : gs[kt]? = some gt) (hopt : gt.op = GateOp.not)
    (honly : ∀ k g, gs[k]? = some g → g.op = GateOp.not → k = kt)
    (w : ℕ) (hw : RS gs n (n + kt) 0 w) (hNl : Rch gs n out (n + kt))
    (hR1 : ∀ c, ∃ x, V gs n (ext x) (frc (fun _ => none) (n + kt) c) out ≠ f x) : False := by
  set Nw := n + kt with hNw
  have hwN : w < Nw := RS_lt hw
  have hkt : kt < gs.length := lt_of_getElem_some hgt
  have htop : ∀ k' g', gs[k']? = some g' → g'.op = GateOp.not → k' ≤ kt :=
    fun k' g' h h' => le_of_eq (honly k' g' h h')
  have hfree : ∀ (i : ℕ), ∀ y g', Rch gs n w y → n ≤ y → gs[y - n]? = some g' → g'.op = GateOp.not →
      ¬ Rch gs n y i := by
    intro i y g' hy hyn hg' hop' _
    have := honly _ _ hg' hop'; have := RB_le hy; omega
  by_cases hcut : ∃ i : Fin n, ¬ RB gs n (fun y => y = Nw) out i.val
  · obtain ⟨i, hi⟩ := hcut
    exact parity hops f hf hmono i (hess i) kt gt hgt hopt htop w hw hi (hfree i.val)
  push Not at hcut

  set gs' := gs.set kt andNil with hgs'
  have hops' : ∀ g ∈ gs', g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hg
    obtain ⟨k, hk⟩ := mem_getElem hg
    rcases getElem_set_cases hk with ⟨_, rfl⟩ | ⟨hne, hk'⟩
    · exact Or.inl rfl
    · rcases hops g (List.mem_of_getElem? hk') with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (honly k g hk' h) hne
  have hlen' : ∀ g ∈ gs', g.inputs.length ≤ 2 := by
    intro g hg
    rcases List.mem_or_eq_of_mem_set hg with h | h
    · exact hlen g h
    · subst h; simp [andNil]
  have hlen's : gs'.length ≤ n + 2 := by simp [gs', hs]
  have hin' : ∀ i < n, Rch gs' n out i := fun i hi =>
    RB_rch (RB_set andNil (B := fun y => y = Nw) rfl (hcut ⟨i, hi⟩))
  have hNl' : ∀ k g, gs'[k]? = some g → g.op = GateOp.not → Rch gs' n out (n + k) := by
    intro k g hk hop
    rcases getElem_set_cases hk with ⟨_, rfl⟩ | ⟨hne, hk'⟩
    · simp [andNil] at hop
    · exact absurd (honly k g hk' hop) hne
  have hout' : out < n + gs'.length := by
    have := out_lt hNl (by omega); simpa [gs'] using this
  have hNl'' : Rch gs' n out Nw :=
    RB_rch (RB_set andNil (B := fun y => y = Nw) rfl
      (rch_top (fun y => y = Nw) hNl (fun b hb hbN => absurd hb hbN)))
  obtain ⟨X, Y, hX, hY, hc, hX0, _, hpair, _, _, _⟩ :=
    count_structc (c := 2) hlen' hlen's hin' hNl' hout'
  have hNT : (NT gs').card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro k hk
    simp only [NT, Finset.mem_filter, Finset.mem_range, isNotG] at hk
    obtain ⟨_, g, hg, hop⟩ := hk
    rcases hops' g (List.mem_of_getElem? hg) with h | h <;> rw [h] at hop <;> cases hop
  have g'N : gs'[kt]? = some andNil := by simp [gs', List.getElem?_set_self hkt]
  have hY2 : 2 ≤ Y := by
    have h := defS_le (gs := gs') (out := out) {Nw} (by
      intro y hy
      simp only [Finset.mem_singleton] at hy
      subst hy
      refine ⟨hNl'', by omega, by simp [gs']; omega, ?_⟩
      rintro ⟨g, hg, hop⟩
      rw [show Nw - n = kt by omega, g'N] at hg; cases hg; simp [andNil] at hop)
    rw [Finset.sum_singleton, show Nw - n = kt by omega, sOut_nil g'N] at h
    simp at h; omega
  have hX1 : X ≤ 1 := by omega

  obtain ⟨v, hU⟩ : ∃ v, UExc gs' n out v := by
    by_cases hex : ∃ v, Rch gs' n out v ∧ v ≠ out ∧ ¬ Uniq gs' n out v
    · obtain ⟨v, hvl, hvo, hvu⟩ := hex
      refine ⟨v, fun j hj hjo hjv => ?_⟩
      rcases hpair j v hj hjo hvl hvo hjv hX1 with h | h
      · exact h
      · exact absurd h hvu
    · push Not at hex
      exact ⟨out, fun j hj hjo _ => hex j hj hjo⟩
  have hconn := gconn hops' hlen' (N := Nw) (by omega) hU out RB.refl (fun _ => none) rfl

  obtain ⟨G, hGd⟩ : ∃ G : Bool → (Fin n → Bool) → Bool,
      ∀ z x, G z x = V gs n (ext x) (frc (fun _ => none) Nw z) out := ⟨_, fun _ _ => rfl⟩
  have hG : ∀ z x, Vz gs' n (fun _ => none) Nw z out x = G z x := fun z x => by
    rw [hGd]; exact V_set_forced gs n (ext x) _ kt andNil (by simp [frc, hNw]) out
  have hGm : ∀ x, G false x ≤ G true x := by
    intro x; rw [← hG, ← hG]; exact V_mono_frc hops' _ _ _ _ (Bool.false_le _)
  obtain ⟨wv, hwd⟩ : ∃ wv : (Fin n → Bool) → Bool, ∀ x, wv x = V gs n (ext x) (fun _ => none) w :=
    ⟨_, fun _ => rfl⟩
  have hfG : ∀ x, f x = G (!wv x) x := by
    intro x
    rw [hGd, hwd, ← hf, ← V_frc_self gs n (ext x) (fun _ => none) Nw out, V_not hgt hopt hw rfl]
  have hwm : ∀ x y : Fin n → Bool, x ≤ y → wv x ≤ wv y := by
    intro x y hxy
    rw [hwd, hwd]
    apply V_mono gs n hops _ _ _ _ (ext_le hxy) (fun _ => Iff.rfl) (fun _ _ _ h => by cases h)
    intro t ht g' htn hg' hop' _
    have := honly _ _ hg' hop'; have := RB_le ht; omega
  have hZ : ∀ x, Zs gs' n (fun _ => none) Nw out x ↔ (G false x = false ∧ G true x = true) := by
    intro x; simp only [Zs, hG]
  have pick : ∀ (c : Bool) x, G c x ≠ f x → wv x = c ∧ Zs gs' n (fun _ => none) Nw out x := by
    intro c x hx
    rw [hZ]
    have hm := hGm x
    rw [hfG] at hx
    have e : ∀ b, G b x = if b then G true x else G false x := fun b => by cases b <;> rfl
    rw [e c, e (!wv x)] at hx
    exact pick_bool c (wv x) _ _ hx hm
  obtain ⟨a, ha⟩ := hR1 false
  obtain ⟨b, hb⟩ := hR1 true
  rw [← hGd] at ha hb
  have hza := pick false a ha
  have hzb := pick true b hb
  have key := hconn wv (by
    intro p q hp hq hpq
    rw [hZ] at hp hq
    have h1 := hmono hpq
    rw [hfG, hfG] at h1
    have h2 := hwm p q hpq
    revert h1 h2
    generalize wv p = a1
    generalize wv q = b1
    cases a1 <;> cases b1 <;> simp [hp.1, hp.2, hq.1, hq.2]) a b hza.2 hzb.2
  rw [hza.1, hzb.1] at key
  cases key

end W4

namespace W4

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity W3

open Classical

structure Ctx (n : ℕ) (C : Circuit) (f : (Fin n → Bool) → Bool) : Prop where
  hC : FanInTwo C
  hops : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not
  hlen : ∀ g ∈ C.gates, g.inputs.length ≤ 2
  hs : C.gates.length ≤ n + 2
  hf : ∀ x, V C.gates n (ext x) (fun _ => none) C.output = f x
  hmono : Monotone f
  hess : ∀ i : Fin n, ∃ x, f x ≠ f (Function.update x i (!x i))
  hH : ∀ C', ¬ Better n C C'
  hR0 : ∀ k g, C.gates[k]? = some g → g.op = GateOp.not → ∃ j, RS C.gates n (n + k) 0 j
  hR1 : ∀ k g, C.gates[k]? = some g → g.op = GateOp.not → ∀ c, ∃ x,
    V C.gates n (ext x) (frc (fun _ => none) (n + k) c) C.output ≠ f x
  hRc : ∀ k g, C.gates[k]? = some g → g.op = GateOp.not → ∀ j, j < n + k → ∃ X : ℕ → Bool,
    V C.gates n X (fun _ => none) (n + k) ≠ V C.gates n X (fun _ => none) j
  hNl : ∀ k g, C.gates[k]? = some g → g.op = GateOp.not → Rch C.gates n C.output (n + k)
  hin : ∀ i < n, Rch C.gates n C.output i

theorem gv_mono_ao (g : Gate) (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (j : ℕ) (val val' : ℕ → Bool)
    (h : ∀ i, val i ≤ val' i) : gv g j val ≤ gv g j val' := by
  simp only [gv]
  have hch : ∀ i ∈ g.inputs, (if i < j then val i else false) ≤ (if i < j then val' i else false) := by
    intro i _; split_ifs
    · exact h i
    · exact le_rfl
  rcases hop with h' | h' <;> rw [h']
  · exact and_mono_map _ _ _ hch
  · exact or_mono_map _ _ _ hch

theorem phi_cases {gs : List Gate} {n w M : ℕ} {gw : Gate} (hwn : n ≤ w) (hgw : gs[w - n]? = some gw)
    (hop : gw.op = GateOp.and ∨ gw.op = GateOp.or) (hreads : ∀ p i, RS gs n w p i → i = M) :
    (∀ X, V gs n X (fun _ => none) w = V gs n X (fun _ => none) M) ∨
      ∃ c, ∀ X, V gs n X (fun _ => none) w = c := by
  have e : ∀ X, V gs n X (fun _ => none) w = gv gw w (fun _ => V gs n X (fun _ => none) M) := by
    intro X
    rw [V_gate rfl hwn hgw]
    exact gv_congr_reads gs n w gw hwn hgw _ _ (fun p i hs => by rw [hreads p i hs])
  have hm : gv gw w (fun _ => false) ≤ gv gw w (fun _ => true) :=
    gv_mono_ao gw hop w _ _ (fun _ => Bool.false_le _)
  have ev : ∀ X, V gs n X (fun _ => none) w =
      if V gs n X (fun _ => none) M then gv gw w (fun _ => true) else gv gw w (fun _ => false) := by
    intro X; rw [e X]; cases V gs n X (fun _ => none) M <;> rfl
  cases h0 : gv gw w (fun _ => false) <;> cases h1 : gv gw w (fun _ => true)
  · exact Or.inr ⟨false, fun X => by rw [ev, h0, h1]; split_ifs <;> rfl⟩
  · exact Or.inl (fun X => by rw [ev, h0, h1]; cases V gs n X (fun _ => none) M <;> rfl)
  · rw [h0, h1] at hm; exact absurd hm (by decide)
  · exact Or.inr ⟨true, fun X => by rw [ev, h0, h1]; split_ifs <;> rfl⟩

theorem last_reader {gs : List Gate} {n a j : ℕ} (h : Rch gs n a j) (hne : a ≠ j) :
    ∃ r p, Rch gs n a r ∧ RS gs n r p j := by
  cases h with
  | refl => exact absurd rfl hne
  | step hy _ hs => exact ⟨_, _, hy, hs⟩

theorem region_cut {gs : List Gate} {n out Nw w : ℕ} (A : ℕ → Prop) (hA : ∀ y, A y → Rch gs n w y)
    (hwN : w < Nw) (hNo : Nw ≤ out) (hwr : ∀ r p, LS gs n out w r p → r = Nw)
    (hcl : ∀ y, A y → y ≠ w → ∀ r p, LS gs n out y r p → A r) :
    ∀ i, A i → ¬ RB gs n (fun y => y = Nw) out i := by
  intro i hi hr
  refine not_reach_of_closed (fun y => y = Nw) A (fun h => ?_) (fun y p j hy hyN hs hj => ?_) i hr hi
  · have := RB_le (hA out h); omega
  · by_cases hjw : j = w
    · subst hjw; exact absurd (hwr y p ⟨hy, hs⟩) hyN
    · exact hcl j hj hjw y p ⟨hy, hs⟩

section
variable {n : ℕ} {C : Circuit} {f : (Fin n → Bool) → Bool}

theorem Ctx.no_const (ctx : Ctx n C f) {k : ℕ} {g : Gate} (hg : C.gates[k]? = some g)
    (hop : g.op = GateOp.not) {c : Bool} (h : ∀ X, V C.gates n X (fun _ => none) (n + k) = c) : False := by
  obtain ⟨x, hx⟩ := ctx.hR1 k g hg hop c
  apply hx
  rw [← ctx.hf, ← h (ext x), V_frc_self]

theorem Ctx.not_not (ctx : Ctx n C f) {k : ℕ} {g : Gate} (hg : C.gates[k]? = some g)
    (hop : g.op = GateOp.not) {w : ℕ} (hw : RS C.gates n (n + k) 0 w) {g' : Gate} (hwn : n ≤ w)
    (hg' : C.gates[w - n]? = some g') (hop' : g'.op = GateOp.not) : False := by
  obtain ⟨a, ha⟩ := ctx.hR0 (w - n) g' hg' hop'
  rw [show n + (w - n) = w by omega] at ha
  have haw : a < w := RS_lt ha
  have hwk : w < n + k := RS_lt hw
  obtain ⟨X, hX⟩ := ctx.hRc k g hg hop a (by omega)
  apply hX
  rw [V_not hg hop hw rfl]
  have := V_not (x := X) (ov := fun _ => none) hg' hop' (by rwa [show n + (w - n) = w by omega]) rfl
  rw [show n + (w - n) = w by omega] at this
  rw [this, Bool.not_not]

theorem Ctx.par_region (ctx : Ctx n C f) {kt : ℕ} {gt : Gate} (hgt : C.gates[kt]? = some gt)
    (hopt : gt.op = GateOp.not) (htop : ∀ k' g', C.gates[k']? = some g' → g'.op = GateOp.not → k' ≤ kt)
    {w : ℕ} (hw : RS C.gates n (n + kt) 0 w) (A : ℕ → Prop) (hA : ∀ y, A y → Rch C.gates n w y)
    (hwr : ∀ r p, LS C.gates n C.output w r p → r = n + kt)
    (hcl : ∀ y, A y → y ≠ w → ∀ r p, LS C.gates n C.output y r p → A r)
    (hfree : ∀ i, A i → ∀ y g', Rch C.gates n w y → n ≤ y → C.gates[y - n]? = some g' →
      g'.op = GateOp.not → ¬ Rch C.gates n y i) :
    ∀ i, i < n → ¬ A i := by
  intro i hi hAi
  have hNo : n + kt ≤ C.output := RB_le (ctx.hNl kt gt hgt hopt)
  have hcut := region_cut A hA (RS_lt hw) hNo hwr hcl i hAi
  exact parity ctx.hops f ctx.hf ctx.hmono ⟨i, hi⟩ (ctx.hess ⟨i, hi⟩) kt gt hgt hopt htop w hw hcut
    (hfree i hAi)

end

end W4

namespace W4

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity W3

open Classical

theorem gate_at {gs : List Gate} {n y : ℕ} (hyn : n ≤ y) (hy : y < n + gs.length) :
    ∃ g, gs[y - n]? = some g := ⟨gs[y - n], List.getElem?_eq_getElem (by omega)⟩

theorem RS_get {gs : List Gate} {n v p j : ℕ} {g : Gate} (h : RS gs n v p j) (hg : gs[v - n]? = some g) :
    g.inputs[p]? = some j := by
  obtain ⟨_, g', hg', hp, _⟩ := h
  rw [hg] at hg'; cases hg'; exact hp

theorem NT_mem {gs : List Gate} {k : ℕ} : k ∈ NT gs ↔ ∃ g, gs[k]? = some g ∧ g.op = GateOp.not := by
  simp only [NT, Finset.mem_filter, Finset.mem_range, isNotG]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨g, hg, hop⟩; exact ⟨lt_of_getElem_some hg, g, hg, hop⟩

theorem below_reader {gs : List Gate} {n out M j s p : ℕ} (hMl : Rch gs n out M) (h : Rch gs n M j)
    (hne : j ≠ M) (hu : Uniq gs n out j) (hs : LS gs n out j s p) : Rch gs n M s := by
  obtain ⟨r, p', hr, hs'⟩ := last_reader h (Ne.symm hne)
  have := (hu r p' s p ⟨RB_trans hMl hr, hs'⟩ hs).1
  subst this; exact hr

section
variable {n : ℕ} {C : Circuit} {f : (Fin n → Bool) → Bool}

theorem t3 (ctx : Ctx n C f) {kt : ℕ} {gt : Gate} (hgt : C.gates[kt]? = some gt) (hopt : gt.op = GateOp.not)
    (htop : ∀ k' g', C.gates[k']? = some g' → g'.op = GateOp.not → k' ≤ kt)
    {w : ℕ} (hw : RS C.gates n (n + kt) 0 w) (hcard : (NT C.gates).card = 3) : False := by
  set gs := C.gates with hgs
  set out := C.output with hout_def
  have hNl := ctx.hNl kt gt hgt hopt
  have hkt : kt < gs.length := lt_of_getElem_some hgt
  have hout : out < n + gs.length := out_lt hNl (by omega)
  have hwN : w < n + kt := RS_lt hw
  have hNo : n + kt ≤ out := RB_le hNl
  have hwl : Rch gs n out w := RB.step hNl (fun h => h) hw
  obtain ⟨X, Y, hX, hY, hc, hX0, _, _, _, htwo, _⟩ := count_structc (c := 2) ctx.hlen ctx.hs ctx.hin ctx.hNl hout
  have hcard' : (NT C.gates).card = 3 := hcard
  have hX00 : X = 0 := by omega
  have hY0 : Y = 0 := by omega
  have hU : ∀ j, Rch gs n out j → j ≠ out → Uniq gs n out j := fun j hj hjo => hX0 j hj hjo hX00

  have hktm : kt ∈ NT gs := NT_mem.2 ⟨gt, hgt, hopt⟩
  obtain ⟨a, b, hab, hAB⟩ := Finset.card_eq_two.1
    (show ((NT gs).erase kt).card = 2 by rw [Finset.card_erase_of_mem hktm, hcard])
  have ha : a ∈ (NT gs).erase kt := by rw [hAB]; simp
  have hb : b ∈ (NT gs).erase kt := by rw [hAB]; simp
  obtain ⟨hat, ham⟩ := Finset.mem_erase.1 ha
  obtain ⟨hbt, hbm⟩ := Finset.mem_erase.1 hb
  obtain ⟨g1, hg1, hop1⟩ := NT_mem.1 ham
  obtain ⟨g2, hg2, hop2⟩ := NT_mem.1 hbm
  have honly : ∀ k g, gs[k]? = some g → g.op = GateOp.not → k = kt ∨ k = a ∨ k = b := by
    intro k g hg hop
    by_cases hk : k = kt
    · exact Or.inl hk
    · have : k ∈ (NT gs).erase kt := Finset.mem_erase.2 ⟨hk, NT_mem.2 ⟨g, hg, hop⟩⟩
      rw [hAB] at this; simp at this; exact Or.inr this
  have hakt : a < kt := lt_of_le_of_ne (htop a g1 hg1 hop1) hat
  have hbkt : b < kt := lt_of_le_of_ne (htop b g2 hg2 hop2) hbt
  have hl1 := ctx.hNl a g1 hg1 hop1
  have hl2 := ctx.hNl b g2 hg2 hop2
  have hwr : ∀ r p, LS gs n out w r p → r = n + kt := fun r p h =>
    (hU w hwl (by omega) r p (n + kt) 0 h ⟨hNl, hw⟩).1

  let Stop : ℕ → Prop := fun y => Rch gs n (n + a) y ∨ Rch gs n (n + b) y
  let A : ℕ → Prop := fun y => Rch gs n w y ∧ ¬ Stop y
  have hcl : ∀ y, A y → y ≠ w → ∀ r p, LS gs n out y r p → A r := by
    rintro y ⟨hy, hyS⟩ hyw r p ⟨hr, hs⟩
    have hyo : y ≠ out := by have := RB_le hy; omega
    refine ⟨reader_in hwl (hU y (RB_trans hwl hy) hyo) hy hyw hr hs, fun hS => hyS ?_⟩
    rcases hS with h | h
    · exact Or.inl (RB_trans h (rch_one hs))
    · exact Or.inr (RB_trans h (rch_one hs))
  have hnotS : ∀ y g', Rch gs n w y → n ≤ y → gs[y - n]? = some g' → g'.op = GateOp.not → Stop y := by
    intro y g' hy hyn hg' hop'
    rcases honly (y - n) g' hg' hop' with h | h | h
    · have := RB_le hy; omega
    · exact Or.inl (by rw [show y = n + a by omega]; exact RB.refl)
    · exact Or.inr (by rw [show y = n + b by omega]; exact RB.refl)
  have noinp := ctx.par_region hgt hopt htop hw A (fun y h => h.1) hwr hcl (by
    intro i hi y g' hy hyn hg' hop' hyi
    apply hi.2
    rcases hnotS y g' hy hyn hg' hop' with h | h
    · exact Or.inl (RB_trans h hyi)
    · exact Or.inr (RB_trans h hyi))

  have hwS : ¬ Stop w := by
    have one : ∀ c g, gs[c]? = some g → g.op = GateOp.not → Rch gs n out (n + c) → n + c < n + kt →
        ¬ Rch gs n (n + c) w := by
      intro c g hg hop hcl' hck h
      by_cases hcw : n + c = w
      · exact ctx.not_not hgt hopt hw (by omega) (by rw [← hcw, show n + c - n = c by omega]; exact hg) hop
      · obtain ⟨r, p, hr, hs⟩ := last_reader h hcw
        have := hwr r p ⟨RB_trans hcl' hr, hs⟩
        have := RB_le hr; omega
    rintro (h | h)
    · exact one a g1 hg1 hop1 hl1 (by omega) h
    · exact one b g2 hg2 hop2 hl2 (by omega) h
  have hwn : n ≤ w := by
    by_contra h; exact noinp w (by omega) ⟨RB.refl, hwS⟩
  obtain ⟨gw, hgw⟩ := gate_at hwn (show w < n + gs.length by omega)
  have hopw : gw.op = GateOp.and ∨ gw.op = GateOp.or := by
    rcases ctx.hops gw (List.mem_of_getElem? hgw) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (ctx.not_not hgt hopt hw hwn hgw h).elim

  let S : Finset ℕ := (Finset.range (n + gs.length)).filter (fun y => n ≤ y ∧ A y)
  have memS : ∀ y, y ∈ S ↔ y < n + gs.length ∧ n ≤ y ∧ A y := by
    intro y; simp [S]
  have hwS' : w ∈ S := (memS w).2 ⟨by omega, hwn, RB.refl, hwS⟩
  have hSl : ∀ y ∈ S, Rch gs n out y := fun y hy => RB_trans hwl ((memS y).1 hy).2.2.1
  have hT : ∀ s ∈ S, ∀ p j, RS gs n s p j → j ∉ S → j ∈ ({n + a, n + b} : Finset ℕ) := by
    intro s hs p j hsj hjS
    obtain ⟨_, hsn, hsw, hsS⟩ := (memS s).1 hs
    have hwj : Rch gs n w j := RB_trans hsw (rch_one hsj)
    have hjl : Rch gs n out j := RB_trans hwl hwj
    have hjo : j ≠ out := by have := RS_lt hsj; have := RB_le hsw; omega
    have hjSt : Stop j := by
      by_contra hn
      by_cases hjn : n ≤ j
      · exact hjS ((memS j).2 ⟨by have := RS_lt hsj; have := RB_le hsw; omega, hjn, hwj, hn⟩)
      · exact noinp j (by omega) ⟨hwj, hn⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hjSt with h | h
    · by_contra hne
      exact hsS (Or.inl (below_reader hl1 h (fun e => hne (Or.inl e)) (hU j hjl hjo) ⟨hSl s hs, hsj⟩))
    · by_contra hne
      exact hsS (Or.inr (below_reader hl2 h (fun e => hne (Or.inr e)) (hU j hjl hjo) ⟨hSl s hs, hsj⟩))
  have hcount := sc (out := out) S {n + a, n + b} w (fun _ => 1) hwS'
    (by
      intro y hy
      obtain ⟨h1, h2, h3, h4⟩ := (memS y).1 hy
      refine ⟨hSl y hy, h2, h1, fun ⟨g', hg', hop'⟩ => h4 (hnotS y g' h3 h2 hg' hop')⟩)
    (fun y hy => RB_le ((memS y).1 hy).2.2.1)
    (fun j hj hjw => slotsTo_uniq ctx.hlen hSl
      (hU j (hSl j hj) (by have := RB_le ((memS j).1 hj).2.2.1; omega)))
    hT
    (by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact slotsTo_uniq ctx.hlen hSl (hU _ hl1 (by omega))
      · exact slotsTo_uniq ctx.hlen hSl (hU _ hl2 (by omega)))
  rw [← hY, hY0] at hcount
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hcount
  have hc2 := Finset.card_le_two (a := n + a) (b := n + b)
  have hSone : ∀ y ∈ S, y = w := fun y hy => Finset.card_le_one.1 (by omega) y hy w hwS'

  obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := htwo w gw hwl hwn hgw (by rcases hopw with h | h <;> rw [h] <;> simp) hY0
  have tgt : ∀ p t, RS gs n w p t → t = n + a ∨ t = n + b := by
    intro p t ht
    have htS : t ∉ S := fun h => by have := hSone t h; have := RS_lt ht; omega
    have := hT w hwS' p t ht htS
    simpa using this
  have hne : a' ≠ b' := by
    rintro rfl
    have hal : Rch gs n out a' := RB.step hwl (fun h => h) ha'
    have := (hU a' hal (by have := RS_lt ha'; omega) w 0 w 1 ⟨hwl, ha'⟩ ⟨hwl, hb'⟩).2
    omega
  have hin2 : gw.inputs = [a', b'] := inputs_two (ctx.hlen gw (List.mem_of_getElem? hgw))
    (RS_get ha' hgw) (RS_get hb' hgw)
  have notg : ∀ t, (t = n + a ∨ t = n + b) → n ≤ t ∧ ∃ g, gs[t - n]? = some g ∧ g.op = GateOp.not ∧
      ∃ j, RS gs n t 0 j := by
    rintro t (rfl | rfl)
    · refine ⟨by omega, g1, by simpa using hg1, hop1, ctx.hR0 a g1 hg1 hop1⟩
    · refine ⟨by omega, g2, by simpa using hg2, hop2, ctx.hR0 b g2 hg2 hop2⟩
  obtain ⟨hn1, g1', hg1', hop1', c1, hc1⟩ := notg a' (tgt 0 a' ha')
  obtain ⟨hn2, g2', hg2', hop2', c2, hc2'⟩ := notg b' (tgt 1 b' hb')
  obtain ⟨C', hC'⟩ := dm_step C ctx.hC kt w a' b' c1 c2 gt gw g1' g2' hgt hopt hw hwn hgw hopw hin2
    (RS_lt ha') (RS_lt hb') hn1 hg1' hop1' hc1 hn2 hg2' hop2' hc2'
  exact ctx.hH C' hC'

end

end W4

namespace W4

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity W3

open Classical

theorem RS_not0 {gs : List Gate} {n k p c : ℕ} {g : Gate} (hg : gs[k]? = some g) (hop : g.op = GateOp.not)
    (h : RS gs n (n + k) p c) : p = 0 := by
  obtain ⟨g', hg', _, _, h0⟩ := RS_gate h
  rw [hg] at hg'; cases hg'
  rcases h0 with h0 | h0
  · exact h0
  · exact absurd hop h0

theorem RB_of_lt {gs : List Gate} {n c y w : ℕ} (h : Rch gs n c y) (hc : c < w) :
    RB gs n (fun t => t = w) c y := by
  induction h with
  | refl => exact RB.refl
  | step hy _ hs ih => exact RB.step ih (by have := RB_le hy; omega) hs

theorem getElem_set2 {gs : List Gate} {k1 k2 j : ℕ} {g1 g2 g : Gate}
    (h : ((gs.set k1 g1).set k2 g2)[j]? = some g) :
    (j = k2 ∧ g = g2) ∨ (j = k1 ∧ j ≠ k2 ∧ g = g1) ∨ (j ≠ k1 ∧ j ≠ k2 ∧ gs[j]? = some g) := by
  rcases getElem_set_cases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · rcases getElem_set_cases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inr (Or.inl ⟨h3, h1, h4⟩)
    · exact Or.inr (Or.inr ⟨h3, h1, h4⟩)

section
variable {n : ℕ} {C : Circuit} {f : (Fin n → Bool) → Bool}

theorem t2A (ctx : Ctx n C f) {kt : ℕ} {gt : Gate} (hgt : C.gates[kt]? = some gt) (hopt : gt.op = GateOp.not)
    {w : ℕ} (hw : RS C.gates n (n + kt) 0 w)
    {kM : ℕ} {gM : Gate} (hgM : C.gates[kM]? = some gM) (hopM : gM.op = GateOp.not) (hMt : kM < kt)
    (honly : ∀ k g, C.gates[k]? = some g → g.op = GateOp.not → k = kt ∨ k = kM)
    {m : ℕ} (hm : RS C.gates n (n + kM) 0 m) (hA : ¬ Rch C.gates n w (n + kM)) : False := by
  have hwN : w < n + kt := RS_lt hw
  have hmM : m < n + kM := RS_lt hm
  have hNl := ctx.hNl kt gt hgt hopt
  have hMl := ctx.hNl kM gM hgM hopM
  have hkt : kt < C.gates.length := lt_of_getElem_some hgt
  have hkM : kM < C.gates.length := lt_of_getElem_some hgM
  let B : ℕ → Prop := fun y => y = n + kt ∨ y = n + kM
  by_cases hcut : ∃ i : Fin n, ¬ RB C.gates n B C.output i.val
  · obtain ⟨i, hi⟩ := hcut
    apply par2 ctx.hops f ctx.hf ctx.hmono i (ctx.hess i) kt kM gt gM hgt hopt hgM hopM honly hMt w m hw hm hi
    · intro y g' hy hyn hg' hop' _
      rcases honly (y - n) g' hg' hop' with h | h
      · have := RB_le hy; omega
      · exact hA (by rw [show n + kM = y by omega]; exact hy)
    · intro y g' hy hyn hg' hop' _
      have := RB_le hy
      rcases honly (y - n) g' hg' hop' with h | h <;> omega
  push Not at hcut
  set gs'' := (C.gates.set kt andNil).set kM andNil with hgs''
  have hops'' : ∀ g ∈ gs'', g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hg
    obtain ⟨k, hk⟩ := mem_getElem hg
    rcases getElem_set2 hk with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨h1, h2, hk'⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
    · rcases ctx.hops g (List.mem_of_getElem? hk') with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · rcases honly k g hk' h with h' | h'
        · exact absurd h' h1
        · exact absurd h' h2
  have hlen'' : ∀ g ∈ gs'', g.inputs.length ≤ 2 := by
    intro g hg
    obtain ⟨k, hk⟩ := mem_getElem hg
    rcases getElem_set2 hk with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, hk'⟩
    · simp [andNil]
    · simp [andNil]
    · exact ctx.hlen g (List.mem_of_getElem? hk')
  have hs'' : gs''.length ≤ n + 2 := by simp [gs'', ctx.hs]
  have lift : ∀ j, RB C.gates n B C.output j → Rch gs'' n C.output j := fun j h =>
    RB_rch (RB_set andNil (B := B) (Or.inr rfl) (RB_set andNil (B := B) (Or.inl rfl) h))
  have hin'' : ∀ i < n, Rch gs'' n C.output i := fun i hi => lift i (hcut ⟨i, hi⟩)
  have hNl'' : ∀ k g, gs''[k]? = some g → g.op = GateOp.not → Rch gs'' n C.output (n + k) := by
    intro k g hk hop
    rcases hops'' g (List.mem_of_getElem? hk) with h | h <;> rw [h] at hop <;> cases hop
  have hout'' : C.output < n + gs''.length := by
    have := out_lt hNl (by omega); simpa [gs''] using this
  have hNB : RB C.gates n B C.output (n + kt) := rch_top B hNl (by
    rintro b (rfl | rfl) hne
    · exact absurd rfl hne
    · intro h; have := RB_le h; omega)
  have hMB : RB C.gates n B C.output (n + kM) := by
    rcases first_hit B hMl with h | ⟨b, hb, h1, h2⟩
    · exact h
    · rcases hb with rfl | rfl
      · exfalso
        rcases RB_head h2 with h' | ⟨p, c, _, hs, hc⟩
        · omega
        · have hp := RS_not0 hgt hopt hs
          subst hp
          have := RS_fun hs hw
          subst this
          exact hA hc
      · exact h1
  obtain ⟨X, Y, _, hY, hc, _⟩ := count_structc (c := 2) hlen'' hs'' hin'' hNl'' hout''
  have g1 : gs''[kt]? = some andNil := by
    simp only [gs'']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self hkt]
  have g2 : gs''[kM]? = some andNil := by
    simp only [gs'']
    rw [List.getElem?_set_self (by simp; omega)]
  have h4 := defS_le (gs := gs'') (out := C.output) {n + kt, n + kM} (by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · refine ⟨lift _ hNB, by omega, by simp [gs'']; omega, ?_⟩
      rintro ⟨g, hg, hop⟩
      rw [show n + kt - n = kt by omega, g1] at hg; cases hg; simp [andNil] at hop
    · refine ⟨lift _ hMB, by omega, by simp [gs'']; omega, ?_⟩
      rintro ⟨g, hg, hop⟩
      rw [show n + kM - n = kM by omega, g2] at hg; cases hg; simp [andNil] at hop)
  rw [Finset.sum_pair (by omega), show n + kt - n = kt by omega, show n + kM - n = kM by omega,
    sOut_nil g1, sOut_nil g2] at h4
  simp at h4
  omega

theorem t2B (ctx : Ctx n C f) {kt : ℕ} {gt : Gate} (hgt : C.gates[kt]? = some gt) (hopt : gt.op = GateOp.not)
    {w : ℕ} (hw : RS C.gates n (n + kt) 0 w)
    {kM : ℕ} {gM : Gate} (hgM : C.gates[kM]? = some gM) (hopM : gM.op = GateOp.not) (hMt : kM < kt)
    (honly : ∀ k g, C.gates[k]? = some g → g.op = GateOp.not → k = kt ∨ k = kM)
    {m : ℕ} (hm : RS C.gates n (n + kM) 0 m) (hcard : (NT C.gates).card = 2)
    (hwM : Rch C.gates n w (n + kM)) (hwu : ¬ Uniq C.gates n C.output w) : False := by
  set gs := C.gates with hgs
  set out := C.output with hout_def
  have hwN : w < n + kt := RS_lt hw
  have hmM : m < n + kM := RS_lt hm
  have hNl := ctx.hNl kt gt hgt hopt
  have hMl := ctx.hNl kM gM hgM hopM
  have hkt : kt < gs.length := lt_of_getElem_some hgt
  have hout : out < n + gs.length := out_lt hNl (by omega)
  have hNo : n + kt ≤ out := RB_le hNl
  have hwl : Rch gs n out w := RB.step hNl (fun h => h) hw
  have hwo : w ≠ out := by omega
  obtain ⟨X, Y, _, _, hc, _, _, hpair, hnonu, htwo, hone⟩ :=
    count_structc (c := 2) ctx.hlen ctx.hs ctx.hin ctx.hNl hout
  have hcard' : (NT C.gates).card = 2 := hcard
  have hX1 := hnonu w hwl hwo hwu
  have hY0 : Y = 0 := by omega
  have hUE : UExc gs n out w := by
    intro j hj hjo hjw
    rcases hpair j w hj hjo hwl hwo hjw (by omega) with h | h
    · exact h
    · exact absurd h hwu

  have hwMne : w ≠ n + kM := by
    rintro rfl
    exact ctx.not_not hgt hopt hw (by omega) (by rw [show n + kM - n = kM by omega]; exact hgM) hopM
  have hMw : n + kM < w := lt_of_le_of_ne (RB_le hwM) (Ne.symm hwMne)
  have hwn : n ≤ w := by
    rcases RB_head hwM with h | ⟨p, c, _, hs, _⟩
    · exact absurd h.symm hwMne
    · exact hs.1
  obtain ⟨gw, hgw⟩ := gate_at hwn (show w < n + gs.length by omega)
  have hopw : gw.op ≠ GateOp.not := fun h => ctx.not_not hgt hopt hw hwn hgw h
  obtain ⟨⟨c0, hc0⟩, ⟨c1, hc1⟩⟩ := htwo w gw hwl hwn hgw hopw hY0
  have hne01 : c0 ≠ c1 := by
    rintro rfl
    have hcl : Rch gs n out c0 := RB.step hwl (fun h => h) hc0
    have := (hUE c0 hcl (by have := RS_lt hc0; omega) (by have := RS_lt hc0; omega)
      w 0 w 1 ⟨hwl, hc0⟩ ⟨hwl, hc1⟩).2
    omega

  obtain ⟨pc, c, hcs, hcM⟩ : ∃ pc c, RS gs n w pc c ∧ ¬ Rch gs n c (n + kM) := by
    by_contra hall
    push Not at hall
    exact disj_children hUE hwl hc0 hc1 hne01 (by omega) (RB_of_lt (hall 0 c0 hc0) (RS_lt hc0))
      (RB_of_lt (hall 1 c1 hc1) (RS_lt hc1))
  have hcw : c < w := RS_lt hcs
  have hcl : Rch gs n out c := RB.step hwl (fun h => h) hcs
  have hrd : ∀ v, Rch gs n out v → n ≤ v → ∃ p j, RS gs n v p j := by
    intro v hv hvn
    obtain ⟨g', hg'⟩ := gate_at (gs := gs) hvn (by have := RB_le hv; omega)
    by_cases hop' : g'.op = GateOp.not
    · obtain ⟨j, hj⟩ := ctx.hR0 (v - n) g' hg' hop'
      rw [show n + (v - n) = v by omega] at hj
      exact ⟨0, j, hj⟩
    · exact hone v g' hv hvn hg' hop' (by omega)
  obtain ⟨i, hin, hci⟩ := reaches_input hrd c hcl
  have hMi : ¬ Rch gs n (n + kM) i := by
    intro h
    rcases chainB hUE c (RB_of_lt hci hcw) (by omega) (n + kM) hcl hMl
      (RB_of_lt h (by omega)) with h' | h'
    · exact hcM h'
    · have hcne : c ≠ n + kM := by rintro rfl; exact hcM RB.refl
      have := below_reader hMl h' hcne (hUE c hcl (by omega) (by omega)) ⟨hwl, hcs⟩
      have := RB_le this; omega
  have hml : Rch gs n out m := RB.step hMl (fun h => h) hm
  obtain ⟨k, hkn, hmk⟩ := reaches_input hrd m hml
  have hMk : Rch gs n (n + kM) k := RB_trans (rch_one hm) hmk

  have hcut : ∀ j, j < n → Rch gs n w j → ¬ RB gs n (fun y => y = w) out j := by
    intro j hjn hwj hr
    refine not_reach_of_closed (fun y => y = w) (fun y => Rch gs n w y ∧ y ≠ w)
      (fun h => by have := RB_le h.1; omega) ?_ j hr ⟨hwj, by omega⟩
    rintro y p j' hy hyw hs ⟨hwj', hj'w⟩
    have hj'l : Rch gs n out j' := RB.step hy (fun h => h) hs
    have hj'o : j' ≠ out := by have := RS_lt hs; have := RB_le hy; omega
    exact ⟨reader_in hwl (hUE j' hj'l hj'o hj'w) hwj' hj'w hy hs, hyw⟩

  have hup : ∀ x : Fin n → Bool, x ⟨i, hin⟩ = false →
      V gs n (ext x) (fun _ => none) w ≤ V gs n (ext (Function.update x ⟨i, hin⟩ true)) (fun _ => none) w := by
    intro x _
    apply up_i ctx.hops x ⟨i, hin⟩ w
    intro y g' hy hyn hg' hop'
    rcases honly (y - n) g' hg' hop' with h | h
    · have := RB_le hy; omega
    · rw [show y = n + kM by omega]; exact hMi

  have hcutk : ¬ RB gs n (fun y => y = n + kM) w k := by
    intro hr
    refine not_reach_of_closed (out := w) (fun y => y = n + kM)
      (fun y => Rch gs n (n + kM) y ∧ y ≠ n + kM) (fun h => by have := RB_le h.1; omega) ?_ k hr
      ⟨hMk, by omega⟩
    rintro y p j' hy hyM hs ⟨hMj', hj'M⟩
    have hyl : Rch gs n out y := RB_trans hwl hy
    have hj'l : Rch gs n out j' := RB.step hyl (fun h => h) hs
    have hj'o : j' ≠ out := by have := RS_lt hs; have := RB_le hy; omega
    have hj'w : j' ≠ w := by have := RS_lt hs; have := RB_le hy; omega
    exact ⟨below_reader hMl hMj' hj'M (hUE j' hj'l hj'o hj'w) ⟨hyl, hs⟩, hyM⟩
  have hdn : ∀ x : Fin n → Bool, x ⟨k, hkn⟩ = false →
      V gs n (ext (Function.update x ⟨k, hkn⟩ true)) (fun _ => none) w ≤ V gs n (ext x) (fun _ => none) w := by
    intro x _
    set Xk := ext (Function.update x ⟨k, hkn⟩ true)
    have hX1 : Xk = Function.update (ext x) k true := ext_update x ⟨k, hkn⟩ true
    let W : Bool → (ℕ → Bool) → Bool := fun β Y => V gs n Y (frc (fun _ => none) (n + kM) β) w
    have e1 : ∀ Y, V gs n Y (fun _ => none) w = W (V gs n Y (fun _ => none) (n + kM)) Y := fun Y =>
      (V_frc_self gs n Y _ (n + kM) w).symm
    have e2 : ∀ β, W β Xk = W β (ext x) := by
      intro β
      apply V_indep gs n _ _ _ _ (fun y => y = n + kM)
      intro y hy
      refine ⟨fun h => by subst h; simp [frc], rfl, fun _ _ => ?_⟩
      have hyk : y ≠ k := by rintro rfl; exact hcutk hy
      rw [hX1]; simp [Function.update_apply, hyk]
    have e3 : ∀ Y (β β' : Bool), β ≤ β' → W β Y ≤ W β' Y := by
      intro Y β β' hb
      apply V_mono gs n ctx.hops Y Y _ _ (fun _ => le_rfl) (frc_dom _ _ β β')
      · intro y c c' h1 h2
        by_cases hy : y = n + kM
        · subst hy; simp [frc] at h1 h2; rw [← h1, ← h2]; exact hb
        · simp [frc, hy] at h1
      · intro y _ g' hyn hg' hop' hyo
        rcases honly (y - n) g' hg' hop' with h | h
        · exfalso; rename_i hyr; have := RB_le hyr; omega
        · simp [frc, show y = n + kM by omega] at hyo
    have e4 : V gs n Xk (fun _ => none) (n + kM) ≤ V gs n (ext x) (fun _ => none) (n + kM) := by
      rw [V_not hgM hopM hm rfl, V_not hgM hopM hm rfl]
      have := up_i ctx.hops x ⟨k, hkn⟩ m (by
        intro y g' hy hyn hg' hop'
        have := RB_le hy
        rcases honly (y - n) g' hg' hop' with h | h <;> omega)
      revert this
      cases V gs n (ext x) (fun _ => none) m <;> cases V gs n Xk (fun _ => none) m <;> decide
    rw [e1, e1 (ext x), e2]
    exact e3 _ _ _ e4
  exact bc f ctx.hf ctx.hmono w ⟨i, hin⟩ ⟨k, hkn⟩ (ctx.hess _) (ctx.hess _) (RB_trans (rch_one hcs) hci)
    (RB_trans hwM hMk) hcut hup hdn

end

end W4

namespace W4

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity W3

open Classical

section
variable {n : ℕ} {C : Circuit} {f : (Fin n → Bool) → Bool}

theorem regionS (ctx : Ctx n C f) {kt : ℕ} {gt : Gate} (hgt : C.gates[kt]? = some gt)
    (hopt : gt.op = GateOp.not) (htop : ∀ k' g', C.gates[k']? = some g' → g'.op = GateOp.not → k' ≤ kt)
    {w : ℕ} (hw : RS C.gates n (n + kt) 0 w) (Stop : ℕ → Prop)
    (hSt : ∀ y c, Stop y → Rch C.gates n y c → Stop c)
    (hNS : ∀ y g', Rch C.gates n w y → n ≤ y → C.gates[y - n]? = some g' → g'.op = GateOp.not → Stop y)
    (hwS : ¬ Stop w) (hwn : n ≤ w)
    (hwr : ∀ r p, LS C.gates n C.output w r p → r = n + kt)
    (hcl : ∀ y, Rch C.gates n w y → ¬ Stop y → y ≠ w → ∀ r p, LS C.gates n C.output y r p →
      Rch C.gates n w r) :
    ∃ S : Finset ℕ, w ∈ S ∧ (∀ y ∈ S, Rch C.gates n w y ∧ ¬ Stop y) ∧
      (∀ y ∈ S, Rch C.gates n C.output y ∧ n ≤ y ∧ y < n + C.gates.length ∧ ¬ isNotG C.gates (y - n)) ∧
      (∀ y ∈ S, y ≤ w) ∧ (∀ s ∈ S, ∀ p j, RS C.gates n s p j → j ∉ S → Stop j) ∧
      (∀ y, n ≤ y → Rch C.gates n w y → ¬ Stop y → y ∈ S) ∧
      (∀ i, i < n → Rch C.gates n w i → Stop i) := by
  have hNl := ctx.hNl kt gt hgt hopt
  have hwN : w < n + kt := RS_lt hw
  have hkt : kt < C.gates.length := lt_of_getElem_some hgt
  have hwl : Rch C.gates n C.output w := RB.step hNl (fun h => h) hw
  let A : ℕ → Prop := fun y => Rch C.gates n w y ∧ ¬ Stop y
  have noinp := ctx.par_region hgt hopt htop hw A (fun y h => h.1) hwr
    (fun y hy hyw r p hr => ⟨hcl y hy.1 hy.2 hyw r p hr, fun h => hy.2 (hSt r y h (rch_one hr.2))⟩)
    (fun i hi y g' hy hyn hg' hop' hyi => hi.2 (hSt y i (hNS y g' hy hyn hg' hop') hyi))
  let S : Finset ℕ := (Finset.range (n + C.gates.length)).filter (fun y => n ≤ y ∧ A y)
  have memS : ∀ y, y ∈ S ↔ y < n + C.gates.length ∧ n ≤ y ∧ A y := by intro y; simp [S]
  have hin : ∀ y, n ≤ y → Rch C.gates n w y → ¬ Stop y → y ∈ S := fun y hyn hy hyS =>
    (memS y).2 ⟨by have := RB_le hy; omega, hyn, hy, hyS⟩
  refine ⟨S, hin w hwn RB.refl hwS, fun y hy => ((memS y).1 hy).2.2, ?_, ?_, ?_, hin, ?_⟩
  · intro y hy
    obtain ⟨h1, h2, h3, h4⟩ := (memS y).1 hy
    exact ⟨RB_trans hwl h3, h2, h1, fun ⟨g', hg', hop'⟩ => h4 (hNS y g' h3 h2 hg' hop')⟩
  · intro y hy; exact RB_le ((memS y).1 hy).2.2.1
  · intro s hs p j hsj hjS
    obtain ⟨_, _, hsw, _⟩ := (memS s).1 hs
    have hwj : Rch C.gates n w j := RB_trans hsw (rch_one hsj)
    by_contra hn
    by_cases hjn : n ≤ j
    · exact hjS (hin j hjn hwj hn)
    · exact noinp j (by omega) ⟨hwj, hn⟩
  · intro i hi hwi
    by_contra hn
    exact noinp i hi ⟨hwi, hn⟩

theorem t2C (ctx : Ctx n C f) {kt : ℕ} {gt : Gate} (hgt : C.gates[kt]? = some gt) (hopt : gt.op = GateOp.not)
    (htop : ∀ k' g', C.gates[k']? = some g' → g'.op = GateOp.not → k' ≤ kt)
    {w : ℕ} (hw : RS C.gates n (n + kt) 0 w)
    {kM : ℕ} {gM : Gate} (hgM : C.gates[kM]? = some gM) (hopM : gM.op = GateOp.not) (hMt : kM < kt)
    (honly : ∀ k g, C.gates[k]? = some g → g.op = GateOp.not → k = kt ∨ k = kM)
    {m : ℕ} (hm : RS C.gates n (n + kM) 0 m) (hcard : (NT C.gates).card = 2)
    (hwM : Rch C.gates n w (n + kM)) (hwu : Uniq C.gates n C.output w) : False := by
  set gs := C.gates with hgs
  set out := C.output with hout_def
  have hwN : w < n + kt := RS_lt hw
  have hmM : m < n + kM := RS_lt hm
  have hNl := ctx.hNl kt gt hgt hopt
  have hMl := ctx.hNl kM gM hgM hopM
  have hkt : kt < gs.length := lt_of_getElem_some hgt
  have hout : out < n + gs.length := out_lt hNl (by omega)
  have hNo : n + kt ≤ out := RB_le hNl
  have hwl : Rch gs n out w := RB.step hNl (fun h => h) hw
  have hwo : w ≠ out := by omega
  obtain ⟨X, Y, _, hYd, hc, _, hthree, hpair, hnonu, htwo, _⟩ :=
    count_structc (c := 2) ctx.hlen ctx.hs ctx.hin ctx.hNl hout
  have hcard' : (NT C.gates).card = 2 := hcard
  have hXY : X + Y ≤ 1 := by omega
  have hwMne : w ≠ n + kM := by
    rintro rfl
    exact ctx.not_not hgt hopt hw (by omega) (by rw [show n + kM - n = kM by omega]; exact hgM) hopM
  have hMw : n + kM < w := lt_of_le_of_ne (RB_le hwM) (Ne.symm hwMne)
  have hwn : n ≤ w := by
    rcases RB_head hwM with h | ⟨p, c, _, hs, _⟩
    · exact absurd h.symm hwMne
    · exact hs.1
  obtain ⟨gw, hgw⟩ := gate_at (gs := gs) hwn (by omega)
  have hopw : gw.op = GateOp.and ∨ gw.op = GateOp.or := by
    rcases ctx.hops gw (List.mem_of_getElem? hgw) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (ctx.not_not hgt hopt hw hwn hgw h).elim
  have hwr : ∀ r p, LS gs n out w r p → r = n + kt := fun r p h => (hwu r p (n + kt) 0 h ⟨hNl, hw⟩).1
  have hMo : n + kM ≠ out := by omega

  obtain ⟨u0, hUo, hu0l, hu0o, hu0⟩ : ∃ u0, (∀ j, Rch gs n out j → j ≠ out → j ≠ u0 → Uniq gs n out j) ∧
      Rch gs n out u0 ∧ u0 ≠ out ∧ (u0 = n + kM ∨ (¬ Uniq gs n out u0 ∧ Y = 0)) := by
    by_cases hex : ∃ u, Rch gs n out u ∧ u ≠ out ∧ ¬ Uniq gs n out u
    · obtain ⟨u, hul, huo, huu⟩ := hex
      have := hnonu u hul huo huu
      refine ⟨u, fun j hj hjo hju => ?_, hul, huo, Or.inr ⟨huu, by omega⟩⟩
      rcases hpair j u hj hjo hul huo hju (by omega) with h | h
      · exact h
      · exact absurd h huu
    · push Not at hex
      exact ⟨n + kM, fun j hj hjo _ => hex j hj hjo, hMl, hMo, Or.inl rfl⟩
  have hth := hthree u0 hu0l hu0o (by omega)
  have hu0w : u0 ≠ w := by
    rintro rfl
    rcases hu0 with h | ⟨h, _⟩
    · exact hwMne h
    · exact h hwu
  have hY0 : u0 ≠ n + kM → Y = 0 := fun h => by
    rcases hu0 with h' | ⟨_, h'⟩
    · exact absurd h' h
    · exact h'
  have hMu : u0 ≠ n + kM → Uniq gs n out (n + kM) := fun h => hUo _ hMl hMo (Ne.symm h)
  have hNS : ∀ y g', Rch gs n w y → n ≤ y → gs[y - n]? = some g' → g'.op = GateOp.not →
      Rch gs n (n + kM) y := by
    intro y g' hy hyn hg' hop'
    rcases honly (y - n) g' hg' hop' with h | h
    · have := RB_le hy; omega
    · rw [show y = n + kM by omega]; exact RB.refl
  have hrw : ∀ y, Rch gs n w y → y ≠ w → y ≠ u0 → ∀ r p, LS gs n out y r p → Rch gs n w r := by
    intro y hy hyw hyu r p ⟨hr, hs⟩
    exact reader_in hwl (hUo y (RB_trans hwl hy) (by have := RB_le hy; omega) hyu) hy hyw hr hs

  have finish : (∀ p t, RS gs n w p t → t = n + kM ∨ (t = u0 ∧ u0 ≠ n + kM)) →
      (∀ p, RS gs n w p u0 → u0 ≠ n + kM → ∃ r q, LS gs n out u0 r q ∧ r ≠ w) → False := by
    intro hall hu1
    by_cases hallM : ∀ p t, RS gs n w p t → t = n + kM
    · rcases phi_cases hwn hgw hopw hallM with hcp | ⟨c, hcst⟩
      · obtain ⟨X0, hX0⟩ := ctx.hRc kt gt hgt hopt m (by omega)
        apply hX0
        rw [V_not hgt hopt hw rfl, hcp, V_not hgM hopM hm rfl, Bool.not_not]
      · exact ctx.no_const hgt hopt (c := !c) (fun X0 => by rw [V_not hgt hopt hw rfl, hcst])
    · push Not at hallM
      obtain ⟨p, t, hpt, htM⟩ := hallM
      have hu0M : u0 ≠ n + kM := by
        rcases hall p t hpt with h | ⟨_, h⟩
        · exact absurd h htM
        · exact h
      obtain ⟨⟨t0, ht0⟩, ⟨t1, ht1⟩⟩ := htwo w gw hwl hwn hgw
        (by rcases hopw with h | h <;> rw [h] <;> simp) (hY0 hu0M)
      have hne : t0 ≠ t1 := by
        rintro rfl
        rcases hall 0 t0 ht0 with h | ⟨h, _⟩
        · subst h
          have := (hMu hu0M w 0 w 1 ⟨hwl, ht0⟩ ⟨hwl, ht1⟩).2; omega
        · subst h
          obtain ⟨r, q, hrq, hrw'⟩ := hu1 0 ht0 hu0M
          rcases hth (w, 0) (w, 1) (r, q) ⟨hwl, ht0⟩ ⟨hwl, ht1⟩ hrq with h | h | h
          · simp at h
          · simp only [Prod.mk.injEq] at h; exact hrw' h.1.symm
          · simp only [Prod.mk.injEq] at h; exact hrw' h.1.symm
      have hin2 : gw.inputs = [t0, t1] := inputs_two (ctx.hlen gw (List.mem_of_getElem? hgw))
        (RS_get ht0 hgw) (RS_get ht1 hgw)
      have hinP : gw.inputs = [u0, n + kM] ∨ gw.inputs = [n + kM, u0] := by
        rcases hall 0 t0 ht0 with h0 | ⟨h0, _⟩ <;> rcases hall 1 t1 ht1 with h1 | ⟨h1, _⟩
        · exact absurd (h0.trans h1.symm) hne
        · right; rw [hin2, h0, h1]
        · left; rw [hin2, h0, h1]
        · exact absurd (h0.trans h1.symm) hne
      have hu0lt : u0 < w := by
        rcases hinP with h | h
        · have e := hin2.symm.trans h; simp at e; rw [← e.1]; exact RS_lt ht0
        · have e := hin2.symm.trans h; simp at e; rw [← e.2]; exact RS_lt ht1
      have hw' : RS gs n (n + kt) 0 (n + (w - n)) := by rw [show n + (w - n) = w by omega]; exact hw
      have hgw' : gs[w - n]? = some gw := hgw
      obtain ⟨C', hC'⟩ := push_step C ctx.hC kt (w - n) kM u0 m gt gw gM hgt hopt hw' hgw' hopw hinP
        hgM hopM hm (by omega) (by omega) hNl (by rw [show n + (w - n) = w by omega]; exact hwu) (hMu hu0M)
      exact ctx.hH C' hC'

  let A0 : ℕ → Prop := fun y => Rch gs n w y ∧ ¬ Rch gs n (n + kM) y
  have hStM : ∀ y c, Rch gs n (n + kM) y → Rch gs n y c → Rch gs n (n + kM) c := fun y c h1 h2 => RB_trans h1 h2
  by_cases hCb : A0 u0
  · have hu0M : u0 ≠ n + kM := by rintro rfl; exact hCb.2 RB.refl
    have hYz := hY0 hu0M
    by_cases hi : ∀ r p, LS gs n out u0 r p → A0 r
    ·
      obtain ⟨S, hwS, hSA, hS, hSw, hSt, hSin, hinp⟩ := regionS ctx hgt hopt htop hw (fun y => Rch gs n (n + kM) y)
        hStM hNS (fun h => by have := RB_le h; omega) hwn hwr (by
          intro y hy hyS hyw r p hr
          by_cases hyu : y = u0
          · subst hyu; exact (hi r p hr).1
          · exact hrw y hy hyw hyu r p hr)
      have hu0n : n ≤ u0 := by
        by_contra h; exact hCb.2 (hinp u0 (by omega) hCb.1)
      have hu0S := hSin u0 hu0n hCb.1 hCb.2
      have hSl : ∀ y ∈ S, Rch gs n out y := fun y hy => (hS y hy).1
      have hcount := sc_u (out := out) S {n + kM} w u0 (fun _ => 1) hwS hS hSw
        (fun j hj hjw hju => slotsTo_uniq ctx.hlen hSl (hUo j (hSl j hj)
          (by have := hSw j hj; omega) hju))
        (slotsTo_two ctx.hlen hSl hth)
        (by
          intro s hs p j hsj hjS
          have hMj := hSt s hs p j hsj hjS
          simp only [Finset.mem_singleton]
          by_contra hne
          have hju : j ≠ u0 := by rintro rfl; exact hCb.2 hMj
          have hjl : Rch gs n out j := RB.step (hSl s hs) (fun h => h) hsj
          have hjo : j ≠ out := by have := RS_lt hsj; have := hSw s hs; omega
          exact (hSA s hs).2 (below_reader hMl hMj hne (hUo j hjl hjo hju) ⟨hSl s hs, hsj⟩))
        (by
          intro j hj
          simp only [Finset.mem_singleton] at hj
          subst hj
          exact slotsTo_uniq ctx.hlen hSl (hMu hu0M))
      rw [← hYd, hYz] at hcount
      simp at hcount
      have := Finset.card_le_one.1 hcount w hwS u0 hu0S
      exact hu0w this.symm
    ·
      push Not at hi
      obtain ⟨r0, p0, hr0, hr0A⟩ := hi
      have hu0lt : u0 < w := lt_of_le_of_ne (RB_le hCb.1) hu0w
      let Stop : ℕ → Prop := fun y => Rch gs n (n + kM) y ∨ Rch gs n u0 y
      obtain ⟨S, hwS, hSA, hS, hSw, hSt, _, _⟩ := regionS ctx hgt hopt htop hw Stop
        (fun y c h1 h2 => h1.elim (fun h => Or.inl (RB_trans h h2)) (fun h => Or.inr (RB_trans h h2)))
        (fun y g' hy hyn hg' hop' => Or.inl (hNS y g' hy hyn hg' hop'))
        (fun h => h.elim (fun h => absurd (RB_le h) (by omega)) (fun h => absurd (RB_le h) (by omega)))
        hwn hwr (by
          intro y hy hyS hyw r p hr
          exact hrw y hy hyw (by rintro rfl; exact hyS (Or.inr RB.refl)) r p hr)
      have hSl : ∀ y ∈ S, Rch gs n out y := fun y hy => (hS y hy).1
      have hr0S : r0 ∉ S := fun h => hr0A ⟨(hSA r0 h).1, fun h' => (hSA r0 h).2 (Or.inl h')⟩
      have hT : ∀ s ∈ S, ∀ p j, RS gs n s p j → j ∉ S → j ∈ ({n + kM, u0} : Finset ℕ) := by
        intro s hs p j hsj hjS
        have hj := hSt s hs p j hsj hjS
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hne
        push Not at hne
        have hjl : Rch gs n out j := RB.step (hSl s hs) (fun h => h) hsj
        have hjo : j ≠ out := by have := RS_lt hsj; have := hSw s hs; omega
        have hju := hUo j hjl hjo hne.2
        rcases hj with h | h
        · exact (hSA s hs).2 (Or.inl (below_reader hMl h hne.1 hju ⟨hSl s hs, hsj⟩))
        · exact (hSA s hs).2 (Or.inr (below_reader hu0l h hne.2 hju ⟨hSl s hs, hsj⟩))
      have hcount := sc (out := out) S {n + kM, u0} w (fun _ => 1) hwS hS hSw
        (fun j hj hjw => slotsTo_uniq ctx.hlen hSl (hUo j (hSl j hj) (by have := hSw j hj; omega)
          (by rintro rfl; exact (hSA _ hj).2 (Or.inr RB.refl))))
        hT
        (by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with h | h <;> rw [h]
          · exact slotsTo_uniq ctx.hlen hSl (hMu hu0M)
          · exact slotsTo_out ctx.hlen hSl hth hr0 hr0S)
      rw [← hYd, hYz] at hcount
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hcount
      have hc2 := Finset.card_le_two (a := n + kM) (b := u0)
      have hSone : ∀ y ∈ S, y = w := fun y hy => Finset.card_le_one.1 (by omega) y hy w hwS
      apply finish
      · intro p t ht
        have htS : t ∉ S := fun h => by have := hSone t h; have := RS_lt ht; omega
        have := hT w hwS p t ht htS
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, hu0M⟩
      · intro p _ _
        exact ⟨r0, p0, hr0, fun h => hr0S (h ▸ hwS)⟩
  ·
    obtain ⟨S, hwS, hSA, hS, hSw, hSt, _, _⟩ := regionS ctx hgt hopt htop hw (fun y => Rch gs n (n + kM) y)
      hStM hNS (fun h => by have := RB_le h; omega) hwn hwr (by
        intro y hy hyS hyw r p hr
        exact hrw y hy hyw (by rintro rfl; exact hCb ⟨hy, hyS⟩) r p hr)
    have hSl : ∀ y ∈ S, Rch gs n out y := fun y hy => (hS y hy).1
    have hSu : u0 ∉ S := fun h => hCb (hSA u0 h)
    have hT : ∀ s ∈ S, ∀ p j, RS gs n s p j → j ∉ S → j ∈ ({n + kM, u0} : Finset ℕ) := by
      intro s hs p j hsj hjS
      have hj := hSt s hs p j hsj hjS
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hne
      push Not at hne
      have hjl : Rch gs n out j := RB.step (hSl s hs) (fun h => h) hsj
      have hjo : j ≠ out := by have := RS_lt hsj; have := hSw s hs; omega
      exact (hSA s hs).2 (below_reader hMl hj hne.1 (hUo j hjl hjo hne.2) ⟨hSl s hs, hsj⟩)

    have hu0r : ∀ s ∈ S, ∀ p, RS gs n s p u0 → u0 ≠ n + kM → ∃ r q, LS gs n out u0 r q ∧ r ∉ S := by
      intro s hs p hsu hu0M
      have hMu0 : Rch gs n (n + kM) u0 := hSt s hs p u0 hsu hSu
      obtain ⟨r, q, hr, hrs⟩ := last_reader hMu0 (Ne.symm hu0M)
      exact ⟨r, q, ⟨RB_trans hMl hr, hrs⟩, fun h => (hSA r h).2 hr⟩
    have hU' : ∀ j ∈ S, j ≠ w → (slotsTo gs n S j).card ≤ 1 := fun j hj hjw =>
      slotsTo_uniq ctx.hlen hSl (hUo j (hSl j hj) (by have := hSw j hj; omega) (fun h => hSu (h ▸ hj)))
    have hSone : ∀ y ∈ S, y = w := by
      by_cases hu0M : u0 = n + kM
      · have hcount := sc (out := out) S {n + kM} w
          (fun _ => if Uniq gs n out (n + kM) then 1 else 2) hwS hS hSw hU'
          (by
            intro s hs p j hsj hjS
            have := hT s hs p j hsj hjS
            simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with h | h
            · exact h
            · exact h.trans hu0M)
          (by
            intro j hj
            simp only [Finset.mem_singleton] at hj
            subst hj
            split_ifs with hU1
            · exact slotsTo_uniq ctx.hlen hSl hU1
            · exact slotsTo_two ctx.hlen hSl (hu0M ▸ hth))
        rw [← hYd] at hcount
        simp only [Finset.sum_singleton] at hcount
        have : Y + (if Uniq gs n out (n + kM) then 1 else 2) ≤ 2 := by
          split_ifs with hU1
          · omega
          · have := hnonu _ hMl hMo hU1; omega
        exact fun y hy => Finset.card_le_one.1 (by omega) y hy w hwS
      · have hcount := sc (out := out) S {n + kM, u0} w (fun _ => 1) hwS hS hSw hU' hT
          (by
            intro j hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with h | h <;> rw [h]
            · exact slotsTo_uniq ctx.hlen hSl (hMu hu0M)
            · by_cases hrd : ∃ s ∈ S, ∃ p, RS gs n s p u0
              · obtain ⟨s, hs, p, hsp⟩ := hrd
                obtain ⟨r, q, hrq, hrS⟩ := hu0r s hs p hsp hu0M
                exact slotsTo_out ctx.hlen hSl hth hrq hrS
              · push Not at hrd
                apply Finset.card_le_one.2
                intro a ha
                rw [slotsTo_mem ctx.hlen] at ha
                exact absurd ha.2 (hrd a.1 ha.1 a.2))
        rw [← hYd, hY0 hu0M] at hcount
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at hcount
        have hc2 := Finset.card_le_two (a := n + kM) (b := u0)
        exact fun y hy => Finset.card_le_one.1 (by omega) y hy w hwS
    apply finish
    · intro p t ht
      have htS : t ∉ S := fun h => by have := hSone t h; have := RS_lt ht; omega
      have := hT w hwS p t ht htS
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h
      · exact Or.inl h
      · by_cases hu0M : u0 = n + kM
        · exact Or.inl (h.trans hu0M)
        · exact Or.inr ⟨h, hu0M⟩
    · intro p hp hu0M
      obtain ⟨r, q, hrq, hrS⟩ := hu0r w hwS p hp hu0M
      exact ⟨r, q, hrq, fun h => hrS (h ▸ hwS)⟩

end

end W4

namespace W4

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity W3

open Classical

theorem not_nil_true {gs : List Gate} {n k : ℕ} {g : Gate} (hg : gs[k]? = some g) (hop : g.op = GateOp.not)
    (hno : ∀ j, ¬ RS gs n (n + k) 0 j) (X : ℕ → Bool) : V gs n X (fun _ => none) (n + k) = true := by
  rw [V_gate (g := g) rfl (by omega) (by simpa using hg)]
  simp only [gv, hop, GateOp.eval]
  cases hi : g.inputs with
  | nil => simp
  | cons a rest =>
    simp only [List.map_cons, List.headD_cons]
    split_ifs with ha
    · exact absurd ⟨by omega, g, by simpa using hg, by simp [hi], ha, Or.inl rfl⟩ (hno a)
    · simp

theorem replace4 {n : ℕ} (f : (Fin n → Bool) → Bool) (hmono : Monotone f)
    (hess : ∀ i : Fin n, ∃ x, f x ≠ f (Function.update x i (!x i)))
    (C : Circuit) (hC : FanInTwo C) (hsz : C.size ≤ n + 2) (hev : ∀ x, C.eval (List.ofFn x) = f x)
    (hnot : ∃ (k : ℕ) (g : Gate), C.gates[k]? = some g ∧ g.op = GateOp.not) :
    ∃ C', Better n C C' := by
  by_contra H
  push Not at H
  set gs := C.gates with hgs
  set out := C.output with hout_def
  have hf : ∀ x, V gs n (ext x) (fun _ => none) out = f x := fun x => by rw [← eval_eq_V]; exact hev x
  have hops := hops_of_fan hC
  have hlen := hlen_of_fan hC
  have hR1 : ∀ k g, gs[k]? = some g → g.op = GateOp.not → ∀ c, ∃ x,
      V gs n (ext x) (frc (fun _ => none) (n + k) c) out ≠ f x := by
    intro k g hg hop c
    by_contra hall
    push Not at hall
    exact H _ (const_step C hC k g hg hop c (fun x => by rw [hall x, hf]))
  have hR0 : ∀ k g, gs[k]? = some g → g.op = GateOp.not → ∃ j, RS gs n (n + k) 0 j := by
    intro k g hg hop
    by_contra hno
    push Not at hno
    obtain ⟨x, hx⟩ := hR1 k g hg hop true
    apply hx
    rw [← hf, ← not_nil_true hg hop hno (ext x), V_frc_self]
  have hRc : ∀ k g, gs[k]? = some g → g.op = GateOp.not → ∀ j, j < n + k → ∃ X : ℕ → Bool,
      V gs n X (fun _ => none) (n + k) ≠ V gs n X (fun _ => none) j := by
    intro k g hg hop j hj
    by_contra hall
    push Not at hall
    exact H _ (copy_step C hC k g hg hop j hj hall)
  have hNl : ∀ k g, gs[k]? = some g → g.op = GateOp.not → Rch gs n out (n + k) := by
    intro k g hg hop
    by_contra hn
    obtain ⟨x, hx⟩ := hR1 k g hg hop false
    apply hx
    rw [← hf]
    apply V_indep gs n _ _ _ _ (fun _ => False)
    intro y hy
    have hyk : y ≠ n + k := by rintro rfl; exact hn hy
    exact ⟨fun h => h.elim, frc_none_ne hyk, fun _ _ => rfl⟩
  have hin : ∀ i < n, Rch gs n out i := by
    intro i hi
    by_contra hn
    obtain ⟨x, hx⟩ := hess ⟨i, hi⟩
    apply hx
    rw [← hf, ← hf]
    apply V_indep gs n _ _ _ _ (fun _ => False)
    intro y hy
    have hyi : y ≠ i := by rintro rfl; exact hn hy
    refine ⟨fun h => h.elim, rfl, fun _ _ => ?_⟩
    rw [ext_update]
    simp [Function.update_apply, hyi]
  have ctx : Ctx n C f := ⟨hC, hops, hlen, hsz, hf, hmono, hess, H, hR0, hR1, hRc, hNl, hin⟩

  obtain ⟨k0, g0, hg0, hop0⟩ := hnot
  let P : ℕ → Prop := fun k => ∃ g, gs[k]? = some g ∧ g.op = GateOp.not
  have hk0len : k0 ≤ gs.length := le_of_lt (lt_of_getElem_some hg0)
  set kt := Nat.findGreatest P gs.length with hktdef
  have hkt : P kt := Nat.findGreatest_spec hk0len ⟨g0, hg0, hop0⟩
  have htop : ∀ k' (g' : Gate), gs[k']? = some g' → g'.op = GateOp.not → k' ≤ kt := by
    intro k' g' hg' hop'
    exact Nat.le_findGreatest (le_of_lt (lt_of_getElem_some hg')) ⟨g', hg', hop'⟩
  obtain ⟨gt, hgt, hopt⟩ := hkt
  obtain ⟨w, hw⟩ := hR0 kt gt hgt hopt
  have hktm : kt ∈ NT gs := NT_mem.2 ⟨gt, hgt, hopt⟩
  have hout : out < n + gs.length := out_lt (hNl kt gt hgt hopt) (by have := lt_of_getElem_some hgt; omega)
  obtain ⟨X, Y, _, _, hc, _⟩ := count_structc (c := 2) hlen hsz hin hNl hout
  have hpos : 1 ≤ (NT gs).card := Finset.card_pos.2 ⟨kt, hktm⟩
  have hc' : X + Y + (NT gs).card ≤ 3 := hc
  rcases (show (NT gs).card = 1 ∨ (NT gs).card = 2 ∨ (NT gs).card = 3 by omega) with h1 | h2 | h3
  ·
    have honly : ∀ k g, gs[k]? = some g → g.op = GateOp.not → k = kt := fun k g hg hop =>
      Finset.card_le_one.1 (le_of_eq h1) k (NT_mem.2 ⟨g, hg, hop⟩) kt hktm
    exact t1 hops hlen hsz f hf hmono hess kt gt hgt hopt honly w hw (hNl kt gt hgt hopt) (hR1 kt gt hgt hopt)
  ·
    obtain ⟨kM, hkM⟩ := Finset.card_eq_one.1
      (show ((NT gs).erase kt).card = 1 by rw [Finset.card_erase_of_mem hktm, h2])
    have hkMm : kM ∈ (NT gs).erase kt := by rw [hkM]; simp
    obtain ⟨hkMt, hkMN⟩ := Finset.mem_erase.1 hkMm
    obtain ⟨gM, hgM, hopM⟩ := NT_mem.1 hkMN
    have honly : ∀ k g, gs[k]? = some g → g.op = GateOp.not → k = kt ∨ k = kM := by
      intro k g hg hop
      by_cases hk : k = kt
      · exact Or.inl hk
      · have : k ∈ (NT gs).erase kt := Finset.mem_erase.2 ⟨hk, NT_mem.2 ⟨g, hg, hop⟩⟩
        rw [hkM] at this; exact Or.inr (Finset.mem_singleton.1 this)
    have hMt : kM < kt := lt_of_le_of_ne (htop kM gM hgM hopM) hkMt
    obtain ⟨m, hm⟩ := hR0 kM gM hgM hopM
    by_cases hA : Rch gs n w (n + kM)
    · by_cases hwu : Uniq gs n out w
      · exact t2C ctx hgt hopt htop hw hgM hopM hMt honly hm h2 hA hwu
      · exact t2B ctx hgt hopt hw hgM hopM hMt honly hm h2 hA hwu
    · exact t2A ctx hgt hopt hw hgM hopM hMt honly hm hA
  · exact t3 ctx hgt hopt htop hw h3

theorem w4_induct {n : ℕ} (f : (Fin n → Bool) → Bool) (hmono : Monotone f)
    (hess : ∀ i : Fin n, ∃ x, f x ≠ f (Function.update x i (!x i))) :
    ∀ m, ∀ C : Circuit, nn C.gates ≤ m → FanInTwo C → C.size ≤ n + 2 →
      (∀ x, C.eval (List.ofFn x) = f x) →
      ∃ C' : Circuit, Monotone2 C' ∧ C'.size ≤ C.size ∧ ∀ x, C'.eval (List.ofFn x) = f x := by
  intro m
  induction m with
  | zero =>
    intro C hm hC _ hev
    refine ⟨C, ?_, le_rfl, hev⟩
    intro g hg
    refine ⟨?_, (hC g hg).2⟩
    have h0 : isNotOp g.op = false := by
      have := List.countP_eq_zero.1 (Nat.le_zero.1 hm) g hg
      simpa using this
    rcases hops_of_fan hC g hg with h | h | h
    · simp [h]
    · simp [h]
    · rw [h] at h0; simp [isNotOp] at h0
  | succ m ih =>
    intro C hm hC hsz hev
    by_cases hnot : ∃ (k : ℕ) (g : Gate), C.gates[k]? = some g ∧ g.op = GateOp.not
    · obtain ⟨C', hC', hs', hnn, hev'⟩ := replace4 f hmono hess C hC hsz hev hnot
      obtain ⟨C'', h1, h2, h3⟩ := ih C' (by omega) hC' (by omega) (fun x => by rw [hev', hev])
      exact ⟨C'', h1, by omega, h3⟩
    · exact ih C (by
        have : nn C.gates = 0 := by
          apply List.countP_eq_zero.2
          intro g hg hp
          obtain ⟨k, hk⟩ := mem_getElem hg
          exact hnot ⟨k, g, hk, (isNotOp_iff _).1 (by simpa using hp)⟩
        omega) hC hsz hev

theorem w4_general (n : ℕ) (f : (Fin n → Bool) → Bool) (hmono : Monotone f)
    (hess : ∀ i : Fin n, ∃ x, f x ≠ f (Function.update x i (!x i)))
    (C : Circuit) (hC : FanInTwo C) (hev : ∀ x, C.eval (List.ofFn x) = f x) (hsz : C.size ≤ n + 2) :
    ∃ C' : Circuit, Monotone2 C' ∧ C'.size ≤ C.size ∧ ∀ x, C'.eval (List.ofFn x) = f x :=
  w4_induct f hmono hess _ C le_rfl hC hsz hev

theorem w4_has (n : ℕ) (f : (Fin n → Bool) → Bool) (hmono : Monotone f)
    (hess : ∀ i : Fin n, ∃ x, f x ≠ f (Function.update x i (!x i)))
    (s : ℕ) (hs : HasCircuitSize n f s) (hsn : s ≤ n + 2) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x, C.eval (List.ofFn x) = f x := by
  obtain ⟨C, hC, hCs, hev⟩ := hs
  obtain ⟨C', h1, h2, h3⟩ := w4_general n f hmono hess C hC hev (by omega)
  exact ⟨C', h1, by omega, h3⟩

theorem w4_row (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hess : ∀ i : Fin n, ∃ x, f x ≠ f (Function.update x i (!x i)))
    (D : Circuit) (hD : Monotone2 D) (hDs : D.size ≤ n + 3) (hev : ∀ x, D.eval (List.ofFn x) = f x) :
    Row n f := by
  intro s hs
  by_cases hsn : s ≤ n + 2
  · exact w4_has n f (mono_of_monotone2 f D hD hev) hess s hs hsn
  · exact ⟨D, hD, by omega, hev⟩

end W4

end PEqualNP.Outside.L_lib_7482_aux

theorem PEqualNP.Outside.L_lib_7482 : (∀ (n : ℕ) (f : (Fin n → Bool) → Bool), (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) → (∀ i : Fin n, ∃ x : Fin n → Bool, f x ≠ f (Function.update x i (!x i))) → (∃ M : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ n + 3 ∧ ∀ x : Fin n → Bool, M.eval (List.ofFn x) = f x) → ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize n f s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) := by
  intro n f _ hess hM s hs
  obtain ⟨M, hM2, hMs, hMev⟩ := hM
  exact PEqualNP.Outside.L_lib_7482_aux.W4.w4_row n f hess M hM2 hMs hMev s hs
