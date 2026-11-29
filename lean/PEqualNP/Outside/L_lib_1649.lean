import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1649

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

private def isAnd : GateOp → Bool
  | .and => true
  | _ => false

private def isOr : GateOp → Bool
  | .or => true
  | _ => false

private lemma isAnd_eq_true (op : GateOp) : isAnd op = true ↔ op = .and := by
  cases op <;> simp [isAnd]

private lemma isOr_eq_true (op : GateOp) : isOr op = true ↔ op = .or := by
  cases op <;> simp [isOr]

private lemma list_getElem_eq_of_eq {α : Type*} (l : List α) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i] = l[j] := by
  subst h; rfl

private lemma foldl_attach_eq {α β : Type*} (f : β → α → β) (init : β) {l₁ l₂ : List α} (h : l₁ = l₂) :
    l₁.attach.foldl (fun acc x => f acc x.1) init = l₂.attach.foldl (fun acc x => f acc x.1) init := by
  subst h; rfl

private def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w

private lemma wiresFrom_nil (w : List Bool) : wiresFrom [] w = w := rfl

private lemma wiresFrom_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    wiresFrom (g :: gs) w =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

private lemma wiresFrom_append (gs₁ gs₂ : List Gate) (w : List Bool) :
    wiresFrom (gs₁ ++ gs₂) w = wiresFrom gs₂ (wiresFrom gs₁ w) := by
  simp [wiresFrom, List.foldl_append]

private lemma circuit_wires_eq (C : Circuit) (x : List Bool) :
    C.wires x = wiresFrom C.gates x := rfl

private lemma wiresFrom_length (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [wiresFrom]
  | cons g gs ih =>
    rw [wiresFrom_cons, ih, List.length_append]
    simp
    omega

private lemma wiresFrom_getD_lt (gs : List Gate) (w : List Bool) {i : Nat} (hi : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [wiresFrom_cons]
    have hi' : i < (w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]).length := by
      simp
      omega
    rw [ih _ hi']
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma wiresFrom_getD_step (gs : List Gate) (w : List Bool) {k : Nat} (hk : k < gs.length)
    (hrb : ∀ i ∈ gs[k].inputs, i < w.length + k) :
    (wiresFrom gs w).getD (w.length + k) false =
      gs[k].op.eval (gs[k].inputs.map fun i => (wiresFrom gs w).getD i false) := by
  induction gs generalizing w k with
  | nil => simp at hk
  | cons g gs ih =>
    cases k with
    | zero =>
      rw [wiresFrom_cons]
      simp only [Nat.add_zero]
      have hlen : w.length < (w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]).length := by
        simp
      rw [wiresFrom_getD_lt gs _ hlen]
      have hlast :
          (w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]).getD w.length false =
            g.op.eval (g.inputs.map fun j => w.getD j false) := by
        simp [List.getD_eq_getElem?_getD]
      rw [hlast]
      congr 1
      apply List.map_congr_left
      intro i hi
      have hil : i < w.length := by
        have := hrb i hi
        omega
      have hi' : i < (w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]).length := by
        simp
        omega
      rw [wiresFrom_getD_lt gs _ hi']
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hil]
    | succ k' =>
      rw [wiresFrom_cons]
      have hk' : k' < gs.length := Nat.lt_of_succ_lt_succ hk
      set w' := w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]
      have hw' : w'.length = w.length + 1 := by simp [w']
      have heq : w.length + (k' + 1) = w'.length + k' := by omega
      rw [heq]
      have hrb' : ∀ i ∈ gs[k'].inputs, i < w'.length + k' := by
        intro i hi
        have := hrb i hi
        omega
      exact ih w' hk' hrb'

private lemma gateAt_eq_getElem (C : Circuit) {k : Nat} (hk : k < C.gates.length) :
    gateAt C k = C.gates[k] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hk]

private lemma circuit_wires_getD_gate (C : Circuit) (x : List Bool)
    (hRB : ReadsBack x.length C) {k : Nat} (hk : k < C.gates.length) :
    (C.wires x).getD (x.length + k) false =
      C.gates[k].op.eval (C.gates[k].inputs.map fun i => (C.wires x).getD i false) := by
  rw [circuit_wires_eq]
  apply wiresFrom_getD_step C.gates x hk
  intro i hi
  have := hRB k hk i
  rw [gateAt_eq_getElem C hk] at this
  exact this hi

private lemma circuit_wires_getD_input (C : Circuit) (x : List Bool) {i : Nat} (hi : i < x.length) :
    (C.wires x).getD i false = x.getD i false := by
  rw [circuit_wires_eq]
  exact wiresFrom_getD_lt C.gates x hi

private lemma list_all_id_eq_true (l : List Bool) :
    l.all id = true ↔ ∀ b ∈ l, b = true := by
  simp

private lemma list_any_id_eq_true (l : List Bool) :
    l.any id = true ↔ ∃ b ∈ l, b = true := by
  simp

private lemma list_all_id_ofFn {n : Nat} (x : Fin n → Bool) :
    (List.ofFn x).all id = true ↔ ∀ j : Fin n, x j = true := by
  simp [List.mem_ofFn]

private def inpX {n : Nat} (x : Fin n → Bool) : List Bool :=
  List.ofFn x ++ [false, true]

private lemma inpX_length {n : Nat} (x : Fin n → Bool) : (inpX x).length = n + 2 := by
  simp [inpX]

private lemma inpX_getD_lt {n : Nat} (x : Fin n → Bool) {j : Nat} (hj : j < n) :
    (inpX x).getD j false = x ⟨j, hj⟩ := by
  have h1 : j < (List.ofFn x).length := by simp [hj]
  simp [inpX, List.getD_eq_getElem?_getD, List.getElem?_append_left h1, hj]

private lemma inpX_getD_n {n : Nat} (x : Fin n → Bool) :
    (inpX x).getD n false = false := by
  have hlen : (List.ofFn x).length = n := List.length_ofFn
  simp [inpX, List.getD_eq_getElem?_getD, hlen]

private lemma inpX_getD_n1 {n : Nat} (x : Fin n → Bool) :
    (inpX x).getD (n + 1) false = true := by
  have hlen : (List.ofFn x).length = n := List.length_ofFn
  simp [inpX, List.getD_eq_getElem?_getD, hlen]

private def evalW (C : Circuit) (n : Nat) (w : Nat) (x : Fin n → Bool) : Bool :=
  (C.wires (inpX x)).getD w false

private lemma evalW_lt (C : Circuit) {n : Nat} {j : Nat} (hj : j < n) (x : Fin n → Bool) :
    evalW C n j x = x ⟨j, hj⟩ := by
  unfold evalW
  rw [circuit_wires_getD_input C (inpX x) (by rw [inpX_length]; omega)]
  exact inpX_getD_lt x hj

private lemma evalW_n (C : Circuit) {n : Nat} (x : Fin n → Bool) :
    evalW C n n x = false := by
  unfold evalW
  rw [circuit_wires_getD_input C (inpX x) (by rw [inpX_length]; omega)]
  exact inpX_getD_n x

private lemma evalW_n1 (C : Circuit) {n : Nat} (x : Fin n → Bool) :
    evalW C n (n + 1) x = true := by
  unfold evalW
  rw [circuit_wires_getD_input C (inpX x) (by rw [inpX_length]; omega)]
  exact inpX_getD_n1 x

private lemma evalW_gate (C : Circuit) {n : Nat} (hRB : ReadsBack (n + 2) C)
    {k : Nat} (hk : k < C.gates.length) (x : Fin n → Bool) :
    evalW C n (n + 2 + k) x =
      C.gates[k].op.eval (C.gates[k].inputs.map fun i => evalW C n i x) := by
  unfold evalW
  have hlen : (inpX x).length = n + 2 := inpX_length x
  have hRB' : ReadsBack (inpX x).length C := by rw [hlen]; exact hRB
  have h := circuit_wires_getD_gate C (inpX x) hRB' hk
  rw [hlen] at h
  exact h

private lemma evalW_mono (C : Circuit) {n : Nat} (hMono : Monotone2 C) (hRB : ReadsBack (n + 2) C)
    {x y : Fin n → Bool} (hxy : ∀ j, x j = true → y j = true) :
    ∀ w < n + 2 + C.gates.length, evalW C n w x = true → evalW C n w y = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hwx
    by_cases h1 : w < n
    · rw [evalW_lt C h1] at hwx ⊢
      exact hxy ⟨w, h1⟩ hwx
    · by_cases h2 : w = n
      · subst h2
        rw [evalW_n] at hwx
        cases hwx
      · by_cases h3 : w = n + 1
        · subst h3
          exact evalW_n1 C y
        · have hge : n + 2 ≤ w := by omega
          set k := w - (n + 2)
          have hk : k < C.gates.length := by omega
          have hw_eq : w = n + 2 + k := by omega
          rw [hw_eq] at hwx ⊢
          rw [evalW_gate C hRB hk] at hwx ⊢
          have hgmem : C.gates[k] ∈ C.gates := List.getElem_mem hk
          have hop := (hMono _ hgmem).1
          rcases hop with hop | hop
          · rw [hop] at hwx ⊢
            simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq, forall_exists_index,
              and_imp, forall_apply_eq_imp_iff₂] at hwx ⊢
            intro i hi
            have hil : i < n + 2 + k := by
              have := hRB k hk i
              rw [gateAt_eq_getElem C hk] at this
              exact this hi
            exact ih i (by omega) (by omega) (hwx i hi)
          · rw [hop] at hwx ⊢
            simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at hwx ⊢
            rcases hwx with ⟨_, ⟨i, hi, rfl⟩, hix⟩
            have hil : i < n + 2 + k := by
              have := hRB k hk i
              rw [gateAt_eq_getElem C hk] at this
              exact this hi
            exact ⟨evalW C n i y, ⟨i, hi, rfl⟩, ih i (by omega) (by omega) hix⟩

private lemma filter_decide_length_eq {α : Type*} (l : List α) (p q : α → Bool)
    (hpq : ∀ a ∈ l, p a = q a) :
    (l.filter p).length = (l.filter q).length := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    have hhead : p a = q a := hpq a (by simp)
    have htail : ∀ b ∈ tl, p b = q b := fun b hb => hpq b (by simp [hb])
    simp only [List.filter_cons, hhead]
    cases q a <;> simp [ih htail]

private lemma filter_and_eq (gs : List Gate) :
    (gs.filter (fun g => @decide (g.op = .and) (Classical.propDecidable _))).length =
      (gs.filter (fun g => isAnd g.op)).length :=
  filter_decide_length_eq gs _ _ (fun g _ => by
    apply Bool.eq_iff_iff.mpr
    rw [@decide_eq_true_eq _ (Classical.propDecidable _), isAnd_eq_true])

private lemma filter_or_eq (gs : List Gate) :
    (gs.filter (fun g => @decide (g.op = .or) (Classical.propDecidable _))).length =
      (gs.filter (fun g => isOr g.op)).length :=
  filter_decide_length_eq gs _ _ (fun g _ => by
    apply Bool.eq_iff_iff.mpr
    rw [@decide_eq_true_eq _ (Classical.propDecidable _), isOr_eq_true])

private lemma card_filter_range_eq_list_filter_length {α : Type*} (l : List α) (d : α) (p : α → Bool) :
    ((Finset.range l.length).filter (fun k => p (l.getD k d))).card =
      (l.filter p).length := by
  induction l with
  | nil => simp
  | cons b ys ih =>
    have hrange : Finset.range (b :: ys).length =
        insert 0 ((Finset.range ys.length).image Nat.succ) := by
      ext k
      cases k with
      | zero => simp
      | succ m => simp
    rw [hrange, Finset.filter_insert]
    have hnotmem : 0 ∉ (Finset.range ys.length).image Nat.succ := by simp
    have himg :
        ((Finset.range ys.length).image Nat.succ).filter (fun k => p ((b :: ys).getD k d)) =
          ((Finset.range ys.length).filter (fun k => p (ys.getD k d))).image Nat.succ := by
      ext k
      cases k with
      | zero => simp
      | succ m => simp [List.getD_eq_getElem?_getD]
    have hcard :
        (((Finset.range ys.length).image Nat.succ).filter
          (fun k => p ((b :: ys).getD k d))).card =
          ((Finset.range ys.length).filter (fun k => p (ys.getD k d))).card := by
      rw [himg, Finset.card_image_of_injective _ Nat.succ_injective]
    have h0 : (b :: ys).getD 0 d = b := by simp [List.getD_eq_getElem?_getD]
    rw [h0]
    cases hpb : p b with
    | true =>
      simp only [hpb, ite_true, List.filter_cons, List.length_cons]
      rw [Finset.card_insert_of_notMem (by intro h; exact hnotmem (Finset.mem_of_mem_filter _ h))]
      rw [hcard, ih]
    | false =>
      simp only [hpb, Bool.false_eq_true, ite_false, List.filter_cons]
      rw [hcard, ih]

private lemma nodup_of_toFinset_card_eq {α : Type*} [DecidableEq α] (l : List α)
    (h : l.toFinset.card = l.length) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    simp only [List.toFinset_cons, List.length_cons] at h
    by_cases ha : a ∈ tl.toFinset
    · rw [Finset.insert_eq_of_mem ha] at h
      have hle : tl.toFinset.card ≤ tl.length := List.toFinset_card_le tl
      omega
    · rw [Finset.card_insert_of_notMem ha] at h
      have htl : tl.toFinset.card = tl.length := by omega
      exact List.nodup_cons.mpr ⟨by simpa using ha, ih htl⟩

private lemma sum_eq_mul_of_le {α : Type*} [DecidableEq α] (s : Finset α) (f : α → Nat) (c : Nat)
    (hle : ∀ a ∈ s, f a ≤ c) (heq : ∑ a ∈ s, f a = s.card * c) :
    ∀ a ∈ s, f a = c := by
  intro a ha
  by_contra hne
  have hlt : f a < c := Nat.lt_of_le_of_ne (hle a ha) hne
  have hsplit := Finset.add_sum_erase s f ha
  have hrest : ∑ b ∈ s.erase a, f b ≤ (s.erase a).card * c := by
    calc ∑ b ∈ s.erase a, f b
        ≤ ∑ _b ∈ s.erase a, c := Finset.sum_le_sum (fun b hb => hle b (Finset.mem_of_mem_erase hb))
      _ = (s.erase a).card * c := by simp
  have hcard : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
  have hsum_lt : f a + ∑ b ∈ s.erase a, f b < s.card * c := by
    calc f a + ∑ b ∈ s.erase a, f b
        < c + (s.erase a).card * c := by omega
      _ = ((s.erase a).card + 1) * c := by ring
      _ = s.card * c := by rw [hcard]
  omega

private lemma mem_flatMap_toList_iff {α β : Type*} [DecidableEq α] (s : Finset α)
    (f : α → List β) (y : β) :
    y ∈ s.toList.flatMap f ↔ ∃ a ∈ s, y ∈ f a := by
  simp [Finset.mem_toList]

private lemma length_flatMap_toList {α β : Type*} [DecidableEq α] (s : Finset α)
    (f : α → List β) :
    (s.toList.flatMap f).length = ∑ a ∈ s, (f a).length := by
  have hgen : ∀ l : List α, l.Nodup → (l.flatMap f).length = ∑ a ∈ l.toFinset, (f a).length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a tl ih =>
      intro hnd
      rcases List.nodup_cons.mp hnd with ⟨ha, htl⟩
      simp only [List.flatMap_cons, List.length_append, List.toFinset_cons]
      rw [Finset.sum_insert (by simpa using ha), ih htl]
  have h1 := hgen s.toList (Finset.nodup_toList s)
  have h2 : s.toList.toFinset = s := by ext a; simp
  rw [h2] at h1
  exact h1

section Dir1

variable (C : Circuit) (n : Nat)

private def allOnes (n : Nat) : Fin n → Bool := fun _ => true

private def dropOne {n : Nat} (j : Fin n) : Fin n → Bool := fun k => decide (k ≠ j)

private noncomputable def pickOrInput (C : Circuit) (n : Nat) (k : Nat) : Nat :=
  letI := Classical.propDecidable
  if h : ∃ u ∈ (gateAt C k).inputs, evalW C n u (allOnes n) = true then
    Classical.choose h
  else
    0

private lemma pickOrInput_spec (C : Circuit) {n : Nat} (hRB : ReadsBack (n + 2) C)
    {k : Nat} (hk : k < C.gates.length) (hor : C.gates[k].op = .or)
    (htrue : evalW C n (n + 2 + k) (allOnes n) = true) :
    pickOrInput C n k ∈ C.gates[k].inputs ∧
      evalW C n (pickOrInput C n k) (allOnes n) = true ∧
      pickOrInput C n k < n + 2 + k := by
  have hex : ∃ u ∈ (gateAt C k).inputs, evalW C n u (allOnes n) = true := by
    rw [evalW_gate C hRB hk, hor] at htrue
    simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at htrue
    rcases htrue with ⟨_, ⟨u, hu, rfl⟩, hut⟩
    rw [gateAt_eq_getElem C hk]
    exact ⟨u, hu, hut⟩
  have hspec : pickOrInput C n k ∈ (gateAt C k).inputs ∧
      evalW C n (pickOrInput C n k) (allOnes n) = true := by
    unfold pickOrInput
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact Classical.choose_spec hex
  rw [gateAt_eq_getElem C hk] at hspec
  refine ⟨hspec.1, hspec.2, ?_⟩
  have := hRB k hk (pickOrInput C n k)
  rw [gateAt_eq_getElem C hk] at this
  exact this hspec.1

private noncomputable def traceData (C : Circuit) (n : Nat) (w : Nat) : Nat × Finset Nat × Finset (Fin n) :=
  if h1 : w < n then
    (w, ∅, {⟨w, h1⟩})
  else if h2 : w < n + 2 then
    (w, ∅, ∅)
  else if hk : w - (n + 2) < C.gates.length then
    let k := w - (n + 2)
    let g := C.gates[k]
    if isOr g.op then
      let u := pickOrInput C n k
      if hu : u < w then
        traceData C n u
      else
        (w, ∅, ∅)
    else
      let subs := g.inputs.attach.map (fun ⟨u, _⟩ =>
        if hu : u < w then traceData C n u else (u, ∅, ∅))
      let S := subs.foldl (fun acc t => acc ∪ t.2.1) {k}
      let L := subs.foldl (fun acc t => acc ∪ t.2.2) ∅
      (w, S, L)
  else
    (w, ∅, ∅)
termination_by w

private noncomputable def canonW (C : Circuit) (n : Nat) (w : Nat) : Nat := (traceData C n w).1
private noncomputable def andConeW (C : Circuit) (n : Nat) (w : Nat) : Finset Nat := (traceData C n w).2.1
private noncomputable def leafConeW (C : Circuit) (n : Nat) (w : Nat) : Finset (Fin n) := (traceData C n w).2.2

private def genW (C : Circuit) (n : Nat) (w : Nat) : Finset Nat :=
  if w < n then {w}
  else if w = n then ∅
  else if w = n + 1 then {n + 1}
  else if hk : w - (n + 2) < C.gates.length then
    let k := w - (n + 2)
    if isAnd C.gates[k].op then {w}
    else
      C.gates[k].inputs.attach.foldl
        (fun acc ⟨u, _⟩ => if _hu : u < w then acc ∪ genW C n u else acc) ∅
  else ∅
termination_by w

private lemma genW_or_mem (C : Circuit) {n k : Nat} (hRB : ReadsBack (n + 2) C)
    (hk : k < C.gates.length) (hne_and : isAnd C.gates[k].op = false) (v : Nat) :
    v ∈ genW C n (n + 2 + k) ↔ ∃ u ∈ C.gates[k].inputs, v ∈ genW C n u := by
  have hstep : genW C n (n + 2 + k) =
      C.gates[k].inputs.attach.foldl
        (fun acc ⟨u, _⟩ => if _hu : u < n + 2 + k then acc ∪ genW C n u else acc) ∅ := by
    rw [genW]
    have ha : ¬ (n + 2 + k < n) := by omega
    have hb : ¬ (n + 2 + k = n) := by omega
    have hc : ¬ (n + 2 + k = n + 1) := by omega
    have hd : n + 2 + k - (n + 2) = k := by omega
    simp only [ha, hb, hc, hd, hk, ite_false, dite_true, hne_and, Bool.false_eq_true]
    exact foldl_attach_eq (fun acc u => if _hu : u < n + 2 + k then acc ∪ genW C n u else acc) ∅
      (congrArg Gate.inputs (list_getElem_eq_of_eq C.gates (by omega) hk hd))
  rw [hstep]
  have hfold : ∀ (l : List {u // u ∈ C.gates[k].inputs}) (init : Finset Nat),
      v ∈ l.foldl (fun acc ⟨u, _⟩ => if _hu : u < n + 2 + k then acc ∪ genW C n u else acc) init ↔
        v ∈ init ∨ ∃ x ∈ l, v ∈ genW C n x.1 := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons hd tl iht =>
      intro init
      have hhlt : hd.1 < n + 2 + k := by
        have := hRB k hk hd.1; rw [gateAt_eq_getElem C hk] at this; exact this hd.2
      simp only [List.foldl_cons, hhlt, dite_true, iht, Finset.mem_union, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨y, hy, hv⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hd, Or.inl rfl, h⟩
        · exact Or.inr ⟨y, Or.inr hy, hv⟩
      · rintro (h | ⟨y, rfl | hy, hv⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr hv)
        · exact Or.inr ⟨y, hy, hv⟩
  rw [hfold]
  simp only [Finset.notMem_empty, false_or, List.mem_attach, true_and, Subtype.exists, exists_prop]

private def orCountC (C : Circuit) (k : Nat) : Nat :=
  ((C.gates.take k).filter (fun g => isOr g.op)).length

private def orIndicesC (C : Circuit) : List Nat :=
  (List.range C.gates.length).filter (fun k => isOr (gateAt C k).op)

private lemma orCountC_mono (C : Circuit) {k₁ k₂ : Nat} (hlt : k₁ < k₂) (hk₂ : k₂ ≤ C.gates.length)
    (hor₁ : (C.gates[k₁]'(by omega)).op = .or) : orCountC C k₁ < orCountC C k₂ := by
  have hk₁ : k₁ < C.gates.length := by omega
  have htake : C.gates.take k₂ =
      C.gates.take k₁ ++ (C.gates[k₁] :: (C.gates.drop (k₁ + 1)).take (k₂ - (k₁ + 1))) := by
    have h1 : C.gates.take k₂ = C.gates.take (k₁ + 1) ++ (C.gates.drop (k₁ + 1)).take (k₂ - (k₁ + 1)) := by
      have := List.take_add (l := C.gates) (i := k₁ + 1) (j := k₂ - (k₁ + 1))
      rw [show k₁ + 1 + (k₂ - (k₁ + 1)) = k₂ by omega] at this
      exact this
    rw [h1, List.take_succ_eq_append_getElem hk₁, List.append_assoc]
    rfl
  unfold orCountC
  rw [htake, List.filter_append, List.length_append, List.filter_cons]
  have hisor : isOr C.gates[k₁].op = true := (isOr_eq_true _).mpr hor₁
  simp only [hisor, ite_true, List.length_cons]
  omega

private lemma orCountC_lt (C : Circuit) {k : Nat} (hk : k < C.gates.length)
    (hor : C.gates[k].op = .or) :
    orCountC C k < (C.gates.filter (fun g => isOr g.op)).length := by
  have h := orCountC_mono C hk le_rfl hor
  simpa [orCountC, List.take_length] using h

private lemma orIndicesC_main (C : Circuit) :
    ∀ (m : Nat), m ≤ C.gates.length →
      let idx := (List.range m).filter (fun k => isOr (gateAt C k).op)
      idx.length = orCountC C m ∧
      ∀ r (hr : r < idx.length),
        idx[r] < m ∧ (gateAt C idx[r]).op = .or ∧ orCountC C idx[r] = r := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨by simp [orCountC], fun r hr => by simp at hr⟩
  | succ m ih =>
    intro hm
    have ihm := ih (by omega)
    have hstep : (List.range (m + 1)).filter (fun k => isOr (gateAt C k).op) =
        (List.range m).filter (fun k => isOr (gateAt C k).op) ++
          if isOr (gateAt C m).op then [m] else [] := by
      rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    have horStep : orCountC C (m + 1) = orCountC C m + if isOr (gateAt C m).op then 1 else 0 := by
      unfold orCountC
      rw [List.take_succ_eq_append_getElem (by omega), List.filter_append, List.length_append,
        List.filter_cons, List.filter_nil, gateAt_eq_getElem C (by omega)]
      cases isOr C.gates[m].op <;> rfl
    refine ⟨?_, ?_⟩
    · rw [hstep, List.length_append, ihm.1, horStep]
      cases isOr (gateAt C m).op <;> rfl
    · intro r hr
      set prev := (List.range m).filter (fun k => isOr (gateAt C k).op)
      have hstep' : (List.range (m + 1)).filter (fun k => isOr (gateAt C k).op) =
          prev ++ if isOr (gateAt C m).op then [m] else [] := hstep
      simp only [hstep'] at hr ⊢
      by_cases hrm : r < prev.length
      · rw [List.getElem_append_left hrm]
        rcases ihm.2 r hrm with ⟨h1, h2, h3⟩
        exact ⟨by omega, h2, h3⟩
      · by_cases hdm : isOr (gateAt C m).op = true
        · simp only [hdm, ite_true, List.length_append, List.length_singleton] at hr
          have hreq : r = prev.length := by omega
          subst hreq
          simp only [hdm, ite_true, List.getElem_append_right (le_refl prev.length),
            Nat.sub_self, List.getElem_singleton]
          refine ⟨by omega, (isOr_eq_true _).mp hdm, ihm.1.symm⟩
        · have hdf : isOr (gateAt C m).op = false := by
            cases hb : isOr (gateAt C m).op <;> simp_all
          simp only [hdf, Bool.false_eq_true, ite_false, List.append_nil] at hr
          omega

private lemma orIndicesC_len (C : Circuit) :
    (orIndicesC C).length = (C.gates.filter (fun g => isOr g.op)).length := by
  have h := (orIndicesC_main C C.gates.length le_rfl).1
  simpa [orIndicesC, orCountC, List.take_length] using h

private lemma orIndicesC_getElem (C : Circuit) {r : Nat} (hr : r < (orIndicesC C).length) :
    (orIndicesC C)[r] < C.gates.length ∧
    (C.gates[(orIndicesC C)[r]]'(by
      have hm := List.getElem_mem hr
      simp only [orIndicesC, List.mem_filter, List.mem_range] at hm
      exact hm.1)).op = .or ∧
    orCountC C (orIndicesC C)[r] = r := by
  rcases (orIndicesC_main C C.gates.length le_rfl).2 r hr with ⟨h1, h2, h3⟩
  refine ⟨h1, ?_, h3⟩
  rw [gateAt_eq_getElem C h1] at h2
  exact h2

private lemma foldl_union_mem {α β : Type*} [DecidableEq β] (l : List α) (f : α → Finset β)
    (init : Finset β) (x : β) :
    x ∈ l.foldl (fun acc a => acc ∪ f a) init ↔ x ∈ init ∨ ∃ a ∈ l, x ∈ f a := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨b, hb, hxb⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, Or.inl rfl, h⟩
      · exact Or.inr ⟨b, Or.inr hb, hxb⟩
    · rintro (h | ⟨b, rfl | hb, hxb⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr hxb)
      · exact Or.inr ⟨b, hb, hxb⟩

private lemma traceData_lt (C : Circuit) {n w : Nat} (hw : w < n) :
    traceData C n w = (w, ∅, {⟨w, hw⟩}) := by
  rw [traceData]
  simp [hw]

private lemma traceData_n1 (C : Circuit) (n : Nat) :
    traceData C n (n + 1) = (n + 1, ∅, ∅) := by
  rw [traceData]
  have h1 : ¬ (n + 1 < n) := by omega
  have h2 : n + 1 < n + 2 := by omega
  simp [h1, h2]

private lemma traceData_or (C : Circuit) {n k : Nat} (hRB : ReadsBack (n + 2) C)
    (hk : k < C.gates.length) (hor : C.gates[k].op = .or)
    (htrue : evalW C n (n + 2 + k) (allOnes n) = true) :
    traceData C n (n + 2 + k) = traceData C n (pickOrInput C n k) := by
  have hpick := pickOrInput_spec C hRB hk hor htrue
  rw [traceData]
  have h1 : ¬ (n + 2 + k < n) := by omega
  have h2 : ¬ (n + 2 + k < n + 2) := by omega
  have hk' : n + 2 + k - (n + 2) = k := by omega
  have hisor : isOr C.gates[k].op = true := (isOr_eq_true _).mpr hor
  simp only [h1, h2, dite_false, hk', hk, dite_true, hisor, ite_true, hpick.2.2]

private lemma traceData_and (C : Circuit) {n k : Nat} (hRB : ReadsBack (n + 2) C)
    (hk : k < C.gates.length) (hand : C.gates[k].op = .and) :
    canonW C n (n + 2 + k) = n + 2 + k ∧
      (∀ r, r ∈ andConeW C n (n + 2 + k) ↔ r = k ∨ ∃ u ∈ C.gates[k].inputs, r ∈ andConeW C n u) ∧
      (∀ j, j ∈ leafConeW C n (n + 2 + k) ↔ ∃ u ∈ C.gates[k].inputs, j ∈ leafConeW C n u) := by
  have h1 : ¬ (n + 2 + k < n) := by omega
  have h2 : ¬ (n + 2 + k < n + 2) := by omega
  have hk' : n + 2 + k - (n + 2) = k := by omega
  have hne : isOr C.gates[k].op = false := by rw [hand]; rfl
  have htd : traceData C n (n + 2 + k) =
      let subs := C.gates[k].inputs.attach.map (fun ⟨u, _⟩ =>
        if _hu : u < n + 2 + k then traceData C n u else (u, ∅, ∅))
      (n + 2 + k,
        subs.foldl (fun acc t => acc ∪ t.2.1) {k},
        subs.foldl (fun acc t => acc ∪ t.2.2) ∅) := by
    rw [traceData]
    simp only [h1, h2, dite_false, hk', hk, dite_true, hne, Bool.false_eq_true, ite_false]
    have hge_eq : C.gates[n + 2 + k - (n + 2)]'(by omega) = C.gates[k] :=
      list_getElem_eq_of_eq C.gates (by omega) hk hk'
    rw [hge_eq]
  refine ⟨?_, ?_, ?_⟩
  · simp [canonW, htd]
  · intro r
    simp only [andConeW, htd]
    rw [foldl_union_mem]
    simp only [Finset.mem_singleton, List.mem_map, List.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro (rfl | ⟨t, ⟨u, hu, rfl⟩, hr⟩)
      · exact Or.inl rfl
      · have hult : u < n + 2 + k := by
          have := hRB k hk u
          rw [gateAt_eq_getElem C hk] at this
          exact this hu
        simp only [hult, dite_true] at hr
        exact Or.inr ⟨u, hu, hr⟩
    · rintro (rfl | ⟨u, hu, hr⟩)
      · exact Or.inl rfl
      · have hult : u < n + 2 + k := by
          have := hRB k hk u
          rw [gateAt_eq_getElem C hk] at this
          exact this hu
        right
        refine ⟨traceData C n u, ⟨u, hu, ?_⟩, hr⟩
        simp [hult]
  · intro j
    simp only [leafConeW, htd]
    rw [foldl_union_mem]
    simp only [Finset.notMem_empty, false_or, List.mem_map, List.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨t, ⟨u, hu, rfl⟩, hj⟩
      have hult : u < n + 2 + k := by
        have := hRB k hk u
        rw [gateAt_eq_getElem C hk] at this
        exact this hu
      simp only [hult, dite_true] at hj
      exact ⟨u, hu, hj⟩
    · rintro ⟨u, hu, hj⟩
      have hult : u < n + 2 + k := by
        have := hRB k hk u
        rw [gateAt_eq_getElem C hk] at this
        exact this hu
      refine ⟨traceData C n u, ⟨u, hu, ?_⟩, hj⟩
      simp [hult]

private lemma trace_props (C : Circuit) {n : Nat} (hMono : Monotone2 C) (hRB : ReadsBack (n + 2) C) :
    ∀ w < n + 2 + C.gates.length, evalW C n w (allOnes n) = true →
      canonW C n w ≤ w ∧
      canonW C n w ≠ n ∧
      evalW C n (canonW C n w) (allOnes n) = true ∧
      traceData C n (canonW C n w) = traceData C n w ∧
      (∀ x : Fin n → Bool, evalW C n (canonW C n w) x = true → evalW C n w x = true) ∧
      (∀ x : Fin n → Bool, (∀ j ∈ leafConeW C n w, x j = true) → evalW C n w x = true) ∧
      (∀ r ∈ andConeW C n w, r < C.gates.length ∧ (gateAt C r).op = .and ∧ n + 2 + r ≤ w) ∧
      (canonW C n w ∈ (leafConeW C n w).image Fin.val ∪ (andConeW C n w).image (fun r => n + 2 + r) ∨
        canonW C n w = n + 1) ∧
      (∀ x ∈ (leafConeW C n w).image Fin.val ∪ (andConeW C n w).image (fun r => n + 2 + r),
        x = canonW C n w ∨
          x ∈ (andConeW C n w).toList.flatMap (fun r => (gateAt C r).inputs.map (canonW C n))) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw htrue
    by_cases h1 : w < n
    · have htd := traceData_lt C h1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [canonW, htd]
      · simp [canonW, htd]; omega
      · simpa [canonW, htd] using htrue
      · simp [canonW, htd]
      · intro x hx; simpa [canonW, htd] using hx
      · intro x hx
        rw [evalW_lt C h1]
        exact hx ⟨w, h1⟩ (by simp [leafConeW, htd])
      · intro r hr; simp [andConeW, htd] at hr
      · left; simp [canonW, leafConeW, htd]
      · intro x hx
        simp only [leafConeW, andConeW, htd, Finset.image_singleton, Finset.image_empty,
          Finset.union_empty, Finset.mem_singleton] at hx
        left; simp [canonW, htd, hx]
    · by_cases h2 : w = n
      · subst h2
        rw [evalW_n] at htrue
        cases htrue
      · by_cases h3 : w = n + 1
        · subst h3
          have htd := traceData_n1 C n
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [canonW, htd]
          · simp [canonW, htd]
          · simpa [canonW, htd] using htrue
          · simp [canonW, htd]
          · intro x hx; simpa [canonW, htd] using hx
          · intro x _; exact evalW_n1 C x
          · intro r hr; simp [andConeW, htd] at hr
          · right; simp [canonW, htd]
          · intro x hx; simp [leafConeW, andConeW, htd] at hx
        · obtain ⟨k, rfl⟩ : ∃ k, w = n + 2 + k := ⟨w - (n + 2), by omega⟩
          have hk : k < C.gates.length := by omega
          have hop := (hMono _ (List.getElem_mem hk)).1
          rcases hop with hand | hor
          · have htda := traceData_and C hRB hk hand
            have hallu : ∀ u ∈ C.gates[k].inputs, evalW C n u (allOnes n) = true := by
              rw [evalW_gate C hRB hk, hand] at htrue
              simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq,
                forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at htrue
              exact htrue
            have hult : ∀ u ∈ C.gates[k].inputs, u < n + 2 + k := by
              intro u hu
              have := hRB k hk u
              rw [gateAt_eq_getElem C hk] at this
              exact this hu
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [htda.1]
            · rw [htda.1]; omega
            · rw [htda.1]; exact htrue
            · rw [htda.1]
            · intro x hx; rw [htda.1] at hx; exact hx
            · intro x hx
              rw [evalW_gate C hRB hk, hand]
              simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq,
                forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
              intro u hu
              have hu_lt := hult u hu
              have hihu := ih u hu_lt (by omega) (hallu u hu)
              exact hihu.2.2.2.2.2.1 x (fun j hj => hx j ((htda.2.2 j).mpr ⟨u, hu, hj⟩))
            · intro r hr
              rcases (htda.2.1 r).mp hr with rfl | ⟨u, hu, hru⟩
              · exact ⟨hk, by rw [gateAt_eq_getElem C hk]; exact hand, le_rfl⟩
              · have hu_lt := hult u hu
                have hihu := ih u hu_lt (by omega) (hallu u hu)
                rcases hihu.2.2.2.2.2.2.1 r hru with ⟨hrl, hrop, hrle⟩
                exact ⟨hrl, hrop, by omega⟩
            · left
              rw [htda.1]
              apply Finset.mem_union_right
              exact Finset.mem_image.mpr ⟨k, (htda.2.1 k).mpr (Or.inl rfl), rfl⟩
            · intro x hx
              rw [htda.1]
              by_cases hxw : x = n + 2 + k
              · exact Or.inl hxw
              · right
                rw [mem_flatMap_toList_iff]
                have hexu : ∃ u ∈ C.gates[k].inputs,
                    x ∈ (leafConeW C n u).image Fin.val ∪
                      (andConeW C n u).image (fun r => n + 2 + r) := by
                  rcases Finset.mem_union.mp hx with hxl | hxr
                  · rcases Finset.mem_image.mp hxl with ⟨j, hj, rfl⟩
                    rcases (htda.2.2 j).mp hj with ⟨u, hu, hju⟩
                    exact ⟨u, hu, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hju, rfl⟩)⟩
                  · rcases Finset.mem_image.mp hxr with ⟨r, hr, rfl⟩
                    rcases (htda.2.1 r).mp hr with rfl | ⟨u, hu, hru⟩
                    · exact absurd rfl hxw
                    · exact ⟨u, hu, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, hru, rfl⟩)⟩
                rcases hexu with ⟨u, hu, hxu⟩
                have hu_lt := hult u hu
                have hihu := ih u hu_lt (by omega) (hallu u hu)
                rcases hihu.2.2.2.2.2.2.2.2 x hxu with rfl | hxp
                · refine ⟨k, (htda.2.1 k).mpr (Or.inl rfl), ?_⟩
                  rw [gateAt_eq_getElem C hk]
                  exact List.mem_map.mpr ⟨u, hu, rfl⟩
                · rw [mem_flatMap_toList_iff] at hxp
                  rcases hxp with ⟨r, hru, hxr⟩
                  exact ⟨r, (htda.2.1 r).mpr (Or.inr ⟨u, hu, hru⟩), hxr⟩
          · have hpick := pickOrInput_spec C hRB hk hor htrue
            have htd := traceData_or C hRB hk hor htrue
            have hihu := ih (pickOrInput C n k) hpick.2.2 (by omega) hpick.2.1
            have hcan : canonW C n (n + 2 + k) = canonW C n (pickOrInput C n k) := by
              simp [canonW, htd]
            have handC : andConeW C n (n + 2 + k) = andConeW C n (pickOrInput C n k) := by
              simp [andConeW, htd]
            have hleafC : leafConeW C n (n + 2 + k) = leafConeW C n (pickOrInput C n k) := by
              simp [leafConeW, htd]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hcan]; have := hihu.1; omega
            · rw [hcan]; exact hihu.2.1
            · rw [hcan]; exact hihu.2.2.1
            · rw [hcan, htd]; exact hihu.2.2.2.1
            · intro x hx
              rw [hcan] at hx
              have hux := hihu.2.2.2.2.1 x hx
              rw [evalW_gate C hRB hk, hor]
              simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
              exact ⟨evalW C n (pickOrInput C n k) x, ⟨pickOrInput C n k, hpick.1, rfl⟩, hux⟩
            · intro x hx
              rw [hleafC] at hx
              have hux := hihu.2.2.2.2.2.1 x hx
              rw [evalW_gate C hRB hk, hor]
              simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
              exact ⟨evalW C n (pickOrInput C n k) x, ⟨pickOrInput C n k, hpick.1, rfl⟩, hux⟩
            · intro r hr
              rw [handC] at hr
              rcases hihu.2.2.2.2.2.2.1 r hr with ⟨hrl, hrop, hrle⟩
              exact ⟨hrl, hrop, by omega⟩
            · rw [hcan, hleafC, handC]; exact hihu.2.2.2.2.2.2.2.1
            · rw [hcan, hleafC, handC]; exact hihu.2.2.2.2.2.2.2.2

private noncomputable def descW (C : Circuit) (n : Nat) (w : Nat) : Finset Nat :=
  (leafConeW C n w).image Fin.val ∪ (andConeW C n w).image (fun r => n + 2 + r)

private lemma descW_le (C : Circuit) {n : Nat} (hMono : Monotone2 C) (hRB : ReadsBack (n + 2) C)
    {w : Nat} (hw : w < n + 2 + C.gates.length) (htrue : evalW C n w (allOnes n) = true)
    {x : Nat} (hx : x ∈ descW C n w) : x ≤ w := by
  have htp := trace_props C hMono hRB w hw htrue
  rcases Finset.mem_union.mp hx with hxl | hxr
  · rcases Finset.mem_image.mp hxl with ⟨j, hj, rfl⟩
    by_cases h1 : w < n
    · have htd := traceData_lt C h1
      simp only [leafConeW, htd, Finset.mem_singleton] at hj
      subst hj; exact le_rfl
    · omega
  · rcases Finset.mem_image.mp hxr with ⟨r, hr, rfl⟩
    exact (htp.2.2.2.2.2.2.1 r hr).2.2

private lemma descW_canon_eq (C : Circuit) {n : Nat} (hMono : Monotone2 C)
    (hRB : ReadsBack (n + 2) C) {w : Nat} (hw : w < n + 2 + C.gates.length)
    (htrue : evalW C n w (allOnes n) = true) :
    descW C n (canonW C n w) = descW C n w := by
  have htd := (trace_props C hMono hRB w hw htrue).2.2.2.1
  simp [descW, leafConeW, andConeW, htd]

private lemma dir1_pos {n m p s : Nat} (hn : 0 < n)
    (A : Fin p → Finset (Fin n)) (terms : Fin m → Finset (Fin p))
    (hInj : Function.Injective A)
    (hCov : ∀ i, ∃ t, i ∈ terms t)
    (hAnti : ∀ t, ∀ i ∈ terms t, ∀ j ∈ terms t, A i ⊆ A j → i = j)
    (C : Circuit) (hMono : Monotone2 C) (hRB : ReadsBack (n + 2) C)
    (hAndLe : (C.gates.filter (fun g => @decide (g.op = .and) (Classical.propDecidable _))).length ≤ n - 1)
    (hOrLe : (C.gates.filter (fun g => @decide (g.op = .or) (Classical.propDecidable _))).length ≤ s)
    (f : Fin (n + 2 + C.size)) (tap : Fin m → Fin (n + 2 + C.size))
    (hSpec : ∀ x : Fin n → Bool,
      let w := C.wires (List.ofFn x ++ [false, true])
      w.getD f.val false = (List.ofFn x).all id ∧
      ∀ t, w.getD (tap t).val false = @decide (∃ i ∈ terms t, ∀ j ∈ A i, x j = true) (Classical.propDecidable _)) :
    (∀ i j, Disjoint (A i) (A j) ∨ A i ⊆ A j ∨ A j ⊆ A i) ∧
    ∃ D : Circuit,
      ReadsBack (p + 1) D ∧ D.size ≤ s ∧
      (∀ g ∈ D.gates, g.op = .or ∧ g.inputs.length ≤ 2) ∧
      ∃ tapD : Fin m → Fin (p + 1 + D.size), ∀ b : Fin p,
        let row := List.ofFn (fun a : Fin p => @decide (A a ⊆ A b) (Classical.propDecidable _)) ++ [false]
        ∀ t, (D.wires row).getD (tapD t).val false =
          @decide (∃ i ∈ terms t, A i ⊆ A b) (Classical.propDecidable _) := by
  have hf_true : evalW C n f.val (allOnes n) = true := by
    have h := (hSpec (allOnes n)).1
    unfold evalW inpX
    rw [h]
    exact (list_all_id_ofFn (allOnes n)).mpr (fun _ => rfl)
  have hf_drop : ∀ j : Fin n, evalW C n f.val (dropOne j) = false := by
    intro j
    have h := (hSpec (dropOne j)).1
    unfold evalW inpX
    rw [h]
    cases hb : (List.ofFn (dropOne j)).all id with
    | false => rfl
    | true =>
      have hall := (list_all_id_ofFn (dropOne j)).mp hb j
      simp [dropOne] at hall
  have htp_f := trace_props C hMono hRB f.val f.isLt hf_true
  have hleaf_f : leafConeW C n f.val = Finset.univ := by
    ext j
    simp only [Finset.mem_univ, iff_true]
    by_contra hj
    have h1 := htp_f.2.2.2.2.2.1 (dropOne j) (fun k hk => by
      have hkj : k ≠ j := fun h => hj (h ▸ hk)
      simp [dropOne, hkj])
    rw [hf_drop j] at h1
    cases h1
  set S_f : Finset Nat := andConeW C n f.val
  set U_f : Finset Nat := descW C n f.val
  set P_f : List Nat := S_f.toList.flatMap (fun r => (gateAt C r).inputs.map (canonW C n))
  have hcanon_f_ne_n1 : canonW C n f.val ≠ n + 1 := by
    intro h
    have htd := htp_f.2.2.2.1
    rw [h, traceData_n1] at htd
    have hemp : leafConeW C n f.val = ∅ := by simp [leafConeW, ← htd]
    rw [hleaf_f] at hemp
    have hmem : (⟨0, hn⟩ : Fin n) ∈ (∅ : Finset (Fin n)) := hemp ▸ Finset.mem_univ _
    exact Finset.notMem_empty _ hmem
  have hcanon_f_mem : canonW C n f.val ∈ U_f := by
    rcases htp_f.2.2.2.2.2.2.2.1 with h | h
    · exact h
    · exact absurd h hcanon_f_ne_n1
  have hDisj_LS : Disjoint ((leafConeW C n f.val).image Fin.val) (S_f.image (fun r => n + 2 + r)) := by
    rw [Finset.disjoint_left]
    intro x hxl hxr
    rcases Finset.mem_image.mp hxl with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp hxr with ⟨r, _, hr⟩
    omega
  have hU_card : U_f.card = n + S_f.card := by
    unfold U_f descW
    rw [Finset.card_union_of_disjoint hDisj_LS, hleaf_f,
      Finset.card_image_of_injective _ Fin.val_injective,
      Finset.card_image_of_injective _ (fun a b h => by omega)]
    simp
  have hU_sub_P : U_f.erase (canonW C n f.val) ⊆ P_f.toFinset := by
    intro x hx
    rw [Finset.mem_erase] at hx
    rcases htp_f.2.2.2.2.2.2.2.2 x hx.2 with h1 | h2
    · exact absurd h1 hx.1
    · exact List.mem_toFinset.mpr h2
  have hP_len_eq : P_f.length = ∑ r ∈ S_f, (gateAt C r).inputs.length := by
    unfold P_f
    rw [length_flatMap_toList]
    simp
  have hP_len_le : P_f.length ≤ 2 * S_f.card := by
    rw [hP_len_eq]
    calc ∑ r ∈ S_f, (gateAt C r).inputs.length
        ≤ ∑ _r ∈ S_f, 2 := by
          apply Finset.sum_le_sum
          intro r hr
          have hrp := htp_f.2.2.2.2.2.2.1 r hr
          rw [gateAt_eq_getElem C hrp.1]
          exact (hMono _ (List.getElem_mem hrp.1)).2
      _ = 2 * S_f.card := by simp [Nat.mul_comm]
  set allAnd : Finset Nat := (Finset.range C.gates.length).filter (fun k => isAnd (gateAt C k).op)
  have hS_sub_allAnd : S_f ⊆ allAnd := by
    intro r hr
    have hrp := htp_f.2.2.2.2.2.2.1 r hr
    simp only [allAnd, Finset.mem_filter, Finset.mem_range]
    exact ⟨hrp.1, (isAnd_eq_true _).mpr hrp.2.1⟩
  have hallAnd_card : allAnd.card ≤ n - 1 := by
    have heq : allAnd.card = (C.gates.filter (fun g => isAnd g.op)).length := by
      have h1 := card_filter_range_eq_list_filter_length C.gates ⟨.or, []⟩ (fun g => isAnd g.op)
      simpa [allAnd, gateAt] using h1
    rw [heq, ← filter_and_eq]
    exact hAndLe
  have hU_erase_card : (U_f.erase (canonW C n f.val)).card = n + S_f.card - 1 := by
    rw [Finset.card_erase_of_mem hcanon_f_mem, hU_card]
  have hCardChain1 : n + S_f.card - 1 ≤ P_f.toFinset.card := by
    rw [← hU_erase_card]
    exact Finset.card_le_card hU_sub_P
  have hCardChain2 : P_f.toFinset.card ≤ P_f.length := List.toFinset_card_le P_f
  have hS_card_le : S_f.card ≤ allAnd.card := Finset.card_le_card hS_sub_allAnd
  have hS_card_eq : S_f.card = n - 1 := by omega
  have hS_eq_allAnd : S_f = allAnd :=
    Finset.eq_of_subset_of_card_le hS_sub_allAnd (by omega)
  have hP_len_exact : P_f.length = 2 * S_f.card := by omega
  have hP_nodup : P_f.Nodup := nodup_of_toFinset_card_eq P_f (by omega)
  have hP_finset_eq : P_f.toFinset = U_f.erase (canonW C n f.val) :=
    (Finset.eq_of_subset_of_card_le hU_sub_P (by omega)).symm
  have hallAnd_len2 : ∀ r ∈ S_f, (gateAt C r).inputs.length = 2 := by
    apply sum_eq_mul_of_le S_f (fun r => (gateAt C r).inputs.length) 2
    · intro r hr
      have hrp := htp_f.2.2.2.2.2.2.1 r hr
      rw [gateAt_eq_getElem C hrp.1]
      exact (hMono _ (List.getElem_mem hrp.1)).2
    · rw [← hP_len_eq, hP_len_exact, Nat.mul_comm]
  have hU_lt : ∀ w ∈ U_f, w < n + 2 + C.gates.length ∧ evalW C n w (allOnes n) = true ∧ canonW C n w = w := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwl | hwr
    · rcases Finset.mem_image.mp hwl with ⟨j, _, rfl⟩
      refine ⟨by omega, ?_, ?_⟩
      · rw [evalW_lt C j.isLt]; rfl
      · simp [canonW, traceData_lt C j.isLt]
    · rcases Finset.mem_image.mp hwr with ⟨r, hr, rfl⟩
      have hrp := htp_f.2.2.2.2.2.2.1 r hr
      have htrue_r : evalW C n (n + 2 + r) (allOnes n) = true := by
        have hmem_erase : n + 2 + r ∈ U_f := hw
        by_cases hrf : n + 2 + r = canonW C n f.val
        · rw [hrf]; exact htp_f.2.2.1
        · have hmemP : n + 2 + r ∈ P_f := by
            rw [← List.mem_toFinset, hP_finset_eq]
            exact Finset.mem_erase.mpr ⟨hrf, hw⟩
          rw [mem_flatMap_toList_iff] at hmemP
          rcases hmemP with ⟨r', hr', hmem'⟩
          rw [List.mem_map] at hmem'
          rcases hmem' with ⟨u, hu, hcu⟩
          have hr'p := htp_f.2.2.2.2.2.2.1 r' hr'
          have hult : u < n + 2 + r' := by
            have := hRB r' hr'p.1 u hu
            exact this
          have htrue_r' : evalW C n (n + 2 + r') (allOnes n) = true := by
            by_contra hfalse
            have hf' : evalW C n (n + 2 + r') (allOnes n) = false := by
              cases h : evalW C n (n + 2 + r') (allOnes n) <;> simp_all
            have h1 : ∀ w < n + 2 + C.gates.length, evalW C n w (allOnes n) = true →
                ∀ q ∈ andConeW C n w, evalW C n (n + 2 + q) (allOnes n) = true := by
              intro w0
              induction w0 using Nat.strong_induction_on with
              | ind w0 ih0 =>
                intro hw0 ht0 q hq
                by_cases hb1 : w0 < n
                · simp [andConeW, traceData_lt C hb1] at hq
                · by_cases hb2 : w0 = n
                  · subst hb2; rw [evalW_n] at ht0; cases ht0
                  · by_cases hb3 : w0 = n + 1
                    · subst hb3; simp [andConeW, traceData_n1 C n] at hq
                    · obtain ⟨k0, rfl⟩ : ∃ k0, w0 = n + 2 + k0 := ⟨w0 - (n + 2), by omega⟩
                      have hk0 : k0 < C.gates.length := by omega
                      rcases (hMono _ (List.getElem_mem hk0)).1 with hand0 | hor0
                      · have htda0 := traceData_and C hRB hk0 hand0
                        rcases (htda0.2.1 q).mp hq with rfl | ⟨u0, hu0, hqu0⟩
                        · exact ht0
                        · have hu0lt : u0 < n + 2 + k0 := by
                            have := hRB k0 hk0 u0
                            rw [gateAt_eq_getElem C hk0] at this
                            exact this hu0
                          have hu0t : evalW C n u0 (allOnes n) = true := by
                            rw [evalW_gate C hRB hk0, hand0] at ht0
                            simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq,
                              forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at ht0
                            exact ht0 u0 hu0
                          exact ih0 u0 hu0lt (by omega) hu0t q hqu0
                      · have hpick0 := pickOrInput_spec C hRB hk0 hor0 ht0
                        have htd0 := traceData_or C hRB hk0 hor0 ht0
                        have hq' : q ∈ andConeW C n (pickOrInput C n k0) := by
                          simpa [andConeW, htd0] using hq
                        exact ih0 _ hpick0.2.2 (by omega) hpick0.2.1 q hq'
            exact absurd (h1 f.val f.isLt hf_true r' hr') (by rw [hf']; decide)
          have htrue_u : evalW C n u (allOnes n) = true := by
            have hr'op : C.gates[r'].op = .and := by rw [← gateAt_eq_getElem C hr'p.1]; exact hr'p.2.1
            rw [evalW_gate C hRB hr'p.1, hr'op] at htrue_r'
            simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq,
              forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at htrue_r'
            rw [gateAt_eq_getElem C hr'p.1] at hu
            exact htrue_r' u hu
          rw [← hcu]
          exact (trace_props C hMono hRB u (by omega) htrue_u).2.2.1
      have hrop : C.gates[r].op = .and := by rw [← gateAt_eq_getElem C hrp.1]; exact hrp.2.1
      exact ⟨by omega, htrue_r, (traceData_and C hRB hrp.1 hrop).1⟩
  have hAnd_true : ∀ r ∈ S_f, evalW C n (n + 2 + r) (allOnes n) = true := fun r hr =>
    (hU_lt (n + 2 + r) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩))).2.1
  have hAnd_in_S : ∀ k (hk : k < C.gates.length), C.gates[k].op = .and → k ∈ S_f := by
    intro k hk hand
    rw [hS_eq_allAnd]
    simp only [allAnd, Finset.mem_filter, Finset.mem_range]
    exact ⟨hk, by rw [gateAt_eq_getElem C hk, hand]; rfl⟩
  have hU_andCone_sub : ∀ w ∈ U_f, andConeW C n w ⊆ S_f := by
    intro w hw r hr
    have hwl := hU_lt w hw
    have hrp := (trace_props C hMono hRB w hwl.1 hwl.2.1).2.2.2.2.2.2.1 r hr
    exact hAnd_in_S r hrp.1 (by rw [← gateAt_eq_getElem C hrp.1]; exact hrp.2.1)
  have hU_desc_sub : ∀ w ∈ U_f, descW C n w ⊆ U_f := by
    intro w hw x hx
    rcases Finset.mem_union.mp hx with hxl | hxr
    · rcases Finset.mem_image.mp hxl with ⟨j, _, rfl⟩
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨j, by rw [hleaf_f]; exact Finset.mem_univ j, rfl⟩
    · rcases Finset.mem_image.mp hxr with ⟨r, hr, rfl⟩
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨r, hU_andCone_sub w hw hr, rfl⟩
  have hP_nodup_split := List.nodup_flatMap.mp hP_nodup
  have hParent_unique : ∀ r₁ ∈ S_f, ∀ r₂ ∈ S_f, ∀ x,
      x ∈ (gateAt C r₁).inputs.map (canonW C n) →
      x ∈ (gateAt C r₂).inputs.map (canonW C n) → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ x hx₁ hx₂
    by_contra hne
    have hpair := hP_nodup_split.2
    have hmem₁ : r₁ ∈ S_f.toList := Finset.mem_toList.mpr hr₁
    have hmem₂ : r₂ ∈ S_f.toList := Finset.mem_toList.mpr hr₂
    have hdisj : List.Disjoint ((gateAt C r₁).inputs.map (canonW C n))
        ((gateAt C r₂).inputs.map (canonW C n)) := by
      have hpw : ∀ l : List Nat, l.Pairwise (fun a b => List.Disjoint ((gateAt C a).inputs.map (canonW C n)) ((gateAt C b).inputs.map (canonW C n))) →
          ∀ a ∈ l, ∀ b ∈ l, a ≠ b → List.Disjoint ((gateAt C a).inputs.map (canonW C n)) ((gateAt C b).inputs.map (canonW C n)) := by
        intro l hl
        induction hl with
        | nil => intro a ha; cases ha
        | @cons hd tl hhd _ ih =>
          intro a ha b hb hab
          rcases List.mem_cons.mp ha with rfl | hat
          · rcases List.mem_cons.mp hb with rfl | hbt
            · exact absurd rfl hab
            · exact hhd b hbt
          · rcases List.mem_cons.mp hb with rfl | hbt
            · exact (hhd a hat).symm
            · exact ih a hat b hbt hab
      exact hpw S_f.toList hpair r₁ hmem₁ r₂ hmem₂ hne
    exact hdisj hx₁ hx₂
  have hParent_of_desc : ∀ w ∈ U_f, ∀ x ∈ descW C n w, x ≠ w →
      ∃ r ∈ andConeW C n w, x ∈ (gateAt C r).inputs.map (canonW C n) := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw x hx hxw
      have hwl := hU_lt w hw
      have htp := trace_props C hMono hRB w hwl.1 hwl.2.1
      have hxp := htp.2.2.2.2.2.2.2.2 x hx
      rw [hwl.2.2] at hxp
      rcases hxp with h1 | h2
      · exact absurd h1 hxw
      · rw [mem_flatMap_toList_iff] at h2
        exact h2
  have hDesc_laminar : ∀ (d : Nat) (x : Nat), n + 2 + C.gates.length - x ≤ d →
      ∀ w₁ ∈ U_f, ∀ w₂ ∈ U_f, x ∈ descW C n w₁ → x ∈ descW C n w₂ →
        w₁ ∈ descW C n w₂ ∨ w₂ ∈ descW C n w₁ := by
    intro d
    induction d with
    | zero =>
      intro x hxd w₁ hw₁ w₂ hw₂ hx₁ _
      have hxl := descW_le C hMono hRB (hU_lt w₁ hw₁).1 (hU_lt w₁ hw₁).2.1 hx₁
      have hw1l := (hU_lt w₁ hw₁).1
      omega
    | succ d ih =>
      intro x hxd w₁ hw₁ w₂ hw₂ hx₁ hx₂
      by_cases h1 : x = w₁
      · subst h1; exact Or.inl hx₂
      · by_cases h2 : x = w₂
        · subst h2; exact Or.inr hx₁
        · rcases hParent_of_desc w₁ hw₁ x hx₁ h1 with ⟨r₁, hr₁, hxr₁⟩
          rcases hParent_of_desc w₂ hw₂ x hx₂ h2 with ⟨r₂, hr₂, hxr₂⟩
          have hr1S : r₁ ∈ S_f := hU_andCone_sub w₁ hw₁ hr₁
          have hr2S : r₂ ∈ S_f := hU_andCone_sub w₂ hw₂ hr₂
          have hreq : r₁ = r₂ := hParent_unique r₁ hr1S r₂ hr2S x hxr₁ hxr₂
          subst hreq
          have hmem₁ : n + 2 + r₁ ∈ descW C n w₁ :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r₁, hr₁, rfl⟩)
          have hmem₂ : n + 2 + r₁ ∈ descW C n w₂ :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r₁, hr₂, rfl⟩)
          have hr1p := htp_f.2.2.2.2.2.2.1 r₁ hr1S
          have hlt : x < n + 2 + r₁ := by
            rcases List.mem_map.mp hxr₁ with ⟨u, hu, rfl⟩
            have hult : u < n + 2 + r₁ := hRB r₁ hr1p.1 u hu
            have hut : evalW C n u (allOnes n) = true := by
              have hrt := hAnd_true r₁ hr1S
              have hr1op : C.gates[r₁].op = .and := by rw [← gateAt_eq_getElem C hr1p.1]; exact hr1p.2.1
              rw [evalW_gate C hRB hr1p.1, hr1op] at hrt
              simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq,
                forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hrt
              rw [gateAt_eq_getElem C hr1p.1] at hu
              exact hrt u hu
            have hcle := (trace_props C hMono hRB u (by omega) hut).1
            omega
          exact ih (n + 2 + r₁) (by omega) w₁ hw₁ w₂ hw₂ hmem₁ hmem₂
  have hDesc_trans : ∀ w₁ ∈ U_f, ∀ w₂ ∈ U_f, w₁ ∈ descW C n w₂ → descW C n w₁ ⊆ descW C n w₂ := by
    intro w₁ hw₁ w₂ hw₂ hmem
    have hwl1 := hU_lt w₁ hw₁
    have hwl2 := hU_lt w₂ hw₂
    have hle : ∀ w ∈ U_f, ∀ v ∈ descW C n w, descW C n v ⊆ descW C n w := by
      intro w
      induction w using Nat.strong_induction_on with
      | ind w ih =>
        intro hw v hv
        by_cases hvw : v = w
        · subst hvw; exact Finset.Subset.rfl
        · by_cases h1 : w < n
          · have htd := traceData_lt C h1
            have : descW C n w = {w} := by simp [descW, leafConeW, andConeW, htd]
            rw [this, Finset.mem_singleton] at hv
            exact absurd hv hvw
          · have hge : n + 2 ≤ w := by
              rcases Finset.mem_union.mp hw with hwl | hwr
              · rcases Finset.mem_image.mp hwl with ⟨j, _, rfl⟩; exact absurd j.isLt h1
              · rcases Finset.mem_image.mp hwr with ⟨r, _, rfl⟩; omega
            set k := w - (n + 2)
            have hk : k < C.gates.length := by have := (hU_lt w hw).1; omega
            have hwk : w = n + 2 + k := by omega
            have hkS : k ∈ S_f := by
              rcases Finset.mem_union.mp hw with hwl | hwr
              · rcases Finset.mem_image.mp hwl with ⟨j, _, hj⟩; omega
              · rcases Finset.mem_image.mp hwr with ⟨r, hr, hrw⟩
                have : r = k := by omega
                exact this ▸ hr
            have hkp := htp_f.2.2.2.2.2.2.1 k hkS
            have hkop : C.gates[k].op = .and := by rw [← gateAt_eq_getElem C hk]; exact hkp.2.1
            have htda := traceData_and C hRB hk hkop
            have hmem_sub : ∃ u ∈ C.gates[k].inputs, v ∈ descW C n (canonW C n u) := by
              rw [hwk] at hv hvw
              rcases Finset.mem_union.mp hv with hvl | hvr
              · rcases Finset.mem_image.mp hvl with ⟨j, hj, rfl⟩
                rcases (htda.2.2 j).mp hj with ⟨u, hu, hju⟩
                have hult : u < n + 2 + k := by
                  have := hRB k hk u; rw [gateAt_eq_getElem C hk] at this; exact this hu
                have hut : evalW C n u (allOnes n) = true := by
                  have hkt := hAnd_true k hkS
                  rw [evalW_gate C hRB hk, hkop] at hkt
                  simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq,
                    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hkt
                  exact hkt u hu
                refine ⟨u, hu, ?_⟩
                rw [descW_canon_eq C hMono hRB (by omega) hut]
                exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hju, rfl⟩)
              · rcases Finset.mem_image.mp hvr with ⟨r, hr, rfl⟩
                rcases (htda.2.1 r).mp hr with rfl | ⟨u, hu, hru⟩
                · exact absurd rfl hvw
                · have hult : u < n + 2 + k := by
                    have := hRB k hk u; rw [gateAt_eq_getElem C hk] at this; exact this hu
                  have hut : evalW C n u (allOnes n) = true := by
                    have hkt := hAnd_true k hkS
                    rw [evalW_gate C hRB hk, hkop] at hkt
                    simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq,
                      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hkt
                    exact hkt u hu
                  refine ⟨u, hu, ?_⟩
                  rw [descW_canon_eq C hMono hRB (by omega) hut]
                  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, hru, rfl⟩)
            rcases hmem_sub with ⟨u, hu, hvu⟩
            have hult : u < n + 2 + k := by
              have := hRB k hk u; rw [gateAt_eq_getElem C hk] at this; exact this hu
            have hut : evalW C n u (allOnes n) = true := by
              have hkt := hAnd_true k hkS
              rw [evalW_gate C hRB hk, hkop] at hkt
              simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq,
                forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hkt
              exact hkt u hu
            have hcu_lt : canonW C n u < w := by
              have := (trace_props C hMono hRB u (by omega) hut).1; omega
            have hcu_U : canonW C n u ∈ U_f := by
              have hmemP : canonW C n u ∈ P_f := by
                rw [mem_flatMap_toList_iff]
                refine ⟨k, hkS, ?_⟩
                rw [gateAt_eq_getElem C hk]
                exact List.mem_map.mpr ⟨u, hu, rfl⟩
              have hmemE : canonW C n u ∈ U_f.erase (canonW C n f.val) := by
                rw [← hP_finset_eq]; exact List.mem_toFinset.mpr hmemP
              exact Finset.mem_of_mem_erase hmemE
            have hsub1 := ih (canonW C n u) hcu_lt hcu_U v hvu
            have hsub2 : descW C n (canonW C n u) ⊆ descW C n w := by
              rw [descW_canon_eq C hMono hRB (by omega) hut, hwk]
              intro z hz
              rcases Finset.mem_union.mp hz with hzl | hzr
              · rcases Finset.mem_image.mp hzl with ⟨j, hj, rfl⟩
                exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, (htda.2.2 j).mpr ⟨u, hu, hj⟩, rfl⟩)
              · rcases Finset.mem_image.mp hzr with ⟨r, hr, rfl⟩
                exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, (htda.2.1 r).mpr (Or.inr ⟨u, hu, hr⟩), rfl⟩)
            exact hsub1.trans hsub2
    exact hle w₂ hw₂ w₁ hmem
  have hLeaf_laminar : ∀ w₁ ∈ U_f, ∀ w₂ ∈ U_f,
      Disjoint (leafConeW C n w₁) (leafConeW C n w₂) ∨
        leafConeW C n w₁ ⊆ leafConeW C n w₂ ∨ leafConeW C n w₂ ⊆ leafConeW C n w₁ := by
    intro w₁ hw₁ w₂ hw₂
    by_cases hdisj : Disjoint (leafConeW C n w₁) (leafConeW C n w₂)
    · exact Or.inl hdisj
    · rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨j, hj₁, hj₂⟩
      have hx₁ : j.val ∈ descW C n w₁ := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hj₁, rfl⟩)
      have hx₂ : j.val ∈ descW C n w₂ := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hj₂, rfl⟩)
      rcases hDesc_laminar (n + 2 + C.gates.length) j.val (by omega) w₁ hw₁ w₂ hw₂ hx₁ hx₂ with h12 | h21
      · right; left
        have hsub := hDesc_trans w₁ hw₁ w₂ hw₂ h12
        intro k hk
        have hkm := hsub (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩))
        rcases Finset.mem_union.mp hkm with hkl | hkr
        · rcases Finset.mem_image.mp hkl with ⟨k', hk', heq⟩
          have : k' = k := Fin.ext heq
          exact this ▸ hk'
        · rcases Finset.mem_image.mp hkr with ⟨r, _, hr⟩
          have := k.isLt; omega
      · right; right
        have hsub := hDesc_trans w₂ hw₂ w₁ hw₁ h21
        intro k hk
        have hkm := hsub (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩))
        rcases Finset.mem_union.mp hkm with hkl | hkr
        · rcases Finset.mem_image.mp hkl with ⟨k', hk', heq⟩
          have : k' = k := Fin.ext heq
          exact this ▸ hk'
        · rcases Finset.mem_image.mp hkr with ⟨r, _, hr⟩
          have := k.isLt; omega
  have hAnd_sib_disj : ∀ r ∈ S_f, ∀ u₁ u₂, (gateAt C r).inputs = [u₁, u₂] →
      Disjoint (leafConeW C n u₁) (leafConeW C n u₂) := by
    intro r hr u₁ u₂ hinp
    have hrp := htp_f.2.2.2.2.2.2.1 r hr
    rw [gateAt_eq_getElem C hrp.1] at hinp
    have hrop : C.gates[r].op = .and := by rw [← gateAt_eq_getElem C hrp.1]; exact hrp.2.1
    have hu1_in : u₁ ∈ C.gates[r].inputs := by rw [hinp]; simp
    have hu2_in : u₂ ∈ C.gates[r].inputs := by rw [hinp]; simp
    have hu1_lt : u₁ < n + 2 + r := by
      have := hRB r hrp.1 u₁; rw [gateAt_eq_getElem C hrp.1] at this; exact this hu1_in
    have hu2_lt : u₂ < n + 2 + r := by
      have := hRB r hrp.1 u₂; rw [gateAt_eq_getElem C hrp.1] at this; exact this hu2_in
    have hrt := hAnd_true r hr
    rw [evalW_gate C hRB hrp.1, hrop] at hrt
    simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hrt
    have hu1t := hrt u₁ hu1_in
    have hu2t := hrt u₂ hu2_in
    have hnodup_r : ((gateAt C r).inputs.map (canonW C n)).Nodup :=
      hP_nodup_split.1 r (Finset.mem_toList.mpr hr)
    rw [gateAt_eq_getElem C hrp.1, hinp] at hnodup_r
    have hne_c : canonW C n u₁ ≠ canonW C n u₂ := by
      simpa using hnodup_r
    have hc1_U : canonW C n u₁ ∈ U_f := by
      have hmemP : canonW C n u₁ ∈ P_f := by
        rw [mem_flatMap_toList_iff]
        refine ⟨r, hr, ?_⟩
        rw [gateAt_eq_getElem C hrp.1, hinp]; simp
      exact Finset.mem_of_mem_erase (hP_finset_eq ▸ List.mem_toFinset.mpr hmemP)
    have hc2_U : canonW C n u₂ ∈ U_f := by
      have hmemP : canonW C n u₂ ∈ P_f := by
        rw [mem_flatMap_toList_iff]
        refine ⟨r, hr, ?_⟩
        rw [gateAt_eq_getElem C hrp.1, hinp]; simp
      exact Finset.mem_of_mem_erase (hP_finset_eq ▸ List.mem_toFinset.mpr hmemP)
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have htd1 := (trace_props C hMono hRB u₁ (by omega) hu1t).2.2.2.1
    have htd2 := (trace_props C hMono hRB u₂ (by omega) hu2t).2.2.2.1
    have hx1 : j.val ∈ descW C n (canonW C n u₁) := by
      rw [descW_canon_eq C hMono hRB (by omega) hu1t]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hj1, rfl⟩)
    have hx2 : j.val ∈ descW C n (canonW C n u₂) := by
      rw [descW_canon_eq C hMono hRB (by omega) hu2t]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hj2, rfl⟩)
    rcases hDesc_laminar (n + 2 + C.gates.length) j.val (by omega) _ hc1_U _ hc2_U hx1 hx2 with h12 | h21
    · rcases hParent_of_desc _ hc2_U _ h12 hne_c with ⟨r', hr', hxr'⟩
      have hr'S : r' ∈ S_f := hU_andCone_sub _ hc2_U hr'
      have hreq : r' = r := hParent_unique r' hr'S r hr (canonW C n u₁) hxr' (by
        rw [gateAt_eq_getElem C hrp.1, hinp]; simp)
      subst hreq
      have hle := descW_le C hMono hRB (hU_lt _ hc2_U).1 (hU_lt _ hc2_U).2.1
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r', hr', rfl⟩))
      have hcu2le := (trace_props C hMono hRB u₂ (by omega) hu2t).1
      omega
    · rcases hParent_of_desc _ hc1_U _ h21 hne_c.symm with ⟨r', hr', hxr'⟩
      have hr'S : r' ∈ S_f := hU_andCone_sub _ hc1_U hr'
      have hreq : r' = r := hParent_unique r' hr'S r hr (canonW C n u₂) hxr' (by
        rw [gateAt_eq_getElem C hrp.1, hinp]; simp)
      subst hreq
      have hle := descW_le C hMono hRB (hU_lt _ hc1_U).1 (hU_lt _ hc1_U).2.1
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r', hr', rfl⟩))
      have hcu1le := (trace_props C hMono hRB u₁ (by omega) hu1t).1
      omega
  have hDrop_false : ∀ (j : Fin n) (d : Nat) (w : Nat), n + 2 + C.gates.length - w ≤ d →
      w ∈ U_f → j ∈ leafConeW C n w → evalW C n w (dropOne j) = false := by
    intro j d
    induction d with
    | zero =>
      intro w hwd hw _
      have := (hU_lt w hw).1
      omega
    | succ d ih =>
      intro w hwd hw hjw
      cases hval : evalW C n w (dropOne j) with
      | false => rfl
      | true =>
        by_cases hwf : w = canonW C n f.val
        · rw [hwf] at hval
          have hft := htp_f.2.2.2.2.1 (dropOne j) hval
          rw [hf_drop j] at hft
          cases hft
        · have hmemP : w ∈ P_f := by
            rw [← List.mem_toFinset, hP_finset_eq]
            exact Finset.mem_erase.mpr ⟨hwf, hw⟩
          rw [mem_flatMap_toList_iff] at hmemP
          rcases hmemP with ⟨r, hr, hwr⟩
          have hrp := htp_f.2.2.2.2.2.2.1 r hr
          have hrop : C.gates[r].op = .and := by rw [← gateAt_eq_getElem C hrp.1]; exact hrp.2.1
          have hlen2 := hallAnd_len2 r hr
          rw [gateAt_eq_getElem C hrp.1] at hlen2 hwr
          rcases List.length_eq_two.mp hlen2 with ⟨u₁, u₂, hinp⟩
          have hdisj := hAnd_sib_disj r hr u₁ u₂ (by rw [gateAt_eq_getElem C hrp.1]; exact hinp)
          have hrt := hAnd_true r hr
          rw [evalW_gate C hRB hrp.1, hrop] at hrt
          simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq,
            forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hrt
          have hu1_in : u₁ ∈ C.gates[r].inputs := by rw [hinp]; simp
          have hu2_in : u₂ ∈ C.gates[r].inputs := by rw [hinp]; simp
          have hu1_lt : u₁ < n + 2 + r := by
            have := hRB r hrp.1 u₁; rw [gateAt_eq_getElem C hrp.1] at this; exact this hu1_in
          have hu2_lt : u₂ < n + 2 + r := by
            have := hRB r hrp.1 u₂; rw [gateAt_eq_getElem C hrp.1] at this; exact this hu2_in
          have htp1 := trace_props C hMono hRB u₁ (by omega) (hrt u₁ hu1_in)
          have htp2 := trace_props C hMono hRB u₂ (by omega) (hrt u₂ hu2_in)
          have htda := traceData_and C hRB hrp.1 hrop
          rw [hinp] at hwr
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hwr
          have hr_true : evalW C n (n + 2 + r) (dropOne j) = true := by
            rw [evalW_gate C hRB hrp.1, hrop, hinp]
            simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
              id_eq, Bool.and_true, Bool.and_eq_true]
            rcases hwr with h1 | h2
            · have hju1 : j ∈ leafConeW C n u₁ := by
                have := htp1.2.2.2.1
                rw [← h1] at this
                simpa [leafConeW, ← this] using hjw
              have hnot2 : j ∉ leafConeW C n u₂ := Finset.disjoint_left.mp hdisj hju1
              refine ⟨htp1.2.2.2.2.1 (dropOne j) (h1 ▸ hval),
                htp2.2.2.2.2.2.1 (dropOne j) (fun k hk => ?_)⟩
              have hkj : k ≠ j := fun h => hnot2 (h ▸ hk)
              simp [dropOne, hkj]
            · have hju2 : j ∈ leafConeW C n u₂ := by
                have := htp2.2.2.2.1
                rw [← h2] at this
                simpa [leafConeW, ← this] using hjw
              have hnot1 : j ∉ leafConeW C n u₁ := Finset.disjoint_right.mp hdisj hju2
              refine ⟨htp1.2.2.2.2.2.1 (dropOne j) (fun k hk => ?_),
                htp2.2.2.2.2.1 (dropOne j) (h2 ▸ hval)⟩
              have hkj : k ≠ j := fun h => hnot1 (h ▸ hk)
              simp [dropOne, hkj]
          have hjr : j ∈ leafConeW C n (n + 2 + r) := by
            rw [htda.2.2]
            rcases hwr with h1 | h2
            · refine ⟨u₁, hu1_in, ?_⟩
              have := htp1.2.2.2.1
              rw [← h1] at this
              simpa [leafConeW, ← this] using hjw
            · refine ⟨u₂, hu2_in, ?_⟩
              have := htp2.2.2.2.1
              rw [← h2] at this
              simpa [leafConeW, ← this] using hjw
          have hw_lt_r : w < n + 2 + r := by
            rcases hwr with h1 | h2
            · have := htp1.1; omega
            · have := htp2.1; omega
          have hrU : n + 2 + r ∈ U_f := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩)
          have hcontra := ih (n + 2 + r) (by omega) hrU hjr
          rw [hr_true] at hcontra
          cases hcontra
  have hEval_U_iff : ∀ w ∈ U_f, ∀ x : Fin n → Bool,
      evalW C n w x = true ↔ ∀ j ∈ leafConeW C n w, x j = true := by
    intro w hw x
    have hwl := hU_lt w hw
    constructor
    · intro hwx j hj
      cases hxj : x j with
      | true => rfl
      | false =>
        have hle : ∀ k, x k = true → dropOne j k = true := by
          intro k hxk
          have hkj : k ≠ j := fun h => by subst h; rw [hxj] at hxk; cases hxk
          simp [dropOne, hkj]
        have hdt := evalW_mono C hMono hRB hle w hwl.1 hwx
        have hdf := hDrop_false j (n + 2 + C.gates.length) w (by omega) hw hj
        rw [hdt] at hdf
        cases hdf
    · intro hx
      exact (trace_props C hMono hRB w hwl.1 hwl.2.1).2.2.2.2.2.1 x hx
  let suppV : Nat → Finset (Fin n) := fun v => if v = n + 1 then ∅ else leafConeW C n v
  have hEval_V_iff : ∀ v ∈ insert (n + 1) U_f, ∀ x : Fin n → Bool,
      evalW C n v x = true ↔ ∀ j ∈ suppV v, x j = true := by
    intro v hv x
    rcases Finset.mem_insert.mp hv with rfl | hvU
    · simp [suppV, evalW_n1]
    · have hne : v ≠ n + 1 := by
        rcases Finset.mem_union.mp hvU with hvl | hvr
        · rcases Finset.mem_image.mp hvl with ⟨j, _, rfl⟩; have := j.isLt; omega
        · rcases Finset.mem_image.mp hvr with ⟨r, _, rfl⟩; omega
      simp only [suppV, hne, ite_false]
      exact hEval_U_iff v hvU x
  have hGen_props : ∀ w < n + 2 + C.gates.length,
      (∀ v ∈ genW C n w, v ∈ insert (n + 1) U_f) ∧
      (∀ x : Fin n → Bool, evalW C n w x = true ↔ ∃ v ∈ genW C n w, ∀ j ∈ suppV v, x j = true) := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw
      by_cases h1 : w < n
      · have hgw : genW C n w = {w} := by rw [genW]; simp [h1]
        have hwU : w ∈ U_f :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨w, h1⟩, by rw [hleaf_f]; exact Finset.mem_univ _, rfl⟩)
        refine ⟨fun v hv => by rw [hgw, Finset.mem_singleton] at hv; subst hv; exact Finset.mem_insert_of_mem hwU, ?_⟩
        intro x
        rw [hgw]
        simp only [Finset.mem_singleton, exists_eq_left]
        exact hEval_V_iff w (Finset.mem_insert_of_mem hwU) x
      · by_cases h2 : w = n
        · subst w
          have hgw : genW C n n = ∅ := by rw [genW]; simp
          refine ⟨(fun v hv => by rw [hgw] at hv; cases hv), ?_⟩
          intro x
          rw [hgw, evalW_n]
          simp
        · by_cases h3 : w = n + 1
          · subst w
            have hgw : genW C n (n + 1) = {n + 1} := by
              rw [genW]
              have ha : ¬ (n + 1 < n) := by omega
              have hb : ¬ (n + 1 = n) := by omega
              simp [ha]
            refine ⟨(fun v hv => by rw [hgw, Finset.mem_singleton] at hv; subst hv; exact Finset.mem_insert_self _ _), ?_⟩
            intro x
            rw [hgw]
            simp only [Finset.mem_singleton, exists_eq_left]
            exact hEval_V_iff (n + 1) (Finset.mem_insert_self _ _) x
          · obtain ⟨k, rfl⟩ : ∃ k, w = n + 2 + k := ⟨w - (n + 2), by omega⟩
            have hk : k < C.gates.length := by omega
            rcases (hMono _ (List.getElem_mem hk)).1 with hand | hor
            · have hgw : genW C n (n + 2 + k) = {n + 2 + k} := by
                rw [genW]
                have ha : ¬ (n + 2 + k < n) := by omega
                have hb : ¬ (n + 2 + k = n) := by omega
                have hc : ¬ (n + 2 + k = n + 1) := by omega
                have hd : n + 2 + k - (n + 2) = k := by omega
                have hisand : isAnd C.gates[k].op = true := (isAnd_eq_true _).mpr hand
                simp [ha, hb, hc, hd, hk, hisand]
              have hkS : k ∈ S_f := hAnd_in_S k hk hand
              have hwU : n + 2 + k ∈ U_f := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, hkS, rfl⟩)
              refine ⟨(fun v hv => by rw [hgw, Finset.mem_singleton] at hv; subst hv; exact Finset.mem_insert_of_mem hwU), ?_⟩
              intro x
              rw [hgw]
              simp only [Finset.mem_singleton, exists_eq_left]
              exact hEval_V_iff (n + 2 + k) (Finset.mem_insert_of_mem hwU) x
            · have hne_and : isAnd C.gates[k].op = false := by rw [hor]; rfl
              have hgw_mem := genW_or_mem C hRB hk hne_and
              refine ⟨?_, ?_⟩
              · intro v hv
                rcases (hgw_mem v).mp hv with ⟨u, hu, hvu⟩
                have hult : u < n + 2 + k := by
                  have := hRB k hk u; rw [gateAt_eq_getElem C hk] at this; exact this hu
                exact (ih u hult (by omega)).1 v hvu
              · intro x
                rw [evalW_gate C hRB hk, hor]
                simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
                constructor
                · rintro ⟨_, ⟨u, hu, rfl⟩, hux⟩
                  have hult : u < n + 2 + k := by
                    have := hRB k hk u; rw [gateAt_eq_getElem C hk] at this; exact this hu
                  rcases ((ih u hult (by omega)).2 x).mp hux with ⟨v, hvu, hvs⟩
                  exact ⟨v, (hgw_mem v).mpr ⟨u, hu, hvu⟩, hvs⟩
                · rintro ⟨v, hv, hvs⟩
                  rcases (hgw_mem v).mp hv with ⟨u, hu, hvu⟩
                  have hult : u < n + 2 + k := by
                    have := hRB k hk u; rw [gateAt_eq_getElem C hk] at this; exact this hu
                  exact ⟨evalW C n u x, ⟨u, hu, rfl⟩, ((ih u hult (by omega)).2 x).mpr ⟨v, hvu, hvs⟩⟩
  have hMatchA : ∀ t (i : Fin p), i ∈ terms t → ∃ v ∈ genW C n (tap t).val, suppV v = A i := by
    intro t i hi
    let xi : Fin n → Bool := fun j => decide (j ∈ A i)
    have htap_true : evalW C n (tap t).val xi = true := by
      have h := (hSpec xi).2 t
      unfold evalW inpX
      rw [h, @decide_eq_true_eq _ (Classical.propDecidable _)]
      exact ⟨i, hi, fun j hj => by simp [xi, hj]⟩
    rcases ((hGen_props (tap t).val (tap t).isLt).2 xi).mp htap_true with ⟨v, hv, hvsub⟩
    have hsub1 : suppV v ⊆ A i := fun j hj => by simpa [xi] using hvsub j hj
    let xv : Fin n → Bool := fun j => decide (j ∈ suppV v)
    have htap_v : evalW C n (tap t).val xv = true :=
      ((hGen_props (tap t).val (tap t).isLt).2 xv).mpr ⟨v, hv, fun j hj => by simp [xv, hj]⟩
    have hspec_v := (hSpec xv).2 t
    unfold evalW inpX at htap_v
    rw [hspec_v, @decide_eq_true_eq _ (Classical.propDecidable _)] at htap_v
    rcases htap_v with ⟨i', hi', hsub2⟩
    have hsub2' : A i' ⊆ suppV v := fun j hj => by simpa [xv] using hsub2 j hj
    have heq_i : i' = i := hAnti t i' hi' i hi (hsub2'.trans hsub1)
    subst heq_i
    exact ⟨v, hv, Finset.Subset.antisymm hsub1 hsub2'⟩
  have hLaminar : ∀ i j, Disjoint (A i) (A j) ∨ A i ⊆ A j ∨ A j ⊆ A i := by
    intro i j
    rcases hCov i with ⟨ti, hti⟩
    rcases hCov j with ⟨tj, htj⟩
    rcases hMatchA ti i hti with ⟨vi, hvi, hAi⟩
    rcases hMatchA tj j htj with ⟨vj, hvj, hAj⟩
    have hviM := (hGen_props (tap ti).val (tap ti).isLt).1 vi hvi
    have hvjM := (hGen_props (tap tj).val (tap tj).isLt).1 vj hvj
    rw [← hAi, ← hAj]
    rcases Finset.mem_insert.mp hviM with rfl | hviU
    · right; left; simp [suppV]
    · rcases Finset.mem_insert.mp hvjM with rfl | hvjU
      · right; right; simp [suppV]
      · have hne1 : vi ≠ n + 1 := by
          rcases Finset.mem_union.mp hviU with h | h
          · rcases Finset.mem_image.mp h with ⟨a, _, rfl⟩; have := a.isLt; omega
          · rcases Finset.mem_image.mp h with ⟨r, _, rfl⟩; omega
        have hne2 : vj ≠ n + 1 := by
          rcases Finset.mem_union.mp hvjU with h | h
          · rcases Finset.mem_image.mp h with ⟨a, _, rfl⟩; have := a.isLt; omega
          · rcases Finset.mem_image.mp h with ⟨r, _, rfl⟩; omega
        simp only [suppV, hne1, hne2, ite_false]
        exact hLeaf_laminar vi hviU vj hvjU
  refine ⟨hLaminar, ?_⟩
  let mapNonOr (v : Nat) : Nat :=
    if v = n then p
    else @dite _ (∃ a : Fin p, A a = suppV v) (Classical.propDecidable _)
      (fun h => (Classical.choose h).val) (fun _ => p)
  let phi (w : Nat) : Nat :=
    if hk : n + 2 ≤ w ∧ w - (n + 2) < C.gates.length then
      let k := w - (n + 2)
      if isOr C.gates[k].op then p + 1 + orCountC C k else mapNonOr w
    else mapNonOr w
  have hmapNonOr_le : ∀ v, mapNonOr v ≤ p := by
    intro v
    unfold mapNonOr
    by_cases h1 : v = n
    · simp [h1]
    · simp only [h1, ite_false]
      by_cases h2 : ∃ a : Fin p, A a = suppV v
      · rw [dite_eq_left_of_eq_true (eq_true h2)]
        exact Nat.le_of_lt (Classical.choose h2).isLt
      · rw [dite_eq_right_of_eq_false (eq_false h2)]
  let D : Circuit :=
    ⟨(orIndicesC C).map (fun k => ⟨.or, (gateAt C k).inputs.map phi⟩), 0⟩
  have hD_size : D.size = (C.gates.filter (fun g => isOr g.op)).length := by
    simp [D, Circuit.size, orIndicesC_len]
  have hD_size_le : D.size ≤ s := by rw [hD_size, ← filter_or_eq]; exact hOrLe
  have hD_or_fanin2 : ∀ g ∈ D.gates, g.op = .or ∧ g.inputs.length ≤ 2 := by
    intro g hg
    simp only [D, List.mem_map] at hg
    rcases hg with ⟨k, hk, rfl⟩
    simp only [orIndicesC, List.mem_filter, List.mem_range] at hk
    refine ⟨rfl, ?_⟩
    rw [List.length_map, gateAt_eq_getElem C hk.1]
    exact (hMono _ (List.getElem_mem hk.1)).2
  have hD_RB : ReadsBack (p + 1) D := by
    intro r hr i hi
    have hr' : r < (orIndicesC C).length := by simpa [D] using hr
    rw [gateAt_eq_getElem D hr] at hi
    simp only [D, List.getElem_map, List.mem_map] at hi
    rcases hi with ⟨u, hu, rfl⟩
    have hspec_r := orIndicesC_getElem C hr'
    have hult : u < n + 2 + (orIndicesC C)[r] := hRB (orIndicesC C)[r] hspec_r.1 u hu
    unfold phi
    by_cases h1 : n + 2 ≤ u ∧ u - (n + 2) < C.gates.length
    · rw [dite_eq_left_of_eq_true (eq_true h1)]
      dsimp only
      cases h2 : isOr (C.gates[u - (n + 2)]'h1.2).op with
      | true =>
        simp only [ite_true]
        have hlt_k : u - (n + 2) < (orIndicesC C)[r] := by omega
        have hcnt := orCountC_mono C hlt_k (le_of_lt hspec_r.1) ((isOr_eq_true _).mp h2)
        omega
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have := hmapNonOr_le u; omega
    · rw [dite_eq_right_of_eq_false (eq_false h1)]
      have := hmapNonOr_le u; omega
  have hphi_lt : ∀ w < n + 2 + C.gates.length, phi w < p + 1 + D.size := by
    intro w hw
    unfold phi
    by_cases h1 : n + 2 ≤ w ∧ w - (n + 2) < C.gates.length
    · rw [dite_eq_left_of_eq_true (eq_true h1)]
      dsimp only
      cases h2 : isOr (C.gates[w - (n + 2)]'h1.2).op with
      | true =>
        simp only [ite_true]
        have hc := orCountC_lt C h1.2 ((isOr_eq_true _).mp h2)
        rw [hD_size]; omega
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have := hmapNonOr_le w; omega
    · rw [dite_eq_right_of_eq_false (eq_false h1)]
      have := hmapNonOr_le w; omega
  have hEvalD_phi : ∀ (b : Fin p),
      let row := List.ofFn (fun a : Fin p => @decide (A a ⊆ A b) (Classical.propDecidable _)) ++ [false]
      ∀ w < n + 2 + C.gates.length,
        (D.wires row).getD (phi w) false = true ↔
          ∃ v ∈ genW C n w, ∃ a : Fin p, A a = suppV v ∧ A a ⊆ A b := by
    intro b row w
    have hrow_len : row.length = p + 1 := by simp [row]
    have hrow_lt : ∀ a : Fin p, row.getD a.val false = @decide (A a ⊆ A b) (Classical.propDecidable _) := by
      intro a
      simp [row, List.getD_eq_getElem?_getD]
    have hrow_p : row.getD p false = false := by
      have hlen : (List.ofFn (fun a : Fin p => @decide (A a ⊆ A b) (Classical.propDecidable _))).length = p := List.length_ofFn
      simp [row, List.getD_eq_getElem?_getD, hlen]
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw
      have hNonOrCase : ∀ (hgen : genW C n w = {w}) (hphi : phi w = mapNonOr w) (hwne : w ≠ n),
          (D.wires row).getD (phi w) false = true ↔
            ∃ v ∈ genW C n w, ∃ a : Fin p, A a = suppV v ∧ A a ⊆ A b := by
        intro hgen hphi hwne
        rw [hphi, hgen]
        simp only [Finset.mem_singleton, exists_eq_left, mapNonOr, hwne, ite_false]
        by_cases hex : ∃ a : Fin p, A a = suppV w
        · rw [dite_eq_left_of_eq_true (eq_true hex)]
          set a0 := Classical.choose hex
          have ha0 : A a0 = suppV w := Classical.choose_spec hex
          rw [circuit_wires_getD_input D row (by rw [hrow_len]; exact Nat.lt_succ_of_lt a0.isLt),
            hrow_lt a0, @decide_eq_true_eq _ (Classical.propDecidable _)]
          constructor
          · intro hsub; exact ⟨a0, ha0, hsub⟩
          · rintro ⟨a, ha, hsub⟩
            have : a = a0 := hInj (ha.trans ha0.symm)
            exact this ▸ hsub
        · rw [dite_eq_right_of_eq_false (eq_false hex)]
          rw [circuit_wires_getD_input D row (by rw [hrow_len]; omega), hrow_p]
          simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
          intro a ha _
          exact hex ⟨a, ha⟩
      by_cases h1 : w < n
      · apply hNonOrCase
        · rw [genW]; simp [h1]
        · unfold phi; have : ¬ (n + 2 ≤ w ∧ w - (n + 2) < C.gates.length) := by omega
          simp [this]
        · omega
      · by_cases h2 : w = n
        · subst w
          have hgw : genW C n n = ∅ := by rw [genW]; simp
          have hph : phi n = p := by
            unfold phi
            simp [mapNonOr]
          rw [hph, hgw, circuit_wires_getD_input D row (by rw [hrow_len]; omega), hrow_p]
          simp
        · by_cases h3 : w = n + 1
          · subst w
            apply hNonOrCase
            · rw [genW]
              have ha : ¬ (n + 1 < n) := by omega
              simp [ha]
            · unfold phi
              simp
            · omega
          · obtain ⟨k, rfl⟩ : ∃ k, w = n + 2 + k := ⟨w - (n + 2), by omega⟩
            have hk : k < C.gates.length := by omega
            rcases (hMono _ (List.getElem_mem hk)).1 with hand | hor
            · apply hNonOrCase
              · rw [genW]
                have ha : ¬ (n + 2 + k < n) := by omega
                have hb : ¬ (n + 2 + k = n) := by omega
                have hc : ¬ (n + 2 + k = n + 1) := by omega
                have hd : n + 2 + k - (n + 2) = k := by omega
                have hisand : isAnd C.gates[k].op = true := (isAnd_eq_true _).mpr hand
                simp [ha, hb, hc, hd, hk, hisand]
              · unfold phi
                have hcond : n + 2 ≤ n + 2 + k ∧ n + 2 + k - (n + 2) < C.gates.length := by omega
                have hd : n + 2 + k - (n + 2) = k := by omega
                have hne : isOr C.gates[k].op = false := by rw [hand]; rfl
                rw [dite_eq_left_of_eq_true (eq_true hcond)]
                have hge := list_getElem_eq_of_eq C.gates (by omega) hk hd
                simp only [hge, hne, Bool.false_eq_true, ite_false]
              · omega
            · set r := orCountC C k
              have hr_lt : r < D.gates.length := by
                have := orCountC_lt C hk hor
                simpa [D, orIndicesC_len] using this
              have hr_idx_lt : r < (orIndicesC C).length := by simpa [D] using hr_lt
              have hor_eq : (orIndicesC C)[r] = k := by
                have hsr := orIndicesC_getElem C hr_idx_lt
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have hc := orCountC_mono C hlt (le_of_lt hk) hsr.2.1
                  omega
                · have hc := orCountC_mono C hgt (le_of_lt hsr.1) hor
                  omega
              have hph : phi (n + 2 + k) = p + 1 + r := by
                unfold phi
                have hcond : n + 2 ≤ n + 2 + k ∧ n + 2 + k - (n + 2) < C.gates.length := by omega
                have hd : n + 2 + k - (n + 2) = k := by omega
                have hisor : isOr C.gates[k].op = true := (isOr_eq_true _).mpr hor
                rw [dite_eq_left_of_eq_true (eq_true hcond)]
                simp only [hisor, ite_true, hd, r]
              rw [hph]
              have hRB_row : ReadsBack row.length D := by rw [hrow_len]; exact hD_RB
              have hgate := circuit_wires_getD_gate D row hRB_row hr_lt
              rw [hrow_len] at hgate
              rw [hgate]
              have hDgate : D.gates[r] = ⟨.or, C.gates[k].inputs.map phi⟩ := by
                simp only [D, List.getElem_map, hor_eq, gateAt_eq_getElem C hk]
              rw [hDgate]
              simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
              have hne_and : isAnd C.gates[k].op = false := by rw [hor]; rfl
              have hgw_mem := genW_or_mem C hRB hk hne_and
              constructor
              · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, hdu⟩
                have hult : u < n + 2 + k := by
                  have := hRB k hk u; rw [gateAt_eq_getElem C hk] at this; exact this hu
                rcases (ih u hult (by omega)).mp hdu with ⟨v, hvu, a, ha, hsub⟩
                exact ⟨v, (hgw_mem v).mpr ⟨u, hu, hvu⟩, a, ha, hsub⟩
              · rintro ⟨v, hv, a, ha, hsub⟩
                rcases (hgw_mem v).mp hv with ⟨u, hu, hvu⟩
                have hult : u < n + 2 + k := by
                  have := hRB k hk u; rw [gateAt_eq_getElem C hk] at this; exact this hu
                exact ⟨(D.wires row).getD (phi u) false,
                  ⟨phi u, ⟨u, hu, rfl⟩, rfl⟩,
                  (ih u hult (by omega)).mpr ⟨v, hvu, a, ha, hsub⟩⟩
  refine ⟨D, hD_RB, hD_size_le, hD_or_fanin2, fun t => ⟨phi (tap t).val, hphi_lt _ (tap t).isLt⟩, ?_⟩
  intro b row t
  apply Bool.eq_iff_iff.mpr
  rw [@decide_eq_true_eq _ (Classical.propDecidable _), hEvalD_phi b (tap t).val (tap t).isLt]
  constructor
  · rintro ⟨v, hv, a, ha, hsub⟩
    let xb : Fin n → Bool := fun j => decide (j ∈ A b)
    have htap_b : evalW C n (tap t).val xb = true :=
      ((hGen_props (tap t).val (tap t).isLt).2 xb).mpr
        ⟨v, hv, fun j hj => by simp [xb]; exact hsub (ha ▸ hj)⟩
    have hsp := (hSpec xb).2 t
    unfold evalW inpX at htap_b
    rw [hsp, @decide_eq_true_eq _ (Classical.propDecidable _)] at htap_b
    rcases htap_b with ⟨i, hi, hisub⟩
    exact ⟨i, hi, fun j hj => by simpa [xb] using hisub j hj⟩
  · rintro ⟨i, hi, hsub⟩
    rcases hMatchA t i hi with ⟨v, hv, hsupp⟩
    exact ⟨v, hv, i, hsupp.symm, hsub⟩

end Dir1

section Dir2

private def ReadsBackFrom (base : Nat) (gs : List Gate) : Prop :=
  ∀ k (hk : k < gs.length), ∀ i ∈ gs[k].inputs, i < base + k

private lemma laminar_and_tree {n : Nat} (F : Finset (Finset (Fin n)))
    (hLam : ∀ B₁ ∈ F, ∀ B₂ ∈ F, Disjoint B₁ B₂ ∨ B₁ ⊆ B₂ ∨ B₂ ⊆ B₁)
    (hSing : ∀ j : Fin n, ({j} : Finset (Fin n)) ∈ F) :
    ∀ (c : Nat) (S : Finset (Fin n)) (base : Nat),
      S.card = c → S.Nonempty → n + 2 ≤ base →
      ∃ (gs : List Gate) (wS : Nat),
        gs.length = S.card - 1 ∧
        (∀ g ∈ gs, g.op = .and ∧ g.inputs.length = 2) ∧
        ReadsBackFrom base gs ∧
        wS < base + gs.length ∧
        (∀ (x : Fin n → Bool) (w0 : List Bool),
          w0.length = base → (∀ j : Fin n, w0.getD j.val false = x j) →
          ((wiresFrom gs w0).getD wS false = true ↔ ∀ j ∈ S, x j = true)) ∧
        (∀ B ∈ F, B.Nonempty → B ⊆ S →
          ∃ wB < base + gs.length,
            ∀ (x : Fin n → Bool) (w0 : List Bool),
              w0.length = base → (∀ j : Fin n, w0.getD j.val false = x j) →
              ((wiresFrom gs w0).getD wB false = true ↔ ∀ j ∈ B, x j = true)) := by
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro S base hcard hne hbase
    by_cases hc1 : c ≤ 1
    · have hS1 : S.card = 1 := by
        have hpos := Finset.card_pos.mpr hne
        omega
      rcases Finset.card_eq_one.mp hS1 with ⟨j0, rfl⟩
      refine ⟨[], j0.val, by simp, (fun _ h => by cases h), (fun _ hk => by simp at hk),
        (by have := j0.isLt; omega), ?_, ?_⟩
      · intro x w0 _ hw0
        rw [wiresFrom_nil, hw0 j0]
        simp
      · intro B _ hBne hBsub
        have hBeq : B = {j0} := by
          rcases hBne with ⟨b, hb⟩
          have hb0 : b = j0 := Finset.mem_singleton.mp (hBsub hb)
          subst hb0
          exact Finset.Subset.antisymm hBsub (Finset.singleton_subset_iff.mpr hb)
        subst hBeq
        refine ⟨j0.val, (by have := j0.isLt; omega), ?_⟩
        intro x w0 _ hw0
        rw [wiresFrom_nil, hw0 j0]
        simp
    · have hge2 : 2 ≤ S.card := by omega
      let P : Finset (Finset (Fin n)) := F.filter (fun B => B.Nonempty ∧ B ⊂ S)
      have hPne : P.Nonempty := by
        rcases hne with ⟨j0, hj0⟩
        refine ⟨{j0}, Finset.mem_filter.mpr ⟨hSing j0, Finset.singleton_nonempty j0, ?_⟩⟩
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.singleton_subset_iff.mpr hj0, ?_⟩
        intro heq
        rw [← heq, Finset.card_singleton] at hge2
        omega
      rcases Finset.exists_max_image P Finset.card hPne with ⟨S₁, hS1P, hS1max⟩
      have hS1F : S₁ ∈ F := (Finset.mem_filter.mp hS1P).1
      have hS1ne : S₁.Nonempty := (Finset.mem_filter.mp hS1P).2.1
      have hS1ss : S₁ ⊂ S := (Finset.mem_filter.mp hS1P).2.2
      set S₂ : Finset (Fin n) := S \ S₁
      have hS2ne : S₂.Nonempty := Finset.sdiff_nonempty.mpr hS1ss.2
      have hS1card : S₁.card < S.card := Finset.card_lt_card hS1ss
      have hS2card : S₂.card < S.card := by
        rw [Finset.card_sdiff_of_subset hS1ss.1]
        have := Finset.card_pos.mpr hS1ne
        omega
      have hsum : S₁.card + S₂.card = S.card := by
        rw [Finset.card_sdiff_of_subset hS1ss.1]
        have := Finset.card_le_card hS1ss.1
        omega
      have hsplit : ∀ B ∈ F, B.Nonempty → B ⊂ S → B ⊆ S₁ ∨ B ⊆ S₂ := by
        intro B hBF hBne hBss
        rcases hLam B hBF S₁ hS1F with hdisj | hsub | hsup
        · right
          intro j hj
          exact Finset.mem_sdiff.mpr ⟨hBss.1 hj, Finset.disjoint_left.mp hdisj hj⟩
        · exact Or.inl hsub
        · have hBP : B ∈ P := Finset.mem_filter.mpr ⟨hBF, hBne, hBss⟩
          have hle := hS1max B hBP
          have heq : S₁ = B := Finset.eq_of_subset_of_card_le hsup hle
          exact Or.inl (heq ▸ Finset.Subset.rfl)
      rcases ih S₁.card (by omega) S₁ base rfl hS1ne hbase with
        ⟨gs₁, w₁, hlen₁, hg₁, hrb₁, hw₁lt, heval₁, hall₁⟩
      set base₁ := base + gs₁.length
      rcases ih S₂.card (by omega) S₂ base₁ rfl hS2ne (by omega) with
        ⟨gs₂, w₂, hlen₂, hg₂, hrb₂, hw₂lt, heval₂, hall₂⟩
      set base₂ := base₁ + gs₂.length
      set gTop : Gate := ⟨.and, [w₁, w₂]⟩
      set gs : List Gate := gs₁ ++ gs₂ ++ [gTop]
      have hlen_gs : gs.length = S.card - 1 := by
        simp only [gs, List.length_append, List.length_singleton, hlen₁, hlen₂]
        have h1 := Finset.card_pos.mpr hS1ne
        have h2 := Finset.card_pos.mpr hS2ne
        omega
      have hg_all : ∀ g ∈ gs, g.op = .and ∧ g.inputs.length = 2 := by
        intro g hg
        simp only [gs, List.mem_append, List.mem_singleton] at hg
        rcases hg with (h | h) | rfl
        · exact hg₁ g h
        · exact hg₂ g h
        · exact ⟨rfl, rfl⟩
      have hrb_gs : ReadsBackFrom base gs := by
        intro k hk i hi
        by_cases hk1 : k < gs₁.length
        · have hget : gs[k] = gs₁[k] := by
            simp only [gs]
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hk1]
          rw [hget] at hi
          exact hrb₁ k hk1 i hi
        · by_cases hk2 : k < gs₁.length + gs₂.length
          · have hget : gs[k] = gs₂[k - gs₁.length] := by
              simp only [gs]
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by omega)]
            rw [hget] at hi
            have := hrb₂ (k - gs₁.length) (by omega) i hi
            omega
          · have hkeq : k = gs₁.length + gs₂.length := by
              simp only [gs, List.length_append, List.length_singleton] at hk
              omega
            have hget : gs[k] = gTop := by
              simp only [gs, hkeq]
              rw [List.getElem_append_right (by simp)]
              simp
            rw [hget] at hi
            simp only [gTop, List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl <;> omega
      have hpre1 : ∀ (w0 : List Bool), w0.length = base →
          (∀ j : Fin n, w0.getD j.val false = (wiresFrom gs₁ w0).getD j.val false) := by
        intro w0 hw0 j
        rw [wiresFrom_getD_lt gs₁ w0 (by have := j.isLt; omega)]
      have hEval1_full : ∀ (x : Fin n → Bool) (w0 : List Bool) (w : Nat),
          w0.length = base → w < base₁ →
          (wiresFrom gs w0).getD w false = (wiresFrom gs₁ w0).getD w false := by
        intro x w0 w hw0 hw
        simp only [gs, wiresFrom_append]
        have hlen1 : (wiresFrom gs₁ w0).length = base₁ := by rw [wiresFrom_length, hw0]
        rw [wiresFrom_getD_lt [gTop] _ (by rw [wiresFrom_length, hlen1]; omega),
          wiresFrom_getD_lt gs₂ _ (by rw [hlen1]; exact hw)]
      have hEval2_full : ∀ (x : Fin n → Bool) (w0 : List Bool) (w : Nat),
          w0.length = base → w < base₂ →
          (wiresFrom gs w0).getD w false = (wiresFrom gs₂ (wiresFrom gs₁ w0)).getD w false := by
        intro x w0 w hw0 hw
        simp only [gs, wiresFrom_append]
        have hlen2 : (wiresFrom gs₂ (wiresFrom gs₁ w0)).length = base₂ := by
          rw [wiresFrom_length, wiresFrom_length, hw0]
        rw [wiresFrom_getD_lt [gTop] _ (by rw [hlen2]; exact hw)]
      refine ⟨gs, base₂, hlen_gs, hg_all, hrb_gs,
        by simp only [gs, List.length_append, List.length_singleton, base₂, base₁]; omega, ?_, ?_⟩
      · intro x w0 hw0 hw0x
        have htop : (wiresFrom gs w0).getD base₂ false =
            ((wiresFrom gs w0).getD w₁ false && (wiresFrom gs w0).getD w₂ false) := by
          have hkTop : gs₁.length + gs₂.length < gs.length := by
            simp only [gs, List.length_append, List.length_singleton]; omega
          have hstep := wiresFrom_getD_step gs w0 hkTop (fun i hi => by
            rw [hw0]; exact hrb_gs (gs₁.length + gs₂.length) hkTop i hi)
          have hbase2_eq : w0.length + (gs₁.length + gs₂.length) = base₂ := by
            simp [hw0, base₂, base₁]; omega
          rw [hbase2_eq] at hstep
          have hgtop_eq : gs[gs₁.length + gs₂.length] = gTop := by
            simp only [gs]
            rw [List.getElem_append_right (by simp)]
            simp
          rw [hgtop_eq] at hstep
          simpa [gTop, GateOp.eval] using hstep
        rw [htop, Bool.and_eq_true, hEval1_full x w0 w₁ hw0 hw₁lt, hEval2_full x w0 w₂ hw0 hw₂lt]
        rw [heval₁ x w0 hw0 hw0x,
          heval₂ x (wiresFrom gs₁ w0) (by rw [wiresFrom_length, hw0])
            (fun j => by rw [← hpre1 w0 hw0 j]; exact hw0x j)]
        constructor
        · rintro ⟨h1, h2⟩ j hj
          by_cases hj1 : j ∈ S₁
          · exact h1 j hj1
          · exact h2 j (Finset.mem_sdiff.mpr ⟨hj, hj1⟩)
        · intro hall
          exact ⟨fun j hj => hall j (hS1ss.1 hj), fun j hj => hall j (Finset.mem_sdiff.mp hj).1⟩
      · intro B hBF hBne hBsub
        by_cases hBeq : B = S
        · subst hBeq
          refine ⟨base₂, by simp only [gs, List.length_append, List.length_singleton, base₂, base₁]; omega, ?_⟩
          intro x w0 hw0 hw0x
          have htop : (wiresFrom gs w0).getD base₂ false =
              ((wiresFrom gs w0).getD w₁ false && (wiresFrom gs w0).getD w₂ false) := by
            have hkTop : gs₁.length + gs₂.length < gs.length := by
              simp only [gs, List.length_append, List.length_singleton]; omega
            have hstep := wiresFrom_getD_step gs w0 hkTop (fun i hi => by
              rw [hw0]; exact hrb_gs (gs₁.length + gs₂.length) hkTop i hi)
            have hbase2_eq : w0.length + (gs₁.length + gs₂.length) = base₂ := by
              simp [hw0, base₂, base₁]; omega
            rw [hbase2_eq] at hstep
            have hgtop_eq : gs[gs₁.length + gs₂.length] = gTop := by
              simp only [gs]
              rw [List.getElem_append_right (by simp)]
              simp
            rw [hgtop_eq] at hstep
            simpa [gTop, GateOp.eval] using hstep
          rw [htop, Bool.and_eq_true, hEval1_full x w0 w₁ hw0 hw₁lt, hEval2_full x w0 w₂ hw0 hw₂lt]
          rw [heval₁ x w0 hw0 hw0x,
            heval₂ x (wiresFrom gs₁ w0) (by rw [wiresFrom_length, hw0])
              (fun j => by rw [← hpre1 w0 hw0 j]; exact hw0x j)]
          constructor
          · rintro ⟨h1, h2⟩ j hj
            by_cases hj1 : j ∈ S₁
            · exact h1 j hj1
            · exact h2 j (Finset.mem_sdiff.mpr ⟨hj, hj1⟩)
          · intro hall
            exact ⟨fun j hj => hall j (hS1ss.1 hj), fun j hj => hall j (Finset.mem_sdiff.mp hj).1⟩
        · have hBss : B ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hBsub, hBeq⟩
          rcases hsplit B hBF hBne hBss with hsub1 | hsub2
          · rcases hall₁ B hBF hBne hsub1 with ⟨wB, hwBlt, hevB⟩
            refine ⟨wB, by simp only [gs, List.length_append, List.length_singleton, base₁] at hwBlt ⊢; omega, ?_⟩
            intro x w0 hw0 hw0x
            rw [hEval1_full x w0 wB hw0 hwBlt]
            exact hevB x w0 hw0 hw0x
          · rcases hall₂ B hBF hBne hsub2 with ⟨wB, hwBlt, hevB⟩
            refine ⟨wB, by simp only [gs, List.length_append, List.length_singleton, base₂, base₁] at hwBlt ⊢; omega, ?_⟩
            intro x w0 hw0 hw0x
            rw [hEval2_full x w0 wB hw0 hwBlt]
            exact hevB x (wiresFrom gs₁ w0) (by rw [wiresFrom_length, hw0])
              (fun j => by rw [← hpre1 w0 hw0 j]; exact hw0x j)

private def reachD (p : Nat) (D : Circuit) (u : Nat) : Finset (Fin p) :=
  if hu : u < p then {⟨u, hu⟩}
  else if u = p then ∅
  else if hr : u - (p + 1) < D.gates.length then
    let r := u - (p + 1)
    D.gates[r].inputs.attach.foldl
      (fun acc ⟨v, _⟩ => if _hv : v < u then acc ∪ reachD p D v else acc) ∅
  else ∅
termination_by u

private lemma reachD_gate_mem (p : Nat) (D : Circuit) (hRB : ReadsBack (p + 1) D)
    {r : Nat} (hr : r < D.gates.length) (a : Fin p) :
    a ∈ reachD p D (p + 1 + r) ↔ ∃ v ∈ D.gates[r].inputs, a ∈ reachD p D v := by
  have hstep : reachD p D (p + 1 + r) =
      D.gates[r].inputs.attach.foldl
        (fun acc ⟨v, _⟩ => if _hv : v < p + 1 + r then acc ∪ reachD p D v else acc) ∅ := by
    rw [reachD]
    have ha : ¬ (p + 1 + r < p) := by omega
    have hb : ¬ (p + 1 + r = p) := by omega
    have hc : p + 1 + r - (p + 1) = r := by omega
    simp only [ha, hb, hc, hr, ite_false, dite_false, dite_true]
    exact foldl_attach_eq (fun acc v => if _hv : v < p + 1 + r then acc ∪ reachD p D v else acc) ∅
      (congrArg Gate.inputs (list_getElem_eq_of_eq D.gates (by omega) hr hc))
  rw [hstep]
  have hfold : ∀ (l : List {v // v ∈ D.gates[r].inputs}) (init : Finset (Fin p)),
      a ∈ l.foldl (fun acc ⟨v, _⟩ => if _hv : v < p + 1 + r then acc ∪ reachD p D v else acc) init ↔
        a ∈ init ∨ ∃ y ∈ l, a ∈ reachD p D y.1 := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons hd tl iht =>
      intro init
      have hhlt : hd.1 < p + 1 + r := by
        have := hRB r hr hd.1; rw [gateAt_eq_getElem D hr] at this; exact this hd.2
      simp only [List.foldl_cons, hhlt, dite_true, iht, Finset.mem_union, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨y, hy, ha⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hd, Or.inl rfl, h⟩
        · exact Or.inr ⟨y, Or.inr hy, ha⟩
      · rintro (h | ⟨y, rfl | hy, ha⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ha)
        · exact Or.inr ⟨y, hy, ha⟩
  rw [hfold]
  simp only [Finset.notMem_empty, false_or, List.mem_attach, true_and, Subtype.exists, exists_prop]

private lemma reachD_eval (p : Nat) (D : Circuit) (hRB : ReadsBack (p + 1) D)
    (hOr : ∀ g ∈ D.gates, g.op = .or ∧ g.inputs.length ≤ 2) (inp : Fin p → Bool) :
    ∀ u < p + 1 + D.gates.length,
      (D.wires (List.ofFn inp ++ [false])).getD u false = true ↔
        ∃ a ∈ reachD p D u, inp a = true := by
  set row := List.ofFn inp ++ [false]
  have hrow_len : row.length = p + 1 := by simp [row]
  have hrow_lt : ∀ j (hj : j < p), row.getD j false = inp ⟨j, hj⟩ := by
    intro j hj
    have h1 : j < (List.ofFn inp).length := by simp [hj]
    simp [row, List.getD_eq_getElem?_getD, List.getElem?_append_left h1, hj]
  have hrow_p : row.getD p false = false := by
    have hlen : (List.ofFn inp).length = p := List.length_ofFn
    simp [row, List.getD_eq_getElem?_getD, hlen]
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu
    by_cases h1 : u < p
    · have hru : reachD p D u = {⟨u, h1⟩} := by rw [reachD]; simp [h1]
      rw [hru, circuit_wires_getD_input D row (by rw [hrow_len]; omega), hrow_lt u h1]
      simp
    · by_cases h2 : u = p
      · subst u
        have hru : reachD p D p = ∅ := by rw [reachD]; simp
        rw [hru, circuit_wires_getD_input D row (by rw [hrow_len]; omega), hrow_p]
        simp
      · obtain ⟨r, rfl⟩ : ∃ r, u = p + 1 + r := ⟨u - (p + 1), by omega⟩
        have hr : r < D.gates.length := by omega
        have hor := (hOr _ (List.getElem_mem hr)).1
        have hRB' : ReadsBack row.length D := by rw [hrow_len]; exact hRB
        have hgate := circuit_wires_getD_gate D row hRB' hr
        rw [hrow_len] at hgate
        rw [hgate, hor]
        simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
        have hrmem := reachD_gate_mem p D hRB hr
        constructor
        · rintro ⟨_, ⟨v, hv, rfl⟩, hvt⟩
          have hvlt : v < p + 1 + r := by
            have := hRB r hr v; rw [gateAt_eq_getElem D hr] at this; exact this hv
          rcases (ih v hvlt (by omega)).mp hvt with ⟨a, ha, hinpa⟩
          exact ⟨a, (hrmem a).mpr ⟨v, hv, ha⟩, hinpa⟩
        · rintro ⟨a, ha, hinpa⟩
          rcases (hrmem a).mp ha with ⟨v, hv, hav⟩
          have hvlt : v < p + 1 + r := by
            have := hRB r hr v; rw [gateAt_eq_getElem D hr] at this; exact this hv
          exact ⟨(D.wires row).getD v false, ⟨v, hv, rfl⟩, (ih v hvlt (by omega)).mpr ⟨a, hav, hinpa⟩⟩

private lemma dir2_pos {n m p s : Nat} (hn : 0 < n)
    (A : Fin p → Finset (Fin n)) (terms : Fin m → Finset (Fin p))
    (hLam : ∀ i j, Disjoint (A i) (A j) ∨ A i ⊆ A j ∨ A j ⊆ A i)
    (D : Circuit) (hRB_D : ReadsBack (p + 1) D) (hD_size : D.size ≤ s)
    (hD_or : ∀ g ∈ D.gates, g.op = .or ∧ g.inputs.length ≤ 2)
    (tapD : Fin m → Fin (p + 1 + D.size))
    (hSample : ∀ b : Fin p,
      let row := List.ofFn (fun a : Fin p => @decide (A a ⊆ A b) (Classical.propDecidable _)) ++ [false]
      ∀ t, (D.wires row).getD (tapD t).val false =
        @decide (∃ i ∈ terms t, A i ⊆ A b) (Classical.propDecidable _)) :
    ∃ C : Circuit,
      Monotone2 C ∧
      ReadsBack (n + 2) C ∧
      (C.gates.filter (fun g => @decide (g.op = .and) (Classical.propDecidable _))).length ≤ n - 1 ∧
      (C.gates.filter (fun g => @decide (g.op = .or) (Classical.propDecidable _))).length ≤ s ∧
      ∃ f : Fin (n + 2 + C.size), ∃ tap : Fin m → Fin (n + 2 + C.size), ∀ x : Fin n → Bool,
        let w := C.wires (List.ofFn x ++ [false, true])
        w.getD f.val false = (List.ofFn x).all id ∧
        ∀ t, w.getD (tap t).val false =
          @decide (∃ i ∈ terms t, ∀ j ∈ A i, x j = true) (Classical.propDecidable _) := by
  let F : Finset (Finset (Fin n)) :=
    Finset.univ.image A ∪ Finset.univ.image (fun j : Fin n => ({j} : Finset (Fin n)))
  have hFLam : ∀ B₁ ∈ F, ∀ B₂ ∈ F, Disjoint B₁ B₂ ∨ B₁ ⊆ B₂ ∨ B₂ ⊆ B₁ := by
    intro B₁ h1 B₂ h2
    rcases Finset.mem_union.mp h1 with h1a | h1s
    · rcases Finset.mem_image.mp h1a with ⟨i, _, rfl⟩
      rcases Finset.mem_union.mp h2 with h2a | h2s
      · rcases Finset.mem_image.mp h2a with ⟨j, _, rfl⟩
        exact hLam i j
      · rcases Finset.mem_image.mp h2s with ⟨j, _, rfl⟩
        by_cases hj : j ∈ A i
        · right; right; exact Finset.singleton_subset_iff.mpr hj
        · left; exact Finset.disjoint_singleton_right.mpr hj
    · rcases Finset.mem_image.mp h1s with ⟨j, _, rfl⟩
      by_cases hj : j ∈ B₂
      · right; left; exact Finset.singleton_subset_iff.mpr hj
      · left; exact Finset.disjoint_singleton_left.mpr hj
  have hFSing : ∀ j : Fin n, ({j} : Finset (Fin n)) ∈ F := fun j =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rcases laminar_and_tree F hFLam hFSing n Finset.univ (n + 2) (by simp) huniv_ne le_rfl with
    ⟨andGates, wUniv, hAndLen, hAndGates, hAndRB, hwUnivLt, hevalUniv, hallF⟩
  have hAndLen' : andGates.length = n - 1 := by simpa using hAndLen
  set andEnd : Nat := n + 2 + andGates.length
  have hWireA : ∀ a : Fin p, ∃ wA < andEnd,
      ∀ x : Fin n → Bool,
        (wiresFrom andGates (inpX x)).getD wA false = true ↔ ∀ j ∈ A a, x j = true := by
    intro a
    by_cases hne : (A a).Nonempty
    · have hAF : A a ∈ F := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
      rcases hallF (A a) hAF hne (Finset.subset_univ _) with ⟨wA, hwAlt, hevA⟩
      refine ⟨wA, hwAlt, fun x => hevA x (inpX x) (inpX_length x) (fun j => inpX_getD_lt x j.isLt)⟩
    · have hemp : A a = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      refine ⟨n + 1, by omega, fun x => ?_⟩
      rw [wiresFrom_getD_lt andGates (inpX x) (by rw [inpX_length]; omega), inpX_getD_n1, hemp]
      simp
  let wireA (a : Fin p) : Nat := Classical.choose (hWireA a)
  have hwireA_lt : ∀ a : Fin p, wireA a < andEnd := fun a => (Classical.choose_spec (hWireA a)).1
  have hwireA_eval : ∀ a : Fin p, ∀ x : Fin n → Bool,
      (wiresFrom andGates (inpX x)).getD (wireA a) false = true ↔ ∀ j ∈ A a, x j = true :=
    fun a => (Classical.choose_spec (hWireA a)).2
  let psi (u : Nat) : Nat :=
    if hu : u < p then wireA ⟨u, hu⟩
    else if u = p then n
    else andEnd + (u - (p + 1))
  let orGates : List Gate := D.gates.map (fun g => ⟨.or, g.inputs.map psi⟩)
  let C : Circuit := ⟨andGates ++ orGates, 0⟩
  have hC_size : C.size = andGates.length + D.size := by
    simp [C, Circuit.size, orGates]
  have hC_mono : Monotone2 C := by
    intro g hg
    simp only [C, List.mem_append] at hg
    rcases hg with h1 | h2
    · rcases hAndGates g h1 with ⟨hop, hlen⟩
      exact ⟨Or.inl hop, by omega⟩
    · simp only [orGates, List.mem_map] at h2
      rcases h2 with ⟨g', hg', rfl⟩
      exact ⟨Or.inr rfl, by rw [List.length_map]; exact (hD_or g' hg').2⟩
  have hC_RB : ReadsBack (n + 2) C := by
    intro k hk i hi
    rw [gateAt_eq_getElem C hk] at hi
    by_cases hk1 : k < andGates.length
    · have hget : C.gates[k] = andGates[k] := List.getElem_append_left hk1
      rw [hget] at hi
      exact hAndRB k hk1 i hi
    · set r := k - andGates.length
      have hr : r < D.gates.length := by
        simp only [C, orGates, List.length_append, List.length_map] at hk; omega
      have hget : C.gates[k] = ⟨.or, D.gates[r].inputs.map psi⟩ := by
        simp only [C]
        rw [List.getElem_append_right (by omega)]
        simp [orGates, r]
      rw [hget] at hi
      simp only [List.mem_map] at hi
      rcases hi with ⟨u, hu, rfl⟩
      have hult : u < p + 1 + r := by
        have := hRB_D r hr u; rw [gateAt_eq_getElem D hr] at this; exact this hu
      unfold psi
      split_ifs with h1 h2
      · have := hwireA_lt ⟨u, h1⟩; omega
      · omega
      · omega
  have hC_and : (C.gates.filter (fun g => @decide (g.op = .and) (Classical.propDecidable _))).length ≤ n - 1 := by
    rw [filter_and_eq]
    have hfilt_or : (orGates.filter (fun g => isAnd g.op)).length = 0 := by
      have : orGates.filter (fun g => isAnd g.op) = [] := by
        rw [List.filter_eq_nil_iff]
        intro g hg
        simp only [orGates, List.mem_map] at hg
        rcases hg with ⟨_, _, rfl⟩
        simp [isAnd]
      simp [this]
    simp only [C, List.filter_append, List.length_append, hfilt_or, Nat.add_zero]
    calc (andGates.filter (fun g => isAnd g.op)).length
        ≤ andGates.length := List.length_filter_le _ _
      _ = n - 1 := hAndLen'
  have hC_or : (C.gates.filter (fun g => @decide (g.op = .or) (Classical.propDecidable _))).length ≤ s := by
    rw [filter_or_eq]
    have hfilt_and : (andGates.filter (fun g => isOr g.op)).length = 0 := by
      have : andGates.filter (fun g => isOr g.op) = [] := by
        rw [List.filter_eq_nil_iff]
        intro g hg
        have hop := (hAndGates g hg).1
        simp [hop, isOr]
      simp [this]
    simp only [C, List.filter_append, List.length_append, hfilt_and, Nat.zero_add]
    calc (orGates.filter (fun g => isOr g.op)).length
        ≤ orGates.length := List.length_filter_le _ _
      _ = D.size := by simp [orGates, Circuit.size]
      _ ≤ s := hD_size
  have hpsi_lt : ∀ u < p + 1 + D.size, psi u < n + 2 + C.size := by
    intro u hu
    unfold psi
    split_ifs with h1 h2
    · have := hwireA_lt ⟨u, h1⟩; rw [hC_size]; omega
    · rw [hC_size]; omega
    · rw [hC_size]; omega
  have hEvalC_psi : ∀ (x : Fin n → Bool) (u : Nat), u < p + 1 + D.gates.length →
      ((C.wires (inpX x)).getD (psi u) false = true ↔
        ∃ a ∈ reachD p D u, ∀ j ∈ A a, x j = true) := by
    intro x u
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      intro hu
      have hC_pre : ∀ w < andEnd, (C.wires (inpX x)).getD w false = (wiresFrom andGates (inpX x)).getD w false := by
        intro w hw
        rw [circuit_wires_eq]
        simp only [C, wiresFrom_append]
        exact wiresFrom_getD_lt orGates _ (by rw [wiresFrom_length, inpX_length]; exact hw)
      by_cases h1 : u < p
      · have hru : reachD p D u = {⟨u, h1⟩} := by rw [reachD]; simp [h1]
        have hpu : psi u = wireA ⟨u, h1⟩ := by unfold psi; simp [h1]
        rw [hru, hpu, hC_pre _ (hwireA_lt ⟨u, h1⟩), hwireA_eval]
        simp
      · by_cases h2 : u = p
        · subst u
          have hru : reachD p D p = ∅ := by rw [reachD]; simp
          have hpu : psi p = n := by unfold psi; simp
          rw [hru, hpu, hC_pre n (by omega),
            wiresFrom_getD_lt andGates (inpX x) (by rw [inpX_length]; omega), inpX_getD_n]
          simp
        · obtain ⟨r, rfl⟩ : ∃ r, u = p + 1 + r := ⟨u - (p + 1), by omega⟩
          have hr : r < D.gates.length := by omega
          have hpu : psi (p + 1 + r) = andEnd + r := by
            unfold psi
            have ha : ¬ (p + 1 + r < p) := by omega
            have hb : ¬ (p + 1 + r = p) := by omega
            simp [ha, hb]
          rw [hpu]
          have hkC : andGates.length + r < C.gates.length := by
            simp only [C, orGates, List.length_append, List.length_map]; omega
          have hRB' : ReadsBack (inpX x).length C := by rw [inpX_length]; exact hC_RB
          have hgate := circuit_wires_getD_gate C (inpX x) hRB' hkC
          have hidx_eq : (inpX x).length + (andGates.length + r) = andEnd + r := by
            rw [inpX_length]; simp [andEnd]; omega
          rw [hidx_eq] at hgate
          have hCgate : C.gates[andGates.length + r] = ⟨.or, D.gates[r].inputs.map psi⟩ := by
            simp only [C]
            rw [List.getElem_append_right (by omega)]
            simp [orGates]
          rw [hgate, hCgate]
          simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
          have hrmem := reachD_gate_mem p D hRB_D hr
          constructor
          · rintro ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, hvt⟩
            have hvlt : v < p + 1 + r := by
              have := hRB_D r hr v; rw [gateAt_eq_getElem D hr] at this; exact this hv
            rcases (ih v hvlt (by omega)).mp hvt with ⟨a, ha, hax⟩
            exact ⟨a, (hrmem a).mpr ⟨v, hv, ha⟩, hax⟩
          · rintro ⟨a, ha, hax⟩
            rcases (hrmem a).mp ha with ⟨v, hv, hav⟩
            have hvlt : v < p + 1 + r := by
              have := hRB_D r hr v; rw [gateAt_eq_getElem D hr] at this; exact this hv
            exact ⟨(C.wires (inpX x)).getD (psi v) false,
              ⟨psi v, ⟨v, hv, rfl⟩, rfl⟩,
              (ih v hvlt (by omega)).mpr ⟨a, hav, hax⟩⟩
  have hReach_iff : ∀ t (b : Fin p),
      (∃ a ∈ reachD p D (tapD t).val, A a ⊆ A b) ↔ (∃ i ∈ terms t, A i ⊆ A b) := by
    intro t b
    have h1 := reachD_eval p D hRB_D hD_or
      (fun a : Fin p => @decide (A a ⊆ A b) (Classical.propDecidable _))
      (tapD t).val (tapD t).isLt
    have h2 := hSample b t
    rw [h2, @decide_eq_true_eq _ (Classical.propDecidable _)] at h1
    simpa [@decide_eq_true_eq _ (Classical.propDecidable _)] using h1.symm
  refine ⟨C, hC_mono, hC_RB, hC_and, hC_or, ⟨wUniv, by rw [hC_size]; omega⟩,
    fun t => ⟨psi (tapD t).val, hpsi_lt _ (tapD t).isLt⟩, ?_⟩
  intro x
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [list_all_id_ofFn]
    have hpre : (C.wires (List.ofFn x ++ [false, true])).getD wUniv false =
        (wiresFrom andGates (inpX x)).getD wUniv false := by
      change (C.wires (inpX x)).getD wUniv false = (wiresFrom andGates (inpX x)).getD wUniv false
      rw [circuit_wires_eq]
      simp only [C, wiresFrom_append]
      exact wiresFrom_getD_lt orGates _ (by rw [wiresFrom_length, inpX_length]; exact hwUnivLt)
    rw [hpre, hevalUniv x (inpX x) (inpX_length x) (fun j => inpX_getD_lt x j.isLt)]
    simp
  · intro t
    apply Bool.eq_iff_iff.mpr
    rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
    have hce := hEvalC_psi x (tapD t).val (tapD t).isLt
    unfold inpX at hce
    rw [hce]
    constructor
    · rintro ⟨a, ha, hax⟩
      have hex : ∃ i ∈ terms t, A i ⊆ A a := (hReach_iff t a).mp ⟨a, ha, Finset.Subset.rfl⟩
      rcases hex with ⟨i, hi, hsub⟩
      exact ⟨i, hi, fun j hj => hax j (hsub hj)⟩
    · rintro ⟨i, hi, hix⟩
      have hex : ∃ a ∈ reachD p D (tapD t).val, A a ⊆ A i := (hReach_iff t i).mpr ⟨i, hi, Finset.Subset.rfl⟩
      rcases hex with ⟨a, ha, hsub⟩
      exact ⟨a, ha, fun j hj => hix j (hsub hj)⟩

end Dir2

private lemma case_zero {m p s : Nat} (A : Fin p → Finset (Fin 0))
    (terms : Fin m → Finset (Fin p)) (hInj : Function.Injective A) :
    (∃ C : Circuit,
      Monotone2 C ∧ ReadsBack (0 + 2) C ∧
      (C.gates.filter (fun g => @decide (g.op = .and) (Classical.propDecidable _))).length ≤ 0 - 1 ∧
      (C.gates.filter (fun g => @decide (g.op = .or) (Classical.propDecidable _))).length ≤ s ∧
      ∃ f : Fin (0 + 2 + C.size), ∃ tap : Fin m → Fin (0 + 2 + C.size), ∀ x : Fin 0 → Bool,
        let w := C.wires (List.ofFn x ++ [false, true])
        w.getD f.val false = (List.ofFn x).all id ∧
        ∀ t, w.getD (tap t).val false =
          @decide (∃ i ∈ terms t, ∀ j ∈ A i, x j = true) (Classical.propDecidable _)) ∧
    ((∀ i j, Disjoint (A i) (A j) ∨ A i ⊆ A j ∨ A j ⊆ A i) ∧
    ∃ D : Circuit,
      ReadsBack (p + 1) D ∧ D.size ≤ s ∧
      (∀ g ∈ D.gates, g.op = .or ∧ g.inputs.length ≤ 2) ∧
      ∃ tap : Fin m → Fin (p + 1 + D.size), ∀ b : Fin p,
        let row := List.ofFn (fun a : Fin p => @decide (A a ⊆ A b) (Classical.propDecidable _)) ++ [false]
        ∀ t, (D.wires row).getD (tap t).val false =
          @decide (∃ i ∈ terms t, A i ⊆ A b) (Classical.propDecidable _)) := by
  have hAemp : ∀ i : Fin p, A i = ∅ := fun i => Finset.eq_empty_of_isEmpty (A i)
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨[], 0⟩, (fun _ h => by cases h), (fun _ hk => by simp at hk), by simp, by simp,
      ⟨1, by simp [Circuit.size]⟩,
      (fun t => if (terms t).Nonempty then ⟨1, by simp [Circuit.size]⟩ else ⟨0, by simp [Circuit.size]⟩), ?_⟩
    intro x
    refine ⟨by simp [Circuit.wires], ?_⟩
    intro t
    dsimp only
    by_cases hne : (terms t).Nonempty
    · simp only [hne, ite_true, Circuit.wires, List.foldl_nil, List.ofFn_zero, List.nil_append,
        List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      rcases hne with ⟨i, hi⟩
      symm
      rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
      exact ⟨i, hi, fun j _ => Fin.elim0 j⟩
    · simp only [hne, ite_false, Circuit.wires, List.foldl_nil, List.ofFn_zero, List.nil_append,
        List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
      symm
      rw [@decide_eq_false_iff_not _ (Classical.propDecidable _)]
      rintro ⟨i, hi, _⟩
      exact hne ⟨i, hi⟩
  · intro i j
    right; left
    rw [hAemp i, hAemp j]
  · by_cases hp0 : p = 0
    · refine ⟨⟨[], 0⟩, (fun _ hk => by simp at hk), by simp [Circuit.size], (fun _ h => by cases h),
        (fun _ => ⟨0, by simp [Circuit.size]⟩), (fun b => by have := b.isLt; omega)⟩
    · have hp1 : 0 < p := Nat.pos_of_ne_zero hp0
      let tap0 : Fin m → Fin (p + 1 + (⟨[], 0⟩ : Circuit).size) :=
        fun t => if (terms t).Nonempty then ⟨0, by simp [Circuit.size]⟩ else ⟨p, by simp [Circuit.size]⟩
      refine ⟨⟨[], 0⟩, (fun _ hk => by simp at hk), by simp [Circuit.size], (fun _ h => by cases h),
        tap0, ?_⟩
      intro b row t
      by_cases hne : (terms t).Nonempty
      · have hval : (tap0 t).val = 0 := by simp [tap0, hne]
        simp only [Circuit.wires, List.foldl_nil, row]
        rw [hval]
        have h1 : 0 < (List.ofFn (fun a : Fin p => @decide (A a ⊆ A b) (Classical.propDecidable _))).length := by
          simp [hp1]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
        simp only [List.getElem?_ofFn, hp1, dite_true, Option.getD_some]
        have hsub0 : @decide (A ⟨0, hp1⟩ ⊆ A b) (Classical.propDecidable _) = true := by
          rw [@decide_eq_true_eq _ (Classical.propDecidable _), hAemp, hAemp]
        rw [hsub0]
        rcases hne with ⟨i, hi⟩
        symm
        rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
        exact ⟨i, hi, by rw [hAemp i, hAemp b]⟩
      · have hval : (tap0 t).val = p := by simp [tap0, hne]
        simp only [Circuit.wires, List.foldl_nil, row]
        rw [hval]
        have hlen : (List.ofFn (fun a : Fin p => @decide (A a ⊆ A b) (Classical.propDecidable _))).length = p :=
          List.length_ofFn
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hlen), hlen]
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        symm
        rw [@decide_eq_false_iff_not _ (Classical.propDecidable _)]
        rintro ⟨i, hi, _⟩
        exact hne ⟨i, hi⟩

end PEqualNP.Outside.L_lib_1649

theorem PEqualNP.Outside.L_lib_1649 : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n m p s : Nat) (A : Fin p → Finset (Fin n)) (terms : Fin m → Finset (Fin p)),
  Function.Injective A → (∀ i, ∃ t, i ∈ terms t) →
  (∀ t, ∀ i ∈ terms t, ∀ j ∈ terms t, A i ⊆ A j → i = j) →
  let fits := ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+2) C ∧
    (C.gates.filter (fun g => decide (g.op = .and))).length ≤ n-1 ∧
    (C.gates.filter (fun g => decide (g.op = .or))).length ≤ s ∧
    ∃ f : Fin (n+2+C.size), ∃ tap : Fin m → Fin (n+2+C.size), ∀ x : Fin n → Bool,
      let w := C.wires (List.ofFn x ++ [false,true])
      w.getD f.val false = (List.ofFn x).all id ∧
      ∀ t, w.getD (tap t).val false = decide (∃ i ∈ terms t, ∀ j ∈ A i, x j = true)
  let laminar := ∀ i j, Disjoint (A i) (A j) ∨ A i ⊆ A j ∨ A j ⊆ A i
  let sampleFits := ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (p+1) D ∧ D.size ≤ s ∧
    (∀ g ∈ D.gates, g.op = .or ∧ g.inputs.length ≤ 2) ∧
    ∃ tap : Fin m → Fin (p+1+D.size), ∀ b : Fin p,
      let row := List.ofFn (fun a : Fin p => decide (A a ⊆ A b)) ++ [false]
      ∀ t, (D.wires row).getD (tap t).val false = decide (∃ i ∈ terms t, A i ⊆ A b)
  fits ↔ laminar ∧ sampleFits) := by
  intro n m p s A terms hInj hCov hAnti
  cases n with
  | zero =>
    have h0 := PEqualNP.Outside.L_lib_1649.case_zero (s := s) A terms hInj
    exact ⟨fun _ => h0.2, fun _ => h0.1⟩
  | succ n' =>
    constructor
    · rintro ⟨C, hMono, hRB, hAnd, hOr, f, tap, hSpec⟩
      exact PEqualNP.Outside.L_lib_1649.dir1_pos (Nat.succ_pos n') A terms hInj hCov hAnti
        C hMono hRB hAnd hOr f tap hSpec
    · rintro ⟨hLam, D, hRB_D, hD_size, hD_or, tapD, hSample⟩
      exact PEqualNP.Outside.L_lib_1649.dir2_pos (Nat.succ_pos n') A terms hLam
        D hRB_D hD_size hD_or tapD hSample
