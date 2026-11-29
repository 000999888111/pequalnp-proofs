import PEqualNP.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

namespace PEqualNP.Outside.L_meta_60493_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

section CircuitCollapse

private lemma foldl_wires_length (gs : List Gate) (init : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) init).length =
      init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp
  | cons g rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, List.length_append, List.length_singleton]
    omega

private lemma foldl_wires_getD_prefix (gs : List Gate) (init : List Bool) (j : Nat)
    (hj : j < init.length) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) init).getD j false =
      init.getD j false := by
  induction gs generalizing init with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.foldl_cons]
    have hj' : j < (init ++ [g.op.eval (g.inputs.map fun i => init.getD i false)]).length := by
      rw [List.length_append, List.length_singleton]; omega
    rw [ih _ hj']
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

private lemma foldl_wires_getD_last (gs : List Gate) (g : Gate) (init : List Bool) :
    let w := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) init
    ((gs ++ [g]).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) init).getD
      (init.length + gs.length) false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  intro w
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : w.length = init.length + gs.length := foldl_wires_length gs init
  change (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]).getD (init.length + gs.length) false = _
  rw [← hlen, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
  simp

private lemma gateOp_monotone_eval {op : GateOp} (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    {xs ys : List Bool} (hlen : xs.length = ys.length)
    (hle : ∀ i, i < xs.length → xs.getD i false ≤ ys.getD i false) :
    op.eval xs ≤ op.eval ys := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl
  · simp only [GateOp.eval]
    induction xs generalizing ys with
    | nil => cases ys <;> simp at hlen ⊢
    | cons a as ih =>
      cases ys with
      | nil => simp at hlen
      | cons b bs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have h0 : a ≤ b := by simpa using hle 0 (by simp)
        have hrest : as.all id ≤ bs.all id :=
          ih hlen (fun i hi => by simpa using hle (i + 1) (by simp; omega))
        simp only [List.all_cons, id_eq]
        cases a <;> cases b <;> simp_all [Bool.le_iff_imp]
  · simp only [GateOp.eval]
    induction xs generalizing ys with
    | nil => cases ys <;> simp at hlen ⊢
    | cons a as ih =>
      cases ys with
      | nil => simp at hlen
      | cons b bs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have h0 : a ≤ b := by simpa using hle 0 (by simp)
        have hrest : as.any id ≤ bs.any id :=
          ih hlen (fun i hi => by simpa using hle (i + 1) (by simp; omega))
        simp only [List.any_cons, id_eq]
        cases a <;> cases b <;> simp_all [Bool.le_iff_imp]

private lemma monotone2_wires_le (C : Circuit) (n : Nat) (hm : Monotone2 C) (hr : ReadsBack n C)
    (xs ys : List Bool) (hxs : xs.length = n) (hys : ys.length = n)
    (hle : ∀ i < n, xs.getD i false ≤ ys.getD i false) :
    ∀ j < n + C.size, (C.wires xs).getD j false ≤ (C.wires ys).getD j false := by
  rcases C with ⟨gs, out⟩
  simp only [Circuit.wires, Circuit.size] at hm hr ⊢
  have hmain : ∀ (k : Nat), k ≤ gs.length → ∀ j < n + k,
      ((gs.take k).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) xs).getD j false ≤
      ((gs.take k).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) ys).getD j false := by
    intro k
    induction k with
    | zero =>
      intro _ j hj
      simp only [List.take_zero, List.foldl_nil, Nat.add_zero] at hj ⊢
      exact hle j hj
    | succ k ih =>
      intro hk j hj
      have hk' : k < gs.length := Nat.lt_of_succ_le hk
      have htake : gs.take (k + 1) = gs.take k ++ [gs[k]] := List.take_succ_eq_append_getElem hk'
      have hlen_tk : (gs.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk')
      have ihk := ih (Nat.le_of_lt hk')
      by_cases hjk : j < n + k
      · rw [htake, List.foldl_append, List.foldl_append]
        have h1 := foldl_wires_getD_prefix [gs[k]]
          ((gs.take k).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) xs) j
          (by rw [foldl_wires_length, hxs, hlen_tk]; exact hjk)
        have h2 := foldl_wires_getD_prefix [gs[k]]
          ((gs.take k).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) ys) j
          (by rw [foldl_wires_length, hys, hlen_tk]; exact hjk)
        rw [h1, h2]
        exact ihk j hjk
      · have hjeq : j = n + k := by omega
        subst hjeq
        rw [htake]
        have h1 := foldl_wires_getD_last (gs.take k) gs[k] xs
        have h2 := foldl_wires_getD_last (gs.take k) gs[k] ys
        rw [hxs, hlen_tk] at h1
        rw [hys, hlen_tk] at h2
        rw [h1, h2]
        apply gateOp_monotone_eval (hm gs[k] (List.getElem_mem hk')).1
        · simp
        · intro idx hidx
          simp only [List.length_map] at hidx
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx,
            Option.map_some, Option.getD_some]
          have hmem : gs[k].inputs[idx] ∈ gs[k].inputs := List.getElem_mem hidx
          have hgat : PEqualNP.MetaComplexity.NestedCover.gateAt ⟨gs, out⟩ k = gs[k] := by
            simp [PEqualNP.MetaComplexity.NestedCover.gateAt, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hk']
          have hrb : gs[k].inputs[idx] < n + k := by
            have := hr k hk' gs[k].inputs[idx]
            rw [hgat] at this
            exact this hmem
          simpa [List.getD_eq_getElem?_getD] using ihk _ hrb
  have hfin := hmain gs.length (le_refl _)
  simpa [List.take_length] using hfin

private lemma monotone2_readsBack_append_gate {n : Nat} {gs : List Gate} {g : Gate}
    (hm : ∀ h ∈ gs, h.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ h.inputs.length ≤ 2)
    (hr : ∀ i < gs.length, ∀ a ∈ (gs.getD i ⟨GateOp.or, []⟩).inputs, a < n + i)
    (hgm : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hgr : ∀ a ∈ g.inputs, a < n + gs.length) :
    (∀ h ∈ gs ++ [g], h.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ h.inputs.length ≤ 2) ∧
    (∀ i < (gs ++ [g]).length, ∀ a ∈ ((gs ++ [g]).getD i ⟨GateOp.or, []⟩).inputs, a < n + i) := by
  constructor
  · intro h hh
    rcases List.mem_append.mp hh with h1 | h2
    · exact hm h h1
    · simp only [List.mem_singleton] at h2; subst h2; exact hgm
  · intro i hi a ha
    rw [List.length_append, List.length_singleton] at hi
    by_cases hilt : i < gs.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hilt, ← List.getD_eq_getElem?_getD] at ha
      exact hr i hilt a ha
    · have hieq : i = gs.length := by omega
      subst hieq
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)] at ha
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at ha
      exact hgr a ha

private lemma build_chain (op : GateOp) (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (n : Nat) (gs : List Gate)
    (hm : ∀ h ∈ gs, h.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ h.inputs.length ≤ 2)
    (hr : ∀ i < gs.length, ∀ a ∈ (gs.getD i ⟨GateOp.or, []⟩).inputs, a < n + i)
    (ws : List Nat) (hws : ∀ a ∈ ws, a < n + gs.length)
    (base : Nat) (hbase : base < n + gs.length) :
    ∃ (gs' : List Gate) (out : Nat),
      (∀ h ∈ gs', h.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ h.inputs.length ≤ 2) ∧
      (∀ i < gs'.length, ∀ a ∈ (gs'.getD i ⟨GateOp.or, []⟩).inputs, a < n + i) ∧
      gs.length ≤ gs'.length ∧ out < n + gs'.length ∧
      (∀ (inp : List Bool), inp.length = n →
        (∀ j < n + gs.length,
          (gs'.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) inp).getD j false =
          (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) inp).getD j false) ∧
        (gs'.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) inp).getD out false =
          let w0 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) inp
          ws.foldl (fun acc idx => op.eval [acc, w0.getD idx false]) (w0.getD base false)) := by
  induction ws generalizing gs base with
  | nil =>
    exact ⟨gs, base, hm, hr, le_refl _, hbase, fun _ _ => ⟨fun _ _ => rfl, rfl⟩⟩
  | cons a rest ih =>
    have ha : a < n + gs.length := hws a (List.mem_cons_self ..)
    let gNew : Gate := ⟨op, [base, a]⟩
    have hstep := monotone2_readsBack_append_gate (g := gNew) hm hr ⟨hop, by simp [gNew]⟩ (by
      intro x hx
      simp only [gNew, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption)
    let gs1 := gs ++ [gNew]
    have hlen1 : gs1.length = gs.length + 1 := by simp [gs1]
    have hrest : ∀ x ∈ rest, x < n + gs1.length := fun x hx => by
      have := hws x (List.mem_cons_of_mem a hx); omega
    obtain ⟨gs', out, hm', hr', hle', hout', heval'⟩ :=
      ih gs1 hstep.1 hstep.2 hrest (n + gs.length) (by omega)
    refine ⟨gs', out, hm', hr', by omega, hout', fun inp hinp => ?_⟩
    obtain ⟨hpres, hout_eq⟩ := heval' inp hinp
    have hgs1_pres : ∀ j < n + gs.length,
        (gs1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) inp).getD j false =
        (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) inp).getD j false := by
      intro j hj
      dsimp only [gs1]
      rw [List.foldl_append]
      apply foldl_wires_getD_prefix
      rw [foldl_wires_length, hinp]
      exact hj
    have hgs1_last :
        (gs1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) inp).getD (n + gs.length) false =
        op.eval [
          (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) inp).getD base false,
          (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) inp).getD a false] := by
      have hl := foldl_wires_getD_last gs gNew inp
      rw [hinp] at hl
      simpa [gs1, gNew] using hl
    constructor
    · intro j hj
      rw [hpres j (by omega), hgs1_pres j hj]
    · rw [hout_eq]
      simp only [List.foldl_cons]
      rw [hgs1_last]
      have hfold_eq : ∀ (l : List Nat) (init : Bool), (∀ idx ∈ l, idx < n + gs.length) →
          l.foldl (fun acc idx => op.eval [acc,
            (gs1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) inp).getD idx false]) init =
          l.foldl (fun acc idx => op.eval [acc,
            (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) inp).getD idx false]) init := by
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons x xs ihx =>
          intro init hl
          simp only [List.foldl_cons]
          rw [hgs1_pres x (hl x (List.mem_cons_self ..))]
          exact ihx _ (fun y hy => hl y (List.mem_cons_of_mem x hy))
      exact hfold_eq rest _ (fun idx hidx => hws idx (List.mem_cons_of_mem a hidx))

private lemma foldl_and_true_iff (ws : List Bool) (b : Bool) :
    ws.foldl (fun acc x => GateOp.and.eval [acc, x]) b = true ↔ b = true ∧ ∀ x ∈ ws, x = true := by
  induction ws generalizing b with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    rw [ih]
    have hev : GateOp.and.eval [b, a] = (b && a) := by cases b <;> cases a <;> rfl
    rw [hev, Bool.and_eq_true, and_assoc]

private lemma foldl_or_true_iff (ws : List Bool) (b : Bool) :
    ws.foldl (fun acc x => GateOp.or.eval [acc, x]) b = true ↔ b = true ∨ ∃ x ∈ ws, x = true := by
  induction ws generalizing b with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.mem_cons, exists_eq_or_imp]
    rw [ih]
    have hev : GateOp.or.eval [b, a] = (b || a) := by cases b <;> cases a <;> rfl
    rw [hev, Bool.or_eq_true, or_assoc]

private theorem keeps_iff_pairs (n : Nat) (A : Finset (Finset (Fin n))) :
    (letI : DecidableEq (Finset (Fin n) → Bool) := Classical.decEq _
    let W := Finset (Fin n)
    let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
    let neg := fun (i : Fin n) (x : W) => !(bit i x)
    let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
    let need := Finset.univ.image neg
    ∀ (S : W) (p : Nat),
      let L := (raw ∪ S.image neg).toList
      (∃ C : Circuit,
        Monotone2 C ∧ ReadsBack L.length C ∧ C.output < L.length + C.size ∧ C.size ≤ p ∧
        ∀ f ∈ need, ∃ j < L.length + C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      (∀ i : Fin n, i ∈ S) ∧ n - S.card ≤ p) ↔
    ∀ i : Fin n, ∃ u ∈ A, i ∉ u ∧ insert i u ∈ A := by
  letI : DecidableEq (Finset (Fin n) → Bool) := Classical.decEq _
  dsimp only
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  have hfalse_mem : ∀ S : W, (fun _ : W => false) ∈ (raw ∪ S.image neg).toList := by
    intro S
    rw [Finset.mem_toList]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
  have htrue_mem : ∀ S : W, (fun _ : W => true) ∈ (raw ∪ S.image neg).toList := by
    intro S
    rw [Finset.mem_toList]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
  have hbit_mem : ∀ (S : W) (i : Fin n), bit i ∈ (raw ∪ S.image neg).toList := by
    intro S i
    rw [Finset.mem_toList]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hneg_mem : ∀ (S : W) (i : Fin n), i ∈ S → neg i ∈ (raw ∪ S.image neg).toList := by
    intro S i hi
    rw [Finset.mem_toList]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
  constructor
  · intro hkeeps i0
    by_contra hno
    push_neg at hno
    let S : W := Finset.univ.erase i0
    let L := (raw ∪ S.image neg).toList
    have hLpos : 0 < L.length := List.length_pos_of_mem (hfalse_mem S)
    have hget_idx : ∀ (f : W → Bool), f ∈ L → ∃ idx < L.length, ∀ x : W, (L.map (fun g => g x)).getD idx false = f x := by
      intro f hf
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hf
      refine ⟨idx, hidx, fun x => ?_⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx,
        Option.map_some, Option.getD_some]
    obtain ⟨idxF, hidxF, hF⟩ := hget_idx (fun _ => false) (hfalse_mem S)
    obtain ⟨idxT, hidxT, hT⟩ := hget_idx (fun _ => true) (htrue_mem S)
    have hlit : ∀ (x : W) (j : Fin n), j ≠ i0 →
        ∃ idx < L.length, ∀ y : W, (L.map (fun g => g y)).getD idx false =
          (if j ∈ x then bit j y else neg j y) := by
      intro x j hne
      by_cases hjx : j ∈ x
      · obtain ⟨idx, hidx, hev⟩ := hget_idx (bit j) (hbit_mem S j)
        exact ⟨idx, hidx, fun y => by simpa [hjx] using hev y⟩
      · have hjS : j ∈ S := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩
        obtain ⟨idx, hidx, hev⟩ := hget_idx (neg j) (hneg_mem S j hjS)
        exact ⟨idx, hidx, fun y => by simpa [hjx] using hev y⟩

    have hbuild_cubes : ∀ (xs : List W), (∀ x ∈ xs, x ∈ A ∧ i0 ∉ x) →
        ∃ (gs : List Gate) (outs : List Nat),
          (∀ h ∈ gs, h.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ h.inputs.length ≤ 2) ∧
          (∀ i < gs.length, ∀ a ∈ (gs.getD i ⟨GateOp.or, []⟩).inputs, a < L.length + i) ∧
          (∀ o ∈ outs, o < L.length + gs.length) ∧
          ∀ y ∈ A,
            (∃ o ∈ outs, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
              (L.map (fun g => g y))).getD o false = true) ↔
            ∃ x ∈ xs, ∀ j : Fin n, j ≠ i0 → (j ∈ y ↔ j ∈ x) := by
      intro xs hxs
      induction xs with
      | nil =>
        refine ⟨[], [], by simp, fun i hi => by simp at hi, by simp, fun y _ => by simp⟩
      | cons x rest ih =>
        obtain ⟨gs0, outs0, hm0, hr0, houts0, hev0⟩ := ih (fun z hz => hxs z (List.mem_cons_of_mem x hz))
        let others : List (Fin n) := (Finset.univ.erase i0).toList
        have hpick : ∀ j ∈ others, ∃ idx < L.length, ∀ y : W, (L.map (fun g => g y)).getD idx false =
            (if j ∈ x then bit j y else neg j y) := by
          intro j hj
          rw [Finset.mem_toList, Finset.mem_erase] at hj
          exact hlit x j hj.1
        choose fidx hfidx_lt hfidx_ev using hpick
        let litIdxs : List Nat := others.attach.map (fun ⟨j, hj⟩ => fidx j hj)
        have hlit_lt : ∀ a ∈ litIdxs, a < L.length + gs0.length := by
          intro a ha
          simp only [litIdxs, List.mem_map, List.mem_attach, true_and, Subtype.exists] at ha
          obtain ⟨j, hj, rfl⟩ := ha
          have := hfidx_lt j hj; omega
        obtain ⟨gs1, out1, hm1, hr1, hle1, hout1, hev1⟩ :=
          build_chain .and (by simp) L.length gs0 hm0 hr0 litIdxs hlit_lt idxT (by omega)
        refine ⟨gs1, out1 :: outs0, hm1, hr1, ?_, ?_⟩
        · intro o ho
          rcases List.mem_cons.mp ho with rfl | ho'
          · exact hout1
          · have := houts0 o ho'; omega
        · intro y hyA
          have hleny : (L.map (fun g => g y)).length = L.length := List.length_map ..
          obtain ⟨hpres, hout_eq⟩ := hev1 (L.map (fun g => g y)) hleny
          have hout1_iff :
              (gs1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
                (L.map (fun g => g y))).getD out1 false = true ↔
              ∀ j : Fin n, j ≠ i0 → (j ∈ y ↔ j ∈ x) := by
            rw [hout_eq]
            set w0 := gs0.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (L.map (fun g => g y))
            have hw0_inp : ∀ idx < L.length, w0.getD idx false = (L.map (fun g => g y)).getD idx false := by
              intro idx hidx
              exact foldl_wires_getD_prefix gs0 _ idx (by rw [hleny]; exact hidx)
            have hbaseT : w0.getD idxT false = true := by rw [hw0_inp idxT hidxT, hT y]
            have hfold_map : ∀ (l : List Nat) (b : Bool),
                l.foldl (fun acc idx => GateOp.and.eval [acc, w0.getD idx false]) b =
                (l.map (fun idx => w0.getD idx false)).foldl (fun acc b => GateOp.and.eval [acc, b]) b := by
              intro l
              induction l with
              | nil => intro _; rfl
              | cons u us ihu =>
                intro b
                simp only [List.map_cons, List.foldl_cons]
                exact ihu _
            rw [hfold_map, hbaseT, foldl_and_true_iff]
            simp only [true_and, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
            constructor
            · intro hall j hne
              have hj : j ∈ others := by simp [others, hne]
              have hmem : fidx j hj ∈ litIdxs := by
                simp only [litIdxs, List.mem_map, List.mem_attach, true_and, Subtype.exists]
                exact ⟨j, hj, rfl⟩
              have hv := hall _ hmem
              rw [hw0_inp _ (hfidx_lt j hj), hfidx_ev j hj y] at hv
              by_cases hjx : j ∈ x
              · simp [hjx, bit] at hv; exact ⟨fun _ => hjx, fun _ => hv⟩
              · simp [hjx, neg, bit] at hv; exact ⟨fun h => absurd h hv, fun h => absurd h hjx⟩
            · intro hiff a ha
              simp only [litIdxs, List.mem_map, List.mem_attach, true_and, Subtype.exists] at ha
              obtain ⟨j, hj, rfl⟩ := ha
              have hne : j ≠ i0 := by
                have := hj; simp [others] at this; exact this
              rw [hw0_inp _ (hfidx_lt j hj), hfidx_ev j hj y]
              by_cases hjx : j ∈ x
              · simp [hjx, bit, (hiff j hne).mpr hjx]
              · simp [hjx, neg, bit]; intro hjy; exact hjx ((hiff j hne).mp hjy)
          simp only [List.mem_cons, exists_eq_or_imp]
          rw [hout1_iff]
          constructor
          · rintro (h1 | ⟨o, ho, heo⟩)
            · exact Or.inl h1
            · rw [hpres o (houts0 o ho)] at heo
              exact Or.inr ((hev0 y hyA).mp ⟨o, ho, heo⟩)
          · rintro (h1 | h2)
            · exact Or.inl h1
            · obtain ⟨o, ho, heo⟩ := (hev0 y hyA).mpr h2
              exact Or.inr ⟨o, ho, by rw [hpres o (houts0 o ho)]; exact heo⟩
    let posList := (A.filter (fun x => i0 ∉ x)).toList
    obtain ⟨gs1, outs1, hm1, hr1, houts1, hev1⟩ := hbuild_cubes posList (by
      intro x hx; rw [Finset.mem_toList, Finset.mem_filter] at hx; exact hx)
    obtain ⟨gs2, out2, hm2, hr2, hle2, hout2, hev2⟩ :=
      build_chain .or (by simp) L.length gs1 hm1 hr1 outs1 houts1 idxF (by omega)
    let C : Circuit := ⟨gs2, idxF⟩
    have hC_lhs : ∃ C : Circuit, Monotone2 C ∧ ReadsBack L.length C ∧ C.output < L.length + C.size ∧
        C.size ≤ gs2.length ∧ ∀ f ∈ need, ∃ j < L.length + C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x := by
      refine ⟨C, hm2, hr2, by simp [C, Circuit.size]; omega, le_refl _, ?_⟩
      intro f hf
      simp only [need, Finset.mem_image, Finset.mem_univ, true_and] at hf
      obtain ⟨i, rfl⟩ := hf
      by_cases hi : i = i0
      · subst i
        refine ⟨out2, hout2, fun y hyA => ?_⟩
        have hleny : (L.map (fun g => g y)).length = L.length := List.length_map ..
        obtain ⟨_, hout_eq⟩ := hev2 (L.map (fun g => g y)) hleny
        change (gs2.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
          (L.map (fun g => g y))).getD out2 false = neg i0 y
        rw [hout_eq]
        set w1 := gs1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (L.map (fun g => g y))
        have hbaseF : w1.getD idxF false = false := by
          rw [foldl_wires_getD_prefix gs1 _ idxF (by rw [hleny]; exact hidxF), hF y]
        have hfold_map : outs1.foldl (fun acc idx => GateOp.or.eval [acc, w1.getD idx false]) (w1.getD idxF false) =
            (outs1.map (fun idx => w1.getD idx false)).foldl (fun acc b => GateOp.or.eval [acc, b]) false := by
          rw [hbaseF, List.foldl_map]
        rw [hfold_map]
        apply Bool.eq_iff_iff.mpr
        rw [foldl_or_true_iff]
        simp only [Bool.false_eq_true, false_or, List.mem_map, exists_exists_and_eq_and]
        rw [hev1 y hyA]
        constructor
        · rintro ⟨x, hx, hiff⟩
          rw [Finset.mem_toList, Finset.mem_filter] at hx
          simp only [neg, bit, Bool.not_eq_true', decide_eq_false_iff_not]
          intro hi0y
          have hy_eq : y = insert i0 x := by
            ext j
            by_cases hj : j = i0
            · rw [hj]; exact ⟨fun _ => Finset.mem_insert_self .., fun _ => hi0y⟩
            · constructor
              · intro hjy; exact Finset.mem_insert_of_mem ((hiff j hj).mp hjy)
              · intro hjins
                rcases Finset.mem_insert.mp hjins with rfl | hjx
                · exact absurd rfl hj
                · exact (hiff j hj).mpr hjx
          exact hno x hx.1 hx.2 (hy_eq ▸ hyA)
        · intro hneg
          simp only [neg, bit, Bool.not_eq_true', decide_eq_false_iff_not] at hneg
          refine ⟨y, ?_, fun _ _ => Iff.rfl⟩
          rw [Finset.mem_toList, Finset.mem_filter]
          exact ⟨hyA, hneg⟩
      · have hiS : i ∈ S := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
        obtain ⟨idx, hidx, hev⟩ := hget_idx (neg i) (hneg_mem S i hiS)
        refine ⟨idx, by simp [C]; omega, fun y _ => ?_⟩
        change (gs2.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
          (L.map (fun g => g y))).getD idx false = neg i y
        rw [foldl_wires_getD_prefix gs2 _ idx (by rw [List.length_map]; exact hidx), hev y]
    have hbad := (hkeeps S gs2.length).mp hC_lhs
    exact (Finset.mem_erase.mp (hbad.1 i0)).1 rfl
  · intro hpairs S p
    let L := (raw ∪ S.image neg).toList
    constructor
    · rintro ⟨C, hm, hr, hout, hsz, hcomp⟩
      have hall : ∀ i : Fin n, i ∈ S := by
        intro i0
        by_contra hi0S
        obtain ⟨u, huA, hi0u, hi0ins⟩ := hpairs i0
        obtain ⟨j, hj, hjeq⟩ := hcomp (neg i0) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hle_inp : ∀ k < L.length,
            (L.map (fun g => g u)).getD k false ≤ (L.map (fun g => g (insert i0 u))).getD k false := by
          intro k hk
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
            Option.map_some, Option.getD_some]
          have hmem : L[k] ∈ raw ∪ S.image neg := Finset.mem_toList.mp (List.getElem_mem hk)
          rcases Finset.mem_union.mp hmem with hraw | hS
          · rcases Finset.mem_union.mp hraw with hconst | hbit
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hconst
              rcases hconst with h | h <;> rw [h] <;> simp
            · obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hbit
              rw [← hj']; simp only [bit]
              by_cases hju : j' ∈ u
              · simp [hju, Finset.mem_insert_of_mem hju]
              · simp only [hju, decide_false]; exact Bool.false_le _
          · obtain ⟨j', hj'S, hj'⟩ := Finset.mem_image.mp hS
            have hne : j' ≠ i0 := fun heq => hi0S (heq ▸ hj'S)
            rw [← hj']
            have hiff : j' ∈ insert i0 u ↔ j' ∈ u := by simp [hne]
            simp only [neg, bit, hiff]
            exact le_refl _
        have hwire := monotone2_wires_le C L.length hm hr _ _ (List.length_map ..) (List.length_map ..) hle_inp j hj
        rw [hjeq u huA, hjeq (insert i0 u) hi0ins] at hwire
        have hmem_self : i0 ∈ insert i0 u := Finset.mem_insert_self i0 u
        simp only [neg, bit, hi0u, decide_false, Bool.not_false, decide_eq_true hmem_self, Bool.not_true] at hwire
        have hbad : ¬ (true ≤ false) := by decide
        exact hbad hwire
      have hScard : S.card = n := by
        have hSu : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [hSu, Finset.card_univ, Fintype.card_fin]
      exact ⟨hall, by omega⟩
    · rintro ⟨hall, _⟩
      have hLpos : 0 < L.length := List.length_pos_of_mem (hfalse_mem S)
      refine ⟨⟨[], 0⟩, by simp [Monotone2], fun j hj _ _ => by simp at hj,
        Nat.lt_of_lt_of_le hLpos (Nat.le_add_right _ _),
        by simp [Circuit.size], ?_⟩
      intro f hf
      simp only [need, Finset.mem_image, Finset.mem_univ, true_and] at hf
      obtain ⟨i, rfl⟩ := hf
      have hmem : neg i ∈ L := hneg_mem S i (hall i)
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
      refine ⟨idx, Nat.lt_of_lt_of_le hidx (Nat.le_add_right _ _), fun x _ => ?_⟩
      change (L.map (fun g => g x)).getD idx false = neg i x
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hidx, Option.map_some, Option.getD_some, hget]

private theorem valid_iff_min_margin (n : Nat) (D : Nat) (w : Finset (Fin n) → Nat) :
    (∀ lost : Finset (Fin n) → Nat, (∑ x, lost x) < D →
      ∀ i : Fin n, ∃ u ∈ Finset.univ.filter (fun x => lost x < w x),
        i ∉ u ∧ insert i u ∈ Finset.univ.filter (fun x => lost x < w x)) ↔
    ∀ i : Fin n, D ≤ (Finset.univ.filter (fun u : Finset (Fin n) => i ∉ u)).sum
      (fun u => min (w u) (w (insert i u))) := by
  classical
  constructor
  · intro hval i
    by_contra hlt
    push_neg at hlt
    let L := Finset.univ.filter (fun u : Finset (Fin n) => i ∉ u)
    let lost : Finset (Fin n) → Nat := fun x =>
      if h : i ∉ x then
        if w x ≤ w (insert i x) then w x else 0
      else
        if w (x.erase i) ≤ w x then 0 else w x
    have hsplit : (∑ x : Finset (Fin n), lost x) =
        L.sum (fun u => lost u + lost (insert i u)) := by
      have hpart : (Finset.univ : Finset (Finset (Fin n))) =
          L ∪ L.image (insert i) := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, L, Finset.mem_filter,
          true_and, true_iff]
        by_cases hi : i ∈ x
        · exact Or.inr ⟨x.erase i, Finset.notMem_erase i x, Finset.insert_erase hi⟩
        · exact Or.inl hi
      have hdisj : Disjoint L (L.image (insert i)) := by
        rw [Finset.disjoint_left]
        intro x hxL hxI
        rw [Finset.mem_filter] at hxL
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hxI
        exact hxL.2 (Finset.mem_insert_self i u)
      have hinj : Set.InjOn (insert i) (L : Set (Finset (Fin n))) := by
        intro u hu v hv heq
        rw [Finset.mem_coe, Finset.mem_filter] at hu hv
        have := congrArg (fun s => s.erase i) heq
        rwa [Finset.erase_insert hu.2, Finset.erase_insert hv.2] at this
      rw [hpart, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
    have hpair : ∀ u ∈ L, lost u + lost (insert i u) = min (w u) (w (insert i u)) := by
      intro u hu
      have hiu : i ∉ u := (Finset.mem_filter.mp hu).2
      have hiins : ¬ (i ∉ insert i u) := not_not.mpr (Finset.mem_insert_self i u)
      simp only [lost, hiu, hiins, ↓reduceDIte, Finset.erase_insert hiu]
      by_cases hle : w u ≤ w (insert i u)
      · simp [hle, min_eq_left hle]
      · simp [hle, min_eq_right (le_of_not_ge hle)]
    have hsum : (∑ x : Finset (Fin n), lost x) = L.sum (fun u => min (w u) (w (insert i u))) := by
      rw [hsplit]
      exact Finset.sum_congr rfl hpair
    obtain ⟨u, hu, hiu, hins⟩ := hval lost (hsum ▸ hlt) i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hins
    have hiins : ¬ (i ∉ insert i u) := not_not.mpr (Finset.mem_insert_self i u)
    simp only [lost, hiu, hiins, ↓reduceDIte, Finset.erase_insert hiu] at hu hins
    split_ifs at hu hins <;> omega
  · intro hmin lost hsum i
    by_contra hno
    push_neg at hno
    let L := Finset.univ.filter (fun u : Finset (Fin n) => i ∉ u)
    have hge : ∀ u ∈ L, min (w u) (w (insert i u)) ≤ lost u + lost (insert i u) := by
      intro u hu
      have hiu : i ∉ u := (Finset.mem_filter.mp hu).2
      by_cases h1 : lost u < w u
      · have h2 := hno u (by simp [h1]) hiu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h2
        exact (min_le_right _ _).trans (Nat.le_add_left _ _) |>.trans (Nat.add_le_add_left h2 _)
      · have h1' : w u ≤ lost u := Nat.le_of_not_lt h1
        exact (min_le_left _ _).trans (h1'.trans (Nat.le_add_right _ _))
    have hsplit : L.sum (fun u => lost u + lost (insert i u)) = ∑ x : Finset (Fin n), lost x := by
      have hpart : (Finset.univ : Finset (Finset (Fin n))) = L ∪ L.image (insert i) := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, L, Finset.mem_filter,
          true_and, true_iff]
        by_cases hi : i ∈ x
        · exact Or.inr ⟨x.erase i, Finset.notMem_erase i x, Finset.insert_erase hi⟩
        · exact Or.inl hi
      have hdisj : Disjoint L (L.image (insert i)) := by
        rw [Finset.disjoint_left]
        intro x hxL hxI
        rw [Finset.mem_filter] at hxL
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hxI
        exact hxL.2 (Finset.mem_insert_self i u)
      have hinj : Set.InjOn (insert i) (L : Set (Finset (Fin n))) := by
        intro u hu v hv heq
        rw [Finset.mem_coe, Finset.mem_filter] at hu hv
        have := congrArg (fun s => s.erase i) heq
        rwa [Finset.erase_insert hu.2, Finset.erase_insert hv.2] at this
      rw [hpart, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
    have hle := Finset.sum_le_sum hge
    rw [hsplit] at hle
    have hmi : D ≤ L.sum (fun u => min (w u) (w (insert i u))) := hmin i
    omega

private lemma min_pair_dom (T a1 a2 : Nat) (h1 : a1 ≤ T) (h2 : a2 ≤ T) :
    min a1 (T - a1) + min a2 (T - a2) ≤ min a1 a2 + min (T - a1) (T - a2) := by
  omega

private theorem margin_b_le_margin_i (n T : Nat) (b i : Fin n)
    (w : Finset (Fin n) → Nat)
    (hsum : ∀ u : Finset (Fin n), b ∉ u → w u + w (insert b u) = T) :
    (Finset.univ.filter (fun u : Finset (Fin n) => b ∉ u)).sum (fun u => min (w u) (w (insert b u))) ≤
    (Finset.univ.filter (fun u : Finset (Fin n) => i ∉ u)).sum (fun u => min (w u) (w (insert i u))) := by
  classical
  by_cases hbi : i = b
  · subst hbi; exact le_refl _
  let Q := Finset.univ.filter (fun u : Finset (Fin n) => b ∉ u ∧ i ∉ u)
  have hLb : Finset.univ.filter (fun u : Finset (Fin n) => b ∉ u) = Q ∪ Q.image (insert i) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image, Q]
    constructor
    · intro hbx
      by_cases hix : i ∈ x
      · refine Or.inr ⟨x.erase i, ⟨fun hb => hbx (Finset.mem_of_mem_erase hb), Finset.notMem_erase i x⟩,
          Finset.insert_erase hix⟩
      · exact Or.inl ⟨hbx, hix⟩
    · rintro (⟨hbx, _⟩ | ⟨u, ⟨hbu, _⟩, rfl⟩)
      · exact hbx
      · simp [Finset.mem_insert, Ne.symm hbi, hbu]
  have hLi : Finset.univ.filter (fun u : Finset (Fin n) => i ∉ u) = Q ∪ Q.image (insert b) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image, Q]
    constructor
    · intro hix
      by_cases hbx : b ∈ x
      · refine Or.inr ⟨x.erase b, ⟨Finset.notMem_erase b x, fun hi => hix (Finset.mem_of_mem_erase hi)⟩,
          Finset.insert_erase hbx⟩
      · exact Or.inl ⟨hbx, hix⟩
    · rintro (⟨_, hix⟩ | ⟨u, ⟨_, hiu⟩, rfl⟩)
      · exact hix
      · simp [Finset.mem_insert, hbi, hiu]
  have hdisj_i : Disjoint Q (Q.image (insert i)) := by
    rw [Finset.disjoint_left]
    intro x hxQ hxI
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hxI
    exact (Finset.mem_filter.mp hxQ).2.2 (Finset.mem_insert_self i u)
  have hdisj_b : Disjoint Q (Q.image (insert b)) := by
    rw [Finset.disjoint_left]
    intro x hxQ hxI
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hxI
    exact (Finset.mem_filter.mp hxQ).2.1 (Finset.mem_insert_self b u)
  have hinj_i : Set.InjOn (insert i) (Q : Set (Finset (Fin n))) := by
    intro u hu v hv heq
    have hu' := (Finset.mem_filter.mp hu).2.2
    have hv' := (Finset.mem_filter.mp hv).2.2
    have := congrArg (fun s => s.erase i) heq
    rwa [Finset.erase_insert hu', Finset.erase_insert hv'] at this
  have hinj_b : Set.InjOn (insert b) (Q : Set (Finset (Fin n))) := by
    intro u hu v hv heq
    have hu' := (Finset.mem_filter.mp hu).2.1
    have hv' := (Finset.mem_filter.mp hv).2.1
    have := congrArg (fun s => s.erase b) heq
    rwa [Finset.erase_insert hu', Finset.erase_insert hv'] at this
  rw [hLb, hLi, Finset.sum_union hdisj_i, Finset.sum_union hdisj_b,
      Finset.sum_image hinj_i, Finset.sum_image hinj_b,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u hu
  have ⟨hbu, hiu⟩ := (Finset.mem_filter.mp hu).2
  have hbiu : b ∉ insert i u := by simp [Finset.mem_insert, Ne.symm hbi, hbu]
  have h1 := hsum u hbu
  have h2 := hsum (insert i u) hbiu
  have hcomm : insert b (insert i u) = insert i (insert b u) := Finset.insert_comm b i u
  rw [hcomm] at h2 ⊢
  have hdom := min_pair_dom T (w u) (w (insert i u)) (by omega) (by omega)
  have hw1 : T - w u = w (insert b u) := by omega
  have hw2 : T - w (insert i u) = w (insert i (insert b u)) := by omega
  rw [hw1, hw2] at hdom
  exact hdom

end CircuitCollapse

section ScorePolynomial

private def psi (k t m : Nat) : Int :=
  min ((k : Int) - m) ((k : Int) + 1 - t + m)

private lemma psi_nat (k t m : Nat) (h1 : m ≤ k) (h2 : t ≤ k + 1) :
    ((min (k - m) (k + 1 - t + m) : Nat) : Int) = psi k t m := by
  unfold psi
  omega

private def alpha (k t d : Nat) : Int :=
  ∑ j ∈ Finset.range (d + 1), (-1 : Int) ^ (d - j) * (Nat.choose d j : Int) * psi k t j

private lemma alternating_choose_sum_zero {m : Nat} (hm : 0 < m) :
    ∑ i ∈ Finset.range (m + 1), (-1 : Int) ^ i * (Nat.choose m i : Int) = 0 := by
  have h := Int.alternating_sum_range_choose_of_ne (Nat.ne_of_gt hm)
  simpa [mul_comm] using h

private lemma newton_interp (k t m : Nat) (hm : m ≤ t) :
    psi k t m = ∑ d ∈ Finset.range (t + 1), alpha k t d * (Nat.choose m d : Int) := by
  unfold alpha
  have h1 : ∀ d ∈ Finset.range (t + 1),
      (∑ j ∈ Finset.range (d + 1), (-1 : Int) ^ (d - j) * (Nat.choose d j : Int) * psi k t j) * (Nat.choose m d : Int) =
      ∑ j ∈ Finset.range (t + 1),
        if j ≤ d then (-1 : Int) ^ (d - j) * (Nat.choose d j : Int) * (Nat.choose m d : Int) * psi k t j else 0 := by
    intro d hd
    rw [Finset.mem_range] at hd
    rw [Finset.sum_mul]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (t + 1)).filter (· ≤ d) = Finset.range (d + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
    apply Finset.sum_congr rfl
    intro j _; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range (t + 1),
      (∑ d ∈ Finset.range (t + 1),
        if j ≤ d then (-1 : Int) ^ (d - j) * (Nat.choose d j : Int) * (Nat.choose m d : Int) * psi k t j else 0) =
      if j = m then psi k t m else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hjm : j ≤ m
    · have hsum_eq :
          (∑ d ∈ Finset.range (t + 1),
            if j ≤ d then (-1 : Int) ^ (d - j) * (Nat.choose d j : Int) * (Nat.choose m d : Int) * psi k t j else 0) =
          (Nat.choose m j : Int) * psi k t j *
            ∑ i ∈ Finset.range (m - j + 1), (-1 : Int) ^ i * (Nat.choose (m - j) i : Int) := by
        rw [Finset.mul_sum]
        rw [← Finset.sum_filter]
        have hsub : (Finset.range (t + 1)).filter (fun d => j ≤ d) =
            (Finset.range (t + 1)).filter (fun d => j ≤ d ∧ d ≤ m) ∪
            (Finset.range (t + 1)).filter (fun d => m < d) := by
          ext d; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]; omega
        have hdisj : Disjoint ((Finset.range (t + 1)).filter (fun d => j ≤ d ∧ d ≤ m))
            ((Finset.range (t + 1)).filter (fun d => m < d)) := by
          rw [Finset.disjoint_left]; intro d h1 h2
          simp only [Finset.mem_filter] at h1 h2; omega
        rw [hsub, Finset.sum_union hdisj]
        have hhi : ∑ d ∈ (Finset.range (t + 1)).filter (fun d => m < d),
            (-1 : Int) ^ (d - j) * (Nat.choose d j : Int) * (Nat.choose m d : Int) * psi k t j = 0 := by
          apply Finset.sum_eq_zero
          intro d hd
          have hdm : m < d := (Finset.mem_filter.mp hd).2
          rw [Nat.choose_eq_zero_of_lt hdm]; simp
        rw [hhi, add_zero]
        apply Finset.sum_bij (fun d _ => d - j)
        · intro d hd; simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢; omega
        · intro d1 hd1 d2 hd2 heq; simp only [Finset.mem_filter] at hd1 hd2; omega
        · intro i hi
          rw [Finset.mem_range] at hi
          refine ⟨j + i, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_range]; omega
        · intro d hd
          simp only [Finset.mem_filter] at hd
          have hcm : Nat.choose m d * Nat.choose d j = Nat.choose m j * Nat.choose (m - j) (d - j) := by
            exact Nat.choose_mul (n := m) (k := d) (s := j) (by omega)
          have hcm' : (Nat.choose m d : Int) * (Nat.choose d j : Int) =
              (Nat.choose m j : Int) * (Nat.choose (m - j) (d - j) : Int) := by exact_mod_cast hcm
          calc (-1 : Int) ^ (d - j) * (Nat.choose d j : Int) * (Nat.choose m d : Int) * psi k t j
              = (-1 : Int) ^ (d - j) * ((Nat.choose m d : Int) * (Nat.choose d j : Int)) * psi k t j := by ring
            _ = (-1 : Int) ^ (d - j) * ((Nat.choose m j : Int) * (Nat.choose (m - j) (d - j) : Int)) * psi k t j := by rw [hcm']
            _ = (Nat.choose m j : Int) * psi k t j * ((-1 : Int) ^ (d - j) * (Nat.choose (m - j) (d - j) : Int)) := by ring
      rw [hsum_eq]
      by_cases heq : j = m
      · subst heq; simp
      · have hpos : 0 < m - j := by omega
        rw [alternating_choose_sum_zero hpos]; simp [heq]
    · have hne : j ≠ m := by omega
      simp only [hne, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro d _
      split_ifs with hjd
      · have hmd : m < d := by omega
        rw [Nat.choose_eq_zero_of_lt hmd]; simp
      · rfl
  rw [Finset.sum_congr rfl hinner]
  simp [Finset.mem_range, Nat.lt_succ_of_le hm]

private lemma alt_sum_choose_partial (t q : Nat) (ht : 1 ≤ t) (hq : 1 ≤ q) :
    ∑ j ∈ Finset.range q, (-1 : Int) ^ j * (Nat.choose t j : Int) =
      (-1 : Int) ^ (q - 1) * (Nat.choose (t - 1) (q - 1) : Int) := by
  induction q with
  | zero => omega
  | succ q ih =>
    cases q with
    | zero => simp
    | succ q' =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hpas : Nat.choose t (q' + 1) = Nat.choose (t - 1) q' + Nat.choose (t - 1) (q' + 1) := by
        cases t with
        | zero => omega
        | succ t' => simp [Nat.choose_succ_succ, add_comm]
      have hpas' : (Nat.choose t (q' + 1) : Int) =
          (Nat.choose (t - 1) q' : Int) + (Nat.choose (t - 1) (q' + 1) : Int) := by exact_mod_cast hpas
      simp only [Nat.add_sub_cancel, hpas']
      rw [pow_succ]
      ring

private lemma alt_sum_j_choose_partial (t q : Nat) (ht : 2 ≤ t) (hq : 2 ≤ q) :
    ∑ j ∈ Finset.range q, (-1 : Int) ^ j * (j : Int) * (Nat.choose t j : Int) =
      (-1 : Int) ^ (q - 1) * (t : Int) * (Nat.choose (t - 2) (q - 2) : Int) := by
  cases q with
  | zero => omega
  | succ q' =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    have hterm : ∀ j ∈ Finset.range q',
        (-1 : Int) ^ (j + 1) * ((j + 1 : Nat) : Int) * (Nat.choose t (j + 1) : Int) =
        -(t : Int) * ((-1 : Int) ^ j * (Nat.choose (t - 1) j : Int)) := by
      intro j _
      have hmul : (j + 1) * Nat.choose t (j + 1) = t * Nat.choose (t - 1) j := by
        cases t with
        | zero => omega
        | succ t' =>
          have := Nat.add_one_mul_choose_eq t' j
          simpa [Nat.mul_comm] using this.symm
      have hmul' : ((j + 1 : Nat) : Int) * (Nat.choose t (j + 1) : Int) =
          (t : Int) * (Nat.choose (t - 1) j : Int) := by exact_mod_cast hmul
      calc (-1 : Int) ^ (j + 1) * ((j + 1 : Nat) : Int) * (Nat.choose t (j + 1) : Int)
          = (-1 : Int) ^ (j + 1) * (((j + 1 : Nat) : Int) * (Nat.choose t (j + 1) : Int)) := by ring
        _ = (-1 : Int) ^ (j + 1) * ((t : Int) * (Nat.choose (t - 1) j : Int)) := by rw [hmul']
        _ = -(t : Int) * ((-1 : Int) ^ j * (Nat.choose (t - 1) j : Int)) := by rw [pow_succ]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, alt_sum_choose_partial (t - 1) q' (by omega) (by omega)]
    have hsub : t - 1 - 1 = t - 2 := by omega
    have hsubq : q' + 1 - 2 = q' - 1 := by omega
    have hpow : (-1 : Int) ^ (q' + 1 - 1) = -((-1 : Int) ^ (q' - 1)) := by
      have : q' + 1 - 1 = (q' - 1) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [hsub, hsubq, hpow]
    ring

private lemma alpha_top_ne_zero (k t : Nat) (ht : 1 ≤ t) : alpha k t t ≠ 0 := by
  by_cases ht1 : t = 1
  · subst ht1
    unfold alpha psi
    simp [Finset.sum_range_succ]
    omega
  · have ht2 : 2 ≤ t := by omega
    unfold alpha

    have hpsi : ∀ j : Nat, psi k t j = ((k : Int) - j) - max 0 ((t : Int) - 1 - 2 * j) := by
      intro j; unfold psi; omega
    have hlin0 : ∑ j ∈ Finset.range (t + 1), (-1 : Int) ^ (t - j) * (Nat.choose t j : Int) * ((k : Int) - j) = 0 := by
      have hpart : ∀ j ∈ Finset.range (t + 1),
          (-1 : Int) ^ (t - j) * (Nat.choose t j : Int) * ((k : Int) - j) =
          (-1 : Int) ^ t * ((k : Int) * ((-1 : Int) ^ j * (Nat.choose t j : Int)) -
            ((-1 : Int) ^ j * (j : Int) * (Nat.choose t j : Int))) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hpow : (-1 : Int) ^ (t - j) = (-1 : Int) ^ t * (-1 : Int) ^ j := by
          have : (-1 : Int) ^ t = (-1 : Int) ^ (t - j) * (-1 : Int) ^ j := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          have hsq : (-1 : Int) ^ j * (-1 : Int) ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
          calc (-1 : Int) ^ (t - j) = (-1 : Int) ^ (t - j) * 1 := (mul_one _).symm
            _ = (-1 : Int) ^ (t - j) * ((-1 : Int) ^ j * (-1 : Int) ^ j) := by rw [hsq]
            _ = ((-1 : Int) ^ (t - j) * (-1 : Int) ^ j) * (-1 : Int) ^ j := by ring
            _ = (-1 : Int) ^ t * (-1 : Int) ^ j := by rw [← this]
        rw [hpow]; ring
      rw [Finset.sum_congr rfl hpart, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [alternating_choose_sum_zero (by omega)]
      rw [alt_sum_j_choose_partial t (t + 1) ht2 (by omega)]
      have hzero : Nat.choose (t - 2) (t + 1 - 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hzero]; simp
    have hsplit : (∑ j ∈ Finset.range (t + 1), (-1 : Int) ^ (t - j) * (Nat.choose t j : Int) * psi k t j) =
        -(∑ j ∈ Finset.range (t + 1), (-1 : Int) ^ (t - j) * (Nat.choose t j : Int) * max 0 ((t : Int) - 1 - 2 * j)) := by
      have heq : ∀ j ∈ Finset.range (t + 1),
          (-1 : Int) ^ (t - j) * (Nat.choose t j : Int) * psi k t j =
          (-1 : Int) ^ (t - j) * (Nat.choose t j : Int) * ((k : Int) - j) -
          (-1 : Int) ^ (t - j) * (Nat.choose t j : Int) * max 0 ((t : Int) - 1 - 2 * j) := by
        intro j _; rw [hpsi j]; ring
      rw [Finset.sum_congr rfl heq, Finset.sum_sub_distrib, hlin0, zero_sub]
    rw [hsplit]
    intro hneg
    have hzero : ∑ j ∈ Finset.range (t + 1), (-1 : Int) ^ (t - j) * (Nat.choose t j : Int) * max 0 ((t : Int) - 1 - 2 * j) = 0 := by
      linarith
    let q := (t + 1) / 2
    have hq_le : q ≤ t + 1 := by omega
    have htrunc : ∑ j ∈ Finset.range (t + 1), (-1 : Int) ^ (t - j) * (Nat.choose t j : Int) * max 0 ((t : Int) - 1 - 2 * j) =
        (-1 : Int) ^ t * ∑ j ∈ Finset.range q, (-1 : Int) ^ j * (Nat.choose t j : Int) * ((t : Int) - 1 - 2 * j) := by
      rw [Finset.mul_sum]
      have hcut : Finset.range (t + 1) = Finset.range q ∪ (Finset.range (t + 1)).filter (fun j => q ≤ j) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_filter]; omega
      have hdisj : Disjoint (Finset.range q) ((Finset.range (t + 1)).filter (fun j => q ≤ j)) := by
        rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_range, Finset.mem_filter] at h1 h2; omega
      rw [hcut, Finset.sum_union hdisj]
      have htail : ∑ j ∈ (Finset.range (t + 1)).filter (fun j => q ≤ j),
          (-1 : Int) ^ (t - j) * (Nat.choose t j : Int) * max 0 ((t : Int) - 1 - 2 * j) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hjq : q ≤ j := (Finset.mem_filter.mp hj).2
        have hmax : max (0 : Int) ((t : Int) - 1 - 2 * j) = 0 := by omega
        rw [hmax, mul_zero]
      rw [htail, add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      have hmax : max (0 : Int) ((t : Int) - 1 - 2 * j) = (t : Int) - 1 - 2 * j := by omega
      have hpow : (-1 : Int) ^ (t - j) = (-1 : Int) ^ t * (-1 : Int) ^ j := by
        have : (-1 : Int) ^ t = (-1 : Int) ^ (t - j) * (-1 : Int) ^ j := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        have hsq : (-1 : Int) ^ j * (-1 : Int) ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : Int) ^ (t - j) = (-1 : Int) ^ (t - j) * 1 := (mul_one _).symm
          _ = (-1 : Int) ^ (t - j) * ((-1 : Int) ^ j * (-1 : Int) ^ j) := by rw [hsq]
          _ = ((-1 : Int) ^ (t - j) * (-1 : Int) ^ j) * (-1 : Int) ^ j := by ring
          _ = (-1 : Int) ^ t * (-1 : Int) ^ j := by rw [← this]
      rw [hmax, hpow]; ring
    rw [htrunc] at hzero
    have hS0 : ∑ j ∈ Finset.range q, (-1 : Int) ^ j * (Nat.choose t j : Int) * ((t : Int) - 1 - 2 * j) = 0 := by
      have hpm : (-1 : Int) ^ t = 1 ∨ (-1 : Int) ^ t = -1 := neg_one_pow_eq_or Int t
      rcases hpm with h | h <;> rw [h] at hzero <;> linarith
    by_cases ht2eq : t = 2
    · subst ht2eq
      simp [q, Finset.sum_range_succ] at hS0
    · have hq2 : 2 ≤ q := by omega
      have hexp : ∑ j ∈ Finset.range q, (-1 : Int) ^ j * (Nat.choose t j : Int) * ((t : Int) - 1 - 2 * j) =
          ((t : Int) - 1) * (∑ j ∈ Finset.range q, (-1 : Int) ^ j * (Nat.choose t j : Int)) -
          2 * (∑ j ∈ Finset.range q, (-1 : Int) ^ j * (j : Int) * (Nat.choose t j : Int)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hexp, alt_sum_choose_partial t q (by omega) (by omega),
          alt_sum_j_choose_partial t q ht2 hq2] at hS0
      have hinner0 : ((t : Int) - 1) * (Nat.choose (t - 1) (q - 1) : Int) -
          2 * (t : Int) * (Nat.choose (t - 2) (q - 2) : Int) = 0 := by
        have hfac : ((t : Int) - 1) * ((-1 : Int) ^ (q - 1) * (Nat.choose (t - 1) (q - 1) : Int)) -
            2 * ((-1 : Int) ^ (q - 1) * (t : Int) * (Nat.choose (t - 2) (q - 2) : Int)) =
            (-1 : Int) ^ (q - 1) * (((t : Int) - 1) * (Nat.choose (t - 1) (q - 1) : Int) -
              2 * (t : Int) * (Nat.choose (t - 2) (q - 2) : Int)) := by ring
        rw [hfac] at hS0
        have hpm : (-1 : Int) ^ (q - 1) = 1 ∨ (-1 : Int) ^ (q - 1) = -1 := neg_one_pow_eq_or Int (q - 1)
        rcases hpm with h | h <;> rw [h] at hS0 <;> linarith
      rcases Nat.even_or_odd t with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hqm : q = m := by omega
        have hm2 : 2 ≤ m := by omega
        have h1 : (t - 1) * Nat.choose (t - 2) (q - 1) = q * Nat.choose (t - 1) (q - 1) := by
          have := Nat.add_one_mul_choose_eq (t - 2) (q - 1)
          have hts : t - 2 + 1 = t - 1 := by omega
          have hqs : q - 1 + 1 = q := by omega
          rw [hts, hqs] at this
          have hsymq : Nat.choose (t - 1) q = Nat.choose (t - 1) (q - 1) := by
            have h := Nat.choose_symm (n := t - 1) (k := q) (by omega)
            have hsub : t - 1 - q = q - 1 := by omega
            rw [hsub] at h
            exact h.symm
          rw [hsymq] at this
          simpa [Nat.mul_comm] using this
        have h2 : (q - 1) * Nat.choose (t - 2) (q - 1) = q * Nat.choose (t - 2) (q - 2) := by
          have hsym : Nat.choose (t - 2) (q - 1) * (q - 1) = Nat.choose (t - 2) (q - 2) * (t - 2 - (q - 2)) := by
            have := Nat.choose_succ_right_eq (t - 2) (q - 2)
            have hqeq : q - 2 + 1 = q - 1 := by omega
            rw [hqeq] at this
            exact this
          have hsub : t - 2 - (q - 2) = q := by omega
          rw [hsub] at hsym
          linarith
        have h1' : ((t : Int) - 1) * (Nat.choose (t - 2) (q - 1) : Int) =
            (q : Int) * (Nat.choose (t - 1) (q - 1) : Int) := by
          have ht1c : ((t - 1 : Nat) : Int) = (t : Int) - 1 := by omega
          have hcast : ((t - 1 : Nat) : Int) * (Nat.choose (t - 2) (q - 1) : Int) =
              (q : Int) * (Nat.choose (t - 1) (q - 1) : Int) := by exact_mod_cast h1
          rw [ht1c] at hcast; exact hcast
        have h2' : ((q : Int) - 1) * (Nat.choose (t - 2) (q - 1) : Int) =
            (q : Int) * (Nat.choose (t - 2) (q - 2) : Int) := by
          have hcast : ((q - 1 : Nat) : Int) * (Nat.choose (t - 2) (q - 1) : Int) =
              (q : Int) * (Nat.choose (t - 2) (q - 2) : Int) := by exact_mod_cast h2
          have hq1c : ((q - 1 : Nat) : Int) = (q : Int) - 1 := by omega
          rw [hq1c] at hcast; exact hcast
        have hpos : 0 < Nat.choose (t - 2) (q - 1) := Nat.choose_pos (by omega)
        have hmul0 : (q : Int) * (((t : Int) - 1) * (Nat.choose (t - 1) (q - 1) : Int) -
            2 * (t : Int) * (Nat.choose (t - 2) (q - 2) : Int)) = 0 := by rw [hinner0, mul_zero]
        have hcalc : (q : Int) * (((t : Int) - 1) * (Nat.choose (t - 1) (q - 1) : Int) -
            2 * (t : Int) * (Nat.choose (t - 2) (q - 2) : Int)) =
            (((t : Int) - 1) * ((t : Int) - 1) - 2 * (t : Int) * ((q : Int) - 1)) * (Nat.choose (t - 2) (q - 1) : Int) := by
          calc (q : Int) * (((t : Int) - 1) * (Nat.choose (t - 1) (q - 1) : Int) -
                2 * (t : Int) * (Nat.choose (t - 2) (q - 2) : Int))
              = ((t : Int) - 1) * ((q : Int) * (Nat.choose (t - 1) (q - 1) : Int)) -
                2 * (t : Int) * ((q : Int) * (Nat.choose (t - 2) (q - 2) : Int)) := by ring
            _ = ((t : Int) - 1) * (((t : Int) - 1) * (Nat.choose (t - 2) (q - 1) : Int)) -
                2 * (t : Int) * (((q : Int) - 1) * (Nat.choose (t - 2) (q - 1) : Int)) := by rw [← h1', ← h2']
            _ = (((t : Int) - 1) * ((t : Int) - 1) - 2 * (t : Int) * ((q : Int) - 1)) * (Nat.choose (t - 2) (q - 1) : Int) := by ring
        have hcoeff : ((t : Int) - 1) * ((t : Int) - 1) - 2 * (t : Int) * ((q : Int) - 1) = 1 := by
          have htq : (t : Int) = 2 * (q : Int) := by omega
          rw [htq]; ring
        rw [hcalc, hcoeff, one_mul] at hmul0
        omega
      · have hqm : q = m + 1 := by omega
        have hm1 : 1 ≤ m := by omega
        have hsym : Nat.choose (t - 1) (q - 1) = 2 * Nat.choose (t - 2) (q - 2) := by
          have ht1 : t - 1 = (t - 2) + 1 := by omega
          have hq1 : q - 1 = (q - 2) + 1 := by omega
          rw [ht1, hq1, Nat.choose_succ_succ]
          have hrev : Nat.choose (t - 2) (q - 2 + 1) = Nat.choose (t - 2) (q - 2) := by
            have := Nat.choose_symm (n := t - 2) (k := q - 2) (by omega)
            have hsub : t - 2 - (q - 2) = q - 2 + 1 := by omega
            rw [hsub] at this; exact this
          rw [hrev]; omega
        have hsym' : (Nat.choose (t - 1) (q - 1) : Int) = 2 * (Nat.choose (t - 2) (q - 2) : Int) := by
          exact_mod_cast hsym
        rw [hsym'] at hinner0
        have hpos : 0 < Nat.choose (t - 2) (q - 2) := Nat.choose_pos (by omega)
        have : (((t : Int) - 1) * 2 - 2 * (t : Int)) * (Nat.choose (t - 2) (q - 2) : Int) = 0 := by linarith
        have h2 : ((t : Int) - 1) * 2 - 2 * (t : Int) = -2 := by ring
        rw [h2] at this
        omega

private lemma sum_choose_eq_sum_powersetCard {α β : Type} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (F : α → Finset β) (H : Finset β) (d : Nat) :
    (∑ j ∈ A, (Nat.choose (F j ∩ H).card d : Int)) =
    ∑ S ∈ H.powersetCard d, ((A.filter (fun j => S ⊆ F j)).card : Int) := by
  have h1 : ∀ j ∈ A, (Nat.choose (F j ∩ H).card d : Int) =
      ∑ S ∈ H.powersetCard d, if S ⊆ F j then (1 : Int) else 0 := by
    intro j _
    rw [Finset.sum_boole]
    have hfilt : (H.powersetCard d).filter (fun S => S ⊆ F j) = (F j ∩ H).powersetCard d := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
      tauto
    rw [hfilt, Finset.card_powersetCard]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_boole]

end ScorePolynomial

section MobiusAndCube

private lemma mobius_finset {α : Type} [DecidableEq α] (H : Finset α) (a : Finset α → Int) :
    let N : Finset α → Int := fun S => ∑ X ∈ H.powerset.filter (fun X => S ⊆ X), a X
    ∀ X ∈ H.powerset,
      a X = ∑ S ∈ H.powerset.filter (fun S => X ⊆ S), (-1 : Int) ^ (S.card - X.card) * N S := by
  intro N X hX
  dsimp only [N]
  have h1 : ∀ S ∈ H.powerset.filter (fun S => X ⊆ S),
      (-1 : Int) ^ (S.card - X.card) * (∑ Y ∈ H.powerset.filter (fun Y => S ⊆ Y), a Y) =
      ∑ Y ∈ H.powerset.filter (fun Y => X ⊆ Y),
        if S ⊆ Y then (-1 : Int) ^ (S.card - X.card) * a Y else 0 := by
    intro S hS
    rw [Finset.mul_sum, ← Finset.sum_filter]
    congr 1
    ext Y
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    exact ⟨fun ⟨hY, hSY⟩ => ⟨⟨hY, hS.2.trans hSY⟩, hSY⟩, fun ⟨⟨hY, _⟩, hSY⟩ => ⟨hY, hSY⟩⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hinner : ∀ Y ∈ H.powerset.filter (fun Y => X ⊆ Y),
      (∑ S ∈ H.powerset.filter (fun S => X ⊆ S), if S ⊆ Y then (-1 : Int) ^ (S.card - X.card) * a Y else 0) =
      if Y = X then a X else 0 := by
    intro Y hY
    rw [← Finset.sum_filter]
    have hYsub : X ⊆ Y := (Finset.mem_filter.mp hY).2
    have hYH : Y ⊆ H := Finset.mem_powerset.mp (Finset.mem_filter.mp hY).1
    have hbij : (∑ S ∈ (H.powerset.filter (fun S => X ⊆ S)).filter (fun S => S ⊆ Y),
        (-1 : Int) ^ (S.card - X.card) * a Y) =
        a Y * ∑ T ∈ (Y \ X).powerset, (-1 : Int) ^ T.card := by
      rw [Finset.mul_sum]
      apply Finset.sum_bij (fun S _ => S \ X)
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
        exact Finset.sdiff_subset_sdiff hS.2 (subset_refl _)
      · intro S1 hS1 S2 hS2 heq
        simp only [Finset.mem_filter] at hS1 hS2
        have := congrArg (fun Z => Z ∪ X) heq
        rwa [Finset.sdiff_union_of_subset hS1.1.2, Finset.sdiff_union_of_subset hS2.1.2] at this
      · intro T hT
        rw [Finset.mem_powerset] at hT
        refine ⟨T ∪ X, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powerset]
          have hTXY : T ∪ X ⊆ Y := Finset.union_subset (hT.trans Finset.sdiff_subset) hYsub
          exact ⟨⟨hTXY.trans hYH, Finset.subset_union_right⟩, hTXY⟩
        · have hdisj : Disjoint T X := Disjoint.mono_left hT Finset.sdiff_disjoint
          exact Finset.union_sdiff_cancel_right hdisj
      · intro S hS
        simp only [Finset.mem_filter] at hS
        rw [Finset.card_sdiff_of_subset hS.1.2, mul_comm]
    rw [hbij]
    by_cases hYX : Y = X
    · subst hYX; simp
    · simp only [hYX, ↓reduceIte]
      have hne : (Y \ X).Nonempty := Finset.sdiff_nonempty.mpr (fun h => hYX (Finset.Subset.antisymm h hYsub))
      have hpow0 : ∑ T ∈ (Y \ X).powerset, (-1 : Int) ^ T.card = 0 := by
        obtain ⟨x0, hx0⟩ := hne
        let D := Y \ X
        let P0 := D.powerset.filter (fun T => x0 ∉ T)
        have hpart : D.powerset = P0 ∪ P0.image (insert x0) := by
          ext T
          simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image, P0, Finset.mem_filter]
          constructor
          · intro hTD
            by_cases hxT : x0 ∈ T
            · exact Or.inr ⟨T.erase x0, ⟨(Finset.erase_subset ..).trans hTD, Finset.notMem_erase x0 T⟩,
                Finset.insert_erase hxT⟩
            · exact Or.inl ⟨hTD, hxT⟩
          · rintro (⟨hTD, _⟩ | ⟨T', ⟨hT'D, _⟩, rfl⟩)
            · exact hTD
            · exact Finset.insert_subset hx0 hT'D
        have hdisj : Disjoint P0 (P0.image (insert x0)) := by
          rw [Finset.disjoint_left]; intro T h1 h2
          obtain ⟨T', _, rfl⟩ := Finset.mem_image.mp h2
          exact (Finset.mem_filter.mp h1).2 (Finset.mem_insert_self ..)
        have hinj : Set.InjOn (insert x0) (P0 : Set (Finset α)) := by
          intro T1 h1 T2 h2 heq
          have := congrArg (fun Z => Z.erase x0) heq
          rwa [Finset.erase_insert (Finset.mem_filter.mp h1).2,
               Finset.erase_insert (Finset.mem_filter.mp h2).2] at this
        change ∑ T ∈ D.powerset, (-1 : Int) ^ T.card = 0
        rw [hpart, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro T hT
        rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp hT).2, pow_succ]
        ring
      rw [hpow0, mul_zero]
  rw [Finset.sum_congr rfl hinner]
  simp [hX]

private lemma card_parity_powerset {α : Type} [DecidableEq α] (H : Finset α) (hpos : 1 ≤ H.card) :
    (H.powerset.filter (fun X => Even (H.card - X.card))).card = 2 ^ (H.card - 1) ∧
    (H.powerset.filter (fun X => Odd (H.card - X.card))).card = 2 ^ (H.card - 1) := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  let H' := H.erase a
  have hH' : H'.card = H.card - 1 := Finset.card_erase_of_mem ha
  have hcard_bij : ∀ (wantEven : Bool),
      (H.powerset.filter (fun X => decide (Even (H.card - X.card)) = wantEven)).card = 2 ^ (H.card - 1) := by
    intro wantEven
    rw [← hH', ← Finset.card_powerset H']
    apply Finset.card_bij (fun X _ => X.erase a)
    · intro X hX
      simp only [Finset.mem_filter, Finset.mem_powerset] at hX ⊢
      exact Finset.erase_subset_erase a hX.1
    · intro X1 h1 X2 h2 heq
      simp only [Finset.mem_filter, Finset.mem_powerset] at h1 h2
      by_cases ha1 : a ∈ X1 <;> by_cases ha2 : a ∈ X2
      · rw [← Finset.insert_erase ha1, ← Finset.insert_erase ha2, heq]
      · exfalso
        have hc : X1.card = X2.card + 1 := by
          have := congrArg Finset.card heq
          rw [Finset.card_erase_of_mem ha1, Finset.erase_eq_of_notMem ha2] at this
          have h1pos : 1 ≤ X1.card := Finset.card_pos.mpr ⟨a, ha1⟩
          omega
        have hle1 : X1.card ≤ H.card := Finset.card_le_card h1.1
        have hle2 : X2.card ≤ H.card := Finset.card_le_card h2.1
        have hpar : Even (H.card - X1.card) ↔ ¬ Even (H.card - X2.card) := by
          rw [hc]; simp only [Nat.even_iff]; omega
        have he1 := h1.2
        have he2 := h2.2
        cases wantEven <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at he1 he2 <;> tauto
      · exfalso
        have hc : X2.card = X1.card + 1 := by
          have := congrArg Finset.card heq
          rw [Finset.erase_eq_of_notMem ha1, Finset.card_erase_of_mem ha2] at this
          have h2pos : 1 ≤ X2.card := Finset.card_pos.mpr ⟨a, ha2⟩
          omega
        have hle1 : X1.card ≤ H.card := Finset.card_le_card h1.1
        have hle2 : X2.card ≤ H.card := Finset.card_le_card h2.1
        have hpar : Even (H.card - X1.card) ↔ ¬ Even (H.card - X2.card) := by
          rw [hc]; simp only [Nat.even_iff]; omega
        have he1 := h1.2
        have he2 := h2.2
        cases wantEven <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at he1 he2 <;> tauto
      · rwa [Finset.erase_eq_of_notMem ha1, Finset.erase_eq_of_notMem ha2] at heq
    · intro Y hY
      rw [Finset.mem_powerset] at hY
      have haY : a ∉ Y := fun h => (Finset.notMem_erase a H) (hY h)
      have hYH : Y ⊆ H := hY.trans (Finset.erase_subset a H)
      have hYle : Y.card ≤ H.card - 1 := by rw [← hH']; exact Finset.card_le_card hY
      by_cases hpar : decide (Even (H.card - Y.card)) = wantEven
      · refine ⟨Y, ?_, Finset.erase_eq_of_notMem haY⟩
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨hYH, hpar⟩
      · refine ⟨insert a Y, ?_, Finset.erase_insert haY⟩
        simp only [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.insert_subset ha hYH, ?_⟩
        rw [Finset.card_insert_of_notMem haY]
        cases wantEven
        · simp only [decide_eq_false_iff_not, Nat.even_iff] at hpar ⊢; omega
        · simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.even_iff] at hpar ⊢; omega
  constructor
  · simpa using hcard_bij true
  · have hodd : H.powerset.filter (fun X => Odd (H.card - X.card)) =
        H.powerset.filter (fun X => decide (Even (H.card - X.card)) = false) := by
      ext X; simp only [Finset.mem_filter, decide_eq_false_iff_not, Nat.not_even_iff_odd]
    rw [hodd]
    exact hcard_bij false

end MobiusAndCube

section MainCombinatorics

set_option maxHeartbeats 400000 in
private theorem forward_bound {P K k r : Nat} (hr2 : 2 ≤ r) (hrk : r ≤ k) (hK : K = 2 * k + 1)
    (A : Finset (Fin P)) (F G : Fin P → Finset (Fin K))
    (hFA : ∀ j ∈ A, (F j).card = k) (hGA : ∀ j ∈ A, (G j).card = k)
    (hbef : ∀ S : Finset (Fin K), S.card < r →
      (A.filter (fun j => S ⊆ F j)).card = (A.filter (fun j => S ⊆ G j)).card)
    (hdiff : ∃ H0 ∈ (Finset.univ : Finset (Fin K)).powersetCard r,
      (A.filter (fun j => H0 ⊆ F j)).card ≠ (A.filter (fun j => H0 ⊆ G j)).card)
    (hmiss : ∀ e : (Fin r × Bool) ↪ Fin K,
      ∃ s : Fin r → Bool,
        let Hs := Finset.univ.image (fun i : Fin r => e (i, s i))
        (A.filter (fun j => Hs ⊆ F j)).card = (A.filter (fun j => Hs ⊆ G j)).card) :
    3 * 2 ^ (r - 2) ≤ A.card := by
  classical

  suffices hwlog : ∀ (F G : Fin P → Finset (Fin K)),
      (∀ j ∈ A, (F j).card = k) → (∀ j ∈ A, (G j).card = k) →
      (∀ S : Finset (Fin K), S.card < r →
        (A.filter (fun j => S ⊆ F j)).card = (A.filter (fun j => S ⊆ G j)).card) →
      (∃ H0 ∈ (Finset.univ : Finset (Fin K)).powersetCard r,
        (A.filter (fun j => H0 ⊆ G j)).card < (A.filter (fun j => H0 ⊆ F j)).card) →
      (∀ e : (Fin r × Bool) ↪ Fin K,
        ∃ s : Fin r → Bool,
          let Hs := Finset.univ.image (fun i : Fin r => e (i, s i))
          (A.filter (fun j => Hs ⊆ F j)).card = (A.filter (fun j => Hs ⊆ G j)).card) →
      3 * 2 ^ (r - 2) ≤ A.card by
    obtain ⟨H0, hH0, hne⟩ := hdiff
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hwlog G F hGA hFA (fun S hS => (hbef S hS).symm) ⟨H0, hH0, hlt⟩
        (fun e => by obtain ⟨s, hs⟩ := hmiss e; exact ⟨s, hs.symm⟩)
    · exact hwlog F G hFA hGA hbef ⟨H0, hH0, hgt⟩ hmiss
  clear hFA hGA hbef hdiff hmiss F G
  intro F G hFA hGA hbef ⟨H0, hH0, hlt⟩ hmiss
  by_contra hsmall
  push_neg at hsmall
  have hH0card : H0.card = r := (Finset.mem_powersetCard.mp hH0).2
  let h := 2 ^ (r - 1)
  have h2h : 2 * 2 ^ (r - 2) = h := by
    have : r - 1 = (r - 2) + 1 := by omega
    dsimp only [h]; rw [this, pow_succ]; ring
  have h3h : 2 * A.card < 3 * h := by omega
  let NF : Finset (Fin K) → Int := fun S => ((A.filter (fun j => S ⊆ F j)).card : Int)
  let NG : Finset (Fin K) → Int := fun S => ((A.filter (fun j => S ⊆ G j)).card : Int)
  let fX : Finset (Fin K) → Nat := fun X => (A.filter (fun j => F j ∩ H0 = X)).card
  let gX : Finset (Fin K) → Nat := fun X => (A.filter (fun j => G j ∩ H0 = X)).card
  let Δ : Int := NF H0 - NG H0
  have hΔpos : 1 ≤ Δ := by dsimp only [Δ, NF, NG]; omega

  have hmob_fg : ∀ X ∈ H0.powerset, ((fX X : Int) - (gX X : Int)) = (-1 : Int) ^ (r - X.card) * Δ := by
    intro X hX
    have hN : ∀ S ∈ H0.powerset,
        (∑ Y ∈ H0.powerset.filter (fun Y => S ⊆ Y), ((fX Y : Int) - (gX Y : Int))) = NF S - NG S := by
      intro S hS
      rw [Finset.sum_sub_distrib]
      have hSsub : S ⊆ H0 := Finset.mem_powerset.mp hS
      have hsumF : (∑ Y ∈ H0.powerset.filter (fun Y => S ⊆ Y), (fX Y : Int)) = NF S := by
        dsimp only [fX, NF]
        norm_cast
        rw [← Finset.card_biUnion]
        · congr 1; ext j
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
          constructor
          · rintro ⟨Y, ⟨_, hSY⟩, hjA, hjY⟩
            exact ⟨hjA, hSY.trans (hjY ▸ Finset.inter_subset_left)⟩
          · rintro ⟨hjA, hSj⟩
            exact ⟨F j ∩ H0, ⟨Finset.inter_subset_right, Finset.subset_inter hSj hSsub⟩, hjA, rfl⟩
        · intro Y1 _ Y2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro j h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hsumG : (∑ Y ∈ H0.powerset.filter (fun Y => S ⊆ Y), (gX Y : Int)) = NG S := by
        dsimp only [gX, NG]
        norm_cast
        rw [← Finset.card_biUnion]
        · congr 1; ext j
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
          constructor
          · rintro ⟨Y, ⟨_, hSY⟩, hjA, hjY⟩
            exact ⟨hjA, hSY.trans (hjY ▸ Finset.inter_subset_left)⟩
          · rintro ⟨hjA, hSj⟩
            exact ⟨G j ∩ H0, ⟨Finset.inter_subset_right, Finset.subset_inter hSj hSsub⟩, hjA, rfl⟩
        · intro Y1 _ Y2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro j h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hsumF, hsumG]
    have hm := mobius_finset H0 (fun Y => (fX Y : Int) - (gX Y : Int)) X hX
    rw [hm]
    have hterm : ∀ S ∈ H0.powerset.filter (fun S => X ⊆ S),
        (-1 : Int) ^ (S.card - X.card) * (∑ Y ∈ H0.powerset.filter (fun Y => S ⊆ Y), ((fX Y : Int) - (gX Y : Int))) =
        if S = H0 then (-1 : Int) ^ (r - X.card) * Δ else 0 := by
      intro S hS
      have hSH : S ∈ H0.powerset := (Finset.mem_filter.mp hS).1
      rw [hN S hSH]
      by_cases hSe : S = H0
      · subst hSe; simp [hH0card, Δ]
      · simp only [hSe, ↓reduceIte]
        have hSlt : S.card < r := by
          rw [← hH0card]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hSH, hSe⟩)
        have heq := hbef S hSlt
        dsimp only [NF, NG]
        rw [heq]; simp
    rw [Finset.sum_congr rfl hterm]
    simp [Finset.mem_powerset.mp hX]

  have hsum_fX : ∑ X ∈ H0.powerset, fX X = A.card := by
    dsimp only [fX]
    rw [← Finset.card_biUnion]
    · congr 1; ext j
      simp only [Finset.mem_biUnion, Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hjA, _⟩ => hjA, fun hjA => ⟨F j ∩ H0, Finset.inter_subset_right, hjA, rfl⟩⟩
    · intro Y1 _ Y2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro j h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsum_gX : ∑ X ∈ H0.powerset, gX X = A.card := by
    dsimp only [gX]
    rw [← Finset.card_biUnion]
    · congr 1; ext j
      simp only [Finset.mem_biUnion, Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hjA, _⟩ => hjA, fun hjA => ⟨G j ∩ H0, Finset.inter_subset_right, hjA, rfl⟩⟩
    · intro Y1 _ Y2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro j h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hpar_cnt := card_parity_powerset H0 (by omega)
  rw [hH0card] at hpar_cnt
  let Ev := H0.powerset.filter (fun X => Even (r - X.card))
  let Od := H0.powerset.filter (fun X => Odd (r - X.card))
  have hEv_ge : ∀ X ∈ Ev, Δ ≤ (fX X : Int) := by
    intro X hX
    have hXP : X ∈ H0.powerset := (Finset.mem_filter.mp hX).1
    have hE : Even (r - X.card) := (Finset.mem_filter.mp hX).2
    have hm := hmob_fg X hXP
    rw [Even.neg_one_pow hE, one_mul] at hm
    omega
  have hΔleA : (h : Int) * Δ ≤ (A.card : Int) := by
    have h1 : (h : Int) * Δ = ∑ _X ∈ Ev, Δ := by
      rw [Finset.sum_const, hpar_cnt.1]; simp [h]
    rw [h1, ← hsum_fX, Nat.cast_sum]
    calc (∑ _X ∈ Ev, Δ) ≤ ∑ X ∈ Ev, (fX X : Int) := Finset.sum_le_sum hEv_ge
      _ ≤ ∑ X ∈ H0.powerset, (fX X : Int) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun _ _ _ => Nat.cast_nonneg _)
  have hΔ1 : Δ = 1 := by
    have hhpos : 0 < h := Nat.two_pow_pos _
    have h2 : (h : Int) * Δ < 2 * (h : Int) := by omega
    have h3 : (h : Int) * (Δ - 2) < 0 := by linarith
    nlinarith
  let uX : Finset (Fin K) → Nat := fun X => if Even (r - X.card) then gX X else fX X
  have hfX_eq : ∀ X ∈ H0.powerset, fX X = if Even (r - X.card) then 1 + uX X else uX X := by
    intro X hX
    have hm := hmob_fg X hX
    rw [hΔ1, mul_one] at hm
    by_cases hE : Even (r - X.card)
    · rw [Even.neg_one_pow hE] at hm; simp only [uX, hE, ↓reduceIte]; omega
    · simp only [uX, hE, ↓reduceIte]
  have hgX_eq : ∀ X ∈ H0.powerset, gX X = if Even (r - X.card) then uX X else 1 + uX X := by
    intro X hX
    have hm := hmob_fg X hX
    rw [hΔ1, mul_one] at hm
    by_cases hE : Even (r - X.card)
    · simp only [uX, hE, ↓reduceIte]
    · have hO : Odd (r - X.card) := Nat.not_even_iff_odd.mp hE
      rw [Odd.neg_one_pow hO] at hm; simp only [uX, hE, ↓reduceIte]; omega
  let s : Nat := ∑ X ∈ H0.powerset, uX X
  have hAs : A.card = h + s := by
    rw [← hsum_fX]
    dsimp only [s]
    have h1 : ∑ X ∈ H0.powerset, fX X =
        ∑ X ∈ H0.powerset, ((if Even (r - X.card) then 1 else 0) + uX X) := by
      apply Finset.sum_congr rfl; intro X hX; rw [hfX_eq X hX]; split_ifs <;> omega
    rw [h1, Finset.sum_add_distrib, Finset.sum_boole]
    simp only [Nat.cast_id]
    have : (H0.powerset.filter (fun X => Even (r - X.card))).card = h := hpar_cnt.1
    omega
  have h2s_lt : 2 * s < h := by omega

  let fv : Fin K → Finset (Fin K) → Nat := fun v X => (A.filter (fun j => F j ∩ H0 = X ∧ v ∈ F j)).card
  let gv : Fin K → Finset (Fin K) → Nat := fun v X => (A.filter (fun j => G j ∩ H0 = X ∧ v ∈ G j)).card
  let dv : Fin K → Finset (Fin K) → Int := fun v X => (-1 : Int) ^ (r - X.card) * ((fv v X : Int) - (gv v X : Int))
  let sig : Fin K → Fin K → Int := fun v a => NF (insert v (H0.erase a)) - NG (insert v (H0.erase a))

  have hdv_bounds : ∀ v (X : Finset (Fin K)), X ∈ H0.powerset →
      -(uX X : Int) ≤ dv v X ∧ dv v X ≤ 1 + (uX X : Int) := by
    intro v X hX
    have hfv_le : fv v X ≤ fX X := Finset.card_le_card (fun j hj => by
      simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.1⟩)
    have hgv_le : gv v X ≤ gX X := Finset.card_le_card (fun j hj => by
      simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.1⟩)
    have hf := hfX_eq X hX
    have hg := hgX_eq X hX
    dsimp only [dv]
    by_cases hE : Even (r - X.card)
    · rw [Even.neg_one_pow hE, one_mul]; simp only [hE, ↓reduceIte] at hf hg; omega
    · have hO : Odd (r - X.card) := Nat.not_even_iff_odd.mp hE
      rw [Odd.neg_one_pow hO]; simp only [hE, ↓reduceIte] at hf hg; omega
  have hdv_clean : ∀ v (X : Finset (Fin K)), X ∈ H0.powerset → uX X = 0 → dv v X = 0 ∨ dv v X = 1 := by
    intro v X hX hu0
    have ⟨hlo, hhi⟩ := hdv_bounds v X hX
    omega

  have hdv_affine : ∀ v, v ∉ H0 → ∀ X ∈ H0.powerset,
      dv v X = dv v H0 - ∑ a ∈ H0 \ X, sig v a := by
    intro v hv X hX
    have hNv : ∀ S ∈ H0.powerset,
        (∑ Y ∈ H0.powerset.filter (fun Y => S ⊆ Y), ((fv v Y : Int) - (gv v Y : Int))) =
        NF (insert v S) - NG (insert v S) := by
      intro S hS
      rw [Finset.sum_sub_distrib]
      have hSsub : S ⊆ H0 := Finset.mem_powerset.mp hS
      have hsumF : (∑ Y ∈ H0.powerset.filter (fun Y => S ⊆ Y), (fv v Y : Int)) = NF (insert v S) := by
        dsimp only [fv, NF]; norm_cast
        rw [← Finset.card_biUnion]
        · congr 1; ext j
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, Finset.insert_subset_iff]
          constructor
          · rintro ⟨Y, ⟨_, hSY⟩, hjA, hjY, hvj⟩
            exact ⟨hjA, hvj, hSY.trans (hjY ▸ Finset.inter_subset_left)⟩
          · rintro ⟨hjA, hvj, hSj⟩
            exact ⟨F j ∩ H0, ⟨Finset.inter_subset_right, Finset.subset_inter hSj hSsub⟩, hjA, rfl, hvj⟩
        · intro Y1 _ Y2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro j h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
      have hsumG : (∑ Y ∈ H0.powerset.filter (fun Y => S ⊆ Y), (gv v Y : Int)) = NG (insert v S) := by
        dsimp only [gv, NG]; norm_cast
        rw [← Finset.card_biUnion]
        · congr 1; ext j
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, Finset.insert_subset_iff]
          constructor
          · rintro ⟨Y, ⟨_, hSY⟩, hjA, hjY, hvj⟩
            exact ⟨hjA, hvj, hSY.trans (hjY ▸ Finset.inter_subset_left)⟩
          · rintro ⟨hjA, hvj, hSj⟩
            exact ⟨G j ∩ H0, ⟨Finset.inter_subset_right, Finset.subset_inter hSj hSsub⟩, hjA, rfl, hvj⟩
        · intro Y1 _ Y2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro j h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
      rw [hsumF, hsumG]
    have hm := mobius_finset H0 (fun Y => (fv v Y : Int) - (gv v Y : Int)) X hX
    have hXsub : X ⊆ H0 := Finset.mem_powerset.mp hX
    have hXle : X.card ≤ r := by rw [← hH0card]; exact Finset.card_le_card hXsub

    have hfilter_eq : (∑ S ∈ H0.powerset.filter (fun S => X ⊆ S),
        (-1 : Int) ^ (S.card - X.card) * (∑ Y ∈ H0.powerset.filter (fun Y => S ⊆ Y), ((fv v Y : Int) - (gv v Y : Int)))) =
        (-1 : Int) ^ (r - X.card) * dv v H0 +
        ∑ a ∈ H0 \ X, (-1 : Int) ^ (r - 1 - X.card) * sig v a := by
      let Top := ({H0} : Finset (Finset (Fin K)))
      let Mid := (H0 \ X).image (fun a => H0.erase a)
      let Rest := (H0.powerset.filter (fun S => X ⊆ S)).filter (fun S => S.card + 2 ≤ r)
      have hpart : H0.powerset.filter (fun S => X ⊆ S) = Top ∪ (Mid ∪ Rest) := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, Top, Finset.mem_singleton,
          Mid, Finset.mem_image, Finset.mem_sdiff, Rest]
        constructor
        · rintro ⟨hSH, hXS⟩
          have hSle : S.card ≤ r := by rw [← hH0card]; exact Finset.card_le_card hSH
          by_cases h1 : S.card = r
          · exact Or.inl (Finset.eq_of_subset_of_card_le hSH (by omega))
          · by_cases h2 : S.card + 1 = r
            · right; left
              have hne : (H0 \ S).card = 1 := by rw [Finset.card_sdiff_of_subset hSH, hH0card]; omega
              obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hne
              have haH : a ∈ H0 := (Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)).1
              have haS : a ∉ S := (Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)).2
              refine ⟨a, ⟨haH, fun haX => haS (hXS haX)⟩, ?_⟩
              ext y
              simp only [Finset.mem_erase]
              constructor
              · rintro ⟨hya, hyH⟩
                by_contra hyS
                have : y ∈ H0 \ S := Finset.mem_sdiff.mpr ⟨hyH, hyS⟩
                rw [ha, Finset.mem_singleton] at this; exact hya this
              · intro hyS; exact ⟨fun h => haS (h ▸ hyS), hSH hyS⟩
            · exact Or.inr (Or.inr ⟨⟨hSH, hXS⟩, by omega⟩)
        · rintro (rfl | ⟨a, ⟨haH, haX⟩, rfl⟩ | ⟨⟨hSH, hXS⟩, _⟩)
          · exact ⟨subset_refl _, hXsub⟩
          · refine ⟨Finset.erase_subset .., ?_⟩
            intro y hy; exact Finset.mem_erase.mpr ⟨fun h => haX (h ▸ hy), hXsub hy⟩
          · exact ⟨hSH, hXS⟩
      have hd1 : Disjoint Top (Mid ∪ Rest) := by
        rw [Finset.disjoint_left]; intro S h1 h2
        simp only [Top, Finset.mem_singleton] at h1; subst h1
        rcases Finset.mem_union.mp h2 with hM | hR
        · obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hM
          have haH := (Finset.mem_sdiff.mp ha).1
          have := congrArg Finset.card heq
          rw [Finset.card_erase_of_mem haH] at this; omega
        · have := (Finset.mem_filter.mp hR).2; omega
      have hd2 : Disjoint Mid Rest := by
        rw [Finset.disjoint_left]; intro S hM hR
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hM
        have haH := (Finset.mem_sdiff.mp ha).1
        have hle := (Finset.mem_filter.mp hR).2
        rw [Finset.card_erase_of_mem haH, hH0card] at hle; omega
      have hinj_mid : Set.InjOn (fun a => H0.erase a) ((H0 \ X : Finset (Fin K)) : Set (Fin K)) := by
        intro a1 h1 a2 h2 heq
        have ha1 : a1 ∈ H0 := (Finset.mem_sdiff.mp h1).1
        have ha2 : a2 ∈ H0 := (Finset.mem_sdiff.mp h2).1
        by_contra hne
        have : a1 ∈ H0.erase a2 := Finset.mem_erase.mpr ⟨hne, ha1⟩
        change H0.erase a1 = H0.erase a2 at heq
        rw [← heq] at this; exact Finset.notMem_erase a1 H0 this
      rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
      have hRest0 : ∑ S ∈ Rest, (-1 : Int) ^ (S.card - X.card) *
          (∑ Y ∈ H0.powerset.filter (fun Y => S ⊆ Y), ((fv v Y : Int) - (gv v Y : Int))) = 0 := by
        apply Finset.sum_eq_zero
        intro S hS
        have hSP : S ∈ H0.powerset := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
        have hSlt : S.card + 2 ≤ r := (Finset.mem_filter.mp hS).2
        rw [hNv S hSP]
        have hcard_ins : (insert v S).card < r := by
          have := Finset.card_insert_le v S; omega
        have heq := hbef (insert v S) hcard_ins
        dsimp only [NF, NG]; rw [heq]; simp
      rw [hRest0, add_zero]
      have hTop : ∑ S ∈ Top, (-1 : Int) ^ (S.card - X.card) *
          (∑ Y ∈ H0.powerset.filter (fun Y => S ⊆ Y), ((fv v Y : Int) - (gv v Y : Int))) =
          (-1 : Int) ^ (r - X.card) * dv v H0 := by
        simp only [Top, Finset.sum_singleton, hH0card]
        congr 1
        have hfilt : H0.powerset.filter (fun Y => H0 ⊆ Y) = {H0} := by
          ext Y; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2, fun h => h ▸ ⟨subset_refl _, subset_refl _⟩⟩
        rw [hfilt, Finset.sum_singleton]
        simp [dv, hH0card]
      rw [hTop]
      congr 1
      rw [Finset.sum_image hinj_mid]
      apply Finset.sum_congr rfl
      intro a ha
      have haH : a ∈ H0 := (Finset.mem_sdiff.mp ha).1
      rw [Finset.card_erase_of_mem haH, hH0card, hNv _ (Finset.mem_powerset.mpr (Finset.erase_subset ..))]
    dsimp only [dv]
    rw [hm, hfilter_eq]
    have hsq : (-1 : Int) ^ (r - X.card) * (-1 : Int) ^ (r - X.card) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [mul_add, ← mul_assoc, hsq, one_mul, Finset.mul_sum]
    have hneg_sum : ∑ a ∈ H0 \ X, (-1 : Int) ^ (r - X.card) * ((-1 : Int) ^ (r - 1 - X.card) * sig v a) =
        -(∑ a ∈ H0 \ X, sig v a) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      have hXlt : X.card < r := by
        rw [← hH0card]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hXsub, fun h => (Finset.mem_sdiff.mp ha).2 (h ▸ (Finset.mem_sdiff.mp ha).1)⟩)
      have hpow : (-1 : Int) ^ (r - X.card) * (-1 : Int) ^ (r - 1 - X.card) = -1 := by
        have h1 : r - X.card = (r - 1 - X.card) + 1 := by omega
        rw [h1, pow_succ]
        have h2 : (-1 : Int) ^ (r - 1 - X.card) * (-1 : Int) ^ (r - 1 - X.card) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        linarith
      calc (-1 : Int) ^ (r - X.card) * ((-1 : Int) ^ (r - 1 - X.card) * sig v a)
          = ((-1 : Int) ^ (r - X.card) * (-1 : Int) ^ (r - 1 - X.card)) * sig v a := by ring
        _ = -sig v a := by rw [hpow]; ring
    rw [hneg_sum]
    ring

  have hdv_step : ∀ v, v ∉ H0 → ∀ a ∈ H0, ∀ Y ∈ H0.powerset, a ∉ Y →
      dv v (insert a Y) - dv v Y = sig v a := by
    intro v hv a ha Y hY haY
    have hYsub : Y ⊆ H0 := Finset.mem_powerset.mp hY
    have hInsP : insert a Y ∈ H0.powerset := Finset.mem_powerset.mpr (Finset.insert_subset ha hYsub)
    rw [hdv_affine v hv (insert a Y) hInsP, hdv_affine v hv Y hY]
    have hsdiff : H0 \ Y = insert a (H0 \ insert a Y) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [ha, haY]
      · simp [hxa]
    have hanot : a ∉ H0 \ insert a Y := by simp
    rw [hsdiff, Finset.sum_insert hanot]
    ring

  have hsig_abs : ∀ v, v ∉ H0 → ∀ a ∈ H0, sig v a = -1 ∨ sig v a = 0 ∨ sig v a = 1 := by
    intro v hv a ha
    by_contra hbig
    have hge2 : sig v a ≤ -2 ∨ 2 ≤ sig v a := by omega
    let B := (H0.erase a).powerset
    have hBcard : B.card = h := by
      rw [Finset.card_powerset, Finset.card_erase_of_mem ha, hH0card]
    have hcost : ∀ Y ∈ B, 1 ≤ uX Y + uX (insert a Y) := by
      intro Y hY
      by_contra h0
      have hu1 : uX Y = 0 := by omega
      have hu2 : uX (insert a Y) = 0 := by omega
      have hYsub : Y ⊆ H0 := (Finset.mem_powerset.mp hY).trans (Finset.erase_subset ..)
      have haY : a ∉ Y := fun h => Finset.notMem_erase a H0 (Finset.mem_powerset.mp hY h)
      have h1 := hdv_clean v Y (Finset.mem_powerset.mpr hYsub) hu1
      have h2 := hdv_clean v (insert a Y) (Finset.mem_powerset.mpr (Finset.insert_subset ha hYsub)) hu2
      have hd := hdv_step v hv a ha Y (Finset.mem_powerset.mpr hYsub) haY
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
    have hpart : H0.powerset = B ∪ B.image (insert a) := by
      ext X; simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image, B]
      constructor
      · intro hXH
        by_cases haX : a ∈ X
        · exact Or.inr ⟨X.erase a, Finset.erase_subset_erase a hXH, Finset.insert_erase haX⟩
        · exact Or.inl (fun y hy => Finset.mem_erase.mpr ⟨fun h => haX (h ▸ hy), hXH hy⟩)
      · rintro (h1 | ⟨Y, hY, rfl⟩)
        · exact h1.trans (Finset.erase_subset ..)
        · exact Finset.insert_subset ha (hY.trans (Finset.erase_subset ..))
    have hdisj : Disjoint B (B.image (insert a)) := by
      rw [Finset.disjoint_left]; intro X h1 h2
      obtain ⟨Y, _, rfl⟩ := Finset.mem_image.mp h2
      exact Finset.notMem_erase a H0 (Finset.mem_powerset.mp h1 (Finset.mem_insert_self ..))
    have hinj : Set.InjOn (insert a) (B : Set (Finset (Fin K))) := by
      intro Y1 h1 Y2 h2 heq
      have ha1 : a ∉ Y1 := fun h => Finset.notMem_erase a H0 (Finset.mem_powerset.mp h1 h)
      have ha2 : a ∉ Y2 := fun h => Finset.notMem_erase a H0 (Finset.mem_powerset.mp h2 h)
      have := congrArg (fun Z => Z.erase a) heq
      rwa [Finset.erase_insert ha1, Finset.erase_insert ha2] at this
    have hs_ge : h ≤ s := by
      dsimp only [s]
      rw [hpart, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
      calc h = B.card := hBcard.symm
        _ = ∑ _Y ∈ B, 1 := by simp
        _ ≤ ∑ Y ∈ B, (uX Y + uX (insert a Y)) := Finset.sum_le_sum hcost
    omega

  have hsig_uniq : ∀ v, v ∉ H0 → ∀ a1 ∈ H0, ∀ a2 ∈ H0, sig v a1 ≠ 0 → sig v a2 ≠ 0 → a1 = a2 := by
    intro v hv a1 ha1 a2 ha2 hs1 hs2
    by_contra hne
    let Q := ((H0.erase a1).erase a2).powerset
    have hQcard : 2 * Q.card = h := by
      rw [Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, ha2⟩),
          Finset.card_erase_of_mem ha1, hH0card]
      have : r - 1 - 1 = r - 2 := by omega
      rw [this]; exact h2h
    have hcost : ∀ Y ∈ Q, 1 ≤ uX Y + uX (insert a1 Y) + uX (insert a2 Y) + uX (insert a1 (insert a2 Y)) := by
      intro Y hY
      by_contra h0
      have hu0 : uX Y = 0 := by omega
      have hu1 : uX (insert a1 Y) = 0 := by omega
      have hu2 : uX (insert a2 Y) = 0 := by omega
      have hu12 : uX (insert a1 (insert a2 Y)) = 0 := by omega
      have hYsub0 : Y ⊆ (H0.erase a1).erase a2 := Finset.mem_powerset.mp hY
      have hYsub : Y ⊆ H0 := hYsub0.trans ((Finset.erase_subset ..).trans (Finset.erase_subset ..))
      have ha1Y : a1 ∉ Y := fun h => Finset.notMem_erase a1 H0 ((Finset.erase_subset ..) (hYsub0 h))
      have ha2Y : a2 ∉ Y := fun h => Finset.notMem_erase a2 (H0.erase a1) (hYsub0 h)
      have ha1Y2 : a1 ∉ insert a2 Y := by simp [hne, ha1Y]
      have hc0 := hdv_clean v Y (Finset.mem_powerset.mpr hYsub) hu0
      have hc1 := hdv_clean v (insert a1 Y) (Finset.mem_powerset.mpr (Finset.insert_subset ha1 hYsub)) hu1
      have hc2 := hdv_clean v (insert a2 Y) (Finset.mem_powerset.mpr (Finset.insert_subset ha2 hYsub)) hu2
      have hc12 := hdv_clean v (insert a1 (insert a2 Y))
        (Finset.mem_powerset.mpr (Finset.insert_subset ha1 (Finset.insert_subset ha2 hYsub))) hu12
      have hd1 := hdv_step v hv a1 ha1 Y (Finset.mem_powerset.mpr hYsub) ha1Y
      have hd2 := hdv_step v hv a2 ha2 Y (Finset.mem_powerset.mpr hYsub) ha2Y
      have hd12 := hdv_step v hv a1 ha1 (insert a2 Y) (Finset.mem_powerset.mpr (Finset.insert_subset ha2 hYsub)) ha1Y2
      rcases hc0 with h | h <;> rcases hc1 with h' | h' <;> rcases hc2 with h'' | h'' <;> rcases hc12 with h''' | h''' <;> omega

    let P00 := Q
    let P10 := Q.image (insert a1)
    let P01 := Q.image (insert a2)
    let P11 := Q.image (fun Y => insert a1 (insert a2 Y))
    have hmem_flags : ∀ Y ∈ Q, a1 ∉ Y ∧ a2 ∉ Y := fun Y hY =>
      ⟨fun h => Finset.notMem_erase a1 H0 ((Finset.erase_subset ..) (Finset.mem_powerset.mp hY h)),
       fun h => Finset.notMem_erase a2 (H0.erase a1) (Finset.mem_powerset.mp hY h)⟩
    have hsub4 : (P00 ∪ P10) ∪ (P01 ∪ P11) ⊆ H0.powerset := by
      intro X hX
      rw [Finset.mem_powerset]
      rcases Finset.mem_union.mp hX with hL | hR
      · rcases Finset.mem_union.mp hL with h | h
        · exact (Finset.mem_powerset.mp h).trans ((Finset.erase_subset ..).trans (Finset.erase_subset ..))
        · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp h
          exact Finset.insert_subset ha1 ((Finset.mem_powerset.mp hY).trans ((Finset.erase_subset ..).trans (Finset.erase_subset ..)))
      · rcases Finset.mem_union.mp hR with h | h
        · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp h
          exact Finset.insert_subset ha2 ((Finset.mem_powerset.mp hY).trans ((Finset.erase_subset ..).trans (Finset.erase_subset ..)))
        · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp h
          exact Finset.insert_subset ha1 (Finset.insert_subset ha2
            ((Finset.mem_powerset.mp hY).trans ((Finset.erase_subset ..).trans (Finset.erase_subset ..))))
    have hd_00_10 : Disjoint P00 P10 := by
      rw [Finset.disjoint_left]; intro X h1 h2
      obtain ⟨Y, _, rfl⟩ := Finset.mem_image.mp h2
      exact (hmem_flags _ h1).1 (Finset.mem_insert_self ..)
    have hd_01_11 : Disjoint P01 P11 := by
      rw [Finset.disjoint_left]; intro X h1 h2
      obtain ⟨Y1, hY1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨Y2, _, heq⟩ := Finset.mem_image.mp h2
      have : a1 ∈ insert a2 Y1 := by rw [← heq]; exact Finset.mem_insert_self ..
      simp [hne, (hmem_flags Y1 hY1).1] at this
    have hd_L_R : Disjoint (P00 ∪ P10) (P01 ∪ P11) := by
      rw [Finset.disjoint_left]; intro X hL hR
      have ha2_no : a2 ∉ X := by
        rcases Finset.mem_union.mp hL with h | h
        · exact (hmem_flags X h).2
        · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp h
          simp [Ne.symm hne, (hmem_flags Y hY).2]
      have ha2_yes : a2 ∈ X := by
        rcases Finset.mem_union.mp hR with h | h
        · obtain ⟨Y, _, rfl⟩ := Finset.mem_image.mp h; exact Finset.mem_insert_self ..
        · obtain ⟨Y, _, rfl⟩ := Finset.mem_image.mp h; exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
      exact ha2_no ha2_yes
    have hinj10 : Set.InjOn (insert a1) (Q : Set (Finset (Fin K))) := by
      intro Y1 h1 Y2 h2 heq
      have := congrArg (fun Z => Z.erase a1) heq
      rwa [Finset.erase_insert (hmem_flags Y1 h1).1, Finset.erase_insert (hmem_flags Y2 h2).1] at this
    have hinj01 : Set.InjOn (insert a2) (Q : Set (Finset (Fin K))) := by
      intro Y1 h1 Y2 h2 heq
      have := congrArg (fun Z => Z.erase a2) heq
      rwa [Finset.erase_insert (hmem_flags Y1 h1).2, Finset.erase_insert (hmem_flags Y2 h2).2] at this
    have hinj11 : Set.InjOn (fun Y => insert a1 (insert a2 Y)) (Q : Set (Finset (Fin K))) := by
      intro Y1 h1 Y2 h2 heq
      have h1' : a1 ∉ insert a2 Y1 := by simp [hne, (hmem_flags Y1 h1).1]
      have h2' : a1 ∉ insert a2 Y2 := by simp [hne, (hmem_flags Y2 h2).1]
      have h12 := congrArg (fun Z => (Z.erase a1).erase a2) heq
      rwa [Finset.erase_insert h1', Finset.erase_insert h2',
           Finset.erase_insert (hmem_flags Y1 h1).2, Finset.erase_insert (hmem_flags Y2 h2).2] at h12
    have hQle : Q.card ≤ s := by
      calc Q.card = ∑ _Y ∈ Q, 1 := by simp
        _ ≤ ∑ Y ∈ Q, (uX Y + uX (insert a1 Y) + uX (insert a2 Y) + uX (insert a1 (insert a2 Y))) :=
          Finset.sum_le_sum hcost
        _ = (P00.sum uX + P10.sum uX) + (P01.sum uX + P11.sum uX) := by
          simp only [P00, P10, P01, P11, Finset.sum_image hinj10, Finset.sum_image hinj01,
            Finset.sum_image hinj11, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro Y _; ring
        _ = ((P00 ∪ P10) ∪ (P01 ∪ P11)).sum uX := by
          rw [Finset.sum_union hd_L_R, Finset.sum_union hd_00_10, Finset.sum_union hd_01_11]
        _ ≤ s := Finset.sum_le_sum_of_subset hsub4
    omega

  have hdv_bool : ∀ v, v ∉ H0 →
      (∀ X ∈ H0.powerset, dv v X = 0) ∨
      (∀ X ∈ H0.powerset, dv v X = 1) ∨
      (∃ a ∈ H0, (∀ X ∈ H0.powerset, dv v X = if a ∈ X then 1 else 0) ∧ sig v a = 1) ∨
      (∃ a ∈ H0, (∀ X ∈ H0.powerset, dv v X = if a ∉ X then 1 else 0) ∧ sig v a = -1) := by
    intro v hv

    have hex_clean_all : ∃ X ∈ H0.powerset, uX X = 0 := by
      by_contra hno; push_neg at hno
      have hge : 2 * h ≤ s := by
        calc 2 * h = H0.powerset.card := by
              rw [Finset.card_powerset, hH0card]
              dsimp only [h]
              rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          _ = ∑ _X ∈ H0.powerset, 1 := by simp
          _ ≤ ∑ X ∈ H0.powerset, uX X := Finset.sum_le_sum (fun X hX => Nat.pos_of_ne_zero (hno X hX))
          _ = s := rfl
      omega
    have hex_clean_half : ∀ a ∈ H0,
        (∃ X ∈ H0.powerset, a ∉ X ∧ uX X = 0) ∧ (∃ X ∈ H0.powerset, a ∈ X ∧ uX X = 0) := by
      intro a ha
      let B := (H0.erase a).powerset
      have hBcard : B.card = h := by rw [Finset.card_powerset, Finset.card_erase_of_mem ha, hH0card]
      constructor
      · by_contra hno; push_neg at hno
        have hge : h ≤ s := by
          calc h = B.card := hBcard.symm
            _ = ∑ _X ∈ B, 1 := by simp
            _ ≤ ∑ X ∈ B, uX X := Finset.sum_le_sum (fun X hX => by
                have hXsub := (Finset.mem_powerset.mp hX).trans (Finset.erase_subset ..)
                have haX : a ∉ X := fun h => Finset.notMem_erase a H0 (Finset.mem_powerset.mp hX h)
                exact Nat.pos_of_ne_zero (hno X (Finset.mem_powerset.mpr hXsub) haX))
            _ ≤ s := Finset.sum_le_sum_of_subset (Finset.powerset_mono.mpr (Finset.erase_subset ..))
        omega
      · by_contra hno; push_neg at hno
        have hge : h ≤ s := by
          have hinj : Set.InjOn (insert a) (B : Set (Finset (Fin K))) := by
            intro Y1 h1 Y2 h2 heq
            have ha1 : a ∉ Y1 := fun h => Finset.notMem_erase a H0 (Finset.mem_powerset.mp h1 h)
            have ha2 : a ∉ Y2 := fun h => Finset.notMem_erase a H0 (Finset.mem_powerset.mp h2 h)
            have := congrArg (fun Z => Z.erase a) heq
            rwa [Finset.erase_insert ha1, Finset.erase_insert ha2] at this
          have hsub : B.image (insert a) ⊆ H0.powerset := by
            intro X hX; obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hX
            exact Finset.mem_powerset.mpr (Finset.insert_subset ha ((Finset.mem_powerset.mp hY).trans (Finset.erase_subset ..)))
          calc h = B.card := hBcard.symm
            _ = ∑ _Y ∈ B, 1 := by simp
            _ ≤ ∑ Y ∈ B, uX (insert a Y) := Finset.sum_le_sum (fun Y hY => by
                have hInsP : insert a Y ∈ H0.powerset := hsub (Finset.mem_image_of_mem _ hY)
                exact Nat.pos_of_ne_zero (hno _ hInsP (Finset.mem_insert_self ..)))
            _ = (B.image (insert a)).sum uX := (Finset.sum_image hinj).symm
            _ ≤ s := Finset.sum_le_sum_of_subset hsub
        omega
    by_cases hex : ∃ a ∈ H0, sig v a ≠ 0
    · obtain ⟨a, ha, hne⟩ := hex
      have huniq : ∀ b ∈ H0, b ≠ a → sig v b = 0 := fun b hb hba => by
        by_contra hbn; exact hba (hsig_uniq v hv b hb a ha hbn hne)
      have hval : ∀ X ∈ H0.powerset, dv v X = dv v H0 - if a ∈ X then 0 else sig v a := by
        intro X hX
        rw [hdv_affine v hv X hX]
        congr 1
        by_cases haX : a ∈ X
        · simp only [haX, ↓reduceIte]
          apply Finset.sum_eq_zero; intro b hb
          have hbH := (Finset.mem_sdiff.mp hb).1
          have hbX := (Finset.mem_sdiff.mp hb).2
          exact huniq b hbH (fun h => hbX (h ▸ haX))
        · simp only [haX, ↓reduceIte]
          rw [Finset.sum_eq_single a]
          · intro b hb hba; exact huniq b (Finset.mem_sdiff.mp hb).1 hba
          · intro ha_not; exact absurd (Finset.mem_sdiff.mpr ⟨ha, haX⟩) ha_not
      obtain ⟨⟨X0, hX0, haX0, hu0⟩, ⟨X1, hX1, haX1, hu1⟩⟩ := hex_clean_half a ha
      have hc0 := hdv_clean v X0 hX0 hu0
      have hc1 := hdv_clean v X1 hX1 hu1
      rw [hval X0 hX0, if_neg haX0] at hc0
      rw [hval X1 hX1, if_pos haX1, sub_zero] at hc1
      rcases hsig_abs v hv a ha with hm1 | h0 | hp1
      · right; right; right
        have hdH0 : dv v H0 = 0 := by omega
        refine ⟨a, ha, fun X hX => ?_, hm1⟩
        rw [hval X hX, hdH0, hm1]; split_ifs <;> simp
      · exact absurd h0 hne
      · right; right; left
        have hdH0 : dv v H0 = 1 := by omega
        refine ⟨a, ha, fun X hX => ?_, hp1⟩
        rw [hval X hX, hdH0, hp1]; split_ifs <;> simp
    · push_neg at hex
      have hconst : ∀ X ∈ H0.powerset, dv v X = dv v H0 := by
        intro X hX
        rw [hdv_affine v hv X hX]
        have h0 : ∑ a ∈ H0 \ X, sig v a = 0 := Finset.sum_eq_zero (fun a ha => hex a (Finset.mem_sdiff.mp ha).1)
        rw [h0, sub_zero]
      obtain ⟨X0, hX0, hu0⟩ := hex_clean_all
      have hc0 := hdv_clean v X0 hX0 hu0
      rw [hconst X0 hX0] at hc0
      rcases hc0 with h0 | h1
      · left; intro X hX; rw [hconst X hX, h0]
      · right; left; intro X hX; rw [hconst X hX, h1]

  have hsum_all_dv : ∀ X ∈ H0.powerset, ∑ v : Fin K, dv v X = (k : Int) := by
    intro X hX
    have hsumF : ∑ v : Fin K, fv v X = k * fX X := by
      dsimp only [fv, fX]
      calc (∑ v : Fin K, (A.filter (fun j => F j ∩ H0 = X ∧ v ∈ F j)).card)
          = ∑ v : Fin K, ∑ j ∈ A.filter (fun j => F j ∩ H0 = X), if v ∈ F j then 1 else 0 := by
              apply Finset.sum_congr rfl; intro v _
              rw [Finset.sum_boole, Finset.filter_filter]; rfl
        _ = ∑ j ∈ A.filter (fun j => F j ∩ H0 = X), ∑ v : Fin K, if v ∈ F j then 1 else 0 := Finset.sum_comm
        _ = ∑ j ∈ A.filter (fun j => F j ∩ H0 = X), k := by
              apply Finset.sum_congr rfl; intro j hj
              rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
              exact hFA j (Finset.mem_filter.mp hj).1
        _ = (A.filter (fun j => F j ∩ H0 = X)).card * k := by simp
        _ = k * (A.filter (fun j => F j ∩ H0 = X)).card := Nat.mul_comm ..
    have hsumG : ∑ v : Fin K, gv v X = k * gX X := by
      dsimp only [gv, gX]
      calc (∑ v : Fin K, (A.filter (fun j => G j ∩ H0 = X ∧ v ∈ G j)).card)
          = ∑ v : Fin K, ∑ j ∈ A.filter (fun j => G j ∩ H0 = X), if v ∈ G j then 1 else 0 := by
              apply Finset.sum_congr rfl; intro v _
              rw [Finset.sum_boole, Finset.filter_filter]; rfl
        _ = ∑ j ∈ A.filter (fun j => G j ∩ H0 = X), ∑ v : Fin K, if v ∈ G j then 1 else 0 := Finset.sum_comm
        _ = ∑ j ∈ A.filter (fun j => G j ∩ H0 = X), k := by
              apply Finset.sum_congr rfl; intro j hj
              rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
              exact hGA j (Finset.mem_filter.mp hj).1
        _ = (A.filter (fun j => G j ∩ H0 = X)).card * k := by simp
        _ = k * (A.filter (fun j => G j ∩ H0 = X)).card := Nat.mul_comm ..
    dsimp only [dv]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    have hF' : (∑ v : Fin K, (fv v X : Int)) = (k : Int) * (fX X : Int) := by exact_mod_cast hsumF
    have hG' : (∑ v : Fin K, (gv v X : Int)) = (k : Int) * (gX X : Int) := by exact_mod_cast hsumG
    rw [hF', hG']
    have hm := hmob_fg X hX
    rw [hΔ1, mul_one] at hm
    have hsq : (-1 : Int) ^ (r - X.card) * (-1 : Int) ^ (r - X.card) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : Int) ^ (r - X.card) * ((k : Int) * (fX X : Int) - (k : Int) * (gX X : Int))
        = (k : Int) * ((-1 : Int) ^ (r - X.card) * ((fX X : Int) - (gX X : Int))) := by ring
      _ = (k : Int) * ((-1 : Int) ^ (r - X.card) * (-1 : Int) ^ (r - X.card)) := by rw [hm]
      _ = (k : Int) := by rw [hsq, mul_one]
  have hdv_in_H0 : ∀ a ∈ H0, ∀ X ∈ H0.powerset, dv a X = if a ∈ X then 1 else 0 := by
    intro a ha X hX
    have hfa : fv a X = if a ∈ X then fX X else 0 := by
      dsimp only [fv, fX]
      by_cases haX : a ∈ X
      · simp only [haX, ↓reduceIte]; congr 1; ext j
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, (Finset.mem_inter.mp (h2 ▸ haX)).1⟩⟩
      · simp only [haX, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ ⟨h2, haj⟩; exact haX (h2 ▸ Finset.mem_inter.mpr ⟨haj, ha⟩)
    have hga : gv a X = if a ∈ X then gX X else 0 := by
      dsimp only [gv, gX]
      by_cases haX : a ∈ X
      · simp only [haX, ↓reduceIte]; congr 1; ext j
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, (Finset.mem_inter.mp (h2 ▸ haX)).1⟩⟩
      · simp only [haX, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ ⟨h2, haj⟩; exact haX (h2 ▸ Finset.mem_inter.mpr ⟨haj, ha⟩)
    have hm := hmob_fg X hX
    rw [hΔ1, mul_one] at hm
    have hsq : (-1 : Int) ^ (r - X.card) * (-1 : Int) ^ (r - X.card) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    dsimp only [dv]
    rw [hfa, hga]
    by_cases haX : a ∈ X
    · simp only [haX, ↓reduceIte, hm, hsq]
    · simp [haX]

  have hex_partner : ∀ a ∈ H0, ∃ v : Fin K, v ∉ H0 ∧ (∀ X ∈ H0.powerset, dv v X = if a ∉ X then 1 else 0) ∧ sig v a = -1 := by
    intro a ha
    have hstep_sum : ∑ v ∈ (Finset.univ \ H0), sig v a = -1 := by
      have hH_er : H0.erase a ∈ H0.powerset := Finset.mem_powerset.mpr (Finset.erase_subset ..)
      have h1 := hsum_all_dv H0 (Finset.mem_powerset.mpr (subset_refl _))
      have h2 := hsum_all_dv (H0.erase a) hH_er
      have hsplit : ∀ X ∈ H0.powerset,
          (∑ v : Fin K, dv v X) = (∑ v ∈ H0, dv v X) + (∑ v ∈ (Finset.univ \ H0), dv v X) := by
        intro X _
        rw [← Finset.sum_union Finset.disjoint_sdiff]
        congr 1; ext v; simp [or_comm, em]
      rw [hsplit H0 (Finset.mem_powerset.mpr (subset_refl _))] at h1
      rw [hsplit (H0.erase a) hH_er] at h2
      have hH0_1 : ∑ v ∈ H0, dv v H0 = (r : Int) := by
        have : ∑ v ∈ H0, dv v H0 = ∑ v ∈ H0, (1 : Int) :=
          Finset.sum_congr rfl (fun v hv => by rw [hdv_in_H0 v hv H0 (Finset.mem_powerset.mpr (subset_refl _)), if_pos hv])
        rw [this]; simp [hH0card]
      have hH0_2 : ∑ v ∈ H0, dv v (H0.erase a) = (r : Int) - 1 := by
        have : ∑ v ∈ H0, dv v (H0.erase a) = ∑ v ∈ H0, if v = a then (0 : Int) else 1 := by
          apply Finset.sum_congr rfl; intro v hv
          rw [hdv_in_H0 v hv (H0.erase a) hH_er]
          by_cases hva : v = a <;> simp [hva, hv]
        rw [this, Finset.sum_ite, Finset.sum_const_zero, zero_add]
        have hfilt : H0.filter (fun v => v ≠ a) = H0.erase a := by ext v; simp [and_comm]
        rw [hfilt, Finset.sum_const, Finset.card_erase_of_mem ha, hH0card]
        simp; omega
      have hdiff_out : (∑ v ∈ (Finset.univ \ H0), (dv v H0 - dv v (H0.erase a))) = -1 := by
        rw [Finset.sum_sub_distrib]; linarith
      rw [← hdiff_out]
      apply Finset.sum_congr rfl
      intro v hv
      have hv0 : v ∉ H0 := (Finset.mem_sdiff.mp hv).2
      have hst := hdv_step v hv0 a ha (H0.erase a) hH_er (Finset.notMem_erase a H0)
      rw [Finset.insert_erase ha] at hst
      exact hst.symm
    by_contra hno
    push_neg at hno
    have hnonneg : ∀ v ∈ (Finset.univ \ H0), 0 ≤ sig v a := by
      intro v hv
      have hv0 : v ∉ H0 := (Finset.mem_sdiff.mp hv).2
      rcases hdv_bool v hv0 with h0 | h1 | ⟨b, hb, _, hsig⟩ | ⟨b, hb, hdv_eq, hsig⟩
      · have hst := hdv_step v hv0 a ha (H0.erase a) (Finset.mem_powerset.mpr (Finset.erase_subset ..)) (Finset.notMem_erase a H0)
        rw [Finset.insert_erase ha, h0 H0 (Finset.mem_powerset.mpr (subset_refl _)),
            h0 (H0.erase a) (Finset.mem_powerset.mpr (Finset.erase_subset ..))] at hst
        omega
      · have hst := hdv_step v hv0 a ha (H0.erase a) (Finset.mem_powerset.mpr (Finset.erase_subset ..)) (Finset.notMem_erase a H0)
        rw [Finset.insert_erase ha, h1 H0 (Finset.mem_powerset.mpr (subset_refl _)),
            h1 (H0.erase a) (Finset.mem_powerset.mpr (Finset.erase_subset ..))] at hst
        omega
      · by_cases hab : a = b
        · subst hab; omega
        · have : sig v a = 0 := by
            by_contra hnz; exact hab (hsig_uniq v hv0 a ha b hb hnz (by omega))
          omega
      · by_cases hab : a = b
        · subst hab; exact absurd hsig (hno v hv0 hdv_eq)
        · have : sig v a = 0 := by
            by_contra hnz; exact hab (hsig_uniq v hv0 a ha b hb hnz (by omega))
          omega
    have hge0 : 0 ≤ ∑ v ∈ (Finset.univ \ H0), sig v a := Finset.sum_nonneg hnonneg
    linarith

  have hEquiv : Nonempty (Fin r ≃ H0) := by
    rw [← Fintype.card_eq, Fintype.card_fin, Fintype.card_coe, hH0card]
  obtain ⟨enumH0⟩ := hEquiv
  choose partner hpart_out hpart_dv hpart_sig using hex_partner
  let efun : Fin r × Bool → Fin K := fun p =>
    if p.2 then partner (enumH0 p.1).val (enumH0 p.1).prop else (enumH0 p.1).val
  have he_inj : Function.Injective efun := by
    intro ⟨i1, b1⟩ ⟨i2, b2⟩ heq
    cases b1 <;> cases b2
    · simp only [efun, Bool.false_eq_true, ↓reduceIte] at heq
      have : enumH0 i1 = enumH0 i2 := Subtype.ext heq
      rw [enumH0.injective this]
    · simp only [efun, Bool.false_eq_true, ↓reduceIte] at heq
      exact absurd (heq ▸ (enumH0 i1).prop) (hpart_out _ (enumH0 i2).prop)
    · simp only [efun, Bool.false_eq_true, ↓reduceIte] at heq
      exact absurd (heq.symm ▸ (enumH0 i2).prop) (hpart_out _ (enumH0 i1).prop)
    · simp only [efun, ↓reduceIte] at heq
      have haeq : (enumH0 i1).val = (enumH0 i2).val := by
        apply hsig_uniq (partner (enumH0 i1).val (enumH0 i1).prop) (hpart_out _ (enumH0 i1).prop)
          (enumH0 i1).val (enumH0 i1).prop (enumH0 i2).val (enumH0 i2).prop
        · rw [hpart_sig _ (enumH0 i1).prop]; norm_num
        · rw [heq, hpart_sig _ (enumH0 i2).prop]; norm_num
      have : enumH0 i1 = enumH0 i2 := Subtype.ext haeq
      rw [enumH0.injective this]
  let e : (Fin r × Bool) ↪ Fin K := ⟨efun, he_inj⟩

  obtain ⟨sStar, hStarEq⟩ := hmiss e
  let U : Finset (Fin K) := Finset.univ.image e
  let Hs : (Fin r → Bool) → Finset (Fin K) := fun t => Finset.univ.image (fun i : Fin r => e (i, t i))
  let HStar := Hs sStar
  have hHs_sub_U : ∀ t, Hs t ⊆ U := by
    intro t x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem e (Finset.mem_univ (i, t i))
  have hHs_card : ∀ t, (Hs t).card = r := by
    intro t
    rw [Finset.card_image_of_injective _ (fun i1 i2 h => (Prod.mk.inj (e.injective h)).1), Finset.card_univ, Fintype.card_fin]
  have hHs_inj : Function.Injective Hs := by
    intro t1 t2 heq
    funext i
    have hmem : e (i, t1 i) ∈ Hs t2 := heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    have hp := Prod.mk.inj (e.injective hj)
    have hji : j = i := hp.1
    subst hji
    exact hp.2.symm

  let tOfX : Finset (Fin K) → (Fin r → Bool) := fun X i => decide ((enumH0 i).val ∉ X)
  have htOfX_inter : ∀ X ∈ H0.powerset, Hs (tOfX X) ∩ H0 = X := by
    intro X hX
    ext x
    simp only [Finset.mem_inter, Hs, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl⟩, hxH0⟩
      dsimp only [e, efun, Function.Embedding.coeFn_mk, tOfX] at hxH0 ⊢
      by_cases hi : (enumH0 i).val ∈ X
      · simp [hi]
      · simp only [hi, not_false_eq_true, decide_true, ↓reduceIte] at hxH0
        exact absurd hxH0 (hpart_out _ (enumH0 i).prop)
    · intro hxX
      have hxH0 : x ∈ H0 := Finset.mem_powerset.mp hX hxX
      refine ⟨⟨enumH0.symm ⟨x, hxH0⟩, ?_⟩, hxH0⟩
      have heq : (enumH0 (enumH0.symm ⟨x, hxH0⟩)).val = x := congrArg Subtype.val (enumH0.apply_symm_apply _)
      dsimp only [e, efun, Function.Embedding.coeFn_mk, tOfX]
      simp [heq, hxX]

  let mU : Finset (Fin K) → Int := fun Y =>
    ((A.filter (fun j => F j ∩ U = Y)).card : Int) - ((A.filter (fun j => G j ∩ U = Y)).card : Int)
  let tSign : (Fin r → Bool) → Int := fun t => (-1 : Int) ^ ((Finset.univ.filter (fun i : Fin r => t i = true)).card)
  let mClean : Finset (Fin K) → Int := fun Y =>
    ∑ t : Fin r → Bool, if Y = Hs t then tSign t else 0
  let ρ : Finset (Fin K) → Int := fun Y => mU Y - mClean Y

  have hmU_sum : ∀ S ∈ U.powerset, ∑ Y ∈ U.powerset.filter (fun Y => S ⊆ Y), mU Y = NF S - NG S := by
    intro S hS
    have hSsub : S ⊆ U := Finset.mem_powerset.mp hS
    dsimp only [mU, NF, NG]
    rw [Finset.sum_sub_distrib]
    congr 1
    · norm_cast; rw [← Finset.card_biUnion]
      · congr 1; ext j
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun ⟨Y, ⟨_, hSY⟩, hjA, hjY⟩ => ⟨hjA, hSY.trans (hjY ▸ Finset.inter_subset_left)⟩,
               fun ⟨hjA, hSj⟩ => ⟨F j ∩ U, ⟨Finset.inter_subset_right, Finset.subset_inter hSj hSsub⟩, hjA, rfl⟩⟩
      · intro Y1 _ Y2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro j h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    · norm_cast; rw [← Finset.card_biUnion]
      · congr 1; ext j
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun ⟨Y, ⟨_, hSY⟩, hjA, hjY⟩ => ⟨hjA, hSY.trans (hjY ▸ Finset.inter_subset_left)⟩,
               fun ⟨hjA, hSj⟩ => ⟨G j ∩ U, ⟨Finset.inter_subset_right, Finset.subset_inter hSj hSsub⟩, hjA, rfl⟩⟩
      · intro Y1 _ Y2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro j h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hmClean_sum : ∀ S ∈ U.powerset,
      ∑ Y ∈ U.powerset.filter (fun Y => S ⊆ Y), mClean Y =
      ∑ t : Fin r → Bool, if S ⊆ Hs t then tSign t else 0 := by
    intro S _
    dsimp only [mClean]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    by_cases hSt : S ⊆ Hs t
    · simp only [hSt, ↓reduceIte]
      rw [Finset.sum_eq_single (Hs t)]
      · simp
      · intro Y _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hHs_sub_U t), hSt⟩) hnot
    · simp only [hSt, ↓reduceIte]
      apply Finset.sum_eq_zero; intro Y hY
      have hSY : S ⊆ Y := (Finset.mem_filter.mp hY).2
      have hne : Y ≠ Hs t := fun h => hSt (h ▸ hSY)
      simp [hne]
  have hmClean_lt : ∀ S ∈ U.powerset, S.card < r →
      ∑ Y ∈ U.powerset.filter (fun Y => S ⊆ Y), mClean Y = 0 := by
    intro S hS hSlt
    rw [hmClean_sum S hS]

    have hex_coord : ∃ i0 : Fin r, e (i0, false) ∉ S ∧ e (i0, true) ∉ S := by
      by_contra hno; push_neg at hno
      have hcard_ge : r ≤ S.card := by
        let f : Fin r → Fin K := fun i => if e (i, false) ∈ S then e (i, false) else e (i, true)
        have hf_mem : ∀ i : Fin r, f i ∈ S := fun i => by
          dsimp only [f]; split_ifs with h1
          · exact h1
          · exact hno i h1
        have hf_inj : Function.Injective f := by
          intro i1 i2 heq
          dsimp only [f] at heq
          split_ifs at heq <;> exact (Prod.mk.inj (e.injective heq)).1
        calc r = (Finset.univ : Finset (Fin r)).card := by simp
          _ = ((Finset.univ : Finset (Fin r)).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
          _ ≤ S.card := Finset.card_le_card (by intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hf_mem i)
      omega
    obtain ⟨i0, hf0, ht0⟩ := hex_coord
    let flip : (Fin r → Bool) → (Fin r → Bool) := fun t => Function.update t i0 !(t i0)
    have hflip_inv : ∀ t, flip (flip t) = t := fun t => by
      funext i; dsimp only [flip]; by_cases h : i = i0 <;> simp [h]
    have hflip_sub : ∀ t, S ⊆ Hs (flip t) ↔ S ⊆ Hs t := by
      intro t
      have hsym : ∀ u, S ⊆ Hs u → S ⊆ Hs (flip u) := by
        intro u hSu x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hSu hx)
        have hne : i ≠ i0 := by
          intro heq; subst heq
          cases hu : u i <;> rw [hu] at hx
          · exact hf0 hx
          · exact ht0 hx
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
        simp [flip, hne]
      exact ⟨fun h => hflip_inv t ▸ hsym (flip t) h, hsym t⟩
    have hflip_sign : ∀ t, tSign (flip t) = -tSign t := by
      intro t
      dsimp only [tSign]
      let A1 := Finset.univ.filter (fun i : Fin r => t i = true)
      let A2 := Finset.univ.filter (fun i : Fin r => flip t i = true)
      by_cases hti : t i0 = true
      · have hA2 : A2 = A1.erase i0 := by
          ext i; simp only [A2, A1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, flip]
          by_cases h : i = i0 <;> simp [h, hti]
        have hi0A1 : i0 ∈ A1 := by simp [A1, hti]
        have hpos : 1 ≤ A1.card := Finset.card_pos.mpr ⟨i0, hi0A1⟩
        change (-1 : Int) ^ A2.card = -((-1 : Int) ^ A1.card)
        rw [hA2, Finset.card_erase_of_mem hi0A1]
        have hA1c : A1.card = (A1.card - 1) + 1 := by omega
        conv_rhs => rw [hA1c, pow_succ]
        ring
      · have htiF : t i0 = false := Bool.eq_false_iff.mpr hti
        have hA2 : A2 = insert i0 A1 := by
          ext i; simp only [A2, A1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, flip]
          by_cases h : i = i0 <;> simp [h, htiF]
        have hi0A1 : i0 ∉ A1 := by simp [A1, htiF]
        change (-1 : Int) ^ A2.card = -((-1 : Int) ^ A1.card)
        rw [hA2, Finset.card_insert_of_notMem hi0A1, pow_succ]
        ring
    let g : (Fin r → Bool) → Int := fun t => if S ⊆ Hs t then tSign t else 0
    have hg_flip : ∀ t, g (flip t) = -g t := fun t => by
      dsimp only [g]
      by_cases hS : S ⊆ Hs t
      · have hSf : S ⊆ Hs (flip t) := (hflip_sub t).mpr hS
        rw [if_pos hSf, if_pos hS, hflip_sign t]
      · have hSf : ¬ (S ⊆ Hs (flip t)) := fun h => hS ((hflip_sub t).mp h)
        rw [if_neg hSf, if_neg hS, neg_zero]
    have hsum_flip : ∑ t : Fin r → Bool, g (flip t) = ∑ t : Fin r → Bool, g t :=
      Fintype.sum_equiv (Equiv.ofBijective flip ⟨Function.LeftInverse.injective hflip_inv,
        Function.RightInverse.surjective hflip_inv⟩) _ _ (fun _ => rfl)
    have hsum_neg : ∑ t : Fin r → Bool, g (flip t) = -(∑ t : Fin r → Bool, g t) := by
      simp only [hg_flip, Finset.sum_neg_distrib]
    linarith
  have hρ_lt : ∀ S ∈ U.powerset, S.card < r →
      ∑ Y ∈ U.powerset.filter (fun Y => S ⊆ Y), ρ Y = 0 := by
    intro S hS hSlt
    dsimp only [ρ]
    rw [Finset.sum_sub_distrib, hmU_sum S hS, hmClean_lt S hS hSlt, sub_zero]
    have := hbef S hSlt
    dsimp only [NF, NG]; rw [this]; simp

  have hρ_HStar : ∑ Y ∈ U.powerset.filter (fun Y => HStar ⊆ Y), ρ Y = -tSign sStar := by
    dsimp only [ρ]
    have hHSU : HStar ∈ U.powerset := Finset.mem_powerset.mpr (hHs_sub_U sStar)
    rw [Finset.sum_sub_distrib, hmU_sum HStar hHSU, hmClean_sum HStar hHSU]
    have h0 : NF HStar - NG HStar = 0 := by
      dsimp only [NF, NG, HStar, Hs] at hStarEq ⊢
      rw [hStarEq]; simp
    rw [h0, zero_sub]
    congr 1
    rw [Finset.sum_eq_single sStar]
    · simp [HStar]
    · intro t _ hne
      have hnot : ¬ (HStar ⊆ Hs t) := fun hsub =>
        hne (hHs_inj (Finset.eq_of_subset_of_card_le hsub (by rw [hHs_card, hHs_card])).symm)
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ sStar) h
  let ρBar : Finset (Fin K) → Int := fun Z =>
    ∑ Y ∈ U.powerset.filter (fun Y => Y ∩ HStar = Z), ρ Y
  have hρBar_mob : ∀ Z ∈ HStar.powerset, ρBar Z = (-1 : Int) ^ (r - Z.card) * (-tSign sStar) := by
    intro Z hZ
    have hN : ∀ S ∈ HStar.powerset,
        (∑ W ∈ HStar.powerset.filter (fun W => S ⊆ W), ρBar W) =
        ∑ Y ∈ U.powerset.filter (fun Y => S ⊆ Y), ρ Y := by
      intro S hS
      have hSsub : S ⊆ HStar := Finset.mem_powerset.mp hS
      dsimp only [ρBar]
      rw [← Finset.sum_biUnion]
      · congr 1; ext Y
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨W, ⟨_, hSW⟩, hYU, hYW⟩
          exact ⟨hYU, hSW.trans (hYW ▸ Finset.inter_subset_left)⟩
        · rintro ⟨hYU, hSY⟩
          exact ⟨Y ∩ HStar, ⟨Finset.inter_subset_right, Finset.subset_inter hSY hSsub⟩, hYU, rfl⟩
      · intro W1 _ W2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro Y h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hm := mobius_finset HStar ρBar Z hZ
    rw [hm]
    have hterm : ∀ S ∈ HStar.powerset.filter (fun S => Z ⊆ S),
        (-1 : Int) ^ (S.card - Z.card) * (∑ W ∈ HStar.powerset.filter (fun W => S ⊆ W), ρBar W) =
        if S = HStar then (-1 : Int) ^ (r - Z.card) * (-tSign sStar) else 0 := by
      intro S hS
      have hSP : S ∈ HStar.powerset := (Finset.mem_filter.mp hS).1
      rw [hN S hSP]
      by_cases hSe : S = HStar
      · subst hSe; simp only [↓reduceIte, hρ_HStar]; rw [hHs_card sStar]
      · simp only [hSe, ↓reduceIte]
        have hSlt : S.card < r := by
          rw [← hHs_card sStar]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hSP, hSe⟩)
        have hSU : S ∈ U.powerset := Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hSP).trans (hHs_sub_U sStar))
        rw [hρ_lt S hSU hSlt, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    simp [Finset.mem_powerset.mp hZ]
  have hL1_ge : (2 * h : Int) ≤ ∑ Y ∈ U.powerset, |ρ Y| := by
    have hcard_HStar : (HStar.powerset.card : Int) = 2 * h := by
      rw [Finset.card_powerset, hHs_card]
      dsimp only [h]
      have : 2 * 2 ^ (r - 1) = 2 ^ r := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      exact_mod_cast this.symm
    have hpart_U : U.powerset = HStar.powerset.biUnion (fun Z => U.powerset.filter (fun Y => Y ∩ HStar = Z)) := by
      ext Y; simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hYU => ⟨Y ∩ HStar, Finset.inter_subset_right, hYU, rfl⟩, fun ⟨_, _, hYU, _⟩ => hYU⟩
    have hdisj_U : (HStar.powerset : Set (Finset (Fin K))).PairwiseDisjoint
        (fun Z => U.powerset.filter (fun Y => Y ∩ HStar = Z)) := by
      intro Z1 _ Z2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro Y h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    calc (2 * h : Int) = ∑ _Z ∈ HStar.powerset, (1 : Int) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_HStar]
      _ = ∑ Z ∈ HStar.powerset, |ρBar Z| := by
            apply Finset.sum_congr rfl; intro Z hZ
            rw [hρBar_mob Z hZ, abs_mul, abs_neg]
            have h1 : |(-1 : Int) ^ (r - Z.card)| = 1 := by
              rcases neg_one_pow_eq_or Int (r - Z.card) with h | h <;> rw [h] <;> simp
            have h2 : |tSign sStar| = 1 := by
              dsimp only [tSign]
              rcases neg_one_pow_eq_or Int _ with h | h <;> rw [h] <;> simp
            rw [h1, h2]; simp
      _ ≤ ∑ Z ∈ HStar.powerset, ∑ Y ∈ U.powerset.filter (fun Y => Y ∩ HStar = Z), |ρ Y| :=
            Finset.sum_le_sum (fun Z _ => Finset.abs_sum_le_sum_abs ..)
      _ = ∑ Y ∈ U.powerset, |ρ Y| := by rw [← Finset.sum_biUnion hdisj_U, ← hpart_U]

  have hH0_sub_U : H0 ⊆ U := by
    intro a ha
    refine Finset.mem_image.mpr ⟨(enumH0.symm ⟨a, ha⟩, false), Finset.mem_univ _, ?_⟩
    dsimp only [e, efun, Function.Embedding.coeFn_mk]
    simp
  have hL1_le : ∑ Y ∈ U.powerset, |ρ Y| ≤ 4 * (s : Int) := by
    have hpart_H0 : U.powerset = H0.powerset.biUnion (fun X => U.powerset.filter (fun Y => Y ∩ H0 = X)) := by
      ext Y; simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hYU => ⟨Y ∩ H0, Finset.inter_subset_right, hYU, rfl⟩, fun ⟨_, _, hYU, _⟩ => hYU⟩
    have hdisj_H0 : (H0.powerset : Set (Finset (Fin K))).PairwiseDisjoint
        (fun X => U.powerset.filter (fun Y => Y ∩ H0 = X)) := by
      intro X1 _ X2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro Y h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart_H0, Finset.sum_biUnion hdisj_H0]
    have h4s : (4 * (s : Int)) = ∑ X ∈ H0.powerset, 4 * (uX X : Int) := by
      dsimp only [s]; rw [Nat.cast_sum, Finset.mul_sum]
    rw [h4s]
    apply Finset.sum_le_sum
    intro X hX
    have hXsub : X ⊆ H0 := Finset.mem_powerset.mp hX
    have hsign_tOfX : tSign (tOfX X) = (-1 : Int) ^ (r - X.card) := by
      dsimp only [tSign, tOfX]
      congr 1
      have hcard_eq : (Finset.univ.filter (fun i : Fin r => decide ((enumH0 i).val ∉ X) = true)).card =
          (H0 \ X).card := by
        apply Finset.card_bij (fun i _ => (enumH0 i).val)
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi
          exact Finset.mem_sdiff.mpr ⟨(enumH0 i).prop, hi⟩
        · intro i1 _ i2 _ heq; exact enumH0.injective (Subtype.ext heq)
        · intro a ha
          have haH := (Finset.mem_sdiff.mp ha).1
          have haX := (Finset.mem_sdiff.mp ha).2
          refine ⟨enumH0.symm ⟨a, haH⟩, ?_, congrArg Subtype.val (enumH0.apply_symm_apply _)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          rwa [show (enumH0 (enumH0.symm ⟨a, haH⟩)).val = a from congrArg Subtype.val (enumH0.apply_symm_apply _)]
      rw [hcard_eq, Finset.card_sdiff_of_subset hXsub, hH0card]
    have hmClean_on_X : ∀ Y ∈ U.powerset.filter (fun Y => Y ∩ H0 = X),
        mClean Y = if Y = Hs (tOfX X) then (-1 : Int) ^ (r - X.card) else 0 := by
      intro Y hY
      have hYX : Y ∩ H0 = X := (Finset.mem_filter.mp hY).2
      dsimp only [mClean]
      by_cases hYeq : Y = Hs (tOfX X)
      · subst hYeq; simp only [↓reduceIte]
        rw [Finset.sum_eq_single (tOfX X)]
        · simp [hsign_tOfX]
        · intro t _ hne; simp only [ite_eq_right_iff]; intro heq; exact absurd (hHs_inj heq.symm) hne
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hYeq, ↓reduceIte]
        apply Finset.sum_eq_zero; intro t _
        have hne : Y ≠ Hs t := by
          intro h; subst h
          have ht_eq : t = tOfX X := by
            funext i
            dsimp only [tOfX]
            by_cases hi : (enumH0 i).val ∈ X
            · simp only [hi, not_true_eq_false, decide_false]
              rw [← hYX] at hi
              have hmem := (Finset.mem_inter.mp hi).1
              obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
              have heq_e : e (j, t j) = e (i, false) := by simpa [e, efun] using hj
              have hp := Prod.mk.inj (e.injective heq_e)
              have hj' : j = i := hp.1
              subst hj'; exact hp.2
            · simp only [hi, not_false_eq_true, decide_true]
              by_contra hF
              have htf : t i = false := Bool.eq_false_iff.mpr hF
              have hmem : (enumH0 i).val ∈ Hs t := by
                refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
                simp [e, efun, htf]
              exact hi (hYX ▸ Finset.mem_inter.mpr ⟨hmem, (enumH0 i).prop⟩)
          exact hYeq (by rw [ht_eq])
        simp [hne]
    by_cases hu0 : uX X = 0
    ·
      rw [hu0, Nat.cast_zero, mul_zero]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro Y hY
      have hYU : Y ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hY).1
      have hYX : Y ∩ H0 = X := (Finset.mem_filter.mp hY).2
      have hf := hfX_eq X hX
      have hg := hgX_eq X hX
      rw [hu0] at hf hg
      have hclean_match : ∀ (Z : Finset (Fin K)), Z ∩ H0 = X →
          (∀ i : Fin r, partner (enumH0 i).val (enumH0 i).prop ∈ Z ↔ (enumH0 i).val ∉ X) →
          Z ∩ U = Hs (tOfX X) := by
        intro Z hZH hZp
        ext x
        simp only [Finset.mem_inter, Hs, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hxZ, hxU⟩
          obtain ⟨⟨i, b⟩, _, rfl⟩ := Finset.mem_image.mp hxU
          refine ⟨i, ?_⟩
          cases b
          · dsimp only [e, efun, Function.Embedding.coeFn_mk] at hxZ ⊢
            have hiX : (enumH0 i).val ∈ X := hZH ▸ Finset.mem_inter.mpr ⟨hxZ, (enumH0 i).prop⟩
            simp [tOfX, hiX]
          · dsimp only [e, efun, Function.Embedding.coeFn_mk] at hxZ ⊢
            have hiX : (enumH0 i).val ∉ X := (hZp i).mp hxZ
            simp [tOfX, hiX]
        · rintro ⟨i, rfl⟩
          refine ⟨?_, Finset.mem_image_of_mem e (Finset.mem_univ _)⟩
          dsimp only [e, efun, Function.Embedding.coeFn_mk, tOfX]
          by_cases hi : (enumH0 i).val ∈ X
          · simp only [hi, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact (Finset.mem_inter.mp (hZH.symm ▸ hi)).1
          · simp only [hi, not_false_eq_true, decide_true, ↓reduceIte]
            exact (hZp i).mpr hi
      dsimp only [ρ]
      rw [hmClean_on_X Y hY]
      by_cases hE : Even (r - X.card)
      · simp only [hE, ↓reduceIte] at hf hg
        have hG0 : (A.filter (fun j => G j ∩ U = Y)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j hjA hGjU
          have hGjX : G j ∩ H0 = X := by
            rw [← hYX, ← hGjU, Finset.inter_assoc, Finset.inter_eq_right.mpr hH0_sub_U]
          have hpos : 0 < gX X := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjA, hGjX⟩⟩
          omega
        obtain ⟨j0, hj0⟩ := Finset.card_eq_one.mp hf
        have hj0_mem : j0 ∈ A.filter (fun j => F j ∩ H0 = X) := hj0 ▸ Finset.mem_singleton_self j0
        have hj0A : j0 ∈ A := (Finset.mem_filter.mp hj0_mem).1
        have hj0X : F j0 ∩ H0 = X := (Finset.mem_filter.mp hj0_mem).2
        have hj0p : ∀ i : Fin r, partner (enumH0 i).val (enumH0 i).prop ∈ F j0 ↔ (enumH0 i).val ∉ X := by
          intro i
          let v := partner (enumH0 i).val (enumH0 i).prop
          have hdv_v := hpart_dv (enumH0 i).val (enumH0 i).prop X hX
          have hgv0 : gv v X = 0 := by
            have hle : gv v X ≤ gX X := Finset.card_le_card (fun j hj => by
              simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.1⟩)
            omega
          have hfv_eq : (fv v X : Int) = if (enumH0 i).val ∉ X then 1 else 0 := by
            dsimp only [dv] at hdv_v
            rw [Even.neg_one_pow hE, one_mul, hgv0] at hdv_v
            simpa using hdv_v
          have hfv_mem : fv v X = if v ∈ F j0 then 1 else 0 := by
            dsimp only [fv]
            have hfilt : A.filter (fun j => F j ∩ H0 = X ∧ v ∈ F j) =
                (A.filter (fun j => F j ∩ H0 = X)).filter (fun j => v ∈ F j) := by
              rw [Finset.filter_filter]
            rw [hfilt, hj0, Finset.filter_singleton]
            split_ifs <;> simp
          by_cases hi : (enumH0 i).val ∉ X
          · simp only [hi, ↓reduceIte] at hfv_eq
            have hfv1 : fv v X = 1 := by exact_mod_cast hfv_eq
            rw [hfv_mem] at hfv1
            by_cases hvj : v ∈ F j0
            · exact ⟨fun _ => hi, fun _ => hvj⟩
            · simp [hvj] at hfv1
          · simp only [hi, ↓reduceIte] at hfv_eq
            have hfv0 : fv v X = 0 := by exact_mod_cast hfv_eq
            rw [hfv_mem] at hfv0
            by_cases hvj : v ∈ F j0
            · simp [hvj] at hfv0
            · exact ⟨fun h => absurd h hvj, fun h => absurd h hi⟩
        have hj0U : F j0 ∩ U = Hs (tOfX X) := hclean_match (F j0) hj0X hj0p
        have hF_card : (A.filter (fun j => F j ∩ U = Y)).card = if Y = Hs (tOfX X) then 1 else 0 := by
          have hsub : A.filter (fun j => F j ∩ U = Y) ⊆ A.filter (fun j => F j ∩ H0 = X) := by
            intro j hj; simp only [Finset.mem_filter] at hj ⊢
            exact ⟨hj.1, by rw [← hYX, ← hj.2, Finset.inter_assoc, Finset.inter_eq_right.mpr hH0_sub_U]⟩
          by_cases hYe : Y = Hs (tOfX X)
          · subst hYe; simp only [↓reduceIte]
            have heq : A.filter (fun j => F j ∩ U = Hs (tOfX X)) = {j0} := by
              ext j; constructor
              · intro hj; exact hj0 ▸ hsub hj
              · intro hj; rw [Finset.mem_singleton.mp hj]; exact Finset.mem_filter.mpr ⟨hj0A, hj0U⟩
            rw [heq]; simp
          · simp only [hYe, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro j hjA hjU
            have hj_mem : j ∈ ({j0} : Finset (Fin P)) := hj0 ▸ hsub (Finset.mem_filter.mpr ⟨hjA, hjU⟩)
            rw [Finset.mem_singleton.mp hj_mem] at hjU
            exact hYe (hjU.symm.trans hj0U)
        dsimp only [mU]
        rw [hF_card, hG0, Even.neg_one_pow hE]
        split_ifs <;> simp
      · have hO : Odd (r - X.card) := Nat.not_even_iff_odd.mp hE
        simp only [hE, ↓reduceIte] at hf hg
        have hF0 : (A.filter (fun j => F j ∩ U = Y)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j hjA hFjU
          have hFjX : F j ∩ H0 = X := by
            rw [← hYX, ← hFjU, Finset.inter_assoc, Finset.inter_eq_right.mpr hH0_sub_U]
          have hpos : 0 < fX X := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjA, hFjX⟩⟩
          omega
        obtain ⟨j0, hj0⟩ := Finset.card_eq_one.mp hg
        have hj0_mem : j0 ∈ A.filter (fun j => G j ∩ H0 = X) := hj0 ▸ Finset.mem_singleton_self j0
        have hj0A : j0 ∈ A := (Finset.mem_filter.mp hj0_mem).1
        have hj0X : G j0 ∩ H0 = X := (Finset.mem_filter.mp hj0_mem).2
        have hj0p : ∀ i : Fin r, partner (enumH0 i).val (enumH0 i).prop ∈ G j0 ↔ (enumH0 i).val ∉ X := by
          intro i
          let v := partner (enumH0 i).val (enumH0 i).prop
          have hdv_v := hpart_dv (enumH0 i).val (enumH0 i).prop X hX
          have hfv0 : fv v X = 0 := by
            have hle : fv v X ≤ fX X := Finset.card_le_card (fun j hj => by
              simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.1⟩)
            omega
          have hgv_eq : (gv v X : Int) = if (enumH0 i).val ∉ X then 1 else 0 := by
            dsimp only [dv] at hdv_v
            rw [Odd.neg_one_pow hO, hfv0] at hdv_v
            simpa using hdv_v
          have hgv_mem : gv v X = if v ∈ G j0 then 1 else 0 := by
            dsimp only [gv]
            have hfilt : A.filter (fun j => G j ∩ H0 = X ∧ v ∈ G j) =
                (A.filter (fun j => G j ∩ H0 = X)).filter (fun j => v ∈ G j) := by
              rw [Finset.filter_filter]
            rw [hfilt, hj0, Finset.filter_singleton]
            split_ifs <;> simp
          by_cases hi : (enumH0 i).val ∉ X
          · simp only [hi, ↓reduceIte] at hgv_eq
            have hgv1 : gv v X = 1 := by exact_mod_cast hgv_eq
            rw [hgv_mem] at hgv1
            by_cases hvj : v ∈ G j0
            · exact ⟨fun _ => hi, fun _ => hvj⟩
            · simp [hvj] at hgv1
          · simp only [hi, ↓reduceIte] at hgv_eq
            have hgv0 : gv v X = 0 := by exact_mod_cast hgv_eq
            rw [hgv_mem] at hgv0
            by_cases hvj : v ∈ G j0
            · simp [hvj] at hgv0
            · exact ⟨fun h => absurd h hvj, fun h => absurd h hi⟩
        have hj0U : G j0 ∩ U = Hs (tOfX X) := hclean_match (G j0) hj0X hj0p
        have hG_card : (A.filter (fun j => G j ∩ U = Y)).card = if Y = Hs (tOfX X) then 1 else 0 := by
          have hsub : A.filter (fun j => G j ∩ U = Y) ⊆ A.filter (fun j => G j ∩ H0 = X) := by
            intro j hj; simp only [Finset.mem_filter] at hj ⊢
            exact ⟨hj.1, by rw [← hYX, ← hj.2, Finset.inter_assoc, Finset.inter_eq_right.mpr hH0_sub_U]⟩
          by_cases hYe : Y = Hs (tOfX X)
          · subst hYe; simp only [↓reduceIte]
            have heq : A.filter (fun j => G j ∩ U = Hs (tOfX X)) = {j0} := by
              ext j; constructor
              · intro hj; exact hj0 ▸ hsub hj
              · intro hj; rw [Finset.mem_singleton.mp hj]; exact Finset.mem_filter.mpr ⟨hj0A, hj0U⟩
            rw [heq]; simp
          · simp only [hYe, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro j hjA hjU
            have hj_mem : j ∈ ({j0} : Finset (Fin P)) := hj0 ▸ hsub (Finset.mem_filter.mpr ⟨hjA, hjU⟩)
            rw [Finset.mem_singleton.mp hj_mem] at hjU
            exact hYe (hjU.symm.trans hj0U)
        dsimp only [mU]
        rw [hF0, hG_card, Odd.neg_one_pow hO]
        split_ifs <;> simp
    ·
      have hu1 : 1 ≤ uX X := Nat.pos_of_ne_zero hu0
      have htri : ∑ Y ∈ U.powerset.filter (fun Y => Y ∩ H0 = X), |ρ Y| ≤
          (∑ Y ∈ U.powerset.filter (fun Y => Y ∩ H0 = X), |mU Y|) +
          (∑ Y ∈ U.powerset.filter (fun Y => Y ∩ H0 = X), |mClean Y|) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum (fun Y _ => abs_sub (mU Y) (mClean Y))
      have hmU_le : ∑ Y ∈ U.powerset.filter (fun Y => Y ∩ H0 = X), |mU Y| ≤ (fX X : Int) + (gX X : Int) := by
        have hstep : ∀ Y ∈ U.powerset.filter (fun Y => Y ∩ H0 = X),
            |mU Y| ≤ ((A.filter (fun j => F j ∩ U = Y)).card : Int) + ((A.filter (fun j => G j ∩ U = Y)).card : Int) := by
          intro Y _; dsimp only [mU]
          exact (abs_sub ..).trans (by simp)
        have hsum_F : ∑ Y ∈ U.powerset.filter (fun Y => Y ∩ H0 = X), (A.filter (fun j => F j ∩ U = Y)).card = fX X := by
          dsimp only [fX]
          rw [← Finset.card_biUnion]
          · congr 1; ext j
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
            constructor
            · rintro ⟨Y, ⟨_, hYX⟩, hjA, rfl⟩
              exact ⟨hjA, by rw [← hYX, Finset.inter_assoc, Finset.inter_eq_right.mpr hH0_sub_U]⟩
            · rintro ⟨hjA, hjX⟩
              exact ⟨F j ∩ U, ⟨Finset.inter_subset_right, by rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hH0_sub_U, hjX]⟩, hjA, rfl⟩
          · intro Y1 _ Y2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro j h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hsum_G : ∑ Y ∈ U.powerset.filter (fun Y => Y ∩ H0 = X), (A.filter (fun j => G j ∩ U = Y)).card = gX X := by
          dsimp only [gX]
          rw [← Finset.card_biUnion]
          · congr 1; ext j
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
            constructor
            · rintro ⟨Y, ⟨_, hYX⟩, hjA, rfl⟩
              exact ⟨hjA, by rw [← hYX, Finset.inter_assoc, Finset.inter_eq_right.mpr hH0_sub_U]⟩
            · rintro ⟨hjA, hjX⟩
              exact ⟨G j ∩ U, ⟨Finset.inter_subset_right, by rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hH0_sub_U, hjX]⟩, hjA, rfl⟩
          · intro Y1 _ Y2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro j h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        calc (∑ Y ∈ U.powerset.filter (fun Y => Y ∩ H0 = X), |mU Y|)
            ≤ ∑ Y ∈ U.powerset.filter (fun Y => Y ∩ H0 = X),
                (((A.filter (fun j => F j ∩ U = Y)).card : Int) + ((A.filter (fun j => G j ∩ U = Y)).card : Int)) :=
              Finset.sum_le_sum hstep
          _ = (fX X : Int) + (gX X : Int) := by
              rw [Finset.sum_add_distrib]; exact_mod_cast congrArg₂ (· + ·) hsum_F hsum_G
      have hmC_le : ∑ Y ∈ U.powerset.filter (fun Y => Y ∩ H0 = X), |mClean Y| ≤ 1 := by
        have h1 : ∑ Y ∈ U.powerset.filter (fun Y => Y ∩ H0 = X), |mClean Y| =
            ∑ Y ∈ U.powerset.filter (fun Y => Y ∩ H0 = X), if Y = Hs (tOfX X) then (1 : Int) else 0 := by
          apply Finset.sum_congr rfl; intro Y hY
          rw [hmClean_on_X Y hY]
          split_ifs
          · rcases neg_one_pow_eq_or Int (r - X.card) with h | h <;> rw [h] <;> simp
          · simp
        rw [h1, Finset.sum_ite_eq']
        split_ifs <;> omega
      have hfg_sum : fX X + gX X = 1 + 2 * uX X := by
        rw [hfX_eq X hX, hgX_eq X hX]; split_ifs <;> omega
      omega

  omega

set_option maxHeartbeats 400000 in
private theorem backward_construction {P K k r : Nat} (hr2 : 2 ≤ r) (hrk : r ≤ k) (hK : K = 2 * k + 1)
    (A : Finset (Fin P)) (hA : 3 * 2 ^ (r - 2) ≤ A.card) :
    ∃ F G : Fin P → Finset (Fin K),
      ((∀ j ∈ A, (F j).card = k) ∧ ∀ j, j ∉ A → F j = ∅) ∧
      ((∀ j ∈ A, (G j).card = k) ∧ ∀ j, j ∉ A → G j = ∅) ∧
      (∀ S : Finset (Fin K), S.card < r →
        (A.filter (fun j => S ⊆ F j)).card = (A.filter (fun j => S ⊆ G j)).card) ∧
      (∃ H0 ∈ (Finset.univ : Finset (Fin K)).powersetCard r,
        (A.filter (fun j => H0 ⊆ F j)).card ≠ (A.filter (fun j => H0 ⊆ G j)).card) ∧
      (∀ e : (Fin r × Bool) ↪ Fin K,
        ∃ s : Fin r → Bool,
          let Hs := Finset.univ.image (fun i : Fin r => e (i, s i))
          (A.filter (fun j => Hs ⊆ F j)).card = (A.filter (fun j => Hs ⊆ G j)).card) := by
  classical

  obtain ⟨A0, hA0_sub, hA0_card⟩ := Finset.exists_subset_card_eq hA
  have hEquiv : Nonempty (A0 ≃ (Fin 3 × (Fin (r - 2) → Bool))) := by
    rw [← Fintype.card_eq, Fintype.card_coe, hA0_card, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  obtain ⟨idx⟩ := hEquiv
  have h5_le : 5 ≤ K := by omega
  let lbl : Nat → Fin K := fun m => ⟨min m (K - 1), by omega⟩
  have hlbl_val : ∀ m, m < K → (lbl m).val = m := fun m hm => by simp [lbl]; omega
  have hlbl_inj : ∀ m1 m2, m1 < K → m2 < K → lbl m1 = lbl m2 → m1 = m2 := by
    intro m1 m2 h1 h2 heq
    have := congrArg Fin.val heq
    rw [hlbl_val m1 h1, hlbl_val m2 h2] at this; exact this

  let bowF : Fin 3 → Finset (Fin K) := fun u =>
    if u.val = 0 then {lbl 0, lbl 1} else if u.val = 1 then {lbl 0, lbl 2} else {lbl 3, lbl 4}
  let bowG : Fin 3 → Finset (Fin K) := fun u =>
    if u.val = 0 then {lbl 0, lbl 3} else if u.val = 1 then {lbl 0, lbl 4} else {lbl 1, lbl 2}
  let picks : (Fin (r - 2) → Bool) → Finset (Fin K) := fun ε =>
    Finset.univ.image (fun t : Fin (r - 2) => lbl (5 + 2 * t.val + if ε t then 1 else 0))
  let pad : Finset (Fin K) := (Finset.range (k - r)).image (fun t => lbl (2 * r + 1 + t))
  let par : (Fin (r - 2) → Bool) → Bool := fun ε =>
    ((Finset.univ.filter (fun t : Fin (r - 2) => ε t = true)).card % 2 == 1)
  let basePad : Finset (Fin K) := (Finset.range k).image (fun t => lbl t)
  let mkSet : Bool → Fin 3 → (Fin (r - 2) → Bool) → Finset (Fin K) := fun isF u ε =>
    (if xor isF (par ε) then bowF u else bowG u) ∪ picks ε ∪ pad
  let F : Fin P → Finset (Fin K) := fun j =>
    if hj0 : j ∈ A0 then mkSet true (idx ⟨j, hj0⟩).1 (idx ⟨j, hj0⟩).2
    else if j ∈ A then basePad else ∅
  let G : Fin P → Finset (Fin K) := fun j =>
    if hj0 : j ∈ A0 then mkSet false (idx ⟨j, hj0⟩).1 (idx ⟨j, hj0⟩).2
    else if j ∈ A then basePad else ∅
  have hbow_card : ∀ u : Fin 3, (bowF u).card = 2 ∧ (bowG u).card = 2 := by
    intro ⟨u, hu⟩
    have h01 : lbl 0 ≠ lbl 1 := fun h => by have := hlbl_inj 0 1 (by omega) (by omega) h; omega
    have h02 : lbl 0 ≠ lbl 2 := fun h => by have := hlbl_inj 0 2 (by omega) (by omega) h; omega
    have h34 : lbl 3 ≠ lbl 4 := fun h => by have := hlbl_inj 3 4 (by omega) (by omega) h; omega
    have h03 : lbl 0 ≠ lbl 3 := fun h => by have := hlbl_inj 0 3 (by omega) (by omega) h; omega
    have h04 : lbl 0 ≠ lbl 4 := fun h => by have := hlbl_inj 0 4 (by omega) (by omega) h; omega
    have h12 : lbl 1 ≠ lbl 2 := fun h => by have := hlbl_inj 1 2 (by omega) (by omega) h; omega
    interval_cases u <;> simp [bowF, bowG, h01, h02, h34, h03, h04, h12]
  have hpicks_card : ∀ ε, (picks ε).card = r - 2 := by
    intro ε
    rw [Finset.card_image_of_injective]
    · simp
    · intro t1 t2 heq
      have h1 : 5 + 2 * t1.val + (if ε t1 then 1 else 0) < K := by split_ifs <;> omega
      have h2 : 5 + 2 * t2.val + (if ε t2 then 1 else 0) < K := by split_ifs <;> omega
      have hv := hlbl_inj _ _ h1 h2 heq
      apply Fin.ext; split_ifs at hv <;> omega
  have hpad_card : pad.card = k - r := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro t1 h1 t2 h2 heq
      rw [Finset.mem_coe, Finset.mem_range] at h1 h2
      have := hlbl_inj _ _ (by omega) (by omega) heq; omega
  have hmk_card : ∀ b u ε, (mkSet b u ε).card = k := by
    intro b u ε
    dsimp only [mkSet]
    have hbow_lt : ∀ x ∈ (if xor b (par ε) then bowF u else bowG u), x.val < 5 := by
      intro x hx
      split_ifs at hx
      · rcases u with ⟨u, hu⟩; interval_cases u <;> simp [bowF] at hx <;> rcases hx with rfl | rfl <;> rw [hlbl_val _ (by omega)] <;> omega
      · rcases u with ⟨u, hu⟩; interval_cases u <;> simp [bowG] at hx <;> rcases hx with rfl | rfl <;> rw [hlbl_val _ (by omega)] <;> omega
    have hpicks_range : ∀ x ∈ picks ε, 5 ≤ x.val ∧ x.val < 2 * r + 1 := by
      intro x hx; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
      rw [hlbl_val _ (by split_ifs <;> omega)]; split_ifs <;> omega
    have hpad_ge : ∀ x ∈ pad, 2 * r + 1 ≤ x.val := by
      intro x hx; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_range] at ht
      rw [hlbl_val _ (by omega)]; omega
    have hd1 : Disjoint (if xor b (par ε) then bowF u else bowG u) (picks ε) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := hbow_lt x h1; have := hpicks_range x h2; omega
    have hd2 : Disjoint ((if xor b (par ε) then bowF u else bowG u) ∪ picks ε) pad := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have hge := hpad_ge x h2
      rcases Finset.mem_union.mp h1 with h | h
      · have := hbow_lt x h; omega
      · have := hpicks_range x h; omega
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hpicks_card, hpad_card]
    have hbc : (if xor b (par ε) then bowF u else bowG u).card = 2 := by
      split_ifs
      · exact (hbow_card u).1
      · exact (hbow_card u).2
    rw [hbc]; omega
  have hbase_card : basePad.card = k := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro t1 h1 t2 h2 heq
      rw [Finset.mem_coe, Finset.mem_range] at h1 h2
      exact hlbl_inj _ _ (by omega) (by omega) heq
  have hbankF : (∀ j ∈ A, (F j).card = k) ∧ ∀ j, j ∉ A → F j = ∅ := by
    constructor
    · intro j hjA; dsimp only [F]; split_ifs with h1
      · exact hmk_card ..
      · exact hbase_card
    · intro j hjA; dsimp only [F]
      have hnot0 : j ∉ A0 := fun h => hjA (hA0_sub h)
      simp [hnot0, hjA]
  have hbankG : (∀ j ∈ A, (G j).card = k) ∧ ∀ j, j ∉ A → G j = ∅ := by
    constructor
    · intro j hjA; dsimp only [G]; split_ifs with h1
      · exact hmk_card ..
      · exact hbase_card
    · intro j hjA; dsimp only [G]
      have hnot0 : j ∉ A0 := fun h => hjA (hA0_sub h)
      simp [hnot0, hjA]

  have hdiff_A0 : ∀ S : Finset (Fin K),
      ((A.filter (fun j => S ⊆ F j)).card = (A.filter (fun j => S ⊆ G j)).card) ↔
      ((Finset.univ.filter (fun p : Fin 3 × (Fin (r - 2) → Bool) => S ⊆ mkSet true p.1 p.2)).card =
       (Finset.univ.filter (fun p : Fin 3 × (Fin (r - 2) → Bool) => S ⊆ mkSet false p.1 p.2)).card) := by
    intro S
    have hsplit_F : (A.filter (fun j => S ⊆ F j)).card =
        (A0.filter (fun j => S ⊆ F j)).card + ((A \ A0).filter (fun j => S ⊆ basePad)).card := by
      have hpart : A.filter (fun j => S ⊆ F j) =
          A0.filter (fun j => S ⊆ F j) ∪ (A \ A0).filter (fun j => S ⊆ basePad) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hjA, hSF⟩
          by_cases h0 : j ∈ A0
          · exact Or.inl ⟨h0, hSF⟩
          · exact Or.inr ⟨⟨hjA, h0⟩, by simpa [F, h0, hjA] using hSF⟩
        · rintro (⟨h0, hSF⟩ | ⟨⟨hjA, h0⟩, hSb⟩)
          · exact ⟨hA0_sub h0, hSF⟩
          · exact ⟨hjA, by simpa [F, h0, hjA] using hSb⟩
      rw [hpart, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]; intro j h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
    have hsplit_G : (A.filter (fun j => S ⊆ G j)).card =
        (A0.filter (fun j => S ⊆ G j)).card + ((A \ A0).filter (fun j => S ⊆ basePad)).card := by
      have hpart : A.filter (fun j => S ⊆ G j) =
          A0.filter (fun j => S ⊆ G j) ∪ (A \ A0).filter (fun j => S ⊆ basePad) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hjA, hSG⟩
          by_cases h0 : j ∈ A0
          · exact Or.inl ⟨h0, hSG⟩
          · exact Or.inr ⟨⟨hjA, h0⟩, by simpa [G, h0, hjA] using hSG⟩
        · rintro (⟨h0, hSG⟩ | ⟨⟨hjA, h0⟩, hSb⟩)
          · exact ⟨hA0_sub h0, hSG⟩
          · exact ⟨hjA, by simpa [G, h0, hjA] using hSb⟩
      rw [hpart, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]; intro j h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
    have hbij_F : (A0.filter (fun j => S ⊆ F j)).card =
        (Finset.univ.filter (fun p : Fin 3 × (Fin (r - 2) → Bool) => S ⊆ mkSet true p.1 p.2)).card := by
      apply Finset.card_bij (fun j hj => idx ⟨j, (Finset.mem_filter.mp hj).1⟩)
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        simpa [F, hj.1] using hj.2
      · intro j1 h1 j2 h2 heq
        exact congrArg Subtype.val (idx.injective heq)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(idx.symm p).val, ?_, idx.apply_symm_apply p⟩
        simp only [Finset.mem_filter]
        refine ⟨(idx.symm p).prop, ?_⟩
        dsimp only [F]; rw [dif_pos (idx.symm p).prop]
        simpa [idx.apply_symm_apply p] using hp
    have hbij_G : (A0.filter (fun j => S ⊆ G j)).card =
        (Finset.univ.filter (fun p : Fin 3 × (Fin (r - 2) → Bool) => S ⊆ mkSet false p.1 p.2)).card := by
      apply Finset.card_bij (fun j hj => idx ⟨j, (Finset.mem_filter.mp hj).1⟩)
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        simpa [G, hj.1] using hj.2
      · intro j1 h1 j2 h2 heq
        exact congrArg Subtype.val (idx.injective heq)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(idx.symm p).val, ?_, idx.apply_symm_apply p⟩
        simp only [Finset.mem_filter]
        refine ⟨(idx.symm p).prop, ?_⟩
        dsimp only [G]; rw [dif_pos (idx.symm p).prop]
        simpa [idx.apply_symm_apply p] using hp
    rw [hsplit_F, hsplit_G, hbij_F, hbij_G]
    omega

  let pairSet : Fin (r - 2) → Finset (Fin K) := fun t => {lbl (5 + 2 * t.val), lbl (5 + 2 * t.val + 1)}
  let bowVerts : Finset (Fin K) := {lbl 0, lbl 1, lbl 2, lbl 3, lbl 4}
  let bowEdges : Finset (Finset (Fin K)) :=
    {{lbl 0, lbl 1}, {lbl 0, lbl 2}, {lbl 1, lbl 2}, {lbl 0, lbl 3}, {lbl 0, lbl 4}, {lbl 3, lbl 4}}
  have hchar_ne : ∀ S : Finset (Fin K),
      (A.filter (fun j => S ⊆ F j)).card ≠ (A.filter (fun j => S ⊆ G j)).card →
      (∀ t : Fin (r - 2), (S ∩ pairSet t).card = 1) ∧
      (S ∩ bowVerts) ∈ bowEdges := by
    intro S hne
    rw [ne_eq, hdiff_A0 S] at hne

    have hhit_pair : ∀ t : Fin (r - 2), (S ∩ pairSet t).card = 1 := by
      intro t
      have hle1 : (S ∩ pairSet t).card ≤ 1 := by
        by_contra hgt
        have h2 : (S ∩ pairSet t).card = 2 := by
          have : (pairSet t).card ≤ 2 := Finset.card_le_two
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := pairSet t))
          omega
        have hsub : pairSet t ⊆ S := by
          have hpc : (pairSet t).card = 2 := by
            dsimp only [pairSet]
            rw [Finset.card_pair]
            intro h; have := hlbl_inj _ _ (by omega) (by omega) h; omega
          have heq : S ∩ pairSet t = pairSet t := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          exact heq ▸ Finset.inter_subset_left
        have hzero : ∀ b, (Finset.univ.filter (fun p : Fin 3 × (Fin (r - 2) → Bool) => S ⊆ mkSet b p.1 p.2)).card = 0 := by
          intro b
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ⟨u, ε⟩ _ hSmk
          have hm0 : lbl (5 + 2 * t.val) ∈ mkSet b u ε := hSmk (hsub (by simp [pairSet]))
          have hm1 : lbl (5 + 2 * t.val + 1) ∈ mkSet b u ε := hSmk (hsub (by simp [pairSet]))
          have hpick_only : ∀ m, 5 ≤ m → m < 2 * r + 1 → lbl m ∈ mkSet b u ε → lbl m ∈ picks ε := by
            intro m h5 hlt hm
            have hv : (lbl m).val = m := hlbl_val m (by omega)
            rcases Finset.mem_union.mp hm with h1 | hpad
            · rcases Finset.mem_union.mp h1 with hbow | hp
              · exfalso
                split_ifs at hbow
                · rcases u with ⟨u, hu⟩; interval_cases u <;> simp [bowF] at hbow <;> rcases hbow with h | h <;>
                    (have := congrArg Fin.val h; rw [hv, hlbl_val _ (by omega)] at this; omega)
                · rcases u with ⟨u, hu⟩; interval_cases u <;> simp [bowG] at hbow <;> rcases hbow with h | h <;>
                    (have := congrArg Fin.val h; rw [hv, hlbl_val _ (by omega)] at this; omega)
              · exact hp
            · exfalso
              obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hpad
              rw [Finset.mem_range] at hj
              have := congrArg Fin.val heq; rw [hv, hlbl_val _ (by omega)] at this; omega
          have hp0 := hpick_only _ (by omega) (by omega) hm0
          have hp1 := hpick_only _ (by omega) (by omega) hm1
          obtain ⟨t0, _, ht0⟩ := Finset.mem_image.mp hp0
          obtain ⟨t1, _, ht1⟩ := Finset.mem_image.mp hp1
          have htlt := t.isLt
          have ht0lt := t0.isLt
          have ht1lt := t1.isLt
          have he0 := hlbl_inj _ _ (by split_ifs <;> omega) (by omega) ht0
          have he1 := hlbl_inj _ _ (by split_ifs <;> omega) (by omega) ht1
          have ht0_eq : t0 = t := Fin.ext (by split_ifs at he0 <;> omega)
          have ht1_eq : t1 = t := Fin.ext (by split_ifs at he1 <;> omega)
          subst ht0_eq; subst ht1_eq
          split_ifs at he0 he1 <;> omega
        exact hne (by rw [hzero true, hzero false])
      by_contra hne1
      have h0 : S ∩ pairSet t = ∅ := Finset.card_eq_zero.mp (by omega)

      let flip : Fin 3 × (Fin (r - 2) → Bool) → Fin 3 × (Fin (r - 2) → Bool) :=
        fun ⟨u, ε⟩ => ⟨u, Function.update ε t (!(ε t))⟩
      have hflip_par : ∀ ε, par (Function.update ε t (!(ε t))) = !(par ε) := by
        intro ε
        dsimp only [par]
        let A1 := Finset.univ.filter (fun i : Fin (r - 2) => ε i = true)
        let A2 := Finset.univ.filter (fun i : Fin (r - 2) => Function.update ε t (!(ε t)) i = true)
        by_cases hε : ε t = true
        · have hA2 : A2 = A1.erase t := by
            ext i; simp only [A2, A1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            by_cases h : i = t <;> simp [h, hε]
          have htA1 : t ∈ A1 := by simp [A1, hε]
          have hpos : 1 ≤ A1.card := Finset.card_pos.mpr ⟨t, htA1⟩
          change (A2.card % 2 == 1) = !(A1.card % 2 == 1)
          rw [hA2, Finset.card_erase_of_mem htA1]
          have hmod : A1.card % 2 = 0 ∨ A1.card % 2 = 1 := Nat.mod_two_eq_zero_or_one A1.card
          rcases hmod with hm | hm
          · have hm' : (A1.card - 1) % 2 = 1 := by omega
            simp [hm, hm']
          · have hm' : (A1.card - 1) % 2 = 0 := by omega
            simp [hm, hm']
        · have hεF : ε t = false := Bool.eq_false_iff.mpr hε
          have hA2 : A2 = insert t A1 := by
            ext i; simp only [A2, A1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases h : i = t <;> simp [h, hεF]
          have htA1 : t ∉ A1 := by simp [A1, hεF]
          change (A2.card % 2 == 1) = !(A1.card % 2 == 1)
          rw [hA2, Finset.card_insert_of_notMem htA1]
          have hmod : A1.card % 2 = 0 ∨ A1.card % 2 = 1 := Nat.mod_two_eq_zero_or_one A1.card
          rcases hmod with hm | hm
          · have hm' : (A1.card + 1) % 2 = 1 := by omega
            simp [hm, hm']
          · have hm' : (A1.card + 1) % 2 = 0 := by omega
            simp [hm, hm']
      have hflip_sub : ∀ u ε, S ⊆ mkSet true u ε ↔ S ⊆ mkSet false u (Function.update ε t (!(ε t))) := by
        intro u ε
        have hxor : xor false (par (Function.update ε t (!(ε t)))) = xor true (par ε) := by
          rw [hflip_par]; cases par ε <;> rfl
        have hpicks_eq : ∀ x ∈ S, x ∈ picks ε ↔ x ∈ picks (Function.update ε t (!(ε t))) := by
          intro x hxS
          have hnot : x ∉ pairSet t := fun hp => by
            have : x ∈ S ∩ pairSet t := Finset.mem_inter.mpr ⟨hxS, hp⟩
            rw [h0] at this; exact Finset.notMem_empty x this
          simp only [picks, Finset.mem_image, Finset.mem_univ, true_and]
          constructor <;> rintro ⟨i, rfl⟩ <;> refine ⟨i, ?_⟩
          · by_cases hi : i = t
            · subst hi; exfalso; apply hnot
              cases hε : ε i <;> simp [pairSet, hε]
            · simp [hi]
          · by_cases hi : i = t
            · subst hi; exfalso; apply hnot
              cases hε : ε i <;> simp [pairSet, hε]
            · simp [hi]
        constructor <;> intro hS x hxS
        · have hm := hS hxS
          dsimp only [mkSet] at hm ⊢
          rw [hxor]
          rcases Finset.mem_union.mp hm with h1 | hpad
          · rcases Finset.mem_union.mp h1 with hbow | hp
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hbow)
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((hpicks_eq x hxS).mp hp))
          · exact Finset.mem_union_right _ hpad
        · have hm := hS hxS
          dsimp only [mkSet] at hm ⊢
          rw [hxor] at hm
          rcases Finset.mem_union.mp hm with h1 | hpad
          · rcases Finset.mem_union.mp h1 with hbow | hp
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hbow)
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((hpicks_eq x hxS).mpr hp))
          · exact Finset.mem_union_right _ hpad
      have heq : (Finset.univ.filter (fun p : Fin 3 × (Fin (r - 2) → Bool) => S ⊆ mkSet true p.1 p.2)).card =
          (Finset.univ.filter (fun p : Fin 3 × (Fin (r - 2) → Bool) => S ⊆ mkSet false p.1 p.2)).card := by
        apply Finset.card_bij (fun p _ => flip p)
        · intro ⟨u, ε⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact (hflip_sub u ε).mp hp
        · intro ⟨u1, ε1⟩ _ ⟨u2, ε2⟩ _ heq
          simp only [flip, Prod.mk.injEq] at heq
          obtain ⟨rfl, hε⟩ := heq
          congr 1; funext i
          have hi := congrFun hε i
          by_cases h : i = t
          · subst h
            simp only [Function.update_self] at hi
            cases h1 : ε1 i <;> cases h2 : ε2 i <;> simp_all
          · simp only [Function.update_of_ne h] at hi
            exact hi
        · intro ⟨u, ε⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          refine ⟨⟨u, Function.update ε t (!(ε t))⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hflip_sub]
            have hinv : Function.update (Function.update ε t (!(ε t))) t (!(Function.update ε t (!(ε t)) t)) = ε := by
              funext i; by_cases h : i = t
              · subst h; simp
              · simp [Function.update_of_ne h]
            rwa [hinv]
          · simp only [flip, Prod.mk.injEq, true_and]
            funext i; by_cases h : i = t
            · subst h; simp
            · simp [Function.update_of_ne h]
      exact hne heq
    refine ⟨hhit_pair, ?_⟩

    let Sb := S ∩ bowVerts
    have hbow_eq : ∀ T : Finset (Fin K), T ⊆ bowVerts → T ∉ bowEdges →
        (Finset.univ.filter (fun u : Fin 3 => T ⊆ bowF u)).card =
        (Finset.univ.filter (fun u : Fin 3 => T ⊆ bowG u)).card := by
      intro T hTsub hTnot

      by_cases hT3 : 3 ≤ T.card
      · have h0 : ∀ (B : Fin 3 → Finset (Fin K)), (∀ u, (B u).card = 2) →
            (Finset.univ.filter (fun u : Fin 3 => T ⊆ B u)).card = 0 := by
          intro B hB
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u _ hsub; have := Finset.card_le_card hsub; rw [hB u] at this; omega
        rw [h0 bowF (fun u => (hbow_card u).1), h0 bowG (fun u => (hbow_card u).2)]
      · by_cases hT0 : T.card = 0
        · have hTe : T = ∅ := Finset.card_eq_zero.mp hT0
          subst hTe; simp
        · by_cases hT1 : T.card = 1
          · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hT1
            have hx : x ∈ bowVerts := hTsub (Finset.mem_singleton_self x)
            have h01 : lbl 0 ≠ lbl 1 := fun h => by have := hlbl_inj 0 1 (by omega) (by omega) h; omega
            have h02 : lbl 0 ≠ lbl 2 := fun h => by have := hlbl_inj 0 2 (by omega) (by omega) h; omega
            have h03 : lbl 0 ≠ lbl 3 := fun h => by have := hlbl_inj 0 3 (by omega) (by omega) h; omega
            have h04 : lbl 0 ≠ lbl 4 := fun h => by have := hlbl_inj 0 4 (by omega) (by omega) h; omega
            have h12 : lbl 1 ≠ lbl 2 := fun h => by have := hlbl_inj 1 2 (by omega) (by omega) h; omega
            have h13 : lbl 1 ≠ lbl 3 := fun h => by have := hlbl_inj 1 3 (by omega) (by omega) h; omega
            have h14 : lbl 1 ≠ lbl 4 := fun h => by have := hlbl_inj 1 4 (by omega) (by omega) h; omega
            have h23 : lbl 2 ≠ lbl 3 := fun h => by have := hlbl_inj 2 3 (by omega) (by omega) h; omega
            have h24 : lbl 2 ≠ lbl 4 := fun h => by have := hlbl_inj 2 4 (by omega) (by omega) h; omega
            have h34 : lbl 3 ≠ lbl 4 := fun h => by have := hlbl_inj 3 4 (by omega) (by omega) h; omega
            simp only [bowVerts, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl <;>
              (rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_three, Fin.sum_univ_three];
               simp only [bowF, bowG, Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton,
                 Fin.val_zero, Fin.val_one, Fin.val_two,
                 Nat.zero_ne_one, Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
                 ↓reduceIte, true_or, or_true, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
                 h01.symm, h02.symm, h03.symm, h04.symm, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm,
                 or_self, false_or, or_false])
          · have hT2 : T.card = 2 := by omega
            have h0 : ∀ (B : Fin 3 → Finset (Fin K)), (∀ u, (B u).card = 2 ∧ B u ∈ bowEdges) →
                (Finset.univ.filter (fun u : Fin 3 => T ⊆ B u)).card = 0 := by
              intro B hB
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro u _ hsub
              have heq : T = B u := Finset.eq_of_subset_of_card_le hsub (by rw [(hB u).1, hT2])
              exact hTnot (heq ▸ (hB u).2)
            rw [h0 bowF (fun u => ⟨(hbow_card u).1, by
                  dsimp only [bowF, bowEdges]; split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton]
                  · exact Or.inl trivial
                  · exact Or.inr (Or.inl trivial)
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr trivial))))⟩),
                h0 bowG (fun u => ⟨(hbow_card u).2, by
                  dsimp only [bowG, bowEdges]; split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton]
                  · exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))
                  · exact Or.inr (Or.inr (Or.inl trivial))⟩)]
    by_contra hSb_not
    have heq_all : (Finset.univ.filter (fun p : Fin 3 × (Fin (r - 2) → Bool) => S ⊆ mkSet true p.1 p.2)).card =
        (Finset.univ.filter (fun p : Fin 3 × (Fin (r - 2) → Bool) => S ⊆ mkSet false p.1 p.2)).card := by
      have hfactor : ∀ b : Bool,
          (Finset.univ.filter (fun p : Fin 3 × (Fin (r - 2) → Bool) => S ⊆ mkSet b p.1 p.2)).card =
          ∑ ε : Fin (r - 2) → Bool,
            if S \ bowVerts ⊆ picks ε ∪ pad then
              (Finset.univ.filter (fun u : Fin 3 => Sb ⊆ if xor b (par ε) then bowF u else bowG u)).card
            else 0 := by
        intro b
        have hsum : (Finset.univ.filter (fun p : Fin 3 × (Fin (r - 2) → Bool) => S ⊆ mkSet b p.1 p.2)).card =
            ∑ ε : Fin (r - 2) → Bool, (Finset.univ.filter (fun u : Fin 3 => S ⊆ mkSet b u ε)).card := by
          rw [Finset.card_filter, Fintype.sum_prod_type_right]
          apply Finset.sum_congr rfl; intro ε _; rw [Finset.card_filter]
        rw [hsum]
        apply Finset.sum_congr rfl; intro ε _
        have hiff : ∀ u : Fin 3, S ⊆ mkSet b u ε ↔ (S \ bowVerts ⊆ picks ε ∪ pad) ∧ (Sb ⊆ if xor b (par ε) then bowF u else bowG u) := by
          intro u
          have hbow_sub : (if xor b (par ε) then bowF u else bowG u) ⊆ bowVerts := by
            have hFsub : bowF u ⊆ bowVerts := by
              dsimp only [bowF, bowVerts]
              split_ifs
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                rcases hx with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                rcases hx with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inr (Or.inl rfl))
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                rcases hx with rfl | rfl
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
            have hGsub : bowG u ⊆ bowVerts := by
              dsimp only [bowG, bowVerts]
              split_ifs
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                rcases hx with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                rcases hx with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                rcases hx with rfl | rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
            split_ifs
            · exact hFsub
            · exact hGsub
          have hdisj : Disjoint bowVerts (picks ε ∪ pad) := by
            rw [Finset.disjoint_left]; intro x hxb hxp
            have hxlt : x.val < 5 := by
              simp only [bowVerts, Finset.mem_insert, Finset.mem_singleton] at hxb
              rcases hxb with rfl | rfl | rfl | rfl | rfl <;> rw [hlbl_val _ (by omega)] <;> omega
            rcases Finset.mem_union.mp hxp with hp | hpd
            · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp; rw [hlbl_val _ (by split_ifs <;> omega)] at hxlt; split_ifs at hxlt <;> omega
            · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hpd; rw [Finset.mem_range] at ht; rw [hlbl_val _ (by omega)] at hxlt; omega
          constructor
          · intro hS
            constructor
            · intro x hx
              have hxS := (Finset.mem_sdiff.mp hx).1
              have hxb := (Finset.mem_sdiff.mp hx).2
              have hm := hS hxS
              dsimp only [mkSet] at hm
              rcases Finset.mem_union.mp hm with h1 | hpd
              · rcases Finset.mem_union.mp h1 with hbw | hp
                · exact absurd (hbow_sub hbw) hxb
                · exact Finset.mem_union_left _ hp
              · exact Finset.mem_union_right _ hpd
            · intro x hx
              have hxS := (Finset.mem_inter.mp hx).1
              have hxb := (Finset.mem_inter.mp hx).2
              have hm := hS hxS
              dsimp only [mkSet] at hm
              rcases Finset.mem_union.mp hm with h1 | hpd
              · rcases Finset.mem_union.mp h1 with hbw | hp
                · exact hbw
                · exact absurd (Finset.mem_union_left _ hp) (Finset.disjoint_left.mp hdisj hxb)
              · exact absurd (Finset.mem_union_right _ hpd) (Finset.disjoint_left.mp hdisj hxb)
          · rintro ⟨h1, h2⟩ x hxS
            dsimp only [mkSet]
            by_cases hxb : x ∈ bowVerts
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (h2 (Finset.mem_inter.mpr ⟨hxS, hxb⟩)))
            · rcases Finset.mem_union.mp (h1 (Finset.mem_sdiff.mpr ⟨hxS, hxb⟩)) with hp | hpd
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ hp)
              · exact Finset.mem_union_right _ hpd
        by_cases hrest : S \ bowVerts ⊆ picks ε ∪ pad
        · simp only [hrest, ↓reduceIte]
          congr 1; ext u; simp [hiff u, hrest]
        · simp only [hrest, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u _ hS; exact hrest (hiff u |>.mp hS).1
      rw [hfactor true, hfactor false]
      apply Finset.sum_congr rfl; intro ε _
      by_cases hrest : S \ bowVerts ⊆ picks ε ∪ pad
      · simp only [hrest, ↓reduceIte]
        have hbe := hbow_eq Sb Finset.inter_subset_right hSb_not
        cases hpar : par ε
        · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
          exact hbe
        · simp only [Bool.xor_true, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          exact hbe.symm
      · simp only [hrest, ↓reduceIte]
    exact hne heq_all
  refine ⟨F, G, hbankF, hbankG, ?_, ?_, ?_⟩
  ·
    intro S hSlt
    by_contra hne
    obtain ⟨hpairs, hbow⟩ := hchar_ne S hne
    have hbow_card2 : (S ∩ bowVerts).card = 2 := by
      have h01 : lbl 0 ≠ lbl 1 := fun h => by have := hlbl_inj 0 1 (by omega) (by omega) h; omega
      have h02 : lbl 0 ≠ lbl 2 := fun h => by have := hlbl_inj 0 2 (by omega) (by omega) h; omega
      have h12 : lbl 1 ≠ lbl 2 := fun h => by have := hlbl_inj 1 2 (by omega) (by omega) h; omega
      have h03 : lbl 0 ≠ lbl 3 := fun h => by have := hlbl_inj 0 3 (by omega) (by omega) h; omega
      have h04 : lbl 0 ≠ lbl 4 := fun h => by have := hlbl_inj 0 4 (by omega) (by omega) h; omega
      have h34 : lbl 3 ≠ lbl 4 := fun h => by have := hlbl_inj 3 4 (by omega) (by omega) h; omega
      simp only [bowEdges, Finset.mem_insert, Finset.mem_singleton] at hbow
      rcases hbow with h | h | h | h | h | h <;> rw [h] <;> simp [h01, h02, h12, h03, h04, h34]

    let pieces : Finset (Finset (Fin K)) := insert (S ∩ bowVerts) (Finset.univ.image (fun t : Fin (r - 2) => S ∩ pairSet t))
    have hdisj_pairs : ((Finset.univ : Finset (Fin (r - 2))) : Set (Fin (r - 2))).PairwiseDisjoint (fun t => S ∩ pairSet t) := by
      intro t1 _ t2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro x h1 h2
      have hp1 := (Finset.mem_inter.mp h1).2
      have hp2 := (Finset.mem_inter.mp h2).2
      simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      rcases hp1 with rfl | rfl <;> rcases hp2 with heq | heq <;>
        (have := hlbl_inj _ _ (by omega) (by omega) heq; exact hne (Fin.ext (by omega)))
    have hdisj_bow : Disjoint (S ∩ bowVerts) (Finset.univ.biUnion (fun t : Fin (r - 2) => S ∩ pairSet t)) := by
      rw [Finset.disjoint_left]; intro x hb hp
      have hxb := (Finset.mem_inter.mp hb).2
      obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hp
      have hxp := (Finset.mem_inter.mp ht).2
      have hlt5 : x.val < 5 := by
        simp only [bowVerts, Finset.mem_insert, Finset.mem_singleton] at hxb
        rcases hxb with rfl | rfl | rfl | rfl | rfl <;> rw [hlbl_val _ (by omega)] <;> omega
      simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hxp
      rcases hxp with rfl | rfl <;> (rw [hlbl_val _ (by omega)] at hlt5; omega)
    have hsub : (S ∩ bowVerts) ∪ Finset.univ.biUnion (fun t : Fin (r - 2) => S ∩ pairSet t) ⊆ S :=
      Finset.union_subset Finset.inter_subset_left (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_left))
    have hge : r ≤ S.card := by
      have hcard_u : ((S ∩ bowVerts) ∪ Finset.univ.biUnion (fun t : Fin (r - 2) => S ∩ pairSet t)).card = r := by
        rw [Finset.card_union_of_disjoint hdisj_bow, Finset.card_biUnion (fun t1 h1 t2 h2 hne => hdisj_pairs h1 h2 hne), hbow_card2]
        have : ∑ t : Fin (r - 2), (S ∩ pairSet t).card = r - 2 := by
          simp [hpairs]
        rw [this]; omega
      exact hcard_u ▸ Finset.card_le_card hsub
    omega
  ·
    let H0 : Finset (Fin K) := {lbl 0, lbl 1} ∪ picks (fun _ => false)
    have hdisj : Disjoint ({lbl 0, lbl 1} : Finset (Fin K)) (picks (fun _ => false)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h2
      simp only [Finset.mem_insert, Finset.mem_singleton, Bool.false_eq_true, ↓reduceIte, add_zero] at h1
      have htlt : 5 + 2 * t.val < K := by have := t.isLt; omega
      rcases h1 with heq | heq <;> (have := hlbl_inj _ _ htlt (by omega) heq; omega)
    have h01 : lbl 0 ≠ lbl 1 := fun h => by have := hlbl_inj 0 1 (by omega) (by omega) h; omega
    have hH0_card : H0.card = r := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair h01, hpicks_card]; omega
    refine ⟨H0, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hH0_card⟩, ?_⟩
    rw [ne_eq, hdiff_A0 H0]
    have hF1 : (Finset.univ.filter (fun p : Fin 3 × (Fin (r - 2) → Bool) => H0 ⊆ mkSet true p.1 p.2)).card = 1 := by
      have heq : Finset.univ.filter (fun p : Fin 3 × (Fin (r - 2) → Bool) => H0 ⊆ mkSet true p.1 p.2) =
          {(⟨0, by omega⟩, fun _ => false)} := by
        ext ⟨u, ε⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · intro hsub
          have hε : ε = fun _ => false := by
            funext t
            have hm : lbl (5 + 2 * t.val) ∈ mkSet true u ε :=
              hsub (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, by simp⟩))
            rcases Finset.mem_union.mp hm with h1 | hpd
            · rcases Finset.mem_union.mp h1 with hbw | hp
              · exfalso; split_ifs at hbw
                · rcases u with ⟨u, hu⟩; interval_cases u <;> simp [bowF] at hbw <;> rcases hbw with h | h <;>
                    (have := hlbl_inj _ _ (by omega) (by omega) h; omega)
                · rcases u with ⟨u, hu⟩; interval_cases u <;> simp [bowG] at hbw <;> rcases hbw with h | h <;>
                    (have := hlbl_inj _ _ (by omega) (by omega) h; omega)
              · obtain ⟨t', _, ht'⟩ := Finset.mem_image.mp hp
                have hv := hlbl_inj _ _ (by split_ifs <;> omega) (by omega) ht'
                have ht'_eq : t' = t := Fin.ext (by split_ifs at hv <;> omega)
                subst ht'_eq; cases h : ε t' <;> simp [h] at hv ⊢
            · exfalso; obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hpd
              rw [Finset.mem_range] at hj; have := hlbl_inj _ _ (by omega) (by omega) heq; omega
          subst hε
          have hpar0 : par (fun _ => false) = false := by simp [par]
          have h0m : lbl 0 ∈ bowF u := by
            have hm := hsub (Finset.mem_union_left _ (Finset.mem_insert_self ..))
            dsimp only [mkSet] at hm; rw [hpar0] at hm
            rcases Finset.mem_union.mp hm with h1 | hpd
            · rcases Finset.mem_union.mp h1 with hbw | hp
              · simpa using hbw
              · exfalso; obtain ⟨t, _, heq⟩ := Finset.mem_image.mp hp
                have := t.isLt; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at heq
                have := hlbl_inj _ _ (by omega) (by omega) heq; omega
            · exfalso; obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hpd; rw [Finset.mem_range] at hj
              have := hlbl_inj _ _ (by omega) (by omega) heq; omega
          have h1m : lbl 1 ∈ bowF u := by
            have hm := hsub (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            dsimp only [mkSet] at hm; rw [hpar0] at hm
            rcases Finset.mem_union.mp hm with h1 | hpd
            · rcases Finset.mem_union.mp h1 with hbw | hp
              · simpa using hbw
              · exfalso; obtain ⟨t, _, heq⟩ := Finset.mem_image.mp hp
                have := t.isLt; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at heq
                have := hlbl_inj _ _ (by omega) (by omega) heq; omega
            · exfalso; obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hpd; rw [Finset.mem_range] at hj
              have := hlbl_inj _ _ (by omega) (by omega) heq; omega
          have hu0 : u = ⟨0, by omega⟩ := by
            rcases u with ⟨u, hu⟩; interval_cases u
            · rfl
            · simp [bowF] at h1m; rcases h1m with h | h <;> (have := hlbl_inj _ _ (by omega) (by omega) h; omega)
            · simp [bowF] at h0m; rcases h0m with h | h <;> (have := hlbl_inj _ _ (by omega) (by omega) h; omega)
          exact ⟨hu0, rfl⟩
        · rintro ⟨rfl, rfl⟩
          have hpar0 : par (fun _ => false) = false := by simp [par]
          intro x hx
          dsimp only [mkSet]; rw [hpar0]
          rcases Finset.mem_union.mp hx with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simpa [bowF] using h1))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
      rw [heq]; simp
    have hG0 : (Finset.univ.filter (fun p : Fin 3 × (Fin (r - 2) → Bool) => H0 ⊆ mkSet false p.1 p.2)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨u, ε⟩ _ hsub
      have hε : ε = fun _ => false := by
        funext t
        have hm : lbl (5 + 2 * t.val) ∈ mkSet false u ε :=
          hsub (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, by simp⟩))
        rcases Finset.mem_union.mp hm with h1 | hpd
        · rcases Finset.mem_union.mp h1 with hbw | hp
          · exfalso; split_ifs at hbw
            · rcases u with ⟨u, hu⟩; interval_cases u <;> simp [bowF] at hbw <;> rcases hbw with h | h <;>
                (have := hlbl_inj _ _ (by omega) (by omega) h; omega)
            · rcases u with ⟨u, hu⟩; interval_cases u <;> simp [bowG] at hbw <;> rcases hbw with h | h <;>
                (have := hlbl_inj _ _ (by omega) (by omega) h; omega)
          · obtain ⟨t', _, ht'⟩ := Finset.mem_image.mp hp
            have hv := hlbl_inj _ _ (by split_ifs <;> omega) (by omega) ht'
            have ht'_eq : t' = t := Fin.ext (by split_ifs at hv <;> omega)
            subst ht'_eq; cases h : ε t' <;> simp [h] at hv ⊢
        · exfalso; obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hpd
          rw [Finset.mem_range] at hj; have := hlbl_inj _ _ (by omega) (by omega) heq; omega
      subst hε
      have hpar0 : par (fun _ => false) = false := by simp [par]
      have h0m : lbl 0 ∈ bowG u := by
        have hm := hsub (Finset.mem_union_left _ (Finset.mem_insert_self ..))
        dsimp only [mkSet] at hm; rw [hpar0] at hm
        rcases Finset.mem_union.mp hm with h1 | hpd
        · rcases Finset.mem_union.mp h1 with hbw | hp
          · simpa using hbw
          · exfalso; obtain ⟨t, _, heq⟩ := Finset.mem_image.mp hp
            have := t.isLt; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at heq
            have := hlbl_inj _ _ (by omega) (by omega) heq; omega
        · exfalso; obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hpd; rw [Finset.mem_range] at hj
          have := hlbl_inj _ _ (by omega) (by omega) heq; omega
      have h1m : lbl 1 ∈ bowG u := by
        have hm := hsub (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        dsimp only [mkSet] at hm; rw [hpar0] at hm
        rcases Finset.mem_union.mp hm with h1 | hpd
        · rcases Finset.mem_union.mp h1 with hbw | hp
          · simpa using hbw
          · exfalso; obtain ⟨t, _, heq⟩ := Finset.mem_image.mp hp
            have := t.isLt; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at heq
            have := hlbl_inj _ _ (by omega) (by omega) heq; omega
        · exfalso; obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hpd; rw [Finset.mem_range] at hj
          have := hlbl_inj _ _ (by omega) (by omega) heq; omega
      rcases u with ⟨u, hu⟩; interval_cases u
      · simp [bowG] at h1m; rcases h1m with h | h <;> (have := hlbl_inj _ _ (by omega) (by omega) h; omega)
      · simp [bowG] at h1m; rcases h1m with h | h <;> (have := hlbl_inj _ _ (by omega) (by omega) h; omega)
      · simp [bowG] at h0m; rcases h0m with h | h <;> (have := hlbl_inj _ _ (by omega) (by omega) h; omega)
    rw [hF1, hG0]; omega
  ·
    intro e
    by_contra hall
    push_neg at hall
    let Hs : (Fin r → Bool) → Finset (Fin K) := fun s => Finset.univ.image (fun i : Fin r => e (i, s i))
    have hch : ∀ s : Fin r → Bool, (∀ t : Fin (r - 2), (Hs s ∩ pairSet t).card = 1) ∧ (Hs s ∩ bowVerts) ∈ bowEdges :=
      fun s => hchar_ne (Hs s) (hall s)

    have hsame_pair : ∀ (i : Fin r) (t : Fin (r - 2)), e (i, false) ∈ pairSet t → e (i, true) ∈ pairSet t := by
      intro i t hm
      let s0 : Fin r → Bool := fun _ => false
      let s1 : Fin r → Bool := Function.update s0 i true
      have hc0 := (hch s0).1 t
      have hc1 := (hch s1).1 t
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
      have hxHs : x ∈ Hs s1 := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).1
      have hxPt : x ∈ pairSet t := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).2
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxHs
      by_cases hij : j = i
      · subst hij; simpa [s1] using hxPt
      ·
        have hj0 : e (j, false) ∈ Hs s0 ∩ pairSet t :=
          Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, by simpa [s1, hij] using hxPt⟩
        have hi0 : e (i, false) ∈ Hs s0 ∩ pairSet t :=
          Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hm⟩
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc0
        have he1 : e (j, false) = y := Finset.mem_singleton.mp (hy ▸ hj0)
        have he2 : e (i, false) = y := Finset.mem_singleton.mp (hy ▸ hi0)
        exact absurd (Prod.mk.inj (e.injective (he1.trans he2.symm))).1 hij

    let Ibow := Finset.univ.filter (fun i : Fin r => e (i, false) ∈ bowVerts)
    have hIbow_card : Ibow.card = 2 := by
      have h0 := (hch (fun _ => false)).2
      have hcard2 : (Hs (fun _ => false) ∩ bowVerts).card = 2 := by
        have h01 : lbl 0 ≠ lbl 1 := fun h => by have := hlbl_inj 0 1 (by omega) (by omega) h; omega
        have h02 : lbl 0 ≠ lbl 2 := fun h => by have := hlbl_inj 0 2 (by omega) (by omega) h; omega
        have h12 : lbl 1 ≠ lbl 2 := fun h => by have := hlbl_inj 1 2 (by omega) (by omega) h; omega
        have h03 : lbl 0 ≠ lbl 3 := fun h => by have := hlbl_inj 0 3 (by omega) (by omega) h; omega
        have h04 : lbl 0 ≠ lbl 4 := fun h => by have := hlbl_inj 0 4 (by omega) (by omega) h; omega
        have h34 : lbl 3 ≠ lbl 4 := fun h => by have := hlbl_inj 3 4 (by omega) (by omega) h; omega
        simp only [bowEdges, Finset.mem_insert, Finset.mem_singleton] at h0
        rcases h0 with h | h | h | h | h | h <;> rw [h] <;> simp [h01, h02, h12, h03, h04, h34]
      rw [← hcard2]
      apply Finset.card_bij (fun i _ => e (i, false))
      · intro i hi; exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, (Finset.mem_filter.mp hi).2⟩
      · intro i1 _ i2 _ heq; exact (Prod.mk.inj (e.injective heq)).1
      · intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).1
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_inter.mp hx).2⟩, rfl⟩
    obtain ⟨i1, i2, hi12, hIbow_eq⟩ := Finset.card_eq_two.mp hIbow_card

    have hC4 : ∀ b1 b2 : Bool, ({e (i1, b1), e (i2, b2)} : Finset (Fin K)) ∈ bowEdges := by
      intro b1 b2
      let s : Fin r → Bool := fun i => if i = i1 then b1 else if i = i2 then b2 else false
      have hs_bow := (hch s).2
      have hcard2 : (Hs s ∩ bowVerts).card = 2 := by
        have h01 : lbl 0 ≠ lbl 1 := fun h => by have := hlbl_inj 0 1 (by omega) (by omega) h; omega
        have h02 : lbl 0 ≠ lbl 2 := fun h => by have := hlbl_inj 0 2 (by omega) (by omega) h; omega
        have h12 : lbl 1 ≠ lbl 2 := fun h => by have := hlbl_inj 1 2 (by omega) (by omega) h; omega
        have h03 : lbl 0 ≠ lbl 3 := fun h => by have := hlbl_inj 0 3 (by omega) (by omega) h; omega
        have h04 : lbl 0 ≠ lbl 4 := fun h => by have := hlbl_inj 0 4 (by omega) (by omega) h; omega
        have h34 : lbl 3 ≠ lbl 4 := fun h => by have := hlbl_inj 3 4 (by omega) (by omega) h; omega
        simp only [bowEdges, Finset.mem_insert, Finset.mem_singleton] at hs_bow
        rcases hs_bow with h | h | h | h | h | h <;> rw [h] <;> simp [h01, h02, h12, h03, h04, h34]

      have hsub_bow : Hs s ∩ bowVerts ⊆ {e (i1, b1), e (i2, b2)} := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).1
        have hxb := (Finset.mem_inter.mp hx).2
        by_cases h1 : i = i1
        · subst h1; simp [s]
        · by_cases h2 : i = i2
          · subst h2; simp [s, hi12.symm]
          · exfalso
            have hsi : s i = false := by simp [s, h1, h2]
            rw [hsi] at hxb
            have hiI : i ∈ Ibow := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxb⟩
            rw [hIbow_eq] at hiI; simp [h1, h2] at hiI
      have heq_set : Hs s ∩ bowVerts = {e (i1, b1), e (i2, b2)} :=
        Finset.eq_of_subset_of_card_le hsub_bow (by rw [hcard2]; exact Finset.card_le_two)
      exact heq_set ▸ hs_bow

    let u0 := e (i1, false); let u1 := e (i1, true); let v0 := e (i2, false); let v1 := e (i2, true)
    have hne_u0u1 : u0 ≠ u1 := fun h => by have := (Prod.mk.inj (e.injective h)).2; simp at this
    have hne_v0v1 : v0 ≠ v1 := fun h => by have := (Prod.mk.inj (e.injective h)).2; simp at this
    have hne_u0v0 : u0 ≠ v0 := fun h => hi12 (Prod.mk.inj (e.injective h)).1
    have hne_u0v1 : u0 ≠ v1 := fun h => hi12 (Prod.mk.inj (e.injective h)).1
    have hne_u1v0 : u1 ≠ v0 := fun h => hi12 (Prod.mk.inj (e.injective h)).1
    have hne_u1v1 : u1 ≠ v1 := fun h => hi12 (Prod.mk.inj (e.injective h)).1

    have hbow_adj : ∀ x y : Fin K, ({x, y} : Finset (Fin K)) ∈ bowEdges →
        (x.val = 0 ∧ y.val ∈ ({1, 2, 3, 4} : Finset Nat)) ∨
        (y.val = 0 ∧ x.val ∈ ({1, 2, 3, 4} : Finset Nat)) ∨
        (x.val = 1 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 1) ∨
        (x.val = 3 ∧ y.val = 4) ∨ (x.val = 4 ∧ y.val = 3) := by
      intro x y hxy
      simp only [bowEdges, Finset.mem_insert, Finset.mem_singleton] at hxy
      have hv : ∀ m, m < 5 → (lbl m).val = m := fun m hm => hlbl_val m (by omega)
      have hpair : ∀ a b : Nat, a < 5 → b < 5 → ({x, y} : Finset (Fin K)) = {lbl a, lbl b} →
          (x.val = a ∧ y.val = b) ∨ (x.val = b ∧ y.val = a) := by
        intro a b ha hb heq
        have hx : x ∈ ({lbl a, lbl b} : Finset (Fin K)) := heq ▸ Finset.mem_insert_self ..
        have hy : y ∈ ({lbl a, lbl b} : Finset (Fin K)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have ha' : lbl a ∈ ({x, y} : Finset (Fin K)) := heq.symm ▸ Finset.mem_insert_self ..
        have hb' : lbl b ∈ ({x, y} : Finset (Fin K)) := heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ha' hb'
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · rcases hb' with h | h <;> (left; exact ⟨hv a ha, h ▸ hv b hb⟩)
        · left; exact ⟨hv a ha, hv b hb⟩
        · right; exact ⟨hv b hb, hv a ha⟩
        · rcases ha' with h | h <;> (right; exact ⟨hv b hb, h ▸ hv a ha⟩)
      rcases hxy with h | h | h | h | h | h
      · rcases hpair 0 1 (by omega) (by omega) h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      · rcases hpair 0 2 (by omega) (by omega) h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      · rcases hpair 1 2 (by omega) (by omega) h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      · rcases hpair 0 3 (by omega) (by omega) h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      · rcases hpair 0 4 (by omega) (by omega) h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      · rcases hpair 3 4 (by omega) (by omega) h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    have h00 := hbow_adj u0 v0 (hC4 false false)
    have h01 := hbow_adj u0 v1 (hC4 false true)
    have h10 := hbow_adj u1 v0 (hC4 true false)
    have h11 := hbow_adj u1 v1 (hC4 true true)
    have hvn : u0.val ≠ u1.val ∧ v0.val ≠ v1.val ∧ u0.val ≠ v0.val ∧ u0.val ≠ v1.val ∧ u1.val ≠ v0.val ∧ u1.val ≠ v1.val :=
      ⟨Fin.val_ne_of_ne hne_u0u1, Fin.val_ne_of_ne hne_v0v1, Fin.val_ne_of_ne hne_u0v0,
       Fin.val_ne_of_ne hne_u0v1, Fin.val_ne_of_ne hne_u1v0, Fin.val_ne_of_ne hne_u1v1⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at h00 h01 h10 h11
    omega

end MainCombinatorics

private lemma keeps_iff_pairs_any (n : Nat)
    (dMem : ∀ (i : Fin n) (x : Finset (Fin n)), Decidable (i ∈ x))
    (dEq : DecidableEq (Finset (Fin n) → Bool))
    (A : Finset (Finset (Fin n))) :
    (letI : DecidableEq (Finset (Fin n) → Bool) := dEq
     let W := Finset (Fin n)
     let bit := fun (i : Fin n) (x : W) => @decide (i ∈ x) (dMem i x)
     let neg := fun (i : Fin n) (x : W) => !(bit i x)
     let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
     let need := Finset.univ.image neg
     ∀ (S : W) (p : Nat),
       let L := (raw ∪ S.image neg).toList
       (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
         PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
         C.output < L.length + C.size ∧ C.size ≤ p ∧
         ∀ f ∈ need, ∃ j < L.length + C.size,
           ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
       (∀ i : Fin n, i ∈ S) ∧ n - S.card ≤ p) ↔
    ∀ i : Fin n, ∃ u ∈ A, i ∉ u ∧ insert i u ∈ A := by
  have h1 : dMem = fun i x => Finset.decidableMem i x := funext fun i => funext fun x => Subsingleton.elim _ _
  have h2 : dEq = Classical.decEq _ := funext fun a => funext fun b => Subsingleton.elim _ _
  subst h1; subst h2
  exact keeps_iff_pairs n A

private lemma score_eq_psi_dec (n : Nat) (b : Fin n)
    (row : Fin (2 ^ (n - 1)) ≃ {x : Finset (Fin n) // b ∉ x})
    (k : Nat) (A : Finset (Fin (2 ^ (n - 1))))
    (F : Fin (2 ^ (n - 1)) → Finset (Fin (2 * k + 1)))
    (hFA : ∀ j ∈ A, (F j).card = k) (hFout : ∀ j, j ∉ A → F j = ∅)
    (H : Finset (Fin (2 * k + 1))) (hHk : H.card ≤ k) :
    ((letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
      let W := Finset (Fin n)
      let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
      let neg := fun (i : Fin n) (x : W) => !(bit i x)
      let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
      let need := Finset.univ.image neg
      let keeps := fun A' : Finset W => ∀ (S : W) (p : Nat),
        let L := (raw ∪ S.image neg).toList
        (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
          C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length + C.size,
            ∀ x ∈ A', (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
        (∀ i : Fin n, i ∈ S) ∧ n - S.card ≤ p
      let valid := fun (D : Nat) (w : W → Nat) =>
        ∀ lost : W → Nat, (∑ x, lost x) < D →
          keeps (Finset.univ.filter (fun x => lost x < w x))
      let P := 2 ^ (n - 1)
      let lo := fun j : Fin P => (row j).val
      let hi := fun j : Fin P => insert b (lo j)
      let block := fun c : Finset (Fin P) => c.image lo ∪ (Finset.univ \ c).image hi
      let K := 2 * k + 1
      let C := fun i : Fin K => Finset.univ.filter (fun j : Fin P => i ∈ F j)
      let w := fun x : W => (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))).card
      ((Finset.Icc 1 (K * P)).filter (fun d => valid d w)).card) : Int) =
    ∑ j ∈ A, psi k H.card (F j ∩ H).card := by
  classical
  dsimp only
  let P := 2 ^ (n - 1)
  let K := 2 * k + 1
  let lo : Fin P → Finset (Fin n) := fun j => (row j).val
  let hi : Fin P → Finset (Fin n) := fun j => insert b (lo j)
  let block : Finset (Fin P) → Finset (Finset (Fin n)) := fun c => c.image lo ∪ (Finset.univ \ c).image hi
  let C : Fin K → Finset (Fin P) := fun i => Finset.univ.filter (fun j : Fin P => i ∈ F j)
  let w : Finset (Fin n) → Nat := fun x => (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))).card
  have hlo_notb : ∀ j : Fin P, b ∉ lo j := fun j => (row j).prop
  have hlo_inj : Function.Injective lo := fun j1 j2 h => row.injective (Subtype.ext h)
  have hhi_inj : Function.Injective hi := fun j1 j2 h => by
    have := congrArg (fun s => s.erase b) h
    rw [Finset.erase_insert (hlo_notb j1), Finset.erase_insert (hlo_notb j2)] at this
    exact hlo_inj this
  have hmem_block_lo : ∀ (c : Finset (Fin P)) (j : Fin P), lo j ∈ block c ↔ j ∈ c := by
    intro c j
    simp only [block, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨j', hj', heq⟩ | ⟨j', _, heq⟩)
      · exact hlo_inj heq ▸ hj'
      · exact absurd (heq ▸ Finset.mem_insert_self b (lo j')) (hlo_notb j)
    · intro hj; exact Or.inl ⟨j, hj, rfl⟩
  have hmem_block_hi : ∀ (c : Finset (Fin P)) (j : Fin P), hi j ∈ block c ↔ j ∉ c := by
    intro c j
    simp only [block, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨j', _, heq⟩ | ⟨j', hj', heq⟩)
      · exact absurd (heq.symm ▸ Finset.mem_insert_self b (lo j)) (hlo_notb j')
      · exact hhi_inj heq ▸ hj'
    · intro hj; exact Or.inr ⟨j, hj, rfl⟩
  have hw_lo : ∀ j : Fin P, w (lo j) = (F j \ H).card := by
    intro j; dsimp only [w]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_block_lo, C, Finset.mem_sdiff]
    tauto
  have hw_hi : ∀ j : Fin P, w (hi j) = ((Finset.univ \ H) \ F j).card := by
    intro j; dsimp only [w]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_block_hi, C, Finset.mem_sdiff]
  have hw_sum : ∀ u : Finset (Fin n), b ∉ u → w u + w (insert b u) = K - H.card := by
    intro u hbu
    let j := row.symm ⟨u, hbu⟩
    have hju : lo j = u := congrArg Subtype.val (row.apply_symm_apply ⟨u, hbu⟩)
    rw [← hju]
    change w (lo j) + w (hi j) = K - H.card
    rw [hw_lo, hw_hi]
    have hpart : (Finset.univ \ H : Finset (Fin K)) = (F j \ H) ∪ ((Finset.univ \ H) \ F j) := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]; tauto
    have hdisj : Disjoint (F j \ H) ((Finset.univ \ H) \ F j) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
    rw [← Finset.card_union_of_disjoint hdisj, ← hpart, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
  let Mb := (Finset.univ.filter (fun u : Finset (Fin n) => b ∉ u)).sum (fun u => min (w u) (w (insert b u)))
  have hMb_le : Mb ≤ K * P := by
    have hcard_L : (Finset.univ.filter (fun u : Finset (Fin n) => b ∉ u)).card = P := by
      rw [← Fintype.card_fin P, ← Finset.card_univ]
      apply Finset.card_bij (fun u hu => row.symm ⟨u, (Finset.mem_filter.mp hu).2⟩)
      · intro _ _; exact Finset.mem_univ _
      · intro u1 _ u2 _ heq; exact congrArg Subtype.val (row.symm.injective heq)
      · intro j _
        exact ⟨lo j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo_notb j⟩,
          by simpa [lo] using row.symm_apply_apply j⟩
    calc Mb ≤ (Finset.univ.filter (fun u : Finset (Fin n) => b ∉ u)).sum (fun _ => K) := by
            apply Finset.sum_le_sum; intro u hu
            have := hw_sum u (Finset.mem_filter.mp hu).2; omega
      _ = P * K := by rw [Finset.sum_const, hcard_L]; simp
      _ = K * P := Nat.mul_comm ..
  have hMb_eq : Mb = ∑ j ∈ A, min (k - (F j ∩ H).card) (k + 1 - H.card + (F j ∩ H).card) := by
    have hbij : Mb = ∑ j : Fin P, min (w (lo j)) (w (hi j)) := by
      dsimp only [Mb]
      apply Finset.sum_bij (fun u hu => row.symm ⟨u, (Finset.mem_filter.mp hu).2⟩)
      · intro _ _; exact Finset.mem_univ _
      · intro u1 _ u2 _ heq; exact congrArg Subtype.val (row.symm.injective heq)
      · intro j _
        exact ⟨lo j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo_notb j⟩,
          by simpa [lo] using row.symm_apply_apply j⟩
      · intro u hu
        have hju : lo (row.symm ⟨u, (Finset.mem_filter.mp hu).2⟩) = u :=
          congrArg Subtype.val (row.apply_symm_apply _)
        change min (w u) (w (insert b u)) = min (w (lo _)) (w (insert b (lo _)))
        rw [hju]
    rw [hbij, ← Finset.sum_subset (Finset.subset_univ A)]
    · apply Finset.sum_congr rfl; intro j hjA
      have hlo_j : w (lo j) = k - (F j ∩ H).card := by
        rw [hw_lo, Finset.card_sdiff, Finset.inter_comm, hFA j hjA]
      have hhi_j : w (hi j) = k + 1 - H.card + (F j ∩ H).card := by
        have hs := hw_sum (lo j) (hlo_notb j)
        change w (lo j) + w (hi j) = K - H.card at hs
        have hle : (F j ∩ H).card ≤ (F j).card := Finset.card_le_card Finset.inter_subset_left
        rw [hFA j hjA] at hle
        omega
      rw [hlo_j, hhi_j]
    · intro j _ hjA
      rw [hw_lo, hFout j hjA]; simp
  have hiff_d : ∀ d : Nat,
      (∀ lost : Finset (Fin n) → Nat, (∑ x, lost x) < d →
        letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
        let W := Finset (Fin n)
        let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
        let neg := fun (i : Fin n) (x : W) => !(bit i x)
        let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
        let need := Finset.univ.image neg
        ∀ (S : W) (p : Nat),
          let L := (raw ∪ S.image neg).toList
          (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
            PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
            C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length + C.size,
              ∀ x ∈ Finset.univ.filter (fun x => lost x < w x),
                (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
          (∀ i : Fin n, i ∈ S) ∧ n - S.card ≤ p) ↔ d ≤ Mb := by
    intro d
    have hstep : (∀ lost : Finset (Fin n) → Nat, (∑ x, lost x) < d →
        letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
        let W := Finset (Fin n)
        let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
        let neg := fun (i : Fin n) (x : W) => !(bit i x)
        let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
        let need := Finset.univ.image neg
        ∀ (S : W) (p : Nat),
          let L := (raw ∪ S.image neg).toList
          (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
            PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
            C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length + C.size,
              ∀ x ∈ Finset.univ.filter (fun x => lost x < w x),
                (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
          (∀ i : Fin n, i ∈ S) ∧ n - S.card ≤ p) ↔
        (∀ lost : Finset (Fin n) → Nat, (∑ x, lost x) < d →
          ∀ i : Fin n, ∃ u ∈ Finset.univ.filter (fun x => lost x < w x),
            i ∉ u ∧ insert i u ∈ Finset.univ.filter (fun x => lost x < w x)) := by
      constructor <;> intro h lost hlt
      · have hsub : @Finset.filter (Finset (Fin n)) (fun x => lost x < w x) (fun x => Classical.propDecidable (lost x < w x)) Finset.univ =
            Finset.univ.filter (fun x => lost x < w x) := by ext x; simp
        have hk := (keeps_iff_pairs_any n (fun i x => Classical.propDecidable (i ∈ x))
          (fun a b => Classical.propDecidable (a = b))
          (@Finset.filter (Finset (Fin n)) (fun x => lost x < w x) (fun x => Classical.propDecidable (lost x < w x)) Finset.univ)).mp (h lost hlt)
        rwa [hsub] at hk
      · have hsub : @Finset.filter (Finset (Fin n)) (fun x => lost x < w x) (fun x => Classical.propDecidable (lost x < w x)) Finset.univ =
            Finset.univ.filter (fun x => lost x < w x) := by ext x; simp
        have hk := h lost hlt
        rw [← hsub] at hk
        exact (keeps_iff_pairs_any n (fun i x => Classical.propDecidable (i ∈ x))
          (fun a b => Classical.propDecidable (a = b))
          (@Finset.filter (Finset (Fin n)) (fun x => lost x < w x) (fun x => Classical.propDecidable (lost x < w x)) Finset.univ)).mpr hk
    rw [hstep, valid_iff_min_margin]
    constructor
    · intro hall; exact hall b
    · intro hle i; exact hle.trans (margin_b_le_margin_i n (K - H.card) b i w hw_sum)
  have hw_eq : (fun x : Finset (Fin n) =>
      letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
      let P := 2 ^ (n - 1)
      let lo := fun j : Fin P => (row j).val
      let hi := fun j : Fin P => insert b (lo j)
      let block := fun c : Finset (Fin P) => c.image lo ∪ (Finset.univ \ c).image hi
      let K := 2 * k + 1
      let C := fun i : Fin K => Finset.univ.filter (fun j : Fin P => i ∈ F j)
      (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))).card) = w := by
    funext x
    dsimp only [w, C]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply and_congr_right
    intro _
    have hCi : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
        Finset.univ.filter (fun j : Fin P => i ∈ F j)) = Finset.univ.filter (fun j : Fin P => i ∈ F j) := by
      ext j; simp
    have hbl : ∀ c1 c2 : Finset (Fin P), c1 = c2 →
        ((letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
          x ∈ c1.image lo ∪ (Finset.univ \ c1).image (fun j => insert b (lo j))) ↔ x ∈ block c2) := by
      intro c1 c2 hc; subst hc
      dsimp only [block]
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
        · exact Or.inl ⟨j, hj, rfl⟩
        · exact Or.inr ⟨j, hj, by dsimp only [hi]; ext y; simp⟩
      · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
        · exact Or.inl ⟨j, hj, rfl⟩
        · exact Or.inr ⟨j, hj, by dsimp only [hi]; ext y; simp⟩
    exact hbl _ _ hCi
  trans (Mb : Int)
  · norm_cast
    have hcard_Icc : (Finset.Icc 1 Mb).card = Mb := by rw [Nat.card_Icc]; omega
    rw [← hcard_Icc]
    congr 1
    ext d
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
    let w' : Finset (Fin n) → Nat := fun x =>
      letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
      let P := 2 ^ (n - 1)
      let lo := fun j : Fin P => (row j).val
      let hi := fun j : Fin P => insert b (lo j)
      let block := fun c : Finset (Fin P) => c.image lo ∪ (Finset.univ \ c).image hi
      let K := 2 * k + 1
      let C := fun i : Fin K => Finset.univ.filter (fun j : Fin P => i ∈ F j)
      (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))).card
    have hwx : ∀ x : Finset (Fin n), w' x = w x := fun x => congrFun hw_eq x
    dsimp only [w'] at hwx
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      refine ⟨h1, ?_⟩
      have hval : ∀ lost : Finset (Fin n) → Nat, (∑ x, lost x) < d →
          ∀ i : Fin n, ∃ u ∈ Finset.univ.filter (fun x => lost x < w x),
            i ∉ u ∧ insert i u ∈ Finset.univ.filter (fun x => lost x < w x) := by
        intro lost hlt i
        have hk := (keeps_iff_pairs_any n (fun i x => Classical.propDecidable (i ∈ x))
          (fun a b => Classical.propDecidable (a = b)) _).mp (h3 lost hlt) i
        obtain ⟨u, hu, hi, hins⟩ := hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hins
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hwx u]; exact hu⟩, hi,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hwx (insert i u)]; exact hins⟩⟩
      exact (valid_iff_min_margin n d w).mp hval b
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, le_trans h3 hMb_le⟩, ?_⟩
      have hval := (valid_iff_min_margin n d w).mpr (fun i => h3.trans (margin_b_le_margin_i n (K - H.card) b i w hw_sum))
      intro lost hlt
      refine (keeps_iff_pairs_any n (fun i x => Classical.propDecidable (i ∈ x))
        (fun a b => Classical.propDecidable (a = b)) _).mpr ?_
      intro i
      obtain ⟨u, hu, hi, hins⟩ := hval lost hlt i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hins
      exact ⟨u, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hwx u]; exact hu, hi,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hwx (insert i u)]; exact hins⟩
  · rw [hMb_eq, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hjA
    have hle1 : (F j ∩ H).card ≤ (F j).card := Finset.card_le_card Finset.inter_subset_left
    rw [hFA j hjA] at hle1
    exact psi_nat k H.card (F j ∩ H).card hle1 (by omega)

private theorem main_proof_abstract {P K k r : Nat} (hr2 : 2 ≤ r) (hrk : r ≤ k) (hK : K = 2 * k + 1)
    (A : Finset (Fin P))
    (score : (Fin P → Finset (Fin K)) → Finset (Fin K) → Nat)
    (box : ((Fin r × Bool) ↪ Fin K) → Finset (Finset (Fin K)))
    (hbox_mem : ∀ (e : (Fin r × Bool) ↪ Fin K) (H : Finset (Fin K)),
      H ∈ box e ↔ ∃ s : Fin r → Bool, H = Finset.univ.image (fun i : Fin r => e (i, s i)))
    (hscore_eq : ∀ F : Fin P → Finset (Fin K),
      ((∀ j ∈ A, (F j).card = k) ∧ ∀ j, j ∉ A → F j = ∅) →
      ∀ H : Finset (Fin K), H.card ≤ k →
        (score F H : Int) = ∑ j ∈ A, psi k H.card (F j ∩ H).card) :
    (∃ F G : Fin P → Finset (Fin K),
      ((∀ j ∈ A, (F j).card = k) ∧ ∀ j, j ∉ A → F j = ∅) ∧
      ((∀ j ∈ A, (G j).card = k) ∧ ∀ j, j ∉ A → G j = ∅) ∧
      (∀ H : Finset (Fin K), H.card < r → score F H = score G H) ∧
      (∃ H ∈ (Finset.univ : Finset (Fin K)).powersetCard r, score F H ≠ score G H) ∧
      ∀ e : (Fin r × Bool) ↪ Fin K,
        ∃ H ∈ box e, score F H = score G H) ↔
    3 * 2 ^ (r - 2) ≤ A.card := by
  have hpoly : ∀ (F' : Fin P → Finset (Fin K)) (H : Finset (Fin K)),
      (∑ j ∈ A, psi k H.card (F' j ∩ H).card) =
      ∑ d ∈ Finset.range (H.card + 1), alpha k H.card d *
        ∑ S ∈ H.powersetCard d, ((A.filter (fun j => S ⊆ F' j)).card : Int) := by
    intro F' H
    have h1 : ∀ j ∈ A, psi k H.card (F' j ∩ H).card =
        ∑ d ∈ Finset.range (H.card + 1), alpha k H.card d * (Nat.choose (F' j ∩ H).card d : Int) :=
      fun j _ => newton_interp k H.card (F' j ∩ H).card (Finset.card_le_card Finset.inter_subset_right)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d _
    rw [← Finset.mul_sum, sum_choose_eq_sum_powersetCard]
  have hscore_equiv : ∀ (F G : Fin P → Finset (Fin K)),
      ((∀ j ∈ A, (F j).card = k) ∧ ∀ j, j ∉ A → F j = ∅) →
      ((∀ j ∈ A, (G j).card = k) ∧ ∀ j, j ∉ A → G j = ∅) →
      ((∀ H : Finset (Fin K), H.card < r → score F H = score G H) ↔
        ∀ S : Finset (Fin K), S.card < r →
          (A.filter (fun j => S ⊆ F j)).card = (A.filter (fun j => S ⊆ G j)).card) ∧
      ((∀ S : Finset (Fin K), S.card < r →
          (A.filter (fun j => S ⊆ F j)).card = (A.filter (fun j => S ⊆ G j)).card) →
        ∀ H : Finset (Fin K), H.card = r →
          (score F H = score G H ↔
            (A.filter (fun j => H ⊆ F j)).card = (A.filter (fun j => H ⊆ G j)).card)) := by
    intro F G hBF hBG
    have hstep_top : ∀ (H : Finset (Fin K)), 1 ≤ H.card → H.card ≤ k →
        (∀ S : Finset (Fin K), S.card < H.card →
          (A.filter (fun j => S ⊆ F j)).card = (A.filter (fun j => S ⊆ G j)).card) →
        ((∑ j ∈ A, psi k H.card (F j ∩ H).card = ∑ j ∈ A, psi k H.card (G j ∩ H).card) ↔
         (A.filter (fun j => H ⊆ F j)).card = (A.filter (fun j => H ⊆ G j)).card) := by
      intro H hH1 _ hprev
      rw [hpoly F H, hpoly G H, Finset.sum_range_succ, Finset.sum_range_succ]
      have hlo_eq : (∑ d ∈ Finset.range H.card, alpha k H.card d *
            ∑ S ∈ H.powersetCard d, ((A.filter (fun j => S ⊆ F j)).card : Int)) =
          (∑ d ∈ Finset.range H.card, alpha k H.card d *
            ∑ S ∈ H.powersetCard d, ((A.filter (fun j => S ⊆ G j)).card : Int)) := by
        apply Finset.sum_congr rfl; intro d hd
        rw [Finset.mem_range] at hd
        congr 1; apply Finset.sum_congr rfl; intro S hS
        rw [hprev S (by rw [(Finset.mem_powersetCard.mp hS).2]; exact hd)]
      rw [hlo_eq, add_left_cancel_iff]
      have htop_set : H.powersetCard H.card = {H} := Finset.powersetCard_self H
      rw [htop_set, Finset.sum_singleton, Finset.sum_singleton]
      have hnz := alpha_top_ne_zero k H.card hH1
      constructor
      · intro heq; exact_mod_cast mul_left_cancel₀ hnz heq
      · intro heq; rw [heq]
    constructor
    · constructor
      · intro hsc S hSlt
        have hind : ∀ t, t < r → ∀ S : Finset (Fin K), S.card = t →
            (A.filter (fun j => S ⊆ F j)).card = (A.filter (fun j => S ⊆ G j)).card := by
          intro t
          induction t using Nat.strong_induction_on with
          | ind t ih =>
            intro htr S hSt
            by_cases ht0 : t = 0
            · have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
              subst hSe; simp
            · have h1 := hscore_eq F hBF S (by omega)
              have h2 := hscore_eq G hBG S (by omega)
              have hscS : ((∑ j ∈ A, psi k S.card (F j ∩ S).card) = ∑ j ∈ A, psi k S.card (G j ∩ S).card) := by
                rw [← h1, ← h2]; exact_mod_cast hsc S (by omega)
              exact (hstep_top S (by omega) (by omega) (fun T hT => ih T.card (by omega) (by omega) T rfl)).mp hscS
        exact hind S.card hSlt S rfl
      · intro hdeg H hHlt
        have h1 := hscore_eq F hBF H (by omega)
        have h2 := hscore_eq G hBG H (by omega)
        have hEqInt : (∑ j ∈ A, psi k H.card (F j ∩ H).card) = ∑ j ∈ A, psi k H.card (G j ∩ H).card := by
          rw [hpoly F H, hpoly G H]
          apply Finset.sum_congr rfl; intro d hd
          rw [Finset.mem_range] at hd
          congr 1; apply Finset.sum_congr rfl; intro S hS
          rw [hdeg S (by rw [(Finset.mem_powersetCard.mp hS).2]; omega)]
        rw [← h1, ← h2] at hEqInt
        exact_mod_cast hEqInt
    · intro hdeg H hHr
      have h1 := hscore_eq F hBF H (by omega)
      have h2 := hscore_eq G hBG H (by omega)
      have hIntIff : ((∑ j ∈ A, psi k H.card (F j ∩ H).card) = ∑ j ∈ A, psi k H.card (G j ∩ H).card) ↔
          (A.filter (fun j => H ⊆ F j)).card = (A.filter (fun j => H ⊆ G j)).card :=
        hstep_top H (by omega) (by omega) (fun S hS => hdeg S (by omega))
      rw [← h1, ← h2] at hIntIff
      simpa [Nat.cast_inj] using hIntIff
  constructor
  · rintro ⟨F, G, hBF, hBG, hbef, ⟨H0, hH0, hne⟩, hbox⟩
    have heq := hscore_equiv F G hBF hBG
    have hdeg_bef := heq.1.mp hbef
    have hH0_card : H0.card = r := (Finset.mem_powersetCard.mp hH0).2
    have hdeg_ne : (A.filter (fun j => H0 ⊆ F j)).card ≠ (A.filter (fun j => H0 ⊆ G j)).card :=
      fun h => hne ((heq.2 hdeg_bef H0 hH0_card).mpr h)
    have hdeg_miss : ∀ e : (Fin r × Bool) ↪ Fin K,
        ∃ s : Fin r → Bool,
          let Hs := Finset.univ.image (fun i : Fin r => e (i, s i))
          (A.filter (fun j => Hs ⊆ F j)).card = (A.filter (fun j => Hs ⊆ G j)).card := by
      intro e
      obtain ⟨H, hHbox, hHeq⟩ := hbox e
      obtain ⟨s, rfl⟩ := (hbox_mem e H).mp hHbox
      have hcard : (Finset.univ.image (fun i : Fin r => e (i, s i))).card = r := by
        rw [Finset.card_image_of_injective _ (fun i1 i2 h => (Prod.mk.inj (e.injective h)).1)]
        simp
      exact ⟨s, (heq.2 hdeg_bef _ hcard).mp hHeq⟩
    exact forward_bound hr2 hrk hK A F G hBF.1 hBG.1 hdeg_bef ⟨H0, hH0, hdeg_ne⟩ hdeg_miss
  · intro hA
    obtain ⟨F, G, hBF, hBG, hdeg_bef, ⟨H0, hH0, hdeg_ne⟩, hdeg_miss⟩ :=
      backward_construction hr2 hrk hK A hA
    have heq := hscore_equiv F G hBF hBG
    refine ⟨F, G, hBF, hBG, heq.1.mpr hdeg_bef, ⟨H0, hH0, ?_⟩, ?_⟩
    · intro hsc
      exact hdeg_ne ((heq.2 hdeg_bef H0 (Finset.mem_powersetCard.mp hH0).2).mp hsc)
    · intro e
      obtain ⟨s, hs⟩ := hdeg_miss e
      let Hs := Finset.univ.image (fun i : Fin r => e (i, s i))
      have hcard : Hs.card = r := by
        rw [Finset.card_image_of_injective _ (fun i1 i2 h => (Prod.mk.inj (e.injective h)).1)]
        simp
      exact ⟨Hs, (hbox_mem e Hs).mpr ⟨s, rfl⟩, (heq.2 hdeg_bef Hs hcard).mpr hs⟩

end PEqualNP.Outside.L_meta_60493_aux

theorem PEqualNP.Outside.L_meta_60493 : (∀ n : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))

  ∀ b : Fin n,
    let P := 2^(n-1)
    ∀ row : Fin P ≃ {x : W // b ∉ x},
      let lo := fun j : Fin P => (row j).val
      let hi := fun j : Fin P => insert b (lo j)
      let block := fun c : Finset (Fin P) => c.image lo ∪ (Finset.univ \ c).image hi
      ∀ k r : Nat, 2 ≤ r → r ≤ k →
        let K := 2*k+1
        let E := (Finset.univ : Finset (Fin K)).powersetCard r
        let bank := fun (A : Finset (Fin P)) (F : Fin P → Finset (Fin K)) =>
          (∀ j ∈ A, (F j).card = k) ∧ ∀ j : Fin P, j ∉ A → F j = ∅
        let score := fun (F : Fin P → Finset (Fin K)) (H : Finset (Fin K)) =>
          let C := fun i : Fin K => Finset.univ.filter (fun j : Fin P => i ∈ F j)
          let w := fun x : W => (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))).card
          ((Finset.Icc 1 (K*P)).filter (fun d => valid d w)).card
        let before := fun (F G : Fin P → Finset (Fin K)) =>
          ∀ H : Finset (Fin K), H.card < r → score F H = score G H
        let box := fun e : (Fin r × Bool) ↪ Fin K =>
          Finset.univ.image (fun s : Fin r → Bool =>
            Finset.univ.image (fun i : Fin r => e (i, s i)))
        ∀ A : Finset (Fin P),
          (∃ F G, bank A F ∧ bank A G ∧ before F G ∧
            (∃ H ∈ E, score F H ≠ score G H) ∧
            ∀ e : (Fin r × Bool) ↪ Fin K,
              ∃ H ∈ box e, score F H = score G H) ↔ 3*2^(r-2) ≤ A.card) := by
  intro n
  dsimp only
  intro b row k r hr2 hrk A
  exact PEqualNP.Outside.L_meta_60493_aux.main_proof_abstract hr2 hrk rfl A _ _
    (fun e H => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨s, rfl⟩; exact ⟨s, by ext x; simp⟩
      · rintro ⟨s, rfl⟩; exact ⟨s, by ext x; simp⟩)
    (fun F hBF H hHk => by
      have h := PEqualNP.Outside.L_meta_60493_aux.score_eq_psi_dec n b row k A F hBF.1 hBF.2 H hHk
      dsimp only at h
      exact h)
