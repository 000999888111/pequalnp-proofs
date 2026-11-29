import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1691_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

lemma wires_step (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      Circuit.wires ⟨gs, 0⟩ x ++ [g.op.eval (g.inputs.map fun i => (Circuit.wires ⟨gs, 0⟩ x).getD i false)] := by
  simp [Circuit.wires, List.foldl_append]

lemma wires_append (gs1 gs2 : List Gate) (x : List Bool) :
    Circuit.wires ⟨gs1 ++ gs2, 0⟩ x = Circuit.wires ⟨gs2, 0⟩ (Circuit.wires ⟨gs1, 0⟩ x) := by
  simp [Circuit.wires, List.foldl_append]

lemma wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.size := by
  rcases C with ⟨gs, out⟩
  change (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
    rw [wires_step, List.length_append, List.length_singleton, ih, List.length_append, List.length_singleton]
    omega

lemma wires_getD_prefix (gs : List Gate) (g : Gate) (x : List Bool) {i : Nat}
    (hi : i < x.length + gs.length) :
    (Circuit.wires ⟨gs ++ [g], 0⟩ x).getD i false = (Circuit.wires ⟨gs, 0⟩ x).getD i false := by
  rw [wires_step]
  have hlen : (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := wires_length ⟨gs, 0⟩ x
  have hi' : i < (Circuit.wires ⟨gs, 0⟩ x).length := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi']

lemma wires_getD_input (C : Circuit) (x : List Bool) {i : Nat} (hi : i < x.length) :
    (C.wires x).getD i false = x.getD i false := by
  rcases C with ⟨gs, out⟩
  change (Circuit.wires ⟨gs, 0⟩ x).getD i false = x.getD i false
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
    rw [wires_getD_prefix gs g x (by omega), ih]

lemma wires_getD_append_left (gs1 gs2 : List Gate) (x : List Bool) {i : Nat}
    (hi : i < x.length + gs1.length) :
    (Circuit.wires ⟨gs1 ++ gs2, 0⟩ x).getD i false = (Circuit.wires ⟨gs1, 0⟩ x).getD i false := by
  rw [wires_append]
  have hlen : (Circuit.wires ⟨gs1, 0⟩ x).length = x.length + gs1.length := wires_length ⟨gs1, 0⟩ x
  exact wires_getD_input ⟨gs2, 0⟩ (Circuit.wires ⟨gs1, 0⟩ x) (by omega)

lemma wires_getD_gate (C : Circuit) (x : List Bool) (hR : ReadsBack x.length C)
    {j : Nat} (hj : j < C.size) :
    (C.wires x).getD (x.length + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => (C.wires x).getD i false) := by
  rcases C with ⟨gs, out⟩
  simp only [Circuit.size] at hj
  change (Circuit.wires ⟨gs, 0⟩ x).getD (x.length + j) false =
      (gateAt ⟨gs, 0⟩ j).op.eval ((gateAt ⟨gs, 0⟩ j).inputs.map fun i => (Circuit.wires ⟨gs, 0⟩ x).getD i false)
  have hR' : ReadsBack x.length ⟨gs, 0⟩ := hR
  clear hR
  induction gs using List.reverseRecOn with
  | nil => simp at hj
  | append_singleton gs g ih =>
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · have hRgs : ReadsBack x.length ⟨gs, 0⟩ := by
        intro j' hj' i hi
        have h1 := hR' j' (by simp [Circuit.size] at hj' ⊢; omega) i
        have hgat : gateAt ⟨gs ++ [g], 0⟩ j' = gateAt ⟨gs, 0⟩ j' := by
          simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa [Circuit.size] using hj')]
        rw [hgat] at h1
        exact h1 hi
      have hgat : gateAt ⟨gs ++ [g], 0⟩ j = gateAt ⟨gs, 0⟩ j := by
        simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      rw [wires_getD_prefix gs g x (by omega), hgat, ih hlt hRgs]
      congr 1
      apply List.map_congr_left
      intro i hi
      have hilt : i < x.length + j := hRgs j hlt i hi
      exact (wires_getD_prefix gs g x (by omega)).symm
    · have hjeq : j = gs.length := by omega
      subst hjeq
      have hgat : gateAt ⟨gs ++ [g], 0⟩ gs.length = g := by
        simp [gateAt, List.getD_eq_getElem?_getD]
      rw [hgat, wires_step]
      have hlen : (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := wires_length ⟨gs, 0⟩ x
      have hget : (Circuit.wires ⟨gs, 0⟩ x ++ [g.op.eval (g.inputs.map fun i => (Circuit.wires ⟨gs, 0⟩ x).getD i false)]).getD (x.length + gs.length) false =
          g.op.eval (g.inputs.map fun i => (Circuit.wires ⟨gs, 0⟩ x).getD i false) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hlen), hlen]
      rw [hget]
      congr 1
      apply List.map_congr_left
      intro i hi
      have hilt : i < x.length + gs.length := by
        have := hR' gs.length (by simp) i
        rw [hgat] at this
        exact this hi
      rw [← wires_step]
      exact (wires_getD_prefix gs g x hilt).symm

lemma readsBack_append {w : Nat} {gs1 gs2 : List Gate}
    (h1 : ReadsBack w ⟨gs1, 0⟩) (h2 : ReadsBack (w + gs1.length) ⟨gs2, 0⟩) :
    ReadsBack w ⟨gs1 ++ gs2, 0⟩ := by
  intro j hj i hi
  simp only [Circuit.size, List.length_append] at hj
  by_cases hlt : j < gs1.length
  · have hgat : gateAt ⟨gs1 ++ gs2, 0⟩ j = gateAt ⟨gs1, 0⟩ j := by
      simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    rw [hgat] at hi
    exact h1 j hlt i hi
  · have hj2 : j - gs1.length < gs2.length := by omega
    have hgat : gateAt ⟨gs1 ++ gs2, 0⟩ j = gateAt ⟨gs2, 0⟩ (j - gs1.length) := by
      simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : gs1.length ≤ j)]
    rw [hgat] at hi
    have := h2 (j - gs1.length) hj2 i hi
    omega

def oneHot (w : Nat) (i : Fin w) : List Bool :=
  List.ofFn (fun j : Fin w => decide (j = i))

lemma oneHot_length (w : Nat) (i : Fin w) : (oneHot w i).length = w := by
  simp [oneHot]

lemma oneHot_getD (w : Nat) (i : Fin w) {j : Nat} (hj : j < w) :
    (oneHot w i).getD j false = decide (j = i.val) := by
  simp [oneHot, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hj, Fin.ext_iff]

lemma orCircuit_linear (C : Circuit) (w : Nat) (hR : ReadsBack w C)
    (hOr : ∀ g ∈ C.gates, g.op = .or) (x : List Bool) (hx : x.length = w) :
    ∀ u < w + C.size,
      (C.wires x).getD u false = true ↔
        ∃ i : Fin w, x.getD i.val false = true ∧
          (C.wires (oneHot w i)).getD u false = true := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu
    by_cases hlt : u < w
    · rw [wires_getD_input C x (by omega)]
      constructor
      · intro htr
        refine ⟨⟨u, hlt⟩, htr, ?_⟩
        rw [wires_getD_input C (oneHot w ⟨u, hlt⟩) (by rw [oneHot_length]; exact hlt),
          oneHot_getD w ⟨u, hlt⟩ hlt]
        simp
      · rintro ⟨i, hxi, hoh⟩
        rw [wires_getD_input C (oneHot w i) (by rw [oneHot_length]; exact hlt),
          oneHot_getD w i hlt] at hoh
        simp only [decide_eq_true_eq] at hoh
        rwa [hoh]
    · let j : Fin C.size := ⟨u - w, by omega⟩
      have hueq : u = w + j.val := by dsimp [j]; omega
      rw [hueq]
      have hgmem : gateAt C j.val ∈ C.gates := by
        simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
        exact List.getElem_mem j.isLt
      have hop : (gateAt C j.val).op = .or := hOr _ hgmem
      have hgx := wires_getD_gate C x (hx ▸ hR) j.isLt
      rw [hx, hop] at hgx
      rw [hgx]
      simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
      constructor
      · rintro ⟨_, ⟨v, hv_in, rfl⟩, hv_tr⟩
        have hvlt : v < w + j.val := hR j.val j.isLt v hv_in
        obtain ⟨i, hxi, hvi⟩ := (ih v (by omega) (by omega)).mp hv_tr
        refine ⟨i, hxi, ?_⟩
        have hgi := wires_getD_gate C (oneHot w i) (by rw [oneHot_length]; exact hR) j.isLt
        rw [oneHot_length w i, hop] at hgi
        rw [hgi]
        simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
        exact ⟨_, ⟨v, hv_in, rfl⟩, hvi⟩
      · rintro ⟨i, hxi, hgi_tr⟩
        have hgi := wires_getD_gate C (oneHot w i) (by rw [oneHot_length]; exact hR) j.isLt
        rw [oneHot_length w i, hop] at hgi
        rw [hgi] at hgi_tr
        simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at hgi_tr
        rcases hgi_tr with ⟨_, ⟨v, hv_in, rfl⟩, hvi⟩
        have hvlt : v < w + j.val := hR j.val j.isLt v hv_in
        exact ⟨_, ⟨v, hv_in, rfl⟩, (ih v (by omega) (by omega)).mpr ⟨i, hxi, hvi⟩⟩

def chainOr (start acc : Nat) : List Nat → List Gate × Nat
  | [] => ([], acc)
  | w :: ws =>
    let res := chainOr (start + 1) start ws
    (⟨.or, [acc, w]⟩ :: res.1, res.2)

lemma chainOr_size (start acc : Nat) (ws : List Nat) :
    (chainOr start acc ws).1.length = ws.length := by
  induction ws generalizing start acc with
  | nil => rfl
  | cons w ws ih => simp [chainOr, ih]

lemma chainOr_gates (start acc : Nat) (ws : List Nat) :
    ∀ g ∈ (chainOr start acc ws).1, g.op = .or ∧ g.inputs.length = 2 := by
  induction ws generalizing start acc with
  | nil => intro g hg; simp [chainOr] at hg
  | cons w ws ih =>
    intro g hg
    simp only [chainOr, List.mem_cons] at hg
    rcases hg with rfl | hg'
    · exact ⟨rfl, rfl⟩
    · exact ih (start + 1) start g hg'

lemma chainOr_readsBack (start acc : Nat) (ws : List Nat)
    (hacc : acc < start) (hws : ∀ w ∈ ws, w < start) :
    ReadsBack start ⟨(chainOr start acc ws).1, 0⟩ := by
  induction ws generalizing start acc with
  | nil => intro j hj; simp [chainOr] at hj
  | cons w ws ih =>
    intro j hj i hi
    cases j with
    | zero =>
      simp only [gateAt, chainOr, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
        List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · simpa using hacc
      · simpa using hws i List.mem_cons_self
    | succ j' =>
      have hih := ih (start + 1) start (by omega) (fun u hu => by have := hws u (List.mem_cons_of_mem _ hu); omega)
      have hj' : j' < (chainOr (start + 1) start ws).1.length := by
        simp only [chainOr, List.length_cons] at hj; omega
      have hgat : gateAt ⟨(chainOr start acc (w :: ws)).1, 0⟩ (j' + 1) =
          gateAt ⟨(chainOr (start + 1) start ws).1, 0⟩ j' := by
        simp [gateAt, chainOr]
      rw [hgat] at hi
      have h1 := hih j' hj' i hi
      omega

lemma chainOr_out_lt (start acc : Nat) (ws : List Nat) (hacc : acc < start) :
    (chainOr start acc ws).2 < start + ws.length := by
  induction ws generalizing start acc with
  | nil => simpa [chainOr] using hacc
  | cons w ws ih =>
    have := ih (start + 1) start (by omega)
    simp only [chainOr, List.length_cons]
    omega

lemma chainOr_eval (xs : List Bool) (acc : Nat) (ws : List Nat)
    (hacc : acc < xs.length) (hws : ∀ w ∈ ws, w < xs.length) :
    (Circuit.wires ⟨(chainOr xs.length acc ws).1, 0⟩ xs).getD (chainOr xs.length acc ws).2 false =
      (xs.getD acc false || ws.any (fun w => xs.getD w false)) := by
  induction ws generalizing xs acc with
  | nil => simp [chainOr, Circuit.wires]
  | cons w ws ih =>
    let xs1 := xs ++ [xs.getD acc false || xs.getD w false]
    have hlen1 : xs1.length = xs.length + 1 := by simp [xs1]
    have hfold : Circuit.wires ⟨(chainOr xs.length acc (w :: ws)).1, 0⟩ xs =
        Circuit.wires ⟨(chainOr xs1.length xs.length ws).1, 0⟩ xs1 := by
      simp only [chainOr, Circuit.wires, List.foldl_cons, GateOp.eval, List.map_cons, List.map_nil,
        List.any_cons, List.any_nil, id_eq, Bool.or_false, hlen1]
      rfl
    have hres_eq : (chainOr xs.length acc (w :: ws)).2 = (chainOr xs1.length xs.length ws).2 := by
      simp [chainOr, hlen1]
    rw [hfold, hres_eq]
    have hih := ih xs1 xs.length (by simp [xs1]) (fun u hu => by have := hws u (List.mem_cons_of_mem _ hu); simp [xs1]; omega)
    rw [hih]
    have hget_last : xs1.getD xs.length false = (xs.getD acc false || xs.getD w false) := by
      simp [xs1, List.getD_eq_getElem?_getD]
    have hget_ws : ws.any (fun u => xs1.getD u false) = ws.any (fun u => xs.getD u false) := by
      rw [Bool.eq_iff_iff]; simp only [List.any_eq_true]
      constructor <;> rintro ⟨u, hu, h⟩ <;> refine ⟨u, hu, ?_⟩
      · have hult : u < xs.length := hws u (List.mem_cons_of_mem _ hu)
        simpa [xs1, List.getD_eq_getElem?_getD, List.getElem?_append_left hult] using h
      · have hult : u < xs.length := hws u (List.mem_cons_of_mem _ hu)
        simpa [xs1, List.getD_eq_getElem?_getD, List.getElem?_append_left hult] using h
    rw [hget_last, hget_ws, List.any_cons, Bool.or_assoc]

lemma chainOr_nonempty_finset {start : Nat} (S : Finset Nat) (hne : S.Nonempty) (hS : ∀ x ∈ S, x < start) :
    ∃ (gs : List Gate) (out : Nat),
      gs.length = S.card - 1 ∧
      (∀ g ∈ gs, g.op = .or ∧ g.inputs.length = 2) ∧
      ReadsBack start ⟨gs, 0⟩ ∧
      out < start + gs.length ∧
      ∀ (xs : List Bool), xs.length = start →
        (Circuit.wires ⟨gs, 0⟩ xs).getD out false = decide (∃ x ∈ S, xs.getD x false = true) := by
  cases hL : S.toList with
  | nil =>
    obtain ⟨x, hx⟩ := hne
    have := Finset.mem_toList.mpr hx
    rw [hL] at this; simp at this
  | cons a rest =>
    have hlen : rest.length = S.card - 1 := by
      have := Finset.length_toList S
      rw [hL, List.length_cons] at this; omega
    have ha : a < start := hS a (Finset.mem_toList.mp (by rw [hL]; simp))
    have hrest : ∀ x ∈ rest, x < start := fun x hx => hS x (Finset.mem_toList.mp (by rw [hL]; exact List.mem_cons_of_mem _ hx))
    let res := chainOr start a rest
    refine ⟨res.1, res.2, by rw [chainOr_size, hlen], chainOr_gates start a rest,
      chainOr_readsBack start a rest ha hrest, by rw [chainOr_size]; exact chainOr_out_lt start a rest ha, ?_⟩
    intro xs hxs
    have hev := chainOr_eval xs a rest (by omega) (fun w hw => by have := hrest w hw; omega)
    rw [hxs] at hev
    change (Circuit.wires ⟨(chainOr start a rest).1, 0⟩ xs).getD (chainOr start a rest).2 false = _
    rw [hev, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨x, hx, htr⟩)
      · exact ⟨a, Finset.mem_toList.mp (by rw [hL]; simp), h⟩
      · exact ⟨x, Finset.mem_toList.mp (by rw [hL]; exact List.mem_cons_of_mem _ hx), htr⟩
    · rintro ⟨x, hx, htr⟩
      have hx' := Finset.mem_toList.mpr hx
      rw [hL, List.mem_cons] at hx'
      rcases hx' with rfl | hx''
      · exact Or.inl htr
      · exact Or.inr ⟨x, hx'', htr⟩

def rewireIdx (w1 w2 : Nat) (mapIn : Fin w1 → Fin w2) (u : Nat) : Nat :=
  if h : u < w1 then (mapIn ⟨u, h⟩).val else w2 + (u - w1)

def rewireGate (w1 w2 : Nat) (mapIn : Fin w1 → Fin w2) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (rewireIdx w1 w2 mapIn)⟩

lemma rewire_eval (w1 w2 : Nat) (mapIn : Fin w1 → Fin w2) (gs : List Gate)
    (hR : ReadsBack w1 ⟨gs, 0⟩) (xs1 xs2 : List Bool)
    (hxs1 : xs1.length = w1) (hxs2 : xs2.length = w2)
    (hAgree : ∀ i : Fin w1, xs1.getD i.val false = xs2.getD (mapIn i).val false) :
    ∀ u < w1 + gs.length,
      (Circuit.wires ⟨gs.map (rewireGate w1 w2 mapIn), 0⟩ xs2).getD (rewireIdx w1 w2 mapIn u) false =
        (Circuit.wires ⟨gs, 0⟩ xs1).getD u false := by
  have hR2 : ReadsBack w2 ⟨gs.map (rewireGate w1 w2 mapIn), 0⟩ := by
    intro j hj i hi
    have hj' : j < gs.length := by simpa [Circuit.size] using hj
    have hgat : gateAt ⟨gs.map (rewireGate w1 w2 mapIn), 0⟩ j = rewireGate w1 w2 mapIn (gateAt ⟨gs, 0⟩ j) := by
      simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    rw [hgat] at hi
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hi
    have hvlt : v < w1 + j := hR j hj' v hv
    dsimp only [rewireIdx]
    split_ifs with h1
    · have := (mapIn ⟨v, h1⟩).isLt; omega
    · omega
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu
    by_cases hlt : u < w1
    · simp only [rewireIdx, dif_pos hlt]
      rw [wires_getD_input _ xs2 (by rw [hxs2]; exact (mapIn ⟨u, hlt⟩).isLt),
        wires_getD_input _ xs1 (by omega)]
      exact (hAgree ⟨u, hlt⟩).symm
    · simp only [rewireIdx, dif_neg hlt]
      let j : Nat := u - w1
      have hj : j < gs.length := by omega
      have hueq : u = w1 + j := by dsimp [j]; omega
      have h1 := wires_getD_gate ⟨gs.map (rewireGate w1 w2 mapIn), 0⟩ xs2 (hxs2 ▸ hR2) (j := j) (by simp [Circuit.size, hj])
      have h2 := wires_getD_gate ⟨gs, 0⟩ xs1 (hxs1 ▸ hR) (j := j) (by simp [Circuit.size, hj])
      rw [hxs2] at h1
      rw [hxs1] at h2
      rw [h1, hueq, h2]
      have hgat : gateAt ⟨gs.map (rewireGate w1 w2 mapIn), 0⟩ j = rewireGate w1 w2 mapIn (gateAt ⟨gs, 0⟩ j) := by
        simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      rw [hgat]
      simp only [rewireGate, List.map_map, Function.comp_def]
      congr 1
      apply List.map_congr_left
      intro v hv
      have hvlt : v < w1 + j := hR j hj v hv
      exact ih v (by omega) (by omega)

lemma rewire_readsBack (w1 w2 : Nat) (mapIn : Fin w1 → Fin w2) (gs : List Gate)
    (hR : ReadsBack w1 ⟨gs, 0⟩) :
    ReadsBack w2 ⟨gs.map (rewireGate w1 w2 mapIn), 0⟩ := by
  intro j hj i hi
  have hj' : j < gs.length := by simpa [Circuit.size] using hj
  have hgat : gateAt ⟨gs.map (rewireGate w1 w2 mapIn), 0⟩ j = rewireGate w1 w2 mapIn (gateAt ⟨gs, 0⟩ j) := by
    simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
  rw [hgat] at hi
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hi
  have hvlt : v < w1 + j := hR j hj' v hv
  dsimp only [rewireIdx]
  split_ifs with h1
  · have := (mapIn ⟨v, h1⟩).isLt; omega
  · omega

lemma transpose_or (r : Nat) (gs : List Gate)
    (hR : ReadsBack r ⟨gs, 0⟩)
    (hOr : ∀ g ∈ gs, g.op = .or ∧ g.inputs.length = 2) :
    ∀ (n : Nat) (taps : Fin n → Fin (r + gs.length)),
      (∀ l : Fin r, ∃ i : Fin n, (Circuit.wires ⟨gs, 0⟩ (oneHot r l)).getD (taps i).val false = true) →
      ∃ (E : Circuit) (out : Fin r → Fin (n + E.size)),
        r + E.size ≤ gs.length + n ∧
        ReadsBack n E ∧
        (∀ g ∈ E.gates, g.op = .or ∧ g.inputs.length = 2) ∧
        ∀ (i : Fin n) (l : Fin r),
          (E.wires (oneHot n i)).getD (out l).val false =
            (Circuit.wires ⟨gs, 0⟩ (oneHot r l)).getD (taps i).val false := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro n taps hCov
    have hind_r : ∀ (m : Nat), m ≤ r →
        ∃ (gsE : List Gate) (out : Fin m → Fin (n + gsE.length)),
          gsE.length = ∑ l : Fin m, ((Finset.univ.filter (fun i : Fin n => (taps i).val = l.val)).card - 1) ∧
          ReadsBack n ⟨gsE, 0⟩ ∧
          (∀ g ∈ gsE, g.op = .or ∧ g.inputs.length = 2) ∧
          ∀ (i : Fin n) (l : Fin m),
            (Circuit.wires ⟨gsE, 0⟩ (oneHot n i)).getD (out l).val false = decide ((taps i).val = l.val) := by
      intro m
      induction m with
      | zero =>
        intro _
        exact ⟨[], fun l => Fin.elim0 l, by simp, fun j hj => by simp [Circuit.size] at hj,
          fun _ hg => False.elim (List.not_mem_nil hg), fun _ l => Fin.elim0 l⟩
      | succ m' ih =>
        intro hm
        obtain ⟨gsE, outE, hlenE, hRE, hOrE, hEvE⟩ := ih (by omega)
        let S : Finset Nat := (Finset.univ.filter (fun i : Fin n => (taps i).val = m')).image Fin.val
        have hScard : S.card = (Finset.univ.filter (fun i : Fin n => (taps i).val = m')).card :=
          Finset.card_image_of_injective _ Fin.val_injective
        have hSne : S.Nonempty := by
          obtain ⟨i, hi⟩ := hCov ⟨m', hm⟩
          rw [wires_getD_input ⟨[], 0⟩ (oneHot r ⟨m', hm⟩) (by rw [oneHot_length]; exact (taps i).isLt),
            oneHot_getD r ⟨m', hm⟩ (taps i).isLt] at hi
          simp only [decide_eq_true_eq] at hi
          exact ⟨i.val, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩
        have hSlt : ∀ x ∈ S, x < n + gsE.length := by
          intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; omega
        obtain ⟨gsNew, wNew, hlenNew, hOrNew, hRNew, hwNew, hEvNew⟩ :=
          chainOr_nonempty_finset S hSne hSlt
        let gsAll := gsE ++ gsNew
        have hlenAll : gsAll.length = ∑ l : Fin (m' + 1), ((Finset.univ.filter (fun i : Fin n => (taps i).val = l.val)).card - 1) := by
          rw [Fin.sum_univ_castSucc]
          simp only [gsAll, List.length_append, hlenE, hlenNew, hScard, Fin.val_castSucc, Fin.val_last]
        let outAll : Fin (m' + 1) → Fin (n + gsAll.length) := fun l =>
          if hl : l.val < m' then ⟨(outE ⟨l.val, hl⟩).val, by simp [gsAll]; omega⟩
          else ⟨wNew, by simp [gsAll]; omega⟩
        refine ⟨gsAll, outAll, hlenAll, readsBack_append hRE hRNew, fun g hg => ?_, fun i l => ?_⟩
        · rcases List.mem_append.mp hg with hg1 | hg2
          · exact hOrE g hg1
          · exact hOrNew g hg2
        · by_cases hl : l.val < m'
          · simp only [outAll, dif_pos hl]
            rw [wires_getD_append_left gsE gsNew (oneHot n i) (by rw [oneHot_length]; exact (outE ⟨l.val, hl⟩).isLt)]
            exact hEvE i ⟨l.val, hl⟩
          · have hleq : l.val = m' := by omega
            simp only [outAll, dif_neg hl, hleq]
            rw [wires_append, hEvNew (Circuit.wires ⟨gsE, 0⟩ (oneHot n i)) (by rw [wires_length ⟨gsE, 0⟩, oneHot_length]; rfl)]
            rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
            constructor
            · rintro ⟨x, hxS, htr⟩
              obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hxS
              rw [wires_getD_input ⟨gsE, 0⟩ (oneHot n i) (by rw [oneHot_length]; exact i'.isLt),
                oneHot_getD n i i'.isLt] at htr
              simp only [decide_eq_true_eq] at htr
              have hi_eq : i' = i := Fin.ext htr
              subst hi_eq
              exact (Finset.mem_filter.mp hi').2
            · intro ht
              refine ⟨i.val, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩, ?_⟩
              rw [wires_getD_input ⟨gsE, 0⟩ (oneHot n i) (by rw [oneHot_length]; exact i.isLt),
                oneHot_getD n i i.isLt]
              simp
    obtain ⟨gsE, outE, hlenE, hRE, hOrE, hEvE⟩ := hind_r r le_rfl
    have hsum : ∑ l : Fin r, (Finset.univ.filter (fun i : Fin n => (taps i).val = l.val)).card = n := by
      rw [← Finset.card_biUnion]
      · have : (Finset.univ : Finset (Fin r)).biUnion (fun l => Finset.univ.filter (fun i : Fin n => (taps i).val = l.val)) = Finset.univ := by
          ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
          exact ⟨⟨(taps i).val, by simpa using (taps i).isLt⟩, rfl⟩
        rw [this, Finset.card_univ, Fintype.card_fin]
      · intro a _ b _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro i ha hb
        exact hne (Fin.ext ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2))
    have hge1 : ∀ l : Fin r, 1 ≤ (Finset.univ.filter (fun i : Fin n => (taps i).val = l.val)).card := by
      intro l
      obtain ⟨i, hi⟩ := hCov l
      rw [wires_getD_input ⟨[], 0⟩ (oneHot r l) (by rw [oneHot_length]; exact (taps i).isLt),
        oneHot_getD r l (taps i).isLt] at hi
      simp only [decide_eq_true_eq] at hi
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hcard_eq : r + gsE.length = n := by
      rw [hlenE]
      have h1 : ∑ l : Fin r, ((Finset.univ.filter (fun i : Fin n => (taps i).val = l.val)).card - 1 + 1) =
          ∑ l : Fin r, (Finset.univ.filter (fun i : Fin n => (taps i).val = l.val)).card := by
        apply Finset.sum_congr rfl; intro l _; have := hge1 l; omega
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin, hsum] at h1
      omega
    refine ⟨⟨gsE, 0⟩, outE, by simp [Circuit.size]; omega, hRE, hOrE, fun i l => ?_⟩
    rw [hEvE i l, wires_getD_input ⟨[], 0⟩ (oneHot r l) (by rw [oneHot_length]; exact (taps i).isLt),
      oneHot_getD r l (taps i).isLt]
  | append_singleton gs g ih =>
    intro n taps hCov
    have hRgs : ReadsBack r ⟨gs, 0⟩ := by
      intro j hj i hi
      have hj' : j < gs.length := by simpa [Circuit.size] using hj
      have h1 := hR j (by simp [Circuit.size]; omega) i
      have hgat : gateAt ⟨gs ++ [g], 0⟩ j = gateAt ⟨gs, 0⟩ j := by
        simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hj']
      rw [hgat] at h1; exact h1 hi
    have hOrgs : ∀ g' ∈ gs, g'.op = .or ∧ g'.inputs.length = 2 :=
      fun g' hg' => hOr g' (List.mem_append_left _ hg')
    have hgProp := hOr g (List.mem_append_right _ List.mem_cons_self)
    cases hginp : g.inputs with
    | nil => simp [hginp] at hgProp
    | cons a rest =>
      cases rest with
      | nil => simp [hginp] at hgProp
      | cons b rest2 =>
        have hrest2 : rest2 = [] := by cases rest2; rfl; simp [hginp] at hgProp
        subst hrest2
        have hgat_last : gateAt ⟨gs ++ [g], 0⟩ gs.length = g := by
          simp [gateAt, List.getD_eq_getElem?_getD]
        have halt : a < r + gs.length := by
          have := hR gs.length (by simp [Circuit.size]) a
          rw [hgat_last, hginp] at this; exact this (by simp)
        have hblt : b < r + gs.length := by
          have := hR gs.length (by simp [Circuit.size]) b
          rw [hgat_last, hginp] at this; exact this (by simp)
        have hlast_ev : ∀ l : Fin r,
            (Circuit.wires ⟨gs ++ [g], 0⟩ (oneHot r l)).getD (r + gs.length) false =
              ((Circuit.wires ⟨gs, 0⟩ (oneHot r l)).getD a false || (Circuit.wires ⟨gs, 0⟩ (oneHot r l)).getD b false) := by
          intro l
          have h1 := wires_getD_gate ⟨gs ++ [g], 0⟩ (oneHot r l) (by rw [oneHot_length]; exact hR) (j := gs.length) (by simp [Circuit.size])
          rw [oneHot_length r l, hgat_last, hgProp.1, hginp] at h1
          rw [h1]
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
          rw [wires_getD_prefix gs g (oneHot r l) (by rw [oneHot_length]; exact halt),
            wires_getD_prefix gs g (oneHot r l) (by rw [oneHot_length]; exact hblt)]
        let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (taps i).val = r + gs.length)
        by_cases hSne : S.Nonempty
        · let S_nat : Finset Nat := S.image Fin.val
          have hSnat_card : S_nat.card = S.card := Finset.card_image_of_injective _ Fin.val_injective
          have hSnat_ne : S_nat.Nonempty := hSne.image Fin.val
          obtain ⟨gsS, wS, hlenS, hOrS, hRS, hwS, hEvS⟩ :=
            chainOr_nonempty_finset S_nat hSnat_ne (fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact i.isLt)
          let rem : List (Fin n) := (Finset.univ \ S).toList
          have hrem_len : rem.length = n - S.card := by
            rw [Finset.length_toList]
            have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
            have huniv : (Finset.univ : Finset (Fin n)).card = n := by simp
            omega
          let n' : Nat := rem.length + 2
          let mapIn : Fin n' → Fin (n + gsS.length) := fun u =>
            if hu : u.val < rem.length then ⟨(rem[u.val]'hu).val, by omega⟩
            else ⟨wS, hwS⟩
          let taps' : Fin n' → Fin (r + gs.length) := fun u =>
            if hu : u.val < rem.length then
              have hnotS : rem[u.val]'hu ∉ S := (Finset.mem_sdiff.mp (Finset.mem_toList.mp (List.getElem_mem hu))).2
              have hne : (taps (rem[u.val]'hu)).val ≠ r + gs.length := fun h => hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              have hlt := (taps (rem[u.val]'hu)).isLt
              ⟨(taps (rem[u.val]'hu)).val, by simp only [List.length_append, List.length_singleton] at hlt; omega⟩
            else if u.val = rem.length then ⟨a, halt⟩ else ⟨b, hblt⟩
          have hCov' : ∀ l : Fin r, ∃ u : Fin n', (Circuit.wires ⟨gs, 0⟩ (oneHot r l)).getD (taps' u).val false = true := by
            intro l
            obtain ⟨i, hi⟩ := hCov l
            by_cases hiS : i ∈ S
            · have ht : (taps i).val = r + gs.length := (Finset.mem_filter.mp hiS).2
              rw [ht, hlast_ev l, Bool.or_eq_true] at hi
              rcases hi with ha_tr | hb_tr
              · refine ⟨⟨rem.length, by dsimp [n']; omega⟩, ?_⟩
                dsimp only [taps']; rw [dif_neg (by omega), if_pos rfl]; exact ha_tr
              · refine ⟨⟨rem.length + 1, by dsimp [n']; omega⟩, ?_⟩
                dsimp only [taps']; rw [dif_neg (by omega), if_neg (by omega)]; exact hb_tr
            · have hirem : i ∈ rem := Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiS⟩)
              obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hirem
              refine ⟨⟨idx, by dsimp [n']; omega⟩, ?_⟩
              have hlt : (taps i).val < r + gs.length := by
                have h1 := (taps i).isLt
                have h2 : (taps i).val ≠ r + gs.length := fun h => hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                simp only [List.length_append, List.length_singleton] at h1; omega
              rw [wires_getD_prefix gs g (oneHot r l) (by rw [oneHot_length]; exact hlt)] at hi
              simp only [taps', dif_pos hidx_lt, hidx_eq, hi]
          obtain ⟨E', out', hE'_size, hRE', hOrE', hEvE'⟩ := ih hRgs hOrgs n' taps' hCov'
          let gs2 : List Gate := E'.gates.map (rewireGate n' (n + gsS.length) mapIn)
          let E : Circuit := ⟨gsS ++ gs2, 0⟩
          have hE_size : E.size = gsS.length + E'.size := by simp [E, gs2, Circuit.size]
          have hE_bound : r + E.size ≤ (gs ++ [g]).length + n := by
            have hSc : 1 ≤ S.card := Finset.card_pos.mpr hSne
            have hSle : S.card ≤ n := by simpa using Finset.card_le_card (Finset.subset_univ S)
            simp only [List.length_append, List.length_singleton]
            dsimp only [n'] at hE'_size
            omega
          have hRE : ReadsBack n E := readsBack_append hRS (rewire_readsBack n' (n + gsS.length) mapIn E'.gates hRE')
          have hOrE : ∀ g' ∈ E.gates, g'.op = .or ∧ g'.inputs.length = 2 := by
            intro g' hg'
            rcases List.mem_append.mp hg' with h1 | h2
            · exact hOrS g' h1
            · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp h2
              have := hOrE' g0 hg0
              exact ⟨this.1, by simp [rewireGate, this.2]⟩
          let out : Fin r → Fin (n + E.size) := fun l =>
            ⟨rewireIdx n' (n + gsS.length) mapIn (out' l).val, by
              dsimp only [rewireIdx]
              split_ifs with h1
              · have := (mapIn ⟨(out' l).val, h1⟩).isLt; omega
              · have := (out' l).isLt; omega⟩
          refine ⟨E, out, hE_bound, hRE, hOrE, fun i l => ?_⟩
          have hxsS_len : (Circuit.wires ⟨gsS, 0⟩ (oneHot n i)).length = n + gsS.length := by
            rw [wires_length ⟨gsS, 0⟩, oneHot_length]; rfl
          let v : List Bool := List.ofFn (fun u : Fin n' => (Circuit.wires ⟨gsS, 0⟩ (oneHot n i)).getD (mapIn u).val false)
          have hv_len : v.length = n' := List.length_ofFn
          have hv_agree : ∀ u : Fin n', v.getD u.val false = (Circuit.wires ⟨gsS, 0⟩ (oneHot n i)).getD (mapIn u).val false := by
            intro u; dsimp only [v]; rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos u.isLt]; rfl
          have hE_eq : (E.wires (oneHot n i)).getD (out l).val false = (E'.wires v).getD (out' l).val false := by
            dsimp only [E, out]
            rw [wires_append]
            exact rewire_eval n' (n + gsS.length) mapIn E'.gates hRE' v (Circuit.wires ⟨gsS, 0⟩ (oneHot n i)) hv_len hxsS_len hv_agree (out' l).val (out' l).isLt
          rw [hE_eq, Bool.eq_iff_iff, orCircuit_linear E' n' hRE' (fun g' hg' => (hOrE' g' hg').1) v hv_len (out' l).val (out' l).isLt]
          have hwS_ev : (Circuit.wires ⟨gsS, 0⟩ (oneHot n i)).getD wS false = decide (i ∈ S) := by
            rw [hEvS (oneHot n i) (oneHot_length n i), Bool.eq_iff_iff]
            simp only [decide_eq_true_eq]
            constructor
            · rintro ⟨x, hx, htr⟩
              obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hx
              rw [oneHot_getD n i i'.isLt] at htr
              simp only [decide_eq_true_eq] at htr
              exact Fin.ext htr ▸ hi'
            · intro hiS
              refine ⟨i.val, Finset.mem_image.mpr ⟨i, hiS, rfl⟩, ?_⟩
              rw [oneHot_getD n i i.isLt]; simp
          by_cases hiS : i ∈ S
          · have ht : (taps i).val = r + gs.length := (Finset.mem_filter.mp hiS).2
            rw [ht, hlast_ev l, Bool.or_eq_true]
            constructor
            · rintro ⟨u, hvu, hEu⟩
              rw [hv_agree u] at hvu
              rw [hEvE' u l] at hEu
              by_cases hu : u.val < rem.length
              · simp only [mapIn, dif_pos hu] at hvu
                rw [wires_getD_input ⟨gsS, 0⟩ (oneHot n i) (by rw [oneHot_length]; exact (rem[u.val]'hu).isLt),
                  oneHot_getD n i (rem[u.val]'hu).isLt] at hvu
                simp only [decide_eq_true_eq] at hvu
                have hnotS := (Finset.mem_sdiff.mp (Finset.mem_toList.mp (List.getElem_mem hu))).2
                exact absurd (Fin.ext hvu ▸ hiS) hnotS
              · by_cases hua : u.val = rem.length
                · simp only [taps', dif_neg hu, if_pos hua] at hEu
                  exact Or.inl hEu
                · simp only [taps', dif_neg hu, if_neg hua] at hEu
                  exact Or.inr hEu
            · rintro (ha_tr | hb_tr)
              · refine ⟨⟨rem.length, by dsimp [n']; omega⟩, ?_, ?_⟩
                · rw [hv_agree]; dsimp only [mapIn]; rw [dif_neg (by omega), hwS_ev]; simp [hiS]
                · rw [hEvE']; dsimp only [taps']; rw [dif_neg (by omega), if_pos rfl]; exact ha_tr
              · refine ⟨⟨rem.length + 1, by dsimp [n']; omega⟩, ?_, ?_⟩
                · rw [hv_agree]; dsimp only [mapIn]; rw [dif_neg (by omega), hwS_ev]; simp [hiS]
                · rw [hEvE']; dsimp only [taps']; rw [dif_neg (by omega), if_neg (by omega)]; exact hb_tr
          · have hlt : (taps i).val < r + gs.length := by
              have h1 := (taps i).isLt
              have h2 : (taps i).val ≠ r + gs.length := fun h => hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              simp only [List.length_append, List.length_singleton] at h1; omega
            rw [wires_getD_prefix gs g (oneHot r l) (by rw [oneHot_length]; exact hlt)]
            constructor
            · rintro ⟨u, hvu, hEu⟩
              rw [hv_agree u] at hvu
              rw [hEvE' u l] at hEu
              by_cases hu : u.val < rem.length
              · simp only [mapIn, dif_pos hu] at hvu
                rw [wires_getD_input ⟨gsS, 0⟩ (oneHot n i) (by rw [oneHot_length]; exact (rem[u.val]'hu).isLt),
                  oneHot_getD n i (rem[u.val]'hu).isLt] at hvu
                simp only [decide_eq_true_eq] at hvu
                have hieq : rem[u.val]'hu = i := Fin.ext hvu
                simpa [taps', dif_pos hu, hieq] using hEu
              · simp only [mapIn, dif_neg hu, hwS_ev, hiS, decide_false] at hvu
                exact Bool.noConfusion hvu
            · intro htr
              have hirem : i ∈ rem := Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiS⟩)
              obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hirem
              refine ⟨⟨idx, by dsimp [n']; omega⟩, ?_, ?_⟩
              · rw [hv_agree]; simp only [mapIn, dif_pos hidx_lt, hidx_eq]
                rw [wires_getD_input ⟨gsS, 0⟩ (oneHot n i) (by rw [oneHot_length]; exact i.isLt),
                  oneHot_getD n i i.isLt]; simp
              · rw [hEvE']; simpa [taps', dif_pos hidx_lt, hidx_eq] using htr
        · have hnotS : ∀ i : Fin n, (taps i).val < r + gs.length := by
            intro i
            have h1 := (taps i).isLt
            have h2 : (taps i).val ≠ r + gs.length := fun h => hSne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
            simp only [List.length_append, List.length_singleton] at h1; omega
          let taps' : Fin n → Fin (r + gs.length) := fun i => ⟨(taps i).val, hnotS i⟩
          have hCov' : ∀ l : Fin r, ∃ i : Fin n, (Circuit.wires ⟨gs, 0⟩ (oneHot r l)).getD (taps' i).val false = true := by
            intro l
            obtain ⟨i, hi⟩ := hCov l
            rw [wires_getD_prefix gs g (oneHot r l) (by rw [oneHot_length]; exact hnotS i)] at hi
            exact ⟨i, hi⟩
          obtain ⟨E, out, hsz, hRE, hOrE, hEvE⟩ := ih hRgs hOrgs n taps' hCov'
          refine ⟨E, out, by simp; omega, hRE, hOrE, fun i l => ?_⟩
          rw [wires_getD_prefix gs g (oneHot r l) (by rw [oneHot_length]; exact hnotS i)]
          exact hEvE i l

lemma binary_cone_or (w : Nat) (gs : List Gate) (hR : ReadsBack w ⟨gs, 0⟩)
    (hOr : ∀ g ∈ gs, g.op = .or ∧ g.inputs.length = 2)
    (out : Fin (w + gs.length))
    (hUsed : ∀ l : Fin w, (Circuit.wires ⟨gs, 0⟩ (oneHot w l)).getD out.val false = true) :
    w ≤ gs.length + 1 := by
  classical
  let Step : Fin (w + gs.length) → Fin (w + gs.length) → Prop := fun u v =>
    ∃ j : Fin gs.length, v.val = w + j.val ∧ u.val ∈ (gateAt ⟨gs, 0⟩ j.val).inputs
  let Cone : Finset (Fin (w + gs.length)) := Finset.univ.filter (fun u => Relation.ReflTransGen Step u out)
  let I : Finset (Fin (w + gs.length)) := Cone.filter (fun u => u.val < w)
  let G : Finset (Fin (w + gs.length)) := Cone.filter (fun u => ¬ u.val < w)
  have hCone_split : I.card + G.card = Cone.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    congr 1; ext u; simp only [I, G, Finset.mem_union, Finset.mem_filter]; tauto
  have hG_le : G.card ≤ gs.length := by
    by_cases hsz : gs.length = 0
    · have hGe : G = ∅ := by
        ext u; simp only [G, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _; omega
      rw [hGe]; simp
    · let fG : Fin (w + gs.length) → Fin gs.length := fun u =>
        if h : w ≤ u.val then ⟨u.val - w, by omega⟩ else ⟨0, by omega⟩
      have hinj : Set.InjOn fG (G : Set (Fin (w + gs.length))) := by
        intro u hu v hv heq
        have huw : w ≤ u.val := by have := (Finset.mem_filter.mp hu).2; omega
        have hvw : w ≤ v.val := by have := (Finset.mem_filter.mp hv).2; omega
        simp only [fG, dif_pos huw, dif_pos hvw] at heq
        have hval := congrArg Fin.val heq; dsimp only at hval; exact Fin.ext (by omega)
      calc G.card = (G.image fG).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin gs.length)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = gs.length := by simp
  have hout_mem : out ∈ Cone := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have hCone_er_le : (Cone.erase out).card ≤ 2 * G.card := by
    have hsub : (Cone.erase out).image Fin.val ⊆ G.biUnion (fun v => (gateAt ⟨gs, 0⟩ (v.val - w)).inputs.toFinset) := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hune, huC⟩ := Finset.mem_erase.mp hu
      have hreach : Relation.ReflTransGen Step u out := (Finset.mem_filter.mp huC).2
      rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨v, hStep, hvReach⟩
      · exact absurd rfl hune
      · obtain ⟨j, hvj, huj⟩ := hStep
        have hvG : v ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvReach⟩, by omega⟩
        refine Finset.mem_biUnion.mpr ⟨v, hvG, ?_⟩
        have hsub_eq : v.val - w = j.val := by omega
        rw [hsub_eq, List.mem_toFinset]; exact huj
    calc (Cone.erase out).card = ((Cone.erase out).image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (G.biUnion (fun v => (gateAt ⟨gs, 0⟩ (v.val - w)).inputs.toFinset)).card := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ G, ((gateAt ⟨gs, 0⟩ (v.val - w)).inputs.toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ G, 2 := by
        apply Finset.sum_le_sum; intro v hv
        have hvw : w ≤ v.val := by have := (Finset.mem_filter.mp hv).2; omega
        have hjlt : v.val - w < gs.length := by omega
        have hgmem : gateAt ⟨gs, 0⟩ (v.val - w) ∈ gs := by
          simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
          exact List.getElem_mem hjlt
        exact le_trans (List.toFinset_card_le _) (le_of_eq (hOr _ hgmem).2)
      _ = 2 * G.card := by rw [Finset.sum_const, smul_eq_mul]; ring
  have hI_le : I.card ≤ gs.length + 1 := by
    have her := Finset.card_erase_add_one hout_mem
    omega
  have hReach_of_true : ∀ (l : Fin w) (v : Nat) (hv : v < w + gs.length),
      (Circuit.wires ⟨gs, 0⟩ (oneHot w l)).getD v false = true →
      Relation.ReflTransGen Step ⟨l.val, by omega⟩ ⟨v, hv⟩ := by
    intro l v
    induction v using Nat.strong_induction_on with
    | ind v ih =>
      intro hv htr
      by_cases hlt : v < w
      · rw [wires_getD_input ⟨gs, 0⟩ (oneHot w l) (by rw [oneHot_length]; exact hlt),
          oneHot_getD w l hlt] at htr
        simp only [decide_eq_true_eq] at htr
        have : (⟨l.val, by omega⟩ : Fin (w + gs.length)) = ⟨v, hv⟩ := Fin.ext htr.symm
        rw [this]
      · let j : Fin gs.length := ⟨v - w, by omega⟩
        have hveq : v = w + j.val := by dsimp [j]; omega
        have h1 := wires_getD_gate ⟨gs, 0⟩ (oneHot w l) (by rw [oneHot_length]; exact hR) j.isLt
        rw [oneHot_length w l] at h1
        have hgmem : gateAt ⟨gs, 0⟩ j.val ∈ gs := by
          simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
          exact List.getElem_mem j.isLt
        rw [(hOr _ hgmem).1] at h1
        rw [hveq, h1] at htr
        simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at htr
        rcases htr with ⟨_, ⟨u, hu_in, rfl⟩, hu_tr⟩
        have hult : u < w + j.val := hR j.val j.isLt u hu_in
        have hr1 := ih u (by omega) (by omega) hu_tr
        have hstep : Step ⟨u, by omega⟩ ⟨v, hv⟩ := ⟨j, hveq, hu_in⟩
        exact Relation.ReflTransGen.tail hr1 hstep
  have hAll_in_I : (Finset.univ : Finset (Fin w)).image (fun l : Fin w => (⟨l.val, by omega⟩ : Fin (w + gs.length))) ⊆ I := by
    intro u hu
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hReach_of_true l out.val out.isLt (hUsed l)⟩, l.isLt⟩
  calc w = (Finset.univ : Finset (Fin w)).card := by simp
    _ = ((Finset.univ : Finset (Fin w)).image (fun l : Fin w => (⟨l.val, by omega⟩ : Fin (w + gs.length)))).card :=
      (Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))).symm
    _ ≤ I.card := Finset.card_le_card hAll_in_I
    _ ≤ gs.length + 1 := hI_le

def targetMask (k : Nat) (cut : Bool) (x : Fin (2 ^ k)) : Finset (Fin (2 * k)) :=
  Finset.univ.filter (fun l : Fin (2 * k) =>
    Nat.testBit x.val (l.val / 2) = decide (l.val % 2 = 1) ∧
    (cut = false ∨ x.val ≠ 1 ∨ l.val / 2 ≠ 0))

def targetFamily (k : Nat) (cut : Bool) : Finset (Finset (Fin (2 * k))) :=
  (Finset.univ.filter (fun x : Fin (2 ^ k) => x.val ≠ 0)).image (targetMask k cut)

lemma bwd_dir (k s : Nat) (hk : 2 ≤ k) (cut : Bool) (d : Nat)
    (hsize : 2 * (2 ^ k - 1) + d ≤ s + 1)
    (D : Circuit) (hDsize : D.size ≤ d) (hDR : ReadsBack (2 * k) D)
    (hDOr : ∀ g ∈ D.gates, g.op = .or ∧ g.inputs.length = 2)
    (hDCov : ∀ T ∈ targetFamily k cut, ∃ w < 2 * k + D.size, ∀ l : Fin (2 * k),
      (D.wires (oneHot (2 * k) l)).getD w false = decide (l ∈ T)) :
    let n := 2 ^ k - 1
    ∃ (C : Circuit) (p q : Nat),
      C.size ≤ s ∧ 0 < q ∧ q ≤ k ∧ p + q ≤ C.size ∧
      n + n + p ≤ C.output ∧ C.output < n + n + C.size ∧
      ReadsBack (n + n) C ∧
      (∀ j < C.size,
        let g := gateAt C j
        g.inputs.length = 2 ∧
        (if j < p then g.op = .or
         else if j < p + q then g.op = .and ∧ ∀ w ∈ g.inputs, w < n + n + p
         else g.op = .or ∧ ∀ w ∈ g.inputs, n + n + p ≤ w)) ∧
      ∀ i j : Fin n, C.eval (oneEach i j) = decide (i ≠ j) := by
  dsimp only
  let n := 2 ^ k - 1
  have hn_ge : 3 ≤ n := by
    have : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    dsimp [n]; omega
  have h1lt : 1 < 2 ^ k := by omega
  have h3lt : 3 < 2 ^ k := by omega
  have htap_ex : ∀ i : Fin n, ∃ w : Fin (2 * k + D.size), ∀ l : Fin (2 * k),
      (D.wires (oneHot (2 * k) l)).getD w.val false = decide (l ∈ targetMask k cut ⟨i.val + 1, by omega⟩) := by
    intro i
    have hmem : targetMask k cut ⟨i.val + 1, by omega⟩ ∈ targetFamily k cut :=
      Finset.mem_image.mpr ⟨⟨i.val + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
    obtain ⟨w, hwlt, hw⟩ := hDCov _ hmem
    exact ⟨⟨w, hwlt⟩, hw⟩
  choose taps htaps using htap_ex
  have hCovD : ∀ l : Fin (2 * k), ∃ i : Fin n,
      (Circuit.wires ⟨D.gates, 0⟩ (oneHot (2 * k) l)).getD (taps i).val false = true := by
    intro l
    have hD0 : ∀ x, Circuit.wires ⟨D.gates, 0⟩ x = D.wires x := fun _ => rfl
    let c : Nat := l.val / 2
    have hck : c < k := by dsimp [c]; omega
    by_cases hpar : l.val % 2 = 1
    · by_cases hc0 : c = 0
      · refine ⟨⟨2, by omega⟩, ?_⟩
        rw [hD0, htaps ⟨2, by omega⟩ l]
        simp only [targetMask, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        refine ⟨?_, Or.inr (Or.inl (by omega))⟩
        have : (3 : Nat).testBit 0 = true := by decide
        simp [c, hc0, hpar, this]
      · refine ⟨⟨2 ^ c - 1, by
          have : 2 ^ c < 2 ^ k := Nat.pow_lt_pow_right (by omega) hck
          have : 1 ≤ 2 ^ c := Nat.one_le_pow _ _ (by omega)
          dsimp [n]; omega⟩, ?_⟩
        rw [hD0, htaps _ l]
        simp only [targetMask, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        have hsub : 2 ^ c - 1 + 1 = 2 ^ c := by
          have : 1 ≤ 2 ^ c := Nat.one_le_pow _ _ (by omega); omega
        refine ⟨?_, Or.inr (Or.inr hc0)⟩
        simp [hsub, Nat.testBit_two_pow_self, hpar, c]
    · by_cases hc0 : c = 0
      · refine ⟨⟨1, by omega⟩, ?_⟩
        rw [hD0, htaps ⟨1, by omega⟩ l]
        simp only [targetMask, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        refine ⟨?_, Or.inr (Or.inl (by omega))⟩
        have : (2 : Nat).testBit 0 = false := by decide
        simp [c, hc0, hpar, this]
      · refine ⟨⟨0, by omega⟩, ?_⟩
        rw [hD0, htaps ⟨0, by omega⟩ l]
        simp only [targetMask, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        refine ⟨?_, Or.inr (Or.inr hc0)⟩
        have h1 : (1 : Nat).testBit c = false := by
          rw [show (1 : Nat) = 2 ^ 0 by rfl, Nat.testBit_two_pow]
          simp [Ne.symm hc0]
        simp [c, h1, hpar]
  obtain ⟨E, outE, hEbound, hRE, hOrE, hEvE⟩ := transpose_or (2 * k) D.gates hDR hDOr n taps hCovD
  let gsPair : List Gate := List.ofFn (fun i : Fin n => ⟨.or, [i.val, n + i.val]⟩)
  have hPair_len : gsPair.length = n := by simp [gsPair]
  have hRPair : ReadsBack (n + n) ⟨gsPair, 0⟩ := by
    intro j hj i hi
    have hjn : j < n := by simpa [Circuit.size, hPair_len] using hj
    have hg : gateAt ⟨gsPair, 0⟩ j = ⟨.or, [j, n + j]⟩ := by
      simp [gateAt, gsPair, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hjn]
    rw [hg] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> omega
  let mapIn : Fin n → Fin (n + n + gsPair.length) := fun i => ⟨n + n + i.val, by omega⟩
  let gsE' : List Gate := E.gates.map (rewireGate n (n + n + gsPair.length) mapIn)
  let gsL1 : List Gate := gsPair ++ gsE'
  let p : Nat := gsL1.length
  have hp_eq : p = n + E.size := by simp [p, gsL1, gsE', hPair_len, Circuit.size]
  have hRL1 : ReadsBack (n + n) ⟨gsL1, 0⟩ := readsBack_append hRPair (rewire_readsBack n (n + n + gsPair.length) mapIn E.gates hRE)
  let tapL1 : Fin (2 * k) → Nat := fun l => rewireIdx n (n + n + gsPair.length) mapIn (outE l).val
  have htapL1_lt : ∀ l : Fin (2 * k), tapL1 l < n + n + p := by
    intro l
    dsimp only [tapL1, rewireIdx]
    split_ifs with h1
    · have := (mapIn ⟨(outE l).val, h1⟩).isLt; omega
    · have := (outE l).isLt; omega
  let gsL2 : List Gate := List.ofFn (fun c : Fin k => ⟨.and, [tapL1 ⟨2 * c.val, by omega⟩, tapL1 ⟨2 * c.val + 1, by omega⟩]⟩)
  have hL2_len : gsL2.length = k := by simp [gsL2]
  have hRL2 : ReadsBack (n + n + p) ⟨gsL2, 0⟩ := by
    intro j hj i hi
    have hjk : j < k := by simpa [Circuit.size, hL2_len] using hj
    have hg : gateAt ⟨gsL2, 0⟩ j = ⟨.and, [tapL1 ⟨2 * j, by omega⟩, tapL1 ⟨2 * j + 1, by omega⟩]⟩ := by
      simp [gateAt, gsL2, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hjk]
    rw [hg] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · have := htapL1_lt ⟨2 * j, by omega⟩; omega
    · have := htapL1_lt ⟨2 * j + 1, by omega⟩; omega
  let wsL3 : List Nat := List.ofFn (fun c : Fin (k - 1) => n + n + p + 1 + c.val)
  let resL3 := chainOr (n + n + p + k) (n + n + p) wsL3
  let gsL3 : List Gate := resL3.1
  have hL3_len : gsL3.length = k - 1 := by simp [gsL3, resL3, chainOr_size, wsL3]
  have hRL3 : ReadsBack (n + n + p + k) ⟨gsL3, 0⟩ := by
    refine chainOr_readsBack (n + n + p + k) (n + n + p) wsL3 (by omega) ?_
    intro w hw; obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hw; omega
  let C : Circuit := ⟨(gsL1 ++ gsL2) ++ gsL3, resL3.2⟩
  have hCsize : C.size = p + k + (k - 1) := by
    simp [C, Circuit.size, List.length_append, hL2_len, hL3_len, p]; omega
  have hCsize_le : C.size ≤ s := by
    have : 2 * k + E.size ≤ D.size + n := hEbound
    omega
  have hRC : ReadsBack (n + n) C := by
    change ReadsBack (n + n) ⟨(gsL1 ++ gsL2) ++ gsL3, 0⟩
    refine readsBack_append (readsBack_append hRL1 hRL2) ?_
    have : n + n + (gsL1 ++ gsL2).length = n + n + p + k := by simp [p, hL2_len]; omega
    rw [this]; exact hRL3
  have hout_ge : n + n + p ≤ C.output := by
    dsimp only [C, resL3]
    have hge : ∀ (start acc : Nat) (ws : List Nat), n + n + p ≤ acc → n + n + p ≤ start →
        n + n + p ≤ (chainOr start acc ws).2 := by
      intro start acc ws
      induction ws generalizing start acc with
      | nil => intro ha _; simpa [chainOr] using ha
      | cons w ws ih => intro _ hs; exact ih (start + 1) start hs (by omega)
    exact hge (n + n + p + k) (n + n + p) wsL3 le_rfl (by omega)
  have hout_lt : C.output < n + n + C.size := by
    have h1 := chainOr_out_lt (n + n + p + k) (n + n + p) wsL3 (by omega)
    have hwslen : wsL3.length = k - 1 := by simp [wsL3]
    dsimp only [C, resL3]
    rw [hCsize]
    omega
  refine ⟨C, p, k, hCsize_le, by omega, le_rfl, by omega, hout_ge, hout_lt, hRC, ?_, ?_⟩
  · intro j hj
    by_cases h1 : j < p
    · have hgat : gateAt C j = gateAt ⟨gsL1, 0⟩ j := by
        have hCeq : C.gates = gsL1 ++ (gsL2 ++ gsL3) := by simp [C, List.append_assoc]
        simp only [gateAt, hCeq, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa [p] using h1)]
      rw [hgat, if_pos h1]
      have hmem : gateAt ⟨gsL1, 0⟩ j ∈ gsL1 := by
        simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [p] using h1), Option.getD_some]
        exact List.getElem_mem (by simpa [p] using h1)
      rcases List.mem_append.mp hmem with hpa | hpe
      · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hpa; rw [← hi]; exact ⟨rfl, rfl⟩
      · obtain ⟨g0, hg0, hgeq⟩ := List.mem_map.mp hpe
        have := hOrE g0 hg0; rw [← hgeq]; exact ⟨by simp [rewireGate, this.2], this.1⟩
    · by_cases h2 : j < p + k
      · have hj2 : j - p < gsL2.length := by omega
        have hgat : gateAt C j = gateAt ⟨gsL2, 0⟩ (j - p) := by
          have hCeq : C.gates = (gsL1 ++ gsL2) ++ gsL3 := rfl
          have hlt1 : j < (gsL1 ++ gsL2).length := by simp [p, hL2_len]; omega
          simp only [gateAt, hCeq, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1,
            List.getElem?_append_right (by simpa [p] using (Nat.not_lt.mp h1) : gsL1.length ≤ j)]
          rfl
        rw [hgat, if_neg h1, if_pos h2]
        have hg2 : gateAt ⟨gsL2, 0⟩ (j - p) = ⟨.and, [tapL1 ⟨2 * (j - p), by omega⟩, tapL1 ⟨2 * (j - p) + 1, by omega⟩]⟩ := by
          simp [gateAt, gsL2, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos (by omega : j - p < k)]
        rw [hg2]
        refine ⟨rfl, rfl, fun w hw => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact htapL1_lt _
        · exact htapL1_lt _
      · have hj3 : j - (p + k) < gsL3.length := by omega
        have hgat : gateAt C j = gateAt ⟨gsL3, 0⟩ (j - (p + k)) := by
          have hle : (gsL1 ++ gsL2).length ≤ j := by simp [p, hL2_len]; omega
          have heq : j - (gsL1 ++ gsL2).length = j - (p + k) := by simp [p, hL2_len]
          simp only [C, gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_right hle, heq]
        rw [hgat, if_neg h1, if_neg h2]
        have hmem : gateAt ⟨gsL3, 0⟩ (j - (p + k)) ∈ gsL3 := by
          simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj3, Option.getD_some]
          exact List.getElem_mem hj3
        have hprop := chainOr_gates (n + n + p + k) (n + n + p) wsL3 _ hmem
        refine ⟨hprop.2, hprop.1, fun w hw => ?_⟩
        have hge : ∀ (start acc : Nat) (ws : List Nat), n + n + p ≤ acc → n + n + p ≤ start →
            (∀ u ∈ ws, n + n + p ≤ u) → ∀ g ∈ (chainOr start acc ws).1, ∀ u ∈ g.inputs, n + n + p ≤ u := by
          intro start acc ws
          induction ws generalizing start acc with
          | nil => intro _ _ _ g hg; simp [chainOr] at hg
          | cons u0 us ih =>
            intro ha hs hus g hg
            simp only [chainOr, List.mem_cons] at hg
            rcases hg with rfl | hg'
            · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl
              · exact ha
              · exact hus u List.mem_cons_self
            · exact ih (start + 1) start hs (by omega) (fun u hu => hus u (List.mem_cons_of_mem _ hu)) g hg'
        exact hge (n + n + p + k) (n + n + p) wsL3 le_rfl (by omega)
          (fun u hu => by obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hu; omega) _ hmem w hw
  · intro i j
    change (C.wires (oneEach i j)).getD C.output false = decide (i ≠ j)
    have hlen_oe : (oneEach i j).length = n + n := by simp [oneEach, n]
    have hPair_ev : ∀ u : Fin n,
        (Circuit.wires ⟨gsPair, 0⟩ (oneEach i j)).getD (n + n + u.val) false = decide (u = i ∨ u = j) := by
      intro u
      have h1 := wires_getD_gate ⟨gsPair, 0⟩ (oneEach i j) (hlen_oe ▸ hRPair) (j := u.val) (by simp [Circuit.size, hPair_len])
      rw [hlen_oe] at h1
      rw [h1]
      have hg : gateAt ⟨gsPair, 0⟩ u.val = ⟨.or, [u.val, n + u.val]⟩ := by
        simp [gateAt, gsPair, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos u.isLt]
      rw [hg]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
      rw [wires_getD_input ⟨gsPair, 0⟩ (oneEach i j) (by rw [hlen_oe]; omega),
        wires_getD_input ⟨gsPair, 0⟩ (oneEach i j) (by rw [hlen_oe]; omega)]
      have hget1 : (oneEach i j).getD u.val false = decide (u = i) := by
        have hlt1 : u.val < (List.ofFn (fun x : Fin n => decide (x = i))).length := by simp
        dsimp only [oneEach]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1, List.getElem?_ofFn, dif_pos u.isLt]
        rfl
      have hget2 : (oneEach i j).getD (n + u.val) false = decide (u = j) := by
        have hge : (List.ofFn (fun x : Fin n => decide (x = i))).length ≤ n + u.val := by simp
        dsimp only [oneEach]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, List.length_ofFn, Nat.add_sub_cancel_left,
          List.getElem?_ofFn, dif_pos u.isLt]
        rfl
      rw [hget1, hget2, Bool.eq_iff_iff]; simp
    have hL1_ev : ∀ l : Fin (2 * k),
        (Circuit.wires ⟨gsL1, 0⟩ (oneEach i j)).getD (tapL1 l) false =
          decide (l ∈ targetMask k cut ⟨i.val + 1, by omega⟩ ∨ l ∈ targetMask k cut ⟨j.val + 1, by omega⟩) := by
      intro l
      let v : List Bool := List.ofFn (fun u : Fin n => decide (u = i ∨ u = j))
      have hv_len : v.length = n := by simp [v]
      have hxsP_len : (Circuit.wires ⟨gsPair, 0⟩ (oneEach i j)).length = n + n + gsPair.length := by
        rw [wires_length ⟨gsPair, 0⟩, hlen_oe]; simp [Circuit.size]
      have hv_agree : ∀ u : Fin n, v.getD u.val false = (Circuit.wires ⟨gsPair, 0⟩ (oneEach i j)).getD (mapIn u).val false := by
        intro u
        simp only [v, mapIn, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos u.isLt, Option.getD_some]
        exact (hPair_ev u).symm
      dsimp only [gsL1, tapL1]
      rw [wires_append, rewire_eval n (n + n + gsPair.length) mapIn E.gates hRE v _ hv_len hxsP_len hv_agree (outE l).val (outE l).isLt]
      rw [Bool.eq_iff_iff]
      change (E.wires v).getD (outE l).val false = true ↔ _
      rw [orCircuit_linear E n hRE (fun g hg => (hOrE g hg).1) v hv_len (outE l).val (outE l).isLt]
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨u, hvu, hEu⟩
        have hvu' : u = i ∨ u = j := by
          simpa [v, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos u.isLt] using hvu
        rw [hEvE u l] at hEu
        have hD0 : Circuit.wires ⟨D.gates, 0⟩ (oneHot (2 * k) l) = D.wires (oneHot (2 * k) l) := rfl
        rw [hD0, htaps u l, decide_eq_true_eq] at hEu
        rcases hvu' with rfl | rfl
        · exact Or.inl hEu
        · exact Or.inr hEu
      · rintro (hi | hj)
        · refine ⟨i, by simp [v, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt], ?_⟩
          rw [hEvE i l]
          have hD0 : Circuit.wires ⟨D.gates, 0⟩ (oneHot (2 * k) l) = D.wires (oneHot (2 * k) l) := rfl
          rw [hD0, htaps i l]; simp [hi]
        · refine ⟨j, by simp [v, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos j.isLt], ?_⟩
          rw [hEvE j l]
          have hD0 : Circuit.wires ⟨D.gates, 0⟩ (oneHot (2 * k) l) = D.wires (oneHot (2 * k) l) := rfl
          rw [hD0, htaps j l]; simp [hj]
    have hL2_ev : ∀ c : Fin k,
        (Circuit.wires ⟨gsL1 ++ gsL2, 0⟩ (oneEach i j)).getD (n + n + p + c.val) false =
          (decide (⟨2 * c.val, by omega⟩ ∈ targetMask k cut ⟨i.val + 1, by omega⟩ ∨ ⟨2 * c.val, by omega⟩ ∈ targetMask k cut ⟨j.val + 1, by omega⟩) &&
           decide (⟨2 * c.val + 1, by omega⟩ ∈ targetMask k cut ⟨i.val + 1, by omega⟩ ∨ ⟨2 * c.val + 1, by omega⟩ ∈ targetMask k cut ⟨j.val + 1, by omega⟩)) := by
      intro c
      have h1 := wires_getD_gate ⟨gsL1 ++ gsL2, 0⟩ (oneEach i j) (hlen_oe ▸ readsBack_append hRL1 hRL2) (j := p + c.val) (by simp [Circuit.size, p, hL2_len])
      rw [hlen_oe] at h1
      have hadd : n + n + (p + c.val) = n + n + p + c.val := by omega
      rw [hadd] at h1
      rw [h1]
      have hg : gateAt ⟨gsL1 ++ gsL2, 0⟩ (p + c.val) = ⟨.and, [tapL1 ⟨2 * c.val, by omega⟩, tapL1 ⟨2 * c.val + 1, by omega⟩]⟩ := by
        have hle : gsL1.length ≤ p + c.val := by dsimp [p]; omega
        have hsub : p + c.val - gsL1.length = c.val := by dsimp [p]; omega
        simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_right hle, hsub, gsL2, List.getElem?_ofFn, dif_pos c.isLt]
      rw [hg]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
      rw [wires_getD_append_left gsL1 gsL2 (oneEach i j) (by rw [hlen_oe]; exact htapL1_lt _),
        wires_getD_append_left gsL1 gsL2 (oneEach i j) (by rw [hlen_oe]; exact htapL1_lt _),
        hL1_ev _, hL1_ev _]
    have hxs2_len : (Circuit.wires ⟨gsL1 ++ gsL2, 0⟩ (oneEach i j)).length = n + n + p + k := by
      rw [wires_length ⟨gsL1 ++ gsL2, 0⟩, hlen_oe]; simp [Circuit.size, p, hL2_len]; omega
    have hL3_ev := chainOr_eval (Circuit.wires ⟨gsL1 ++ gsL2, 0⟩ (oneEach i j)) (n + n + p) wsL3
      (by omega) (fun w hw => by obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hw; omega)
    rw [hxs2_len] at hL3_ev
    change (Circuit.wires ⟨(gsL1 ++ gsL2) ++ gsL3, 0⟩ (oneEach i j)).getD resL3.2 false = decide (i ≠ j)
    rw [wires_append, hL3_ev, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, List.any_eq_true, wsL3, List.mem_ofFn, decide_eq_true_eq]
    constructor
    · rintro (h0 | ⟨_, ⟨c, rfl⟩, hc⟩)
      · have h0' := hL2_ev ⟨0, by omega⟩
        simp only [Nat.add_zero] at h0'
        rw [h0', Bool.and_eq_true] at h0
        intro hij; subst hij
        rcases (by simpa using h0.1 : ⟨0, by omega⟩ ∈ targetMask k cut ⟨i.val + 1, by omega⟩) with hA
        rcases (by simpa using h0.2 : ⟨1, by omega⟩ ∈ targetMask k cut ⟨i.val + 1, by omega⟩) with hB
        simp only [targetMask, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
        have hA1 := hA.1; have hB1 := hB.1
        simp at hA1 hB1
        rw [hA1] at hB1; omega
      · have hc' := hL2_ev ⟨1 + c.val, by omega⟩
        have hadd : n + n + p + (1 + c.val) = n + n + p + 1 + c.val := by omega
        rw [hadd] at hc'
        rw [hc', Bool.and_eq_true] at hc
        intro hij; subst hij
        have hA : ⟨2 * (1 + c.val), by omega⟩ ∈ targetMask k cut ⟨i.val + 1, by omega⟩ := by simpa using hc.1
        have hB : ⟨2 * (1 + c.val) + 1, by omega⟩ ∈ targetMask k cut ⟨i.val + 1, by omega⟩ := by simpa using hc.2
        simp only [targetMask, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
        have hA1 := hA.1; have hB1 := hB.1
        have hdiv0 : 2 * (1 + c.val) / 2 = 1 + c.val := by omega
        have hdiv1 : (2 * (1 + c.val) + 1) / 2 = 1 + c.val := by omega
        have hmod0 : 2 * (1 + c.val) % 2 = 0 := by omega
        have hmod1 : (2 * (1 + c.val) + 1) % 2 = 1 := by omega
        rw [hdiv0, hmod0] at hA1; rw [hdiv1, hmod1] at hB1
        simp at hA1 hB1; rw [hA1] at hB1; exact Bool.noConfusion hB1
    · intro hne
      have hne_val : i.val + 1 ≠ j.val + 1 := fun h => hne (Fin.ext (by omega))
      have hi_lt2k : i.val + 1 < 2 ^ k := by have := i.isLt; dsimp [n] at *; omega
      have hj_lt2k : j.val + 1 < 2 ^ k := by have := j.isLt; dsimp [n] at *; omega
      have hex_c : ∃ c : Fin k, (i.val + 1).testBit c.val ≠ (j.val + 1).testBit c.val ∧
          (cut = false ∨ c.val ≠ 0 ∨ (i.val + 1 ≠ 1 ∧ j.val + 1 ≠ 1)) := by
        by_cases hcut : cut = false
        · have hex : ∃ c : Nat, (i.val + 1).testBit c ≠ (j.val + 1).testBit c := by
            by_contra hall; push Not at hall
            exact hne_val (Nat.eq_of_testBit_eq hall)
          obtain ⟨c, hc⟩ := hex
          have hck : c < k := by
            by_contra hge
            have h1 : (i.val + 1).testBit c = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hi_lt2k (Nat.pow_le_pow_right (by omega) (by omega)))
            have h2 : (j.val + 1).testBit c = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hj_lt2k (Nat.pow_le_pow_right (by omega) (by omega)))
            exact hc (h1.trans h2.symm)
          exact ⟨⟨c, hck⟩, hc, Or.inl hcut⟩
        · by_cases hi1 : i.val + 1 = 1
          · have hjge2 : 2 ≤ j.val + 1 := by omega
            have hex : ∃ c : Fin k, c.val ≠ 0 ∧ (j.val + 1).testBit c.val = true := by
              by_contra hall; push Not at hall
              have hle1 : j.val + 1 < 2 := by
                have hdiv : (j.val + 1) / 2 = 0 := by
                  apply Nat.eq_of_testBit_eq
                  intro c
                  rw [Nat.zero_testBit, Nat.testBit_div_two]
                  by_cases hck : c + 1 < k
                  · exact Bool.eq_false_iff.mpr (hall ⟨c + 1, hck⟩ (by dsimp only; omega))
                  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hj_lt2k (Nat.pow_le_pow_right (by omega) (by omega)))
                omega
              omega
            obtain ⟨c, hc0, hjc⟩ := hex
            have hic : (i.val + 1).testBit c.val = false := by
              rw [hi1, show (1 : Nat) = 2 ^ 0 by rfl, Nat.testBit_two_pow]; simp [Ne.symm hc0]
            exact ⟨c, by rw [hic, hjc]; decide, Or.inr (Or.inl hc0)⟩
          · by_cases hj1 : j.val + 1 = 1
            · have hige2 : 2 ≤ i.val + 1 := by omega
              have hex : ∃ c : Fin k, c.val ≠ 0 ∧ (i.val + 1).testBit c.val = true := by
                by_contra hall; push Not at hall
                have hle1 : i.val + 1 < 2 := by
                  have hdiv : (i.val + 1) / 2 = 0 := by
                    apply Nat.eq_of_testBit_eq
                    intro c
                    rw [Nat.zero_testBit, Nat.testBit_div_two]
                    by_cases hck : c + 1 < k
                    · exact Bool.eq_false_iff.mpr (hall ⟨c + 1, hck⟩ (by dsimp only; omega))
                    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hi_lt2k (Nat.pow_le_pow_right (by omega) (by omega)))
                  omega
                omega
              obtain ⟨c, hc0, hic⟩ := hex
              have hjc : (j.val + 1).testBit c.val = false := by
                rw [hj1, show (1 : Nat) = 2 ^ 0 by rfl, Nat.testBit_two_pow]; simp [Ne.symm hc0]
              exact ⟨c, by rw [hic, hjc]; decide, Or.inr (Or.inl hc0)⟩
            · have hex : ∃ c : Nat, (i.val + 1).testBit c ≠ (j.val + 1).testBit c := by
                by_contra hall; push Not at hall
                exact hne_val (Nat.eq_of_testBit_eq hall)
              obtain ⟨c, hc⟩ := hex
              have hck : c < k := by
                by_contra hge
                have h1 : (i.val + 1).testBit c = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hi_lt2k (Nat.pow_le_pow_right (by omega) (by omega)))
                have h2 : (j.val + 1).testBit c = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hj_lt2k (Nat.pow_le_pow_right (by omega) (by omega)))
                exact hc (h1.trans h2.symm)
              exact ⟨⟨c, hck⟩, hc, Or.inr (Or.inr ⟨hi1, hj1⟩)⟩
      obtain ⟨c, hdiff, hok⟩ := hex_c
      have hboth : (Circuit.wires ⟨gsL1 ++ gsL2, 0⟩ (oneEach i j)).getD (n + n + p + c.val) false = true := by
        rw [hL2_ev c, Bool.and_eq_true]
        simp only [decide_eq_true_eq, targetMask, Finset.mem_filter, Finset.mem_univ, true_and]
        have hdiv0 : 2 * c.val / 2 = c.val := by omega
        have hdiv1 : (2 * c.val + 1) / 2 = c.val := by omega
        have hmod0 : 2 * c.val % 2 = 0 := by omega
        have hmod1 : (2 * c.val + 1) % 2 = 1 := by omega
        cases hbi : (i.val + 1).testBit c.val <;> cases hbj : (j.val + 1).testBit c.val
        · exact absurd (hbi.trans hbj.symm) hdiff
        · constructor
          · left; refine ⟨by rw [hdiv0, hmod0, hbi]; rfl, ?_⟩
            rcases hok with h1 | h2 | ⟨h3, _⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inr (by rw [hdiv0]; exact h2))
            · exact Or.inr (Or.inl h3)
          · right; refine ⟨by rw [hdiv1, hmod1, hbj]; rfl, ?_⟩
            rcases hok with h1 | h2 | ⟨_, h4⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inr (by rw [hdiv1]; exact h2))
            · exact Or.inr (Or.inl h4)
        · constructor
          · right; refine ⟨by rw [hdiv0, hmod0, hbj]; rfl, ?_⟩
            rcases hok with h1 | h2 | ⟨_, h4⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inr (by rw [hdiv0]; exact h2))
            · exact Or.inr (Or.inl h4)
          · left; refine ⟨by rw [hdiv1, hmod1, hbi]; rfl, ?_⟩
            rcases hok with h1 | h2 | ⟨h3, _⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inr (by rw [hdiv1]; exact h2))
            · exact Or.inr (Or.inl h3)
        · exact absurd (hbi.trans hbj.symm) hdiff
      cases hc0 : c.val with
      | zero => left; simpa [hc0] using hboth
      | succ c' =>
        right
        refine ⟨n + n + p + 1 + c', ⟨⟨c', by omega⟩, rfl⟩, ?_⟩
        have hadd : n + n + p + 1 + c' = n + n + p + c.val := by omega
        rw [hadd]; exact hboth

lemma fwd_dir (k s : Nat) (hk : 2 ≤ k)
    (C : Circuit) (p q : Nat)
    (hCsize : C.size ≤ s) (hq0 : 0 < q) (hqk : q ≤ k) (hpq : p + q ≤ C.size)
    (hout_ge : (2 ^ k - 1) + (2 ^ k - 1) + p ≤ C.output)
    (hout_lt : C.output < (2 ^ k - 1) + (2 ^ k - 1) + C.size)
    (hRC : ReadsBack ((2 ^ k - 1) + (2 ^ k - 1)) C)
    (hGates : ∀ j < C.size,
      let g := gateAt C j
      g.inputs.length = 2 ∧
      (if j < p then g.op = .or
       else if j < p + q then g.op = .and ∧ ∀ w ∈ g.inputs, w < (2 ^ k - 1) + (2 ^ k - 1) + p
       else g.op = .or ∧ ∀ w ∈ g.inputs, (2 ^ k - 1) + (2 ^ k - 1) + p ≤ w))
    (hEval : ∀ i j : Fin (2 ^ k - 1), C.eval (oneEach i j) = decide (i ≠ j)) :
    ∃ (cut : Bool) (d : Nat), 2 * (2 ^ k - 1) + d ≤ s + 1 ∧
      ∃ D : Circuit, D.size ≤ d ∧ ReadsBack (2 * k) D ∧
        (∀ g ∈ D.gates, g.op = .or ∧ g.inputs.length = 2) ∧
        ∀ T ∈ targetFamily k cut, ∃ w < 2 * k + D.size, ∀ l : Fin (2 * k),
          (D.wires (oneHot (2 * k) l)).getD w false = decide (l ∈ T) := by
  classical
  let n := 2 ^ k - 1
  have hn_ge : 3 ≤ n := by
    have : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    dsimp [n]; omega
  let gs1 : List Gate := C.gates.take p
  have hCglen : C.gates.length = C.size := rfl
  have hgs1_len : gs1.length = p := by simp [gs1]; omega
  have hR1 : ReadsBack (n + n) ⟨gs1, 0⟩ := by
    intro j hj i hi
    have hjp : j < p := by simpa [Circuit.size, hgs1_len] using hj
    have hgat : gateAt ⟨gs1, 0⟩ j = gateAt C j := by
      simp [gateAt, gs1, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hjp]
    rw [hgat] at hi
    exact hRC j (by omega) i hi
  have hOr1 : ∀ g ∈ gs1, g.op = .or ∧ g.inputs.length = 2 := by
    intro g hg
    obtain ⟨j, hjl, rfl⟩ := List.mem_iff_getElem.mp hg
    have hjp : j < p := by omega
    have h1 := hGates j (by omega)
    dsimp only at h1
    rw [if_pos hjp] at h1
    have hgat : gateAt C j = gs1[j] := by
      simp [gateAt, gs1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < C.gates.length)]
    rw [← hgat]
    exact ⟨h1.2, h1.1⟩
  let gs3 : List Gate := (C.gates.drop (p + q)).map (fun g => ⟨g.op, g.inputs.map (fun w => w - (n + n + p))⟩)
  have hgs3_len : gs3.length = C.size - (p + q) := by simp [gs3, Circuit.size]
  have hOr3 : ∀ g ∈ gs3, g.op = .or ∧ g.inputs.length = 2 := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
    obtain ⟨j, hjl, rfl⟩ := List.mem_iff_getElem.mp hg0
    have hj_lt : p + q + j < C.size := by simp [Circuit.size] at hjl ⊢; omega
    have h1 := hGates (p + q + j) hj_lt
    dsimp only at h1
    rw [if_neg (by omega), if_neg (by omega)] at h1
    have hgat : gateAt C (p + q + j) = (C.gates.drop (p + q))[j] := by
      simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : p + q + j < C.gates.length)]
    rw [← hgat]
    exact ⟨h1.2.1, by simp [h1.1]⟩
  have hR3 : ReadsBack q ⟨gs3, 0⟩ := by
    intro j hj i hi
    have hjl : j < C.size - (p + q) := by simpa [Circuit.size, hgs3_len] using hj
    have hjl' : j < (C.gates.drop (p + q)).length := by simp [hCglen]; omega
    have hj_lt : p + q + j < C.size := by omega
    have h1 := hGates (p + q + j) hj_lt
    dsimp only at h1
    rw [if_neg (by omega), if_neg (by omega)] at h1
    have hgat : gateAt ⟨gs3, 0⟩ j = ⟨(gateAt C (p + q + j)).op, (gateAt C (p + q + j)).inputs.map (fun w => w - (n + n + p))⟩ := by
      simp [gateAt, gs3, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl', List.getElem?_eq_getElem (by omega : p + q + j < C.gates.length)]
    rw [hgat] at hi
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hi
    have hw_lt : w < n + n + (p + q + j) := hRC (p + q + j) hj_lt w hw
    have hw_ge : n + n + p ≤ w := h1.2.2 w hw
    omega
  have hL3_sim : ∀ (x : List Bool), x.length = n + n →
      let y : List Bool := List.ofFn (fun c : Fin q => (C.wires x).getD (n + n + p + c.val) false)
      ∀ u < q + gs3.length,
        (Circuit.wires ⟨gs3, 0⟩ y).getD u false = (C.wires x).getD (n + n + p + u) false := by
    intro x hx y u
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      intro hu
      have hy_len : y.length = q := by simp [y]
      by_cases hlt : u < q
      · rw [wires_getD_input ⟨gs3, 0⟩ y (by omega)]
        simp [y, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hlt]
      · let j : Nat := u - q
        have hj : j < gs3.length := by omega
        have hueq : u = q + j := by dsimp [j]; omega
        have h1 := wires_getD_gate ⟨gs3, 0⟩ y (hy_len ▸ hR3) (j := j) (by simp [Circuit.size, hj])
        rw [hy_len] at h1
        have h2 := wires_getD_gate C x (hx ▸ hRC) (j := p + q + j) (by omega)
        rw [hx] at h2
        have hadd : n + n + (p + q + j) = n + n + p + u := by omega
        rw [hadd] at h2
        rw [h2, hueq, h1]
        have hj_lt : p + q + j < C.size := by omega
        have hjl' : j < (C.gates.drop (p + q)).length := by simp [hCglen]; omega
        have hgat : gateAt ⟨gs3, 0⟩ j = ⟨(gateAt C (p + q + j)).op, (gateAt C (p + q + j)).inputs.map (fun w => w - (n + n + p))⟩ := by
          simp [gateAt, gs3, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl',
            List.getElem?_eq_getElem (by omega : p + q + j < C.gates.length)]
        rw [hgat]
        simp only [List.map_map, Function.comp_def]
        congr 1
        apply List.map_congr_left
        intro w hw
        have hge : n + n + p ≤ w := by
          have hg := hGates (p + q + j) hj_lt
          dsimp only at hg; rw [if_neg (by omega), if_neg (by omega)] at hg
          exact hg.2.2 w hw
        have hltw : w < n + n + (p + q + j) := hRC (p + q + j) hj_lt w hw
        have := ih (w - (n + n + p)) (by omega) (by omega)
        have hsub : n + n + p + (w - (n + n + p)) = w := by omega
        rw [hsub] at this
        exact this
  let out3 : Fin (q + gs3.length) := ⟨C.output - (n + n + p), by omega⟩
  let active : Finset (Fin q) := Finset.univ.filter (fun c : Fin q =>
    (Circuit.wires ⟨gs3, 0⟩ (oneHot q c)).getD out3.val false = true)
  have hEval_active : ∀ i j : Fin n,
      decide (i ≠ j) = true ↔ ∃ c ∈ active, (C.wires (oneEach i j)).getD (n + n + p + c.val) false = true := by
    intro i j
    rw [← hEval i j]
    change (C.wires (oneEach i j)).getD C.output false = true ↔ _
    have hlen_oe : (oneEach i j).length = n + n := by simp [oneEach]
    let y : List Bool := List.ofFn (fun c : Fin q => (C.wires (oneEach i j)).getD (n + n + p + c.val) false)
    have hsim := hL3_sim (oneEach i j) hlen_oe out3.val out3.isLt
    have hout_eq : n + n + p + out3.val = C.output := by dsimp [out3]; omega
    rw [hout_eq] at hsim
    rw [← hsim, orCircuit_linear ⟨gs3, 0⟩ q hR3 (fun g hg => (hOr3 g hg).1) y (by simp [y]) out3.val out3.isLt]
    constructor
    · rintro ⟨c, hyc, htr⟩
      refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩, ?_⟩
      simpa [y, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos c.isLt] using hyc
    · rintro ⟨c, hc, htr⟩
      refine ⟨c, by simpa [y, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos c.isLt] using htr,
        (Finset.mem_filter.mp hc).2⟩
  have hand_in : ∀ c : Fin q, ∃ a b : Fin (n + n + p),
      (gateAt C (p + c.val)).inputs = [a.val, b.val] ∧
      ∀ (x : List Bool), x.length = n + n →
        (C.wires x).getD (n + n + p + c.val) false =
          ((Circuit.wires ⟨gs1, 0⟩ x).getD a.val false && (Circuit.wires ⟨gs1, 0⟩ x).getD b.val false) := by
    intro c
    have h1 := hGates (p + c.val) (by omega)
    dsimp only at h1
    rw [if_neg (by omega), if_pos (by omega)] at h1
    cases hinp : (gateAt C (p + c.val)).inputs with
    | nil => simp [hinp] at h1
    | cons a rest =>
      cases rest with
      | nil => simp [hinp] at h1
      | cons b rest2 =>
        have hr2 : rest2 = [] := by cases rest2; rfl; simp [hinp] at h1
        subst hr2
        have ha : a < n + n + p := h1.2.2 a (by rw [hinp]; simp)
        have hb : b < n + n + p := h1.2.2 b (by rw [hinp]; simp)
        refine ⟨⟨a, ha⟩, ⟨b, hb⟩, by simpa using hinp, fun x hx => ?_⟩
        have hg := wires_getD_gate C x (hx ▸ hRC) (j := p + c.val) (by omega)
        rw [hx, h1.2.1, hinp] at hg
        have hadd : n + n + (p + c.val) = n + n + p + c.val := by omega
        rw [hadd] at hg; rw [hg]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
        have hCsplit : C.gates = gs1 ++ C.gates.drop p := (List.take_append_drop p C.gates).symm
        have hCeq : C.wires x = Circuit.wires ⟨gs1 ++ C.gates.drop p, 0⟩ x := by
          change Circuit.wires ⟨C.gates, 0⟩ x = _; conv_lhs => rw [hCsplit]
        rw [hCeq, wires_getD_append_left gs1 (C.gates.drop p) x (by rw [hx, hgs1_len]; exact ha),
          wires_getD_append_left gs1 (C.gates.drop p) x (by rw [hx, hgs1_len]; exact hb)]
  choose tapA tapB htapAB_inp htapAB_ev using hand_in
  have h1_oe : ∀ (u : Fin (n + n + p)) (i j : Fin n),
      (Circuit.wires ⟨gs1, 0⟩ (oneEach i j)).getD u.val false = true ↔
        (Circuit.wires ⟨gs1, 0⟩ (oneHot (n + n) ⟨i.val, by omega⟩)).getD u.val false = true ∨
        (Circuit.wires ⟨gs1, 0⟩ (oneHot (n + n) ⟨n + j.val, by omega⟩)).getD u.val false = true := by
    intro u i j
    have hlen_oe : (oneEach i j).length = n + n := by simp [oneEach]
    rw [orCircuit_linear ⟨gs1, 0⟩ (n + n) hR1 (fun g hg => (hOr1 g hg).1) (oneEach i j) hlen_oe u.val (by simp [Circuit.size, hgs1_len])]
    constructor
    · rintro ⟨w, hwo, htr⟩
      by_cases hw : w.val < n
      · have hlt1 : w.val < (List.ofFn (fun x : Fin n => decide (x = i))).length := by simp [hw]
        simp only [oneEach, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1, List.getElem?_ofFn, dif_pos hw, Option.getD_some, decide_eq_true_eq] at hwo
        have hweq : w = ⟨i.val, by omega⟩ := Fin.ext (by have := congrArg Fin.val hwo; dsimp only at this; exact this)
        rw [hweq] at htr; exact Or.inl htr
      · have hge : (List.ofFn (fun x : Fin n => decide (x = i))).length ≤ w.val := by simp; omega
        have hlt2 : w.val - n < n := by omega
        simp only [oneEach, List.getD_eq_getElem?_getD, List.getElem?_append_right hge, List.length_ofFn, List.getElem?_ofFn, dif_pos hlt2, Option.getD_some, decide_eq_true_eq] at hwo
        have hweq : w = ⟨n + j.val, by omega⟩ := Fin.ext (by have := congrArg Fin.val hwo; dsimp only at this ⊢; omega)
        rw [hweq] at htr; exact Or.inr htr
    · rintro (hl | hr)
      · refine ⟨⟨i.val, by omega⟩, ?_, hl⟩
        have hlt1 : i.val < (List.ofFn (fun x : Fin n => decide (x = i))).length := by simp
        simp [oneEach, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1, List.getElem?_ofFn, dif_pos i.isLt]
      · refine ⟨⟨n + j.val, by omega⟩, ?_, hr⟩
        have hge : (List.ofFn (fun x : Fin n => decide (x = i))).length ≤ n + j.val := by simp
        simp [oneEach, List.getD_eq_getElem?_getD, List.getElem?_append_right hge, List.getElem?_ofFn, dif_pos j.isLt]
  let rowA : Fin n → Fin q → Bool := fun i c => (Circuit.wires ⟨gs1, 0⟩ (oneHot (n + n) ⟨i.val, by omega⟩)).getD (tapA c).val false
  let colA : Fin n → Fin q → Bool := fun i c => (Circuit.wires ⟨gs1, 0⟩ (oneHot (n + n) ⟨n + i.val, by omega⟩)).getD (tapA c).val false
  let rowB : Fin n → Fin q → Bool := fun i c => (Circuit.wires ⟨gs1, 0⟩ (oneHot (n + n) ⟨i.val, by omega⟩)).getD (tapB c).val false
  let colB : Fin n → Fin q → Bool := fun i c => (Circuit.wires ⟨gs1, 0⟩ (oneHot (n + n) ⟨n + i.val, by omega⟩)).getD (tapB c).val false
  have hno_diag : ∀ (i : Fin n) (c : Fin q), c ∈ active →
      ¬ ((rowA i c = true ∨ colA i c = true) ∧ (rowB i c = true ∨ colB i c = true)) := by
    intro i c hc ⟨hA, hB⟩
    have htr : (C.wires (oneEach i i)).getD (n + n + p + c.val) false = true := by
      rw [htapAB_ev c (oneEach i i) (by simp [oneEach]), Bool.and_eq_true]
      exact ⟨(h1_oe (tapA c) i i).mpr hA, (h1_oe (tapB c) i i).mpr hB⟩
    have hne := (hEval_active i i).mpr ⟨c, hc, htr⟩
    simp at hne
  have hsep : ∀ (i j : Fin n), i ≠ j →
      ∃ c ∈ active, (rowA i c = true ∧ colB j c = true) ∨ (rowB i c = true ∧ colA j c = true) := by
    intro i j hne
    obtain ⟨c, hc, htr⟩ := (hEval_active i j).mp (by simp [hne])
    rw [htapAB_ev c (oneEach i j) (by simp [oneEach]), Bool.and_eq_true] at htr
    have hA := (h1_oe (tapA c) i j).mp htr.1
    have hB := (h1_oe (tapB c) i j).mp htr.2
    rcases hA with hAi | hAj <;> rcases hB with hBi | hBj
    · exact absurd ⟨Or.inl hAi, Or.inl hBi⟩ (hno_diag i c hc)
    · exact ⟨c, hc, Or.inl ⟨hAi, hBj⟩⟩
    · exact ⟨c, hc, Or.inr ⟨hBi, hAj⟩⟩
    · exact absurd ⟨Or.inr hAj, Or.inr hBj⟩ (hno_diag j c hc)
  let phi : Fin n → (Fin q → Bool) := fun i c => decide (c ∈ active ∧ (rowB i c = true ∨ colB i c = true))
  have hphi_inj : Function.Injective phi := by
    intro i j heq
    by_contra hne
    obtain ⟨c, hc, hAB⟩ := hsep i j hne
    have h1 := congrFun heq c
    rcases hAB with ⟨hAi, hBj⟩ | ⟨hBi, hAj⟩
    · have hpi : phi i c = false := by
        simp only [phi, decide_eq_false_iff_not]; rintro ⟨_, hBi⟩
        exact hno_diag i c hc ⟨Or.inl hAi, hBi⟩
      have hpj : phi j c = true := by simp [phi, hc, hBj]
      rw [hpi, hpj] at h1; exact Bool.noConfusion h1
    · have hpi : phi i c = true := by simp [phi, hc, hBi]
      have hpj : phi j c = false := by
        simp only [phi, decide_eq_false_iff_not]; rintro ⟨_, hBj⟩
        exact hno_diag j c hc ⟨Or.inr hAj, hBj⟩
      rw [hpi, hpj] at h1; exact Bool.noConfusion h1
  have hactive_card : active.card = k := by
    have hphi_range : ∀ i : Fin n, ∀ c : Fin q, c ∉ active → phi i c = false := by
      intro i c hc; simp [phi, hc]
    let phiA : Fin n → (active → Bool) := fun i c => phi i c.val
    have hphiA_inj : Function.Injective phiA := by
      intro i j h; apply hphi_inj; funext c
      by_cases hc : c ∈ active
      · exact congrFun h ⟨c, hc⟩
      · rw [hphi_range i c hc, hphi_range j c hc]
    have hcard := Fintype.card_le_of_injective phiA hphiA_inj
    simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hcard
    have hle : active.card ≤ k := le_trans (Finset.card_le_univ active |> fun h => by simpa using h) hqk
    have hge : k ≤ active.card := by
      by_contra hlt
      have h1 : 2 ^ active.card ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ (k - 1) < 2 ^ k - 1 := by
        have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
          have : k = (k - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
        have : 2 ≤ 2 ^ (k - 1) := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      dsimp [n] at hcard; omega
    omega
  have hq_eq : k = q := by
    have : active.card ≤ q := by simpa using Finset.card_le_univ active
    omega
  rcases hq_eq with rfl
  have hactive_univ : active = Finset.univ :=
    Finset.eq_univ_of_card active (by simp [hactive_card])
  have hL3_ge : k ≤ gs3.length + 1 := by
    apply binary_cone_or k gs3 hR3 hOr3 out3
    intro c
    have hc : c ∈ active := by rw [hactive_univ]; exact Finset.mem_univ c
    exact (Finset.mem_filter.mp hc).2
  have hp_bound : p + 2 * k ≤ s + 1 := by
    have : gs3.length = C.size - (p + k) := hgs3_len
    omega
  let taps1 : Fin (2 * k) → Fin (n + n + gs1.length) := fun l =>
    if l.val % 2 = 0 then ⟨(tapA ⟨l.val / 2, by omega⟩).val, by rw [hgs1_len]; exact (tapA _).isLt⟩
    else ⟨(tapB ⟨l.val / 2, by omega⟩).val, by rw [hgs1_len]; exact (tapB _).isLt⟩
  have hCov1 : ∀ u : Fin (n + n), ∃ l : Fin (2 * k),
      (Circuit.wires ⟨gs1, 0⟩ (oneHot (n + n) u)).getD (taps1 l).val false = true := by
    intro u
    by_cases hu : u.val < n
    · let i : Fin n := ⟨u.val, hu⟩
      have hexj : ∃ j : Fin n, i ≠ j := by
        by_cases hi0 : i.val = 0
        · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      obtain ⟨j, hne⟩ := hexj
      obtain ⟨c, _, hAB⟩ := hsep i j hne
      rcases hAB with ⟨hAi, _⟩ | ⟨hBi, _⟩
      · refine ⟨⟨2 * c.val, by omega⟩, ?_⟩
        have hmod : 2 * c.val % 2 = 0 := by omega
        have hdiv : 2 * c.val / 2 = c.val := by omega
        simpa [taps1, hmod, hdiv, Fin.eta, i, rowA] using hAi
      · refine ⟨⟨2 * c.val + 1, by omega⟩, ?_⟩
        have hmod : (2 * c.val + 1) % 2 = 1 := by omega
        have hdiv : (2 * c.val + 1) / 2 = c.val := by omega
        simpa [taps1, hmod, hdiv, Fin.eta, i, rowB] using hBi
    · let j : Fin n := ⟨u.val - n, by omega⟩
      have hexj : ∃ i : Fin n, i ≠ j := by
        by_cases hj0 : j.val = 0
        · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      obtain ⟨i, hne⟩ := hexj
      obtain ⟨c, _, hAB⟩ := hsep i j hne
      have hueq : u = ⟨n + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      rcases hAB with ⟨_, hBj⟩ | ⟨_, hAj⟩
      · refine ⟨⟨2 * c.val + 1, by omega⟩, ?_⟩
        have hmod : (2 * c.val + 1) % 2 ≠ 0 := by omega
        have hce : (⟨(2 * c.val + 1) / 2, by omega⟩ : Fin k) = c := Fin.ext (by dsimp only; omega)
        dsimp only [taps1]; rw [if_neg hmod, hce]; dsimp only [colB] at hBj; rwa [← hueq] at hBj
      · refine ⟨⟨2 * c.val, by omega⟩, ?_⟩
        have hmod : 2 * c.val % 2 = 0 := by omega
        have hce : (⟨2 * c.val / 2, by omega⟩ : Fin k) = c := Fin.ext (by dsimp only; omega)
        dsimp only [taps1]; rw [if_pos hmod, hce]; dsimp only [colA] at hAj; rwa [← hueq] at hAj
  obtain ⟨D0, outD0, hD0_bound, hRD0, hOrD0, hEvD0⟩ := transpose_or (n + n) gs1 hR1 hOr1 (2 * k) taps1 hCov1
  have hD0_size_bound : 2 * n + D0.size ≤ s + 1 := by omega
  have hex_miss : ∃ m0 : Fin k → Bool, ∀ i : Fin n, phi i ≠ m0 := by
    by_contra hall; push Not at hall
    have hsurj : Function.Surjective phi := hall
    have hcard := Fintype.card_le_of_surjective phi hsurj
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
    dsimp [n] at hcard; omega
  obtain ⟨m0, hm0⟩ := hex_miss
  let phi1 : Fin n → (Fin k → Bool) := fun i c => xor (phi i c) (m0 c)
  have hxor_cancel : ∀ a b c : Bool, xor a c = xor b c → a = b := by decide
  have hxor_false : ∀ a b : Bool, xor a b = false → a = b := by decide
  have hphi1_inj : Function.Injective phi1 := by
    intro i j h; apply hphi_inj; funext c
    exact hxor_cancel (phi i c) (phi j c) (m0 c) (congrFun h c)
  have hphi1_ne0 : ∀ i : Fin n, phi1 i ≠ fun _ => false := by
    intro i h; apply hm0 i; funext c
    exact hxor_false (phi i c) (m0 c) (congrFun h c)
  have hphi1_surj : ∀ v : Fin k → Bool, v ≠ (fun _ => false) → ∃ i : Fin n, phi1 i = v := by
    intro v hv
    have himg : (Finset.univ.image phi1) = Finset.univ.erase (fun _ => false) := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_erase.mpr ⟨hphi1_ne0 i, Finset.mem_univ _⟩
      · rw [Finset.card_image_of_injective _ hphi1_inj, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    have hmem : v ∈ Finset.univ.image phi1 := by rw [himg]; exact Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    exact ⟨i, hi⟩
  let flipLit : Fin (2 * k) → Fin (2 * k) := fun l =>
    let c : Fin k := ⟨l.val / 2, by omega⟩
    let b : Bool := xor (decide (l.val % 2 = 1)) (m0 c)
    ⟨2 * c.val + b.toNat, by cases b <;> dsimp [c] <;> omega⟩
  have hflipLit_inv : ∀ l : Fin (2 * k), flipLit (flipLit l) = l := by
    intro l
    apply Fin.ext
    dsimp only [flipLit]
    have hdiv : ∀ (c : Nat) (b : Bool), (2 * c + b.toNat) / 2 = c := fun c b => by cases b <;> simp <;> omega
    have hmod : ∀ (c : Nat) (b : Bool), decide ((2 * c + b.toNat) % 2 = 1) = b := fun c b => by cases b <;> simp
    have hxor_inv : ∀ a b : Bool, xor (xor a b) b = a := by decide
    simp only [hdiv, hmod, hxor_inv]
    cases h : decide (l.val % 2 = 1)
    · simp only [decide_eq_false_iff_not] at h; simp only [Bool.toNat_false]; omega
    · simp only [decide_eq_true_eq] at h; simp only [Bool.toNat_true]; omega
  let D1 : Circuit := ⟨D0.gates.map (rewireGate (2 * k) (2 * k) flipLit), 0⟩
  have hD1_size : D1.size = D0.size := by simp [D1, Circuit.size]
  have hRD1 : ReadsBack (2 * k) D1 := rewire_readsBack (2 * k) (2 * k) flipLit D0.gates hRD0
  have hOrD1 : ∀ g ∈ D1.gates, g.op = .or ∧ g.inputs.length = 2 := by
    intro g hg; obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
    have := hOrD0 g0 hg0; exact ⟨this.1, by simp [rewireGate, this.2]⟩
  let outD1 : Fin (n + n) → Fin (2 * k + D1.size) := fun u =>
    ⟨rewireIdx (2 * k) (2 * k) flipLit (outD0 u).val, by
      dsimp only [rewireIdx]; split_ifs with h1
      · have := (flipLit ⟨(outD0 u).val, h1⟩).isLt; omega
      · have := (outD0 u).isLt; omega⟩
  have hEvD1 : ∀ (l : Fin (2 * k)) (u : Fin (n + n)),
      (D1.wires (oneHot (2 * k) l)).getD (outD1 u).val false =
        (D0.wires (oneHot (2 * k) (flipLit l))).getD (outD0 u).val false := by
    intro l u
    have hagree : ∀ h : Fin (2 * k),
        (oneHot (2 * k) (flipLit l)).getD h.val false = (oneHot (2 * k) l).getD (flipLit h).val false := by
      intro h
      rw [oneHot_getD (2 * k) (flipLit l) h.isLt, oneHot_getD (2 * k) l (flipLit h).isLt, Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      constructor
      · intro heq; have : h = flipLit l := Fin.ext heq; rw [this, hflipLit_inv]
      · intro heq; have : flipLit h = l := Fin.ext heq; rw [← this, hflipLit_inv]
    exact rewire_eval (2 * k) (2 * k) flipLit D0.gates hRD0 (oneHot (2 * k) (flipLit l)) (oneHot (2 * k) l)
      (oneHot_length _ _) (oneHot_length _ _) hagree (outD0 u).val (outD0 u).isLt
  let R1 : Fin n → Finset (Fin (2 * k)) := fun i =>
    Finset.univ.filter (fun l => (D1.wires (oneHot (2 * k) l)).getD (outD1 ⟨i.val, by omega⟩).val false = true)
  let C1 : Fin n → Finset (Fin (2 * k)) := fun i =>
    Finset.univ.filter (fun l => (D1.wires (oneHot (2 * k) l)).getD (outD1 ⟨n + i.val, by omega⟩).val false = true)
  have hRC1_sub : ∀ (i : Fin n) (l : Fin (2 * k)),
      (l ∈ R1 i ∨ l ∈ C1 i) → phi1 i ⟨l.val / 2, by omega⟩ = decide (l.val % 2 = 1) := by
    intro i l hmem
    let c : Fin k := ⟨l.val / 2, by omega⟩
    let fl := flipLit l
    have hfl_div : fl.val / 2 = c.val := by
      dsimp only [fl, flipLit]; cases xor (decide (l.val % 2 = 1)) (m0 c) <;> simp [c] <;> omega
    have hfl_mod : decide (fl.val % 2 = 1) = xor (decide (l.val % 2 = 1)) (m0 c) := by
      have hmod : ∀ (a : Nat) (b : Bool), decide ((2 * a + b.toNat) % 2 = 1) = b := fun a b => by cases b <;> simp
      exact hmod c.val _
    have htr : (D0.wires (oneHot (2 * k) fl)).getD (outD0 ⟨i.val, by omega⟩).val false = true ∨
        (D0.wires (oneHot (2 * k) fl)).getD (outD0 ⟨n + i.val, by omega⟩).val false = true := by
      rcases hmem with hR | hC
      · left; rw [← hEvD1 l ⟨i.val, by omega⟩]; exact (Finset.mem_filter.mp hR).2
      · right; rw [← hEvD1 l ⟨n + i.val, by omega⟩]; exact (Finset.mem_filter.mp hC).2
    have htr' : (Circuit.wires ⟨gs1, 0⟩ (oneHot (n + n) ⟨i.val, by omega⟩)).getD (taps1 fl).val false = true ∨
        (Circuit.wires ⟨gs1, 0⟩ (oneHot (n + n) ⟨n + i.val, by omega⟩)).getD (taps1 fl).val false = true := by
      rcases htr with h1 | h2
      · left; rwa [hEvD0 fl ⟨i.val, by omega⟩] at h1
      · right; rwa [hEvD0 fl ⟨n + i.val, by omega⟩] at h2
    have hphi_fl : phi i c = decide (fl.val % 2 = 1) := by
      by_cases hpar : fl.val % 2 = 0
      · have hmod0 : decide (fl.val % 2 = 1) = false := by simp; omega
        rw [hmod0]
        simp only [taps1, if_pos hpar] at htr'
        have hce : ⟨fl.val / 2, by omega⟩ = c := Fin.ext hfl_div
        rw [hce] at htr'
        simp only [phi, decide_eq_false_iff_not]; rintro ⟨hc, hB⟩
        exact hno_diag i c hc ⟨htr', hB⟩
      · have hmod1 : decide (fl.val % 2 = 1) = true := by simp; omega
        rw [hmod1]
        simp only [taps1, if_neg hpar] at htr'
        have hce : ⟨fl.val / 2, by omega⟩ = c := Fin.ext hfl_div
        rw [hce] at htr'
        simp only [phi, decide_eq_true_eq]
        exact ⟨by rw [hactive_univ]; exact Finset.mem_univ c, htr'⟩
    dsimp only [phi1]
    rw [hphi_fl, hfl_mod]
    cases decide (l.val % 2 = 1) <;> cases m0 c <;> rfl
  have hRC1_sep : ∀ (i j : Fin n), i ≠ j →
      ∃ c : Fin k, phi1 i c ≠ phi1 j c ∧
        ⟨2 * c.val + (phi1 i c).toNat, by cases phi1 i c <;> simp <;> omega⟩ ∈ R1 i ∧
        ⟨2 * c.val + (phi1 j c).toNat, by cases phi1 j c <;> simp <;> omega⟩ ∈ C1 j := by
    intro i j hne
    obtain ⟨c, hc, hAB⟩ := hsep i j hne
    rcases hAB with ⟨hAi, hBj⟩ | ⟨hBi, hAj⟩
    · have hpi : phi i c = false := by
        simp only [phi, decide_eq_false_iff_not]; rintro ⟨_, hB⟩
        exact hno_diag i c hc ⟨Or.inl hAi, hB⟩
      have hpj : phi j c = true := by simp [phi, hc, hBj]
      have hdiff : phi1 i c ≠ phi1 j c := by
        dsimp only [phi1]; rw [hpi, hpj]; cases m0 c <;> decide
      refine ⟨c, hdiff, ?_, ?_⟩
      · let li : Fin (2 * k) := ⟨2 * c.val + (phi1 i c).toNat, by cases phi1 i c <;> simp <;> omega⟩
        have hfli : flipLit li = ⟨2 * c.val, by omega⟩ := by
          have h1 : flipLit ⟨2 * c.val, by omega⟩ = li := by
            apply Fin.ext
            have hdiv : 2 * c.val / 2 = c.val := by omega
            have hce : (⟨2 * c.val / 2, by omega⟩ : Fin k) = c := Fin.ext hdiv
            have hmod : decide (2 * c.val % 2 = 1) = false := by simp
            dsimp only [li, flipLit, phi1]; rw [hce, hdiv, hmod, hpi]
          rw [← h1, hflipLit_inv]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hEvD1 li ⟨i.val, by omega⟩, hfli, hEvD0]
        have hmod : 2 * c.val % 2 = 0 := by omega
        have hce : (⟨2 * c.val / 2, by omega⟩ : Fin k) = c := Fin.ext (by dsimp only; omega)
        dsimp only [taps1]; rw [if_pos hmod, hce]; exact hAi
      · let lj : Fin (2 * k) := ⟨2 * c.val + (phi1 j c).toNat, by cases phi1 j c <;> simp <;> omega⟩
        have hflj : flipLit lj = ⟨2 * c.val + 1, by omega⟩ := by
          have h1 : flipLit ⟨2 * c.val + 1, by omega⟩ = lj := by
            apply Fin.ext
            have hdiv : (2 * c.val + 1) / 2 = c.val := by omega
            have hce : (⟨(2 * c.val + 1) / 2, by omega⟩ : Fin k) = c := Fin.ext hdiv
            have hmod : decide ((2 * c.val + 1) % 2 = 1) = true := by simp
            dsimp only [lj, flipLit, phi1]; rw [hce, hdiv, hmod, hpj]
          rw [← h1, hflipLit_inv]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hEvD1 lj ⟨n + j.val, by omega⟩, hflj, hEvD0]
        have hmod : (2 * c.val + 1) % 2 ≠ 0 := by omega
        have hce : (⟨(2 * c.val + 1) / 2, by omega⟩ : Fin k) = c := Fin.ext (by dsimp only; omega)
        dsimp only [taps1]; rw [if_neg hmod, hce]; exact hBj
    · have hpi : phi i c = true := by simp [phi, hc, hBi]
      have hpj : phi j c = false := by
        simp only [phi, decide_eq_false_iff_not]; rintro ⟨_, hB⟩
        exact hno_diag j c hc ⟨Or.inr hAj, hB⟩
      have hdiff : phi1 i c ≠ phi1 j c := by
        dsimp only [phi1]; rw [hpi, hpj]; cases m0 c <;> decide
      refine ⟨c, hdiff, ?_, ?_⟩
      · let li : Fin (2 * k) := ⟨2 * c.val + (phi1 i c).toNat, by cases phi1 i c <;> simp <;> omega⟩
        have hfli : flipLit li = ⟨2 * c.val + 1, by omega⟩ := by
          have h1 : flipLit ⟨2 * c.val + 1, by omega⟩ = li := by
            apply Fin.ext
            have hdiv : (2 * c.val + 1) / 2 = c.val := by omega
            have hce : (⟨(2 * c.val + 1) / 2, by omega⟩ : Fin k) = c := Fin.ext hdiv
            have hmod : decide ((2 * c.val + 1) % 2 = 1) = true := by simp
            dsimp only [li, flipLit, phi1]; rw [hce, hdiv, hmod, hpi]
          rw [← h1, hflipLit_inv]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hEvD1 li ⟨i.val, by omega⟩, hfli, hEvD0]
        have hmod : (2 * c.val + 1) % 2 ≠ 0 := by omega
        have hce : (⟨(2 * c.val + 1) / 2, by omega⟩ : Fin k) = c := Fin.ext (by dsimp only; omega)
        dsimp only [taps1]; rw [if_neg hmod, hce]; exact hBi
      · let lj : Fin (2 * k) := ⟨2 * c.val + (phi1 j c).toNat, by cases phi1 j c <;> simp <;> omega⟩
        have hflj : flipLit lj = ⟨2 * c.val, by omega⟩ := by
          have h1 : flipLit ⟨2 * c.val, by omega⟩ = lj := by
            apply Fin.ext
            have hdiv : 2 * c.val / 2 = c.val := by omega
            have hce : (⟨2 * c.val / 2, by omega⟩ : Fin k) = c := Fin.ext hdiv
            have hmod : decide (2 * c.val % 2 = 1) = false := by simp
            dsimp only [lj, flipLit, phi1]; rw [hce, hdiv, hmod, hpj]
          rw [← h1, hflipLit_inv]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hEvD1 lj ⟨n + j.val, by omega⟩, hflj, hEvD0]
        have hmod : 2 * c.val % 2 = 0 := by omega
        have hce : (⟨2 * c.val / 2, by omega⟩ : Fin k) = c := Fin.ext (by dsimp only; omega)
        dsimp only [taps1]; rw [if_pos hmod, hce]; exact hAj
  have hmust : ∀ (i : Fin n) (c : Fin k),
      let v' : Fin k → Bool := fun c' => if c' = c then !(phi1 i c) else phi1 i c'
      v' ≠ (fun _ => false) →
      ⟨2 * c.val + (phi1 i c).toNat, by cases phi1 i c <;> simp <;> omega⟩ ∈ R1 i ∧
      ⟨2 * c.val + (phi1 i c).toNat, by cases phi1 i c <;> simp <;> omega⟩ ∈ C1 i := by
    intro i c v' hv'
    obtain ⟨j, hj⟩ := hphi1_surj v' hv'
    have hne : i ≠ j := by
      intro heq; subst heq
      have h1 := congrFun hj c; dsimp only [v'] at h1; simp at h1
    constructor
    · obtain ⟨c', hdiff, hR, _⟩ := hRC1_sep i j hne
      have hc' : c' = c := by
        by_contra hnec
        have := congrFun hj c'; dsimp only [v'] at this; simp [hnec] at this
        exact hdiff this.symm
      subst hc'; exact hR
    · obtain ⟨c', hdiff, _, hC⟩ := hRC1_sep j i hne.symm
      have hc' : c' = c := by
        by_contra hnec
        have := congrFun hj c'; dsimp only [v'] at this; simp [hnec] at this
        exact hdiff this
      subst hc'; exact hC
  let fullVec : (Fin k → Bool) → Finset (Fin (2 * k)) := fun v =>
    Finset.univ.filter (fun l : Fin (2 * k) => v ⟨l.val / 2, by omega⟩ = decide (l.val % 2 = 1))
  let unitVec : Fin k → (Fin k → Bool) := fun c c' => decide (c' = c)
  have hfull_except_unit : ∀ (i : Fin n) (l : Fin (2 * k)),
      l ∈ fullVec (phi1 i) →
      (l ∈ R1 i ∧ l ∈ C1 i) ∨
      (∃ c : Fin k, phi1 i = unitVec c ∧ l.val = 2 * c.val + 1) := by
    intro i l hl
    have hbit : phi1 i ⟨l.val / 2, by omega⟩ = decide (l.val % 2 = 1) := (Finset.mem_filter.mp hl).2
    let c : Fin k := ⟨l.val / 2, by omega⟩
    let v' : Fin k → Bool := fun c' => if c' = c then !(phi1 i c) else phi1 i c'
    have hleq : l = ⟨2 * c.val + (phi1 i c).toNat, by cases phi1 i c <;> simp <;> omega⟩ := by
      apply Fin.ext
      have h1 : decide (l.val % 2 = 1) = phi1 i c := hbit.symm
      cases hb : phi1 i c <;> rw [hb] at h1 <;> simp at h1 <;> dsimp [c] <;> omega
    by_cases hv0 : v' = fun _ => false
    · right
      have hpc : phi1 i c = true := by
        have := congrFun hv0 c; dsimp only [v'] at this; simp at this; exact this
      refine ⟨c, ?_, ?_⟩
      · funext c'
        by_cases hcc : c' = c
        · subst hcc; simp [unitVec, hpc]
        · have := congrFun hv0 c'; dsimp only [v'] at this; simp [hcc] at this; simp [unitVec, hcc, this]
      · rw [hleq, hpc]; rfl
    · left
      rw [hleq]
      exact hmust i c hv0
  by_cases hRfull : ∀ i : Fin n, R1 i = fullVec (phi1 i)
  · refine ⟨false, D1.size, by omega, D1, le_rfl, hRD1, hOrD1, ?_⟩
    intro T hT
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hT
    have hx0 : x.val ≠ 0 := (Finset.mem_filter.mp hx).2
    let vx : Fin k → Bool := fun c => x.val.testBit c.val
    have hvx0 : vx ≠ fun _ => false := by
      intro h; apply hx0; apply Nat.eq_of_testBit_eq; intro c
      rw [Nat.zero_testBit]
      by_cases hck : c < k
      · exact congrFun h ⟨c, hck⟩
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
    obtain ⟨i, hi⟩ := hphi1_surj vx hvx0
    refine ⟨(outD1 ⟨i.val, by omega⟩).val, (outD1 ⟨i.val, by omega⟩).isLt, fun l => ?_⟩
    have hTm : targetMask k false x = fullVec (phi1 i) := by
      ext l; simp only [targetMask, fullVec, Finset.mem_filter, Finset.mem_univ, true_and, hi, vx, true_or, and_true]
    rw [hTm, ← hRfull i]
    rw [Bool.eq_iff_iff]; simp [R1]
  · by_cases hCfull : ∀ i : Fin n, C1 i = fullVec (phi1 i)
    · refine ⟨false, D1.size, by omega, D1, le_rfl, hRD1, hOrD1, ?_⟩
      intro T hT
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hT
      have hx0 : x.val ≠ 0 := (Finset.mem_filter.mp hx).2
      let vx : Fin k → Bool := fun c => x.val.testBit c.val
      have hvx0 : vx ≠ fun _ => false := by
        intro h; apply hx0; apply Nat.eq_of_testBit_eq; intro c
        rw [Nat.zero_testBit]
        by_cases hck : c < k
        · exact congrFun h ⟨c, hck⟩
        · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
      obtain ⟨i, hi⟩ := hphi1_surj vx hvx0
      refine ⟨(outD1 ⟨n + i.val, by omega⟩).val, (outD1 ⟨n + i.val, by omega⟩).isLt, fun l => ?_⟩
      have hTm : targetMask k false x = fullVec (phi1 i) := by
        ext l; simp only [targetMask, fullVec, Finset.mem_filter, Finset.mem_univ, true_and, hi, vx, true_or, and_true]
      rw [hTm, ← hCfull i]
      rw [Bool.eq_iff_iff]; simp [C1]
    · push Not at hRfull hCfull
      obtain ⟨iR, hiR⟩ := hRfull
      obtain ⟨iC, hiC⟩ := hCfull
      have hex_omR : ∃ cR : Fin k, phi1 iR = unitVec cR ∧ ⟨2 * cR.val + 1, by omega⟩ ∉ R1 iR := by
        have hsub : R1 iR ⊆ fullVec (phi1 iR) := fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRC1_sub iR l (Or.inl hl)⟩
        have hex : ∃ l ∈ fullVec (phi1 iR), l ∉ R1 iR := by
          by_contra hall; push Not at hall
          exact hiR (Finset.Subset.antisymm hsub hall)
        obtain ⟨l, hlF, hlnotR⟩ := hex
        rcases hfull_except_unit iR l hlF with ⟨h1, _⟩ | ⟨cR, hphiR, hlval⟩
        · exact absurd h1 hlnotR
        · refine ⟨cR, hphiR, ?_⟩
          have : l = ⟨2 * cR.val + 1, by omega⟩ := Fin.ext hlval
          rwa [← this]
      have hex_omC : ∃ cC : Fin k, phi1 iC = unitVec cC ∧ ⟨2 * cC.val + 1, by omega⟩ ∉ C1 iC := by
        have hsub : C1 iC ⊆ fullVec (phi1 iC) := fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRC1_sub iC l (Or.inr hl)⟩
        have hex : ∃ l ∈ fullVec (phi1 iC), l ∉ C1 iC := by
          by_contra hall; push Not at hall
          exact hiC (Finset.Subset.antisymm hsub hall)
        obtain ⟨l, hlF, hlnotC⟩ := hex
        rcases hfull_except_unit iC l hlF with ⟨_, h2⟩ | ⟨cC, hphiC, hlval⟩
        · exact absurd h2 hlnotC
        · refine ⟨cC, hphiC, ?_⟩
          have : l = ⟨2 * cC.val + 1, by omega⟩ := Fin.ext hlval
          rwa [← this]
      obtain ⟨c0, hphiR, hnotR⟩ := hex_omR
      obtain ⟨cC, hphiC, hnotC⟩ := hex_omC
      have hc_eq : c0 = cC := by
        by_contra hne
        have hi_ne : iR ≠ iC := fun h => hne (by
          have h1 := congrFun (hphiR.symm.trans (h ▸ hphiC)) c0
          simp [unitVec] at h1; exact h1)
        obtain ⟨c, hdiff, hRc, hCc⟩ := hRC1_sep iR iC hi_ne
        rw [hphiR, hphiC] at hdiff
        by_cases h1 : c = c0
        · subst h1
          have hpt : phi1 iR c = true := by rw [hphiR]; simp [unitVec]
          rw [hpt] at hRc; exact hnotR hRc
        · by_cases h2 : c = cC
          · subst h2
            have hpt : phi1 iC c = true := by rw [hphiC]; simp [unitVec]
            rw [hpt] at hCc; exact hnotC hCc
          · simp [unitVec, h1, h2] at hdiff
      subst hc_eq
      have hR_all_other : ∀ i : Fin n, i ≠ iR → R1 i = fullVec (phi1 i) := by
        intro i hne
        apply Finset.Subset.antisymm (fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRC1_sub i l (Or.inl hl)⟩)
        intro l hl
        rcases hfull_except_unit i l hl with ⟨h1, _⟩ | ⟨c', hphi', hlval⟩
        · exact h1
        · have hc'ne : c' ≠ c0 := fun h => hne (hphi1_inj (hphi'.trans (h ▸ hphiR.symm)))
          have hi_ne : i ≠ iC := fun h => hc'ne (by
            have h1 := congrFun (hphi'.symm.trans (h ▸ hphiC)) c'
            simp [unitVec] at h1; exact h1)
          by_contra hlnotR
          obtain ⟨c, hdiff, hRc, hCc⟩ := hRC1_sep i iC hi_ne
          rw [hphi', hphiC] at hdiff
          by_cases h1 : c = c'
          · subst h1
            have hpt : phi1 i c = true := by rw [hphi']; simp [unitVec]
            have hle : l = ⟨2 * c.val + (phi1 i c).toNat, by cases phi1 i c <;> simp <;> omega⟩ := by
              apply Fin.ext; rw [hpt]; exact hlval
            rw [hle] at hlnotR; exact hlnotR hRc
          · by_cases h2 : c = c0
            · subst h2
              have hpt : phi1 iC c = true := by rw [hphiC]; simp [unitVec]
              rw [hpt] at hCc; exact hnotC hCc
            · simp [unitVec, h1, h2] at hdiff
      have hR_iR : R1 iR = (fullVec (phi1 iR)).erase ⟨2 * c0.val + 1, by omega⟩ := by
        ext l
        simp only [Finset.mem_erase]
        constructor
        · intro hl
          refine ⟨fun h => hnotR (h ▸ hl), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRC1_sub iR l (Or.inl hl)⟩⟩
        · rintro ⟨hne, hlF⟩
          rcases hfull_except_unit iR l hlF with ⟨h1, _⟩ | ⟨c', hphi', hlval⟩
          · exact h1
          · have hc' : c' = c0 := by
              have h1 := congrFun (hphi'.symm.trans hphiR) c'
              simp [unitVec] at h1; exact h1
            subst hc'
            exact absurd (Fin.ext hlval) hne
      let swap0 : Fin k → Fin k := fun c => if c = c0 then ⟨0, by omega⟩ else if c.val = 0 then c0 else c
      have hswap0_inv : ∀ c : Fin k, swap0 (swap0 c) = c := by
        intro c
        dsimp only [swap0]
        by_cases h1 : c = c0
        · subst h1; simp
        · by_cases h2 : c.val = 0
          · have hc0ne : c0.val ≠ 0 := fun h => h1 (Fin.ext (h2.trans h.symm))
            simp [h1, h2]; exact Fin.ext h2.symm
          · simp [h1, h2]
      let swapLit : Fin (2 * k) → Fin (2 * k) := fun l =>
        ⟨2 * (swap0 ⟨l.val / 2, by omega⟩).val + l.val % 2, by omega⟩
      have hswapLit_inv : ∀ l : Fin (2 * k), swapLit (swapLit l) = l := by
        intro l
        apply Fin.ext
        dsimp only [swapLit]
        have hdiv : (2 * (swap0 ⟨l.val / 2, by omega⟩).val + l.val % 2) / 2 = (swap0 ⟨l.val / 2, by omega⟩).val := by omega
        have hmod : (2 * (swap0 ⟨l.val / 2, by omega⟩).val + l.val % 2) % 2 = l.val % 2 := by omega
        have hfin : (⟨(2 * (swap0 ⟨l.val / 2, by omega⟩).val + l.val % 2) / 2, by omega⟩ : Fin k) = swap0 ⟨l.val / 2, by omega⟩ :=
          Fin.ext hdiv
        rw [hfin, hswap0_inv, hmod]
        dsimp only; omega
      let D2 : Circuit := ⟨D1.gates.map (rewireGate (2 * k) (2 * k) swapLit), 0⟩
      have hD2_size : D2.size = D1.size := by simp [D2, Circuit.size]
      have hRD2 : ReadsBack (2 * k) D2 := rewire_readsBack (2 * k) (2 * k) swapLit D1.gates hRD1
      have hOrD2 : ∀ g ∈ D2.gates, g.op = .or ∧ g.inputs.length = 2 := by
        intro g hg; obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
        have := hOrD1 g0 hg0; exact ⟨this.1, by simp [rewireGate, this.2]⟩
      let outD2 : Fin n → Fin (2 * k + D2.size) := fun i =>
        ⟨rewireIdx (2 * k) (2 * k) swapLit (outD1 ⟨i.val, by omega⟩).val, by
          dsimp only [rewireIdx]; split_ifs with h1
          · have := (swapLit ⟨(outD1 ⟨i.val, by omega⟩).val, h1⟩).isLt; omega
          · have := (outD1 ⟨i.val, by omega⟩).isLt; omega⟩
      have hEvD2 : ∀ (l : Fin (2 * k)) (i : Fin n),
          (D2.wires (oneHot (2 * k) l)).getD (outD2 i).val false =
            decide (swapLit l ∈ R1 i) := by
        intro l i
        have hagree : ∀ h : Fin (2 * k),
            (oneHot (2 * k) (swapLit l)).getD h.val false = (oneHot (2 * k) l).getD (swapLit h).val false := by
          intro h
          rw [oneHot_getD (2 * k) (swapLit l) h.isLt, oneHot_getD (2 * k) l (swapLit h).isLt, Bool.eq_iff_iff]
          simp only [decide_eq_true_eq]
          constructor
          · intro heq; have : h = swapLit l := Fin.ext heq; rw [this, hswapLit_inv]
          · intro heq; have : swapLit h = l := Fin.ext heq; rw [← this, hswapLit_inv]
        have hev := rewire_eval (2 * k) (2 * k) swapLit D1.gates hRD1 (oneHot (2 * k) (swapLit l)) (oneHot (2 * k) l)
          (oneHot_length _ _) (oneHot_length _ _) hagree (outD1 ⟨i.val, by omega⟩).val (outD1 ⟨i.val, by omega⟩).isLt
        change (D2.wires (oneHot (2 * k) l)).getD (outD2 i).val false = (D1.wires (oneHot (2 * k) (swapLit l))).getD (outD1 ⟨i.val, by omega⟩).val false at hev
        rw [hev, Bool.eq_iff_iff]; simp [R1]
      refine ⟨true, D2.size, by omega, D2, le_rfl, hRD2, hOrD2, ?_⟩
      intro T hT
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hT
      have hx0 : x.val ≠ 0 := (Finset.mem_filter.mp hx).2
      let vx : Fin k → Bool := fun c => x.val.testBit (swap0 c).val
      have hvx0 : vx ≠ fun _ => false := by
        intro h; apply hx0; apply Nat.eq_of_testBit_eq; intro c
        rw [Nat.zero_testBit]
        by_cases hck : c < k
        · have := congrFun h (swap0 ⟨c, hck⟩)
          dsimp only [vx] at this
          rwa [hswap0_inv] at this
        · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
      obtain ⟨i, hi⟩ := hphi1_surj vx hvx0
      refine ⟨(outD2 i).val, (outD2 i).isLt, fun l => ?_⟩
      rw [hEvD2 l i, Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, targetMask, Finset.mem_filter, Finset.mem_univ, true_and]
      have hdiv_sw : (swapLit l).val / 2 = (swap0 ⟨l.val / 2, by omega⟩).val := by dsimp [swapLit]; omega
      have hmod_sw : (swapLit l).val % 2 = l.val % 2 := by dsimp [swapLit]; omega
      have hbit_sw : phi1 i ⟨(swapLit l).val / 2, by omega⟩ = x.val.testBit (l.val / 2) := by
        have hfin : (⟨(swapLit l).val / 2, by omega⟩ : Fin k) = swap0 ⟨l.val / 2, by omega⟩ := Fin.ext hdiv_sw
        rw [hfin, hi]; dsimp only [vx]; rw [hswap0_inv]
      by_cases hx1 : x.val = 1
      · have hi_eq : i = iR := by
          apply hphi1_inj; rw [hi, hphiR]; funext c
          dsimp only [vx, unitVec]; rw [hx1, show (1 : Nat) = 2 ^ 0 by rfl, Nat.testBit_two_pow]
          rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
          constructor
          · intro h; have : swap0 c = ⟨0, by omega⟩ := Fin.ext h.symm
            have := congrArg swap0 this; rw [hswap0_inv] at this
            rw [this]; dsimp [swap0]; split_ifs with h0; exact h0; rfl
          · intro h; subst h; dsimp [swap0]; simp
        subst hi_eq
        rw [hR_iR, Finset.mem_erase, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, hbit_sw, hmod_sw, hx1, ne_eq, not_true_eq_false, Bool.true_eq_false, false_or]
        constructor
        · rintro ⟨hne, hbit⟩
          refine ⟨hbit, fun hl0 => hne ?_⟩
          apply Fin.ext
          have hsw0 : (swap0 ⟨l.val / 2, by omega⟩).val = c0.val := by
            have : (⟨l.val / 2, by omega⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext hl0
            rw [this]; dsimp [swap0]; split_ifs with h0; exact congrArg Fin.val h0; rfl
          have hbit1 : decide (l.val % 2 = 1) = true := by
            rw [← hbit, hl0]; decide
          simp only [decide_eq_true_eq] at hbit1
          dsimp only [swapLit]; omega
        · rintro ⟨hbit, hl0⟩
          refine ⟨fun heq => hl0 ?_, hbit⟩
          have hv := congrArg Fin.val heq
          dsimp only [swapLit] at hv
          have hsw : swap0 ⟨l.val / 2, by omega⟩ = c0 := Fin.ext (by omega)
          have := congrArg swap0 hsw; rw [hswap0_inv] at this
          have hval := congrArg Fin.val this; dsimp [swap0] at hval; simpa using hval
      · have hi_ne : i ≠ iR := by
          intro h; subst h; apply hx1
          apply Nat.eq_of_testBit_eq; intro c
          by_cases hck : c < k
          · have h1 := congrFun (hi.symm.trans hphiR) (swap0 ⟨c, hck⟩)
            dsimp only [vx, unitVec] at h1; rw [hswap0_inv] at h1
            rw [h1, show (1 : Nat) = 2 ^ 0 by rfl, Nat.testBit_two_pow]
            rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
            constructor
            · intro h; have := congrArg swap0 h; rw [hswap0_inv] at this
              have hval := congrArg Fin.val this; dsimp [swap0] at hval; simpa using hval.symm
            · intro h; have : (⟨c, hck⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext h.symm
              rw [this]; dsimp [swap0]; split_ifs with h0; exact h0; rfl
          · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega : k ≤ c)))
            have h2 : (1 : Nat).testBit c = false := by
              rw [show (1 : Nat) = 2 ^ 0 by rfl, Nat.testBit_two_pow]; simp; omega
            exact h1.trans h2.symm
        rw [hR_all_other i hi_ne]
        simp [fullVec, hbit_sw, hmod_sw, hx1]

end PEqualNP.Outside.L_lib_1691_aux

theorem PEqualNP.Outside.L_lib_1691 : (
let layer := fun (n k s : Nat) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (p q : Nat),
    C.size ≤ s ∧ 0 < q ∧ q ≤ k ∧ p+q ≤ C.size ∧
    n+n+p ≤ C.output ∧ C.output < n+n+C.size ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+n) C ∧
    (∀ j < C.size,
      let g := PEqualNP.MetaComplexity.NestedCover.gateAt C j
      g.inputs.length = 2 ∧
      (if j < p then g.op = PEqualNP.CircuitLowerBounds.GateOp.or
       else if j < p+q then g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∧
         ∀ w ∈ g.inputs, w < n+n+p
       else g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧
         ∀ w ∈ g.inputs, n+n+p ≤ w)) ∧
    ∀ i j : Fin n, C.eval (PEqualNP.Represents.oneEach i j) = decide (i ≠ j)
let decoder := fun (q d : Nat) (targets : Finset (Finset (Fin (2*q)))) =>
  ∃ D : PEqualNP.CircuitLowerBounds.Circuit, D.size ≤ d ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*q) D ∧
    (∀ g ∈ D.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    ∀ T ∈ targets, ∃ w < 2*q+D.size, ∀ l : Fin (2*q),
      (D.wires (List.ofFn (fun h : Fin (2*q) => decide (h = l)))).getD w false = decide (l ∈ T)
∀ k s : Nat, 2 ≤ k →
  let n := 2^k-1
  layer n k s ↔ ∃ (cut : Bool) (d : Nat), 2*n+d ≤ s+1 ∧
    decoder k d ((Finset.univ.filter (fun x : Fin (2^k) => x.val ≠ 0)).image
      (fun x => Finset.univ.filter (fun l : Fin (2*k) =>
        Nat.testBit x.val (l.val / 2) = decide (l.val % 2 = 1) ∧
        (cut = false ∨ x.val ≠ 1 ∨ l.val / 2 ≠ 0))))) := by
  intro layer decoder k s hk n
  constructor
  · rintro ⟨C, p, q, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact PEqualNP.Outside.L_lib_1691_aux.fwd_dir k s hk C p q h1 h2 h3 h4 h5 h6 h7 h8 h9
  · rintro ⟨cut, d, hsz, D, hDsz, hDR, hDOr, hDCov⟩
    exact PEqualNP.Outside.L_lib_1691_aux.bwd_dir k s hk cut d hsz D hDsz hDR hDOr hDCov
