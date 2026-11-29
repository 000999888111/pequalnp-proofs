import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1962

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

lemma wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  simp only [Circuit.wires]
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp; omega

lemma wires_append_getD (gs₁ gs₂ : List Gate) (x : List Bool) (w : Nat)
    (hw : w < x.length + gs₁.length) :
    (Circuit.wires ⟨gs₁ ++ gs₂, 0⟩ x).getD w false =
      (Circuit.wires ⟨gs₁, 0⟩ x).getD w false := by
  have hprefix : ∀ (gs : List Gate) (init : List Bool) (k : Nat), k < init.length →
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) init).getD k false =
      init.getD k false := by
    intro gs
    induction gs with
    | nil => intro init k _; rfl
    | cons g gs ih =>
      intro init k hk
      simp only [List.foldl_cons]
      have hk' : k < (init ++ [g.op.eval (g.inputs.map fun i => init.getD i false)]).length := by
        simp; omega
      rw [ih _ k hk']
      simp only [List.getD, List.getElem?_append_left hk]
  simp only [Circuit.wires, List.foldl_append]
  apply hprefix
  simpa [Circuit.wires] using (wires_length gs₁ x).symm ▸ hw

lemma wires_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    (Circuit.wires ⟨gs ++ [g], 0⟩ x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (Circuit.wires ⟨gs, 0⟩ x).getD i false) := by
  have hlen := wires_length gs x
  simp only [Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil, List.getD] at hlen ⊢
  rw [← hlen, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
    Option.getD_some]

def buildOr (m : Nat) (ws : List Nat) (gs : List Gate) (lvls : List Nat) :
    List Gate × List Nat × Nat :=
  match m with
  | 0 => (gs, lvls, ws.headD 0)
  | m' + 1 =>
    if ws.length ≤ 1 then (gs, lvls, ws.headD 0)
    else
      let r1 := buildOr m' (ws.take (ws.length / 2)) gs lvls
      let r2 := buildOr m' (ws.drop (ws.length / 2)) r1.1 r1.2.1
      let out := r2.2.1.length
      let g : Gate := ⟨GateOp.or, [r1.2.2, r2.2.2]⟩
      let lvl := max (r2.2.1.getD r1.2.2 0) (r2.2.1.getD r2.2.2 0) + 1
      (r2.1 ++ [g], r2.2.1 ++ [lvl], out)

def OrInv (n h : Nat) (gs : List Gate) (lvls : List Nat) : Prop :=
  lvls.length = 2 * n + gs.length ∧
  (∀ w < 2 * n, lvls.getD w 0 = 0) ∧
  (∀ j < gs.length,
    let g := gs.getD j ⟨GateOp.or, []⟩
    g.op = GateOp.or ∧ g.inputs.length = 2 ∧
    lvls.getD (2 * n + j) 0 ≤ h ∧
    ∀ u ∈ g.inputs, u < 2 * n + j ∧ lvls.getD u 0 < lvls.getD (2 * n + j) 0)

lemma list_getD_append_left {α : Type*} (l₁ l₂ : List α) (i : Nat) (d : α) (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp only [List.getD, List.getElem?_append_left hi]

lemma list_getD_snoc_eq {α : Type*} (l : List α) (a d : α) :
    (l ++ [a]).getD l.length d = a := by
  simp only [List.getD, List.getElem?_append_right (le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

lemma buildOr_spec (n h m : Nat) (hm : m ≤ h) (ws : List Nat)
    (hws_ne : 1 ≤ ws.length) (hws_le : ws.length ≤ 2 ^ m)
    (hws_in : ∀ w ∈ ws, w < 2 * n)
    (gs : List Gate) (lvls : List Nat) (hinv : OrInv n h gs lvls) :
    let r := buildOr m ws gs lvls
    (∃ gs_ext, r.1 = gs ++ gs_ext) ∧
    (∃ lvls_ext, r.2.1 = lvls ++ lvls_ext) ∧
    OrInv n h r.1 r.2.1 ∧
    r.2.2 < 2 * n + r.1.length ∧
    r.2.1.getD r.2.2 0 ≤ m ∧
    (∀ x : List Bool, x.length = 2 * n →
      (Circuit.wires ⟨r.1, 0⟩ x).getD r.2.2 false = ws.any (fun w => x.getD w false)) := by
  induction m generalizing ws gs lvls with
  | zero =>
    simp only [buildOr]
    have hlen1 : ws.length = 1 := by simp at hws_le; omega
    obtain ⟨w, hw_eq⟩ : ∃ w, ws = [w] := by
      cases ws with
      | nil => simp at hlen1
      | cons a t =>
        simp only [List.length_cons] at hlen1
        have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
        exact ⟨a, by rw [ht]⟩
    subst hw_eq
    have hw_lt : w < 2 * n := hws_in w (by simp)
    refine ⟨⟨[], by simp⟩, ⟨[], by simp⟩, hinv, by simp; omega, ?_, ?_⟩
    · simpa [List.getD] using hinv.2.1 w hw_lt
    · intro x hx
      have hpre := wires_append_getD [] gs x w (by rw [hx]; exact hw_lt)
      simp only [List.nil_append] at hpre
      simp only [List.headD_cons]
      rw [hpre]
      simp [Circuit.wires, List.getD]
  | succ m' ih =>
    simp only [buildOr]
    by_cases h1 : ws.length ≤ 1
    · rw [if_pos h1]
      have hlen1 : ws.length = 1 := by omega
      obtain ⟨w, hw_eq⟩ : ∃ w, ws = [w] := by
        cases ws with
        | nil => simp at hlen1
        | cons a t =>
          simp only [List.length_cons] at hlen1
          have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
          exact ⟨a, by rw [ht]⟩
      subst hw_eq
      have hw_lt : w < 2 * n := hws_in w (by simp)
      refine ⟨⟨[], by simp⟩, ⟨[], by simp⟩, hinv, by simp; omega, ?_, ?_⟩
      · have h0 := hinv.2.1 w hw_lt
        simp only [List.getD, List.headD_cons] at h0 ⊢
        omega
      · intro x hx
        have hpre := wires_append_getD [] gs x w (by rw [hx]; exact hw_lt)
        simp only [List.nil_append] at hpre
        simp only [List.headD_cons]
        rw [hpre]
        simp [Circuit.wires, List.getD]
    · rw [if_neg h1]
      dsimp only
      have h2 : 2 ≤ ws.length := by omega
      let ws1 := ws.take (ws.length / 2)
      let ws2 := ws.drop (ws.length / 2)
      have hws1_ne : 1 ≤ ws1.length := by simp [ws1]; omega
      have hws2_ne : 1 ≤ ws2.length := by simp [ws2]; omega
      have hws1_le : ws1.length ≤ 2 ^ m' := by
        simp [ws1]; have : 2 ^ (m' + 1) = 2 * 2 ^ m' := by ring
        omega
      have hws2_le : ws2.length ≤ 2 ^ m' := by
        simp [ws2]; have : 2 ^ (m' + 1) = 2 * 2 ^ m' := by ring
        omega
      have hws1_in : ∀ w ∈ ws1, w < 2 * n := fun w hw => hws_in w (List.mem_of_mem_take hw)
      have hws2_in : ∀ w ∈ ws2, w < 2 * n := fun w hw => hws_in w (List.mem_of_mem_drop hw)
      let r1 := buildOr m' ws1 gs lvls
      have hr1 := ih (by omega) ws1 hws1_ne hws1_le hws1_in gs lvls hinv
      rcases hr1 with ⟨⟨gext1, hgext1⟩, ⟨lext1, hlext1⟩, hinv1, hw1_lt, hw1_lvl, hw1_val⟩
      let r2 := buildOr m' ws2 r1.1 r1.2.1
      have hr2 := ih (by omega) ws2 hws2_ne hws2_le hws2_in r1.1 r1.2.1 hinv1
      rcases hr2 with ⟨⟨gext2, hgext2⟩, ⟨lext2, hlext2⟩, hinv2, hw2_lt, hw2_lvl, hw2_val⟩
      have hw1_lt' : r1.2.2 < 2 * n + r1.1.length := hw1_lt
      have hw1_lvl' : r1.2.1.getD r1.2.2 0 ≤ m' := hw1_lvl
      have hw2_lt' : r2.2.2 < 2 * n + r2.1.length := hw2_lt
      have hw2_lvl' : r2.2.1.getD r2.2.2 0 ≤ m' := hw2_lvl
      have hgext2' : r2.1 = r1.1 ++ gext2 := hgext2
      have hlext2' : r2.2.1 = r1.2.1 ++ lext2 := hlext2
      have hw1_lt2 : r1.2.2 < 2 * n + r2.1.length := by
        rw [hgext2', List.length_append]; omega
      have hr1_lvl2 : r2.2.1.getD r1.2.2 0 = r1.2.1.getD r1.2.2 0 := by
        rw [hlext2']
        exact list_getD_append_left r1.2.1 lext2 r1.2.2 0 (by rw [hinv1.1]; exact hw1_lt')
      have hlen_r2 : r2.2.1.length = 2 * n + r2.1.length := hinv2.1
      refine ⟨⟨gext1 ++ gext2 ++ [({ op := GateOp.or, inputs := [r1.2.2, r2.2.2] } : Gate)], ?_⟩,
              ⟨lext1 ++ lext2 ++ [max (r2.2.1.getD r1.2.2 0) (r2.2.1.getD r2.2.2 0) + 1], ?_⟩,
              ?_, ?_, ?_, ?_⟩
      · change r2.1 ++ _ = _
        rw [hgext2', hgext1]
        simp only [List.append_assoc]
        rw [← hgext1]
      · change r2.2.1 ++ _ = _
        rw [hlext2', hlext1]
        simp only [List.append_assoc]
        rw [← hlext1]
      · refine ⟨?_, ?_, ?_⟩
        · change (r2.2.1 ++ _).length = 2 * n + (r2.1 ++ _).length
          simp [hlen_r2]; omega
        · intro w hw
          change (r2.2.1 ++ _).getD w 0 = 0
          rw [list_getD_append_left _ _ w 0 (by rw [hlen_r2]; omega)]
          exact hinv2.2.1 w hw
        · intro j hj
          change j < (r2.1 ++ _).length at hj
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hjl : j < r2.1.length
          · have hg_eq : (r2.1 ++ [({ op := GateOp.or, inputs := [r1.2.2, r2.2.2] } : Gate)]).getD j ⟨GateOp.or, []⟩ =
                r2.1.getD j ⟨GateOp.or, []⟩ := list_getD_append_left r2.1 _ j _ hjl
            have hl_eq : (r2.2.1 ++ [max (r2.2.1.getD r1.2.2 0) (r2.2.1.getD r2.2.2 0) + 1]).getD (2 * n + j) 0 =
                r2.2.1.getD (2 * n + j) 0 := list_getD_append_left r2.2.1 _ (2 * n + j) 0 (by rw [hlen_r2]; omega)
            rcases hinv2.2.2 j hjl with ⟨hop, hlen, hle, hin⟩
            change _ ∧ _ ∧ (r2.2.1 ++ _).getD (2 * n + j) 0 ≤ h ∧ _
            refine ⟨by rw [hg_eq]; exact hop, by rw [hg_eq]; exact hlen, by rw [hl_eq]; exact hle, ?_⟩
            intro u hu
            change u ∈ ((r2.1 ++ _).getD j ⟨GateOp.or, []⟩).inputs at hu
            rw [hg_eq] at hu
            rcases hin u hu with ⟨ult, ule⟩
            have hul : (r2.2.1 ++ [max (r2.2.1.getD r1.2.2 0) (r2.2.1.getD r2.2.2 0) + 1]).getD u 0 =
                r2.2.1.getD u 0 := list_getD_append_left r2.2.1 _ u 0 (by rw [hlen_r2]; omega)
            rw [hul, hl_eq]
            exact ⟨ult, ule⟩
          · have hj_eq : j = r2.1.length := by omega
            subst hj_eq
            have hg_eq : (r2.1 ++ [({ op := GateOp.or, inputs := [r1.2.2, r2.2.2] } : Gate)]).getD r2.1.length ⟨GateOp.or, []⟩ =
                ⟨GateOp.or, [r1.2.2, r2.2.2]⟩ := list_getD_snoc_eq r2.1 _ _
            have hl_eq : (r2.2.1 ++ [max (r2.2.1.getD r1.2.2 0) (r2.2.1.getD r2.2.2 0) + 1]).getD (2 * n + r2.1.length) 0 =
                max (r2.2.1.getD r1.2.2 0) (r2.2.1.getD r2.2.2 0) + 1 := by
              rw [← hlen_r2]
              exact list_getD_snoc_eq r2.2.1 _ 0
            change _ ∧ _ ∧ (r2.2.1 ++ _).getD (2 * n + r2.1.length) 0 ≤ h ∧ _
            rw [hg_eq, hl_eq]
            refine ⟨rfl, rfl, by rw [hr1_lvl2]; omega, ?_⟩
            intro u hu
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl
            · have hul : (r2.2.1 ++ [max (r2.2.1.getD r1.2.2 0) (r2.2.1.getD r2.2.2 0) + 1]).getD r1.2.2 0 =
                  r2.2.1.getD r1.2.2 0 := list_getD_append_left r2.2.1 _ r1.2.2 0 (by rw [hlen_r2]; exact hw1_lt2)
              rw [hul]
              exact ⟨hw1_lt2, by omega⟩
            · have hul : (r2.2.1 ++ [max (r2.2.1.getD r1.2.2 0) (r2.2.1.getD r2.2.2 0) + 1]).getD r2.2.2 0 =
                  r2.2.1.getD r2.2.2 0 := list_getD_append_left r2.2.1 _ r2.2.2 0 (by rw [hlen_r2]; exact hw2_lt')
              rw [hul]
              exact ⟨hw2_lt', by omega⟩
      · change r2.2.1.length < 2 * n + (r2.1 ++ _).length
        rw [hlen_r2]; simp
      · change (r2.2.1 ++ [max (r2.2.1.getD r1.2.2 0) (r2.2.1.getD r2.2.2 0) + 1]).getD r2.2.1.length 0 ≤ m' + 1
        rw [list_getD_snoc_eq, hr1_lvl2]; omega
      · intro x hx
        change (Circuit.wires ⟨r2.1 ++ [⟨GateOp.or, [r1.2.2, r2.2.2]⟩], 0⟩ x).getD r2.2.1.length false = _
        rw [hlen_r2, ← hx, wires_snoc]
        simp only [GateOp.eval, List.map, List.any_cons, List.any_nil, Bool.or_false, id_eq]
        have hw1' : (Circuit.wires ⟨r2.1, 0⟩ x).getD r1.2.2 false =
            (Circuit.wires ⟨r1.1, 0⟩ x).getD r1.2.2 false := by
          rw [hgext2']
          exact wires_append_getD r1.1 gext2 x r1.2.2 (by rw [hx]; exact hw1_lt')
        rw [hw1', hw1_val x hx, hw2_val x hx]
        have hws_split : ws = ws1 ++ ws2 := (List.take_append_drop (ws.length / 2) ws).symm
        conv_rhs => rw [hws_split, List.any_append]

def buildAll (h : Nat) (wss : List (List Nat)) (gs : List Gate) (lvls : List Nat) :
    List Gate × List Nat × List Nat :=
  match wss with
  | [] => (gs, lvls, [])
  | ws :: rest =>
    let r1 := buildOr h ws gs lvls
    let r2 := buildAll h rest r1.1 r1.2.1
    (r2.1, r2.2.1, r1.2.2 :: r2.2.2)

lemma buildAll_spec (n h : Nat) (wss : List (List Nat))
    (hwss_ne : ∀ ws ∈ wss, 1 ≤ ws.length)
    (hwss_le : ∀ ws ∈ wss, ws.length ≤ 2 ^ h)
    (hwss_in : ∀ ws ∈ wss, ∀ w ∈ ws, w < 2 * n)
    (gs : List Gate) (lvls : List Nat) (hinv : OrInv n h gs lvls) :
    let r := buildAll h wss gs lvls
    (∃ gs_ext, r.1 = gs ++ gs_ext) ∧
    OrInv n h r.1 r.2.1 ∧
    r.2.2.length = wss.length ∧
    ∀ idx : Fin wss.length,
      let out := r.2.2.getD idx.val 0
      out < 2 * n + r.1.length ∧
      ∀ x : List Bool, x.length = 2 * n →
        (Circuit.wires ⟨r.1, 0⟩ x).getD out false = (wss[idx.val]).any (fun w => x.getD w false) := by
  induction wss generalizing gs lvls with
  | nil =>
    simp only [buildAll]
    refine ⟨⟨[], by simp⟩, hinv, rfl, fun idx => Fin.elim0 idx⟩
  | cons ws rest ih =>
    simp only [buildAll]
    have h1 := buildOr_spec n h h (le_refl h) ws (hwss_ne ws (by simp)) (hwss_le ws (by simp))
      (hwss_in ws (by simp)) gs lvls hinv
    set r1 := buildOr h ws gs lvls
    rcases h1 with ⟨⟨ge1, hge1⟩, _, hinv1, hout1, _, hval1⟩
    have hrest := ih (fun u hu => hwss_ne u (by simp [hu]))
      (fun u hu => hwss_le u (by simp [hu])) (fun u hu => hwss_in u (by simp [hu]))
      r1.1 r1.2.1 hinv1
    set r2 := buildAll h rest r1.1 r1.2.1
    rcases hrest with ⟨⟨ge2, hge2⟩, hinv2, hlen2, hidx2⟩
    refine ⟨⟨ge1 ++ ge2, by rw [hge2, hge1, List.append_assoc]⟩, hinv2, by simp [hlen2], ?_⟩
    intro idx
    rcases idx with ⟨_ | k, hk⟩
    · simp only [List.getD_cons_zero, List.getElem_cons_zero]
      refine ⟨by rw [hge2, List.length_append]; omega, ?_⟩
      intro x hx
      rw [hge2, wires_append_getD r1.1 ge2 x r1.2.2 (by rw [hx]; exact hout1)]
      exact hval1 x hx
    · have hk' : k < rest.length := by simp only [List.length_cons] at hk; omega
      have hstep := hidx2 ⟨k, hk'⟩
      simp only [List.getD_cons_succ, List.getElem_cons_succ]
      exact hstep

lemma valid_of_fits_card {n d h : Nat} (hd : d + 1 ≤ 2 ^ h)
    (M : Bool → Fin n → Finset (Fin n))
    (hcard : ∀ b i, i ∈ M b i ∧ (M b i).card ≤ d + 1)
    (hfits : ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)) :
    (∀ b i, i ∈ M b i ∧ (M b i).card ≤ d + 1) ∧
    (∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)) ∧
    ∃ C : Circuit,
      (ReadsBack (2 * n) C ∧
       (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
       ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
         (C.wires (List.ofFn (fun h : Fin (2 * n) => decide (h = l)))).getD w false =
           decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))) ∧
      (∃ level : Nat → Nat, (∀ w < 2 * n, level w = 0) ∧
        ∀ j < C.size, level (2 * n + j) ≤ h ∧
          ∀ w ∈ (gateAt C j).inputs, level w < level (2 * n + j)) := by
  refine ⟨hcard, hfits, ?_⟩
  let rows : List (Bool × Fin n) :=
    (List.finRange n).map (fun i => (false, i)) ++ (List.finRange n).map (fun i => (true, i))
  let mkWs : Bool × Fin n → List Nat := fun p =>
    (M p.1 p.2).toList.map (fun j => 2 * j.val + (if j = p.2 then 1 else 0))
  let wss : List (List Nat) := rows.map mkWs
  have hinv0 : OrInv n h [] (List.replicate (2 * n) 0) := by
    refine ⟨by simp, ?_, ?_⟩
    · intro w hw; simp [List.getD, List.getElem?_replicate, hw]
    · intro j hj; simp at hj
  have hwss_ne : ∀ ws ∈ wss, 1 ≤ ws.length := by
    intro ws hws
    simp only [wss, List.mem_map] at hws
    rcases hws with ⟨p, _, rfl⟩
    simp only [mkWs, List.length_map, Finset.length_toList]
    exact Finset.card_pos.mpr ⟨p.2, (hcard p.1 p.2).1⟩
  have hwss_le : ∀ ws ∈ wss, ws.length ≤ 2 ^ h := by
    intro ws hws
    simp only [wss, List.mem_map] at hws
    rcases hws with ⟨p, _, rfl⟩
    simp only [mkWs, List.length_map, Finset.length_toList]
    exact (hcard p.1 p.2).2.trans hd
  have hwss_in : ∀ ws ∈ wss, ∀ w ∈ ws, w < 2 * n := by
    intro ws hws w hw
    simp only [wss, List.mem_map] at hws
    rcases hws with ⟨p, _, rfl⟩
    simp only [mkWs, List.mem_map, Finset.mem_toList] at hw
    rcases hw with ⟨j, _, rfl⟩
    by_cases hji : j = p.2 <;> simp [hji] <;> omega
  have hall := buildAll_spec n h wss hwss_ne hwss_le hwss_in [] (List.replicate (2 * n) 0) hinv0
  set r := buildAll h wss [] (List.replicate (2 * n) 0)
  rcases hall with ⟨_, hinv_f, _, hidx⟩
  refine ⟨⟨r.1, 0⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j hj u hu
    exact ((hinv_f.2.2 j hj).2.2.2 u hu).1
  · intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    have hj' : j < r.1.length := hj
    have hget : r.1.getD j ⟨GateOp.or, []⟩ = r.1[j] := by simp [List.getD, hj']
    have hprop := hinv_f.2.2 j hj'
    rw [hget] at hprop
    exact ⟨hprop.1, hprop.2.1⟩
  · intro b i
    have hi_rows : (if b then n + i.val else i.val) < rows.length := by
      simp only [rows, List.length_map, List.length_append, List.length_finRange]
      cases b <;> simp <;> omega
    have hi_idx : (if b then n + i.val else i.val) < wss.length := by
      simpa [wss] using hi_rows
    have hrow : rows[if b then n + i.val else i.val]'hi_rows = (b, i) := by
      cases b
      · simp [rows, List.getElem_append_left]
      · simp [rows, List.getElem_append_right]
    have hstep := hidx ⟨if b then n + i.val else i.val, hi_idx⟩
    refine ⟨r.2.2.getD (if b then n + i.val else i.val) 0, hstep.1, ?_⟩
    intro l
    have hlen_in : (List.ofFn (fun h : Fin (2 * n) => decide (h = l))).length = 2 * n := by simp
    rw [hstep.2 _ hlen_in]
    simp only [wss, List.getElem_map, hrow, mkWs, List.any_map]
    by_cases hex : ∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0)
    · rw [decide_eq_true hex]
      rw [List.any_eq_true]
      rcases hex with ⟨j, hjM, hjl⟩
      refine ⟨j, Finset.mem_toList.mpr hjM, ?_⟩
      simp only [Function.comp_apply, List.getD, List.getElem?_ofFn]
      have hlt : 2 * j.val + (if j = i then 1 else 0) < 2 * n := by
        by_cases hji : j = i <;> simp [hji] <;> omega
      simp only [hlt, dite_eq_left, Option.getD_some, decide_eq_true_eq]
      exact Fin.ext hjl.symm
    · rw [decide_eq_false hex]
      rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
      rintro ⟨j, hjM, hdec⟩
      apply hex
      refine ⟨j, Finset.mem_toList.mp hjM, ?_⟩
      simp only [Function.comp_apply, List.getD, List.getElem?_ofFn] at hdec
      have hlt : 2 * j.val + (if j = i then 1 else 0) < 2 * n := by
        by_cases hji : j = i <;> simp [hji] <;> omega
      simp only [hlt, dite_eq_left, Option.getD_some, decide_eq_true_eq] at hdec
      exact (congrArg Fin.val hdec).symm
  · refine ⟨fun w => r.2.1.getD w 0, hinv_f.2.1, ?_⟩
    intro j hj
    have hj' : j < r.1.length := hj
    have hprop := hinv_f.2.2 j hj'
    refine ⟨hprop.2.2.1, ?_⟩
    intro w hw
    have hg_eq : gateAt ⟨r.1, 0⟩ j = r.1.getD j ⟨GateOp.or, []⟩ := rfl
    rw [hg_eq] at hw
    exact (hprop.2.2.2 w hw).2

lemma m_saturated {n d : Nat} (hn_eq : n = 2 * d + 1)
    (M : Bool → Fin n → Finset (Fin n))
    (hcard : ∀ b i, i ∈ M b i ∧ (M b i).card ≤ d + 1)
    (hfits : ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)) :
    (∀ b i, (M b i).card = d + 1) ∧
    (∀ i z : Fin n, i ≠ z → (z ∈ M false i ↔ i ∉ M true z)) := by
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)
  let A := pairs.filter (fun p => p.2 ∈ M false p.1)
  let B := pairs.filter (fun p => p.1 ∈ M true p.2)
  have hpairs_card : pairs.card = 2 * n * d := by
    have hdiag : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card = n := by
      let f : Fin n → Fin n × Fin n := fun i => (i, i)
      have hfinj : Function.Injective f := fun a b h => (Prod.mk.inj h).1
      have himg : Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2) = Finset.univ.image f := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hp; exact ⟨p.1, Prod.ext rfl hp⟩
        · rintro ⟨a, rfl⟩; rfl
      rw [himg, Finset.card_image_of_injective _ hfinj, Finset.card_fin]
    have hpart : pairs.card + (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card = n * n := by
      have hdisj : Disjoint pairs (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)) := by
        rw [Finset.disjoint_left]; intro p hp hq
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
        exact hp hq
      have hu : pairs ∪ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2) = Finset.univ := by
        ext p; simp only [Finset.mem_union, pairs, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ne_or_eq p.1 p.2
      rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    rw [hdiag] at hpart
    nlinarith
  have hcov : pairs ⊆ A ∪ B := by
    intro p hp
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hfits p.1 p.2 hp with ⟨j, hjF, hjT, hij⟩
    simp only [Finset.mem_union, A, B, pairs, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hji : j = p.1
    · right; refine ⟨hp, ?_⟩; rw [← hji]; exact hjT
    · left; refine ⟨hp, ?_⟩
      have hjz : j = p.2 := by
        by_contra hne
        exact hji (hij.mpr hne)
      rw [← hjz]; exact hjF
  have hA_eq : A.card = ∑ i : Fin n, ((M false i).erase i).card := by
    have hmap : A = (Finset.univ : Finset (Fin n)).biUnion (fun i => ((M false i).erase i).map ⟨fun z => (i, z), fun a b h => (Prod.mk.inj h).2⟩) := by
      ext ⟨i, z⟩
      simp only [A, pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_erase]
      constructor
      · rintro ⟨hne, hz⟩; exact ⟨i, z, ⟨hne.symm, hz⟩, rfl⟩
      · rintro ⟨i', z', ⟨hne, hz⟩, hmk⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmk
        exact ⟨hne.symm, hz⟩
    rw [hmap, Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro i _; exact Finset.card_map _
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro p hp hq
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp hq
      rcases hp with ⟨_, _, rfl⟩
      rcases hq with ⟨_, _, hmk⟩
      exact hij (Prod.mk.inj hmk).1.symm
  have hB_eq : B.card = ∑ z : Fin n, ((M true z).erase z).card := by
    have hmap : B = (Finset.univ : Finset (Fin n)).biUnion (fun z => ((M true z).erase z).map ⟨fun i => (i, z), fun a b h => (Prod.mk.inj h).1⟩) := by
      ext ⟨i, z⟩
      simp only [B, pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_erase]
      constructor
      · rintro ⟨hne, hi⟩; exact ⟨z, i, ⟨hne, hi⟩, rfl⟩
      · rintro ⟨z', i', ⟨hne, hi⟩, hmk⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmk
        exact ⟨hne, hi⟩
    rw [hmap, Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro z _; exact Finset.card_map _
    · intro z₁ _ z₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro p hp hq
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp hq
      rcases hp with ⟨_, _, rfl⟩
      rcases hq with ⟨_, _, hmk⟩
      exact hne (Prod.mk.inj hmk).2.symm
  have hAe_le : ∀ i, ((M false i).erase i).card ≤ d := fun i => by
    rw [Finset.card_erase_of_mem (hcard false i).1]
    have := (hcard false i).2; omega
  have hBe_le : ∀ z, ((M true z).erase z).card ≤ d := fun z => by
    rw [Finset.card_erase_of_mem (hcard true z).1]
    have := (hcard true z).2; omega
  have hA_le : A.card ≤ n * d := by
    rw [hA_eq]
    calc ∑ i : Fin n, ((M false i).erase i).card ≤ ∑ _i : Fin n, d := Finset.sum_le_sum fun i _ => hAe_le i
      _ = n * d := by simp
  have hB_le : B.card ≤ n * d := by
    rw [hB_eq]
    calc ∑ z : Fin n, ((M true z).erase z).card ≤ ∑ _z : Fin n, d := Finset.sum_le_sum fun z _ => hBe_le z
      _ = n * d := by simp
  have hAB_le := Finset.card_union_add_card_inter A B
  have hle_tot : pairs.card ≤ (A ∪ B).card := Finset.card_le_card hcov
  have h2nd : 2 * n * d = n * d + n * d := by ring
  have hA_eq_nd : A.card = n * d := by linarith
  have hB_eq_nd : B.card = n * d := by linarith
  have hAB_inter : (A ∩ B).card = 0 := by linarith
  have hAB_disj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hAB_inter)
  have hAB_eq : A ∪ B = pairs := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    · rw [Finset.card_union_of_disjoint hAB_disj]; linarith
  constructor
  · intro b i
    cases b
    · have hsum_eq : ∑ x : Fin n, ((M false x).erase x).card = ∑ _x : Fin n, d := by rw [← hA_eq, hA_eq_nd]; simp
      have hle_all : ∀ x ∈ (Finset.univ : Finset (Fin n)), ((M false x).erase x).card ≤ d := fun x _ => hAe_le x
      have heq_i := (Finset.sum_eq_sum_iff_of_le hle_all).mp hsum_eq i (Finset.mem_univ i)
      rw [Finset.card_erase_of_mem (hcard false i).1] at heq_i
      have hpos : 1 ≤ (M false i).card := Finset.card_pos.mpr ⟨i, (hcard false i).1⟩
      omega
    · have hsum_eq : ∑ x : Fin n, ((M true x).erase x).card = ∑ _x : Fin n, d := by rw [← hB_eq, hB_eq_nd]; simp
      have hle_all : ∀ x ∈ (Finset.univ : Finset (Fin n)), ((M true x).erase x).card ≤ d := fun x _ => hBe_le x
      have heq_i := (Finset.sum_eq_sum_iff_of_le hle_all).mp hsum_eq i (Finset.mem_univ i)
      rw [Finset.card_erase_of_mem (hcard true i).1] at heq_i
      have hpos : 1 ≤ (M true i).card := Finset.card_pos.mpr ⟨i, (hcard true i).1⟩
      omega
  · intro i z hiz
    have hp : (i, z) ∈ pairs := by simp [pairs, hiz]
    constructor
    · intro hzF hiT
      have hA : (i, z) ∈ A := by simp [A, pairs, hiz, hzF]
      have hB : (i, z) ∈ B := by simp [B, pairs, hiz, hiT]
      exact Finset.disjoint_left.mp hAB_disj hA hB
    · intro hiT
      have hmem : (i, z) ∈ A ∪ B := by rw [hAB_eq]; exact hp
      rcases Finset.mem_union.mp hmem with hA | hB
      · exact (Finset.mem_filter.mp hA).2
      · exfalso; exact hiT (Finset.mem_filter.mp hB).2

noncomputable def switchM {n : Nat} (M : Bool → Fin n → Finset (Fin n))
    (i₁ i₂ j₁ j₂ : Fin n) : Bool → Fin n → Finset (Fin n) := fun b i =>
  match b with
  | false =>
    if i = i₁ then insert j₂ ((M false i₁).erase j₁)
    else if i = i₂ then insert j₁ ((M false i₂).erase j₂)
    else M false i
  | true =>
    if i = j₁ then insert i₁ ((M true j₁).erase i₂)
    else if i = j₂ then insert i₂ ((M true j₂).erase i₁)
    else M true i

lemma switchM_mem_F {n t d h : Nat} (hd_eq : d = 2 * t + 1) (hn_eq : n = 2 * d + 1)
    (hd2h : d + 1 ≤ 2 ^ h)
    (M : Bool → Fin n → Finset (Fin n))
    (hcard : ∀ b i, i ∈ M b i ∧ (M b i).card = d + 1)
    (hfits_sat : ∀ i z : Fin n, i ≠ z → (z ∈ M false i ↔ i ∉ M true z))
    (i₁ i₂ j₁ j₂ : Fin n) (hi12 : i₁ ≠ i₂)
    (hj1_mem : j₁ ∈ M false i₁) (hj1_nmem : j₁ ∉ M false i₂) (hj1_ne1 : j₁ ≠ i₁) (hj1_ne2 : j₁ ≠ i₂)
    (hj2_mem : j₂ ∈ M false i₂) (hj2_nmem : j₂ ∉ M false i₁) (hj2_ne1 : j₂ ≠ i₁) (hj2_ne2 : j₂ ≠ i₂) :
    let B := switchM M i₁ i₂ j₁ j₂
    ((∀ b i, i ∈ B b i ∧ (B b i).card ≤ d + 1) ∧
     (∀ i z, i ≠ z → ∃ j ∈ B false i, j ∈ B true z ∧ (j = i ↔ j ≠ z)) ∧
     ∃ C : Circuit,
       (ReadsBack (2 * n) C ∧
        (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
        ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
          (C.wires (List.ofFn (fun h : Fin (2 * n) => decide (h = l)))).getD w false =
            decide (∃ j ∈ B b i, l.val = 2 * j.val + (if j = i then 1 else 0))) ∧
       (∃ level : Nat → Nat, (∀ w < 2 * n, level w = 0) ∧
         ∀ j < C.size, level (2 * n + j) ≤ h ∧
           ∀ w ∈ (gateAt C j).inputs, level w < level (2 * n + j))) ∧
    Finset.univ.sum (fun i : Fin n =>
      (M false i \ B false i).card + (M true i \ B true i).card) = 4 := by
  intro B
  have hj12 : j₁ ≠ j₂ := fun heq => hj2_nmem (heq ▸ hj1_mem)
  have hi1_nmem_T1 : i₁ ∉ M true j₁ := (hfits_sat i₁ j₁ hj1_ne1.symm).mp hj1_mem
  have hi2_mem_T1 : i₂ ∈ M true j₁ := by
    by_contra hnot
    exact hj1_nmem ((hfits_sat i₂ j₁ hj1_ne2.symm).mpr hnot)
  have hi1_mem_T2 : i₁ ∈ M true j₂ := by
    have := (hfits_sat i₁ j₂ hj2_ne1.symm).not
    tauto
  have hi2_nmem_T2 : i₂ ∉ M true j₂ := (hfits_sat i₂ j₂ hj2_ne2.symm).mp hj2_mem
  have hBcard : ∀ b i, i ∈ B b i ∧ (B b i).card ≤ d + 1 := by
    intro b i
    cases b
    · by_cases hi1 : i = i₁
      · subst hi1
        simp only [B, switchM, ite_true]
        refine ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hj1_ne1.symm, (hcard false i).1⟩), ?_⟩
        rw [Finset.card_insert_of_notMem (fun hm => hj2_nmem (Finset.mem_erase.mp hm).2),
            Finset.card_erase_of_mem hj1_mem]
        have := (hcard false i).2; omega
      · by_cases hi2 : i = i₂
        · subst hi2
          simp only [B, switchM, hi1, ite_false, ite_true]
          refine ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hj2_ne2.symm, (hcard false i).1⟩), ?_⟩
          rw [Finset.card_insert_of_notMem (fun hm => hj1_nmem (Finset.mem_erase.mp hm).2),
              Finset.card_erase_of_mem hj2_mem]
          have := (hcard false i).2; omega
        · simp only [B, switchM, hi1, hi2, ite_false]
          exact ⟨(hcard false i).1, (hcard false i).2.le⟩
    · by_cases hj1 : i = j₁
      · subst hj1
        simp only [B, switchM, ite_true]
        refine ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hj1_ne2, (hcard true i).1⟩), ?_⟩
        rw [Finset.card_insert_of_notMem (fun hm => hi1_nmem_T1 (Finset.mem_erase.mp hm).2),
            Finset.card_erase_of_mem hi2_mem_T1]
        have := (hcard true i).2; omega
      · by_cases hj2 : i = j₂
        · subst hj2
          simp only [B, switchM, hj1, ite_false, ite_true]
          refine ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hj2_ne1, (hcard true i).1⟩), ?_⟩
          rw [Finset.card_insert_of_notMem (fun hm => hi2_nmem_T2 (Finset.mem_erase.mp hm).2),
              Finset.card_erase_of_mem hi1_mem_T2]
          have := (hcard true i).2; omega
        · simp only [B, switchM, hj1, hj2, ite_false]
          exact ⟨(hcard true i).1, (hcard true i).2.le⟩
  have hBfits : ∀ i z : Fin n, i ≠ z → ∃ j ∈ B false i, j ∈ B true z ∧ (j = i ↔ j ≠ z) := by
    intro i z hiz
    have hsatB : z ∈ B false i ∨ i ∈ B true z := by
      have hsatM : z ∈ M false i ∨ i ∈ M true z := by
        by_cases hm : z ∈ M false i
        · left; exact hm
        · right; by_contra hnt; exact hm ((hfits_sat i z hiz).mpr hnt)
      by_cases hi1 : i = i₁ <;> by_cases hi2 : i = i₂ <;> by_cases hz1 : z = j₁ <;> by_cases hz2 : z = j₂ <;>
        simp [B, switchM, hi1, hi2, hz1, hz2, hi12, hj12, hj12.symm, hi12.symm, hj1_ne1, hj1_ne2, hj2_ne1, hj2_ne2] at * <;>
        tauto
    rcases hsatB with hzB | hiB
    · exact ⟨z, hzB, (hBcard true z).1, ⟨fun heq => False.elim (hiz heq.symm), fun hne => False.elim (hne rfl)⟩⟩
    · exact ⟨i, (hBcard false i).1, hiB, ⟨fun _ => hiz, fun _ => rfl⟩⟩
  refine ⟨⟨hBcard, hBfits, (valid_of_fits_card hd2h B hBcard hBfits).2.2⟩, ?_⟩
  have hF_diff : ∀ i : Fin n, (M false i \ B false i).card = if i = i₁ ∨ i = i₂ then 1 else 0 := by
    intro i
    by_cases hi1 : i = i₁
    · subst hi1; simp only [ite_true, true_or]
      have heq : M false i \ B false i = {j₁} := by
        ext x; simp only [B, switchM, ite_true, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hnot⟩
          by_contra hne
          exact hnot (Or.inr ⟨hne, hx⟩)
        · rintro rfl; exact ⟨hj1_mem, fun h => h.elim (fun h1 => hj12 h1) (fun h => h.1 rfl)⟩
      rw [heq, Finset.card_singleton]
    · by_cases hi2 : i = i₂
      · subst hi2; simp only [hi1, false_or, ite_true]
        have heq : M false i \ B false i = {j₂} := by
          ext x; simp only [B, switchM, hi1, ite_false, ite_true, Finset.mem_sdiff,
            Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, hnot⟩
            by_contra hne
            exact hnot (Or.inr ⟨hne, hx⟩)
          · rintro rfl; exact ⟨hj2_mem, fun h => h.elim (fun h1 => hj12 h1.symm) (fun h => h.1 rfl)⟩
        rw [heq, Finset.card_singleton]
      · simp only [hi1, hi2, or_self, ite_false]
        simp [B, switchM, hi1, hi2]
  have hT_diff : ∀ i : Fin n, (M true i \ B true i).card = if i = j₁ ∨ i = j₂ then 1 else 0 := by
    intro i
    have hi2_mem_T1' : i₂ ∈ M true j₁ := by
      have := (hfits_sat i₂ j₁ hj1_ne2.symm).not
      tauto
    by_cases hj1 : i = j₁
    · subst hj1; simp only [ite_true, true_or]
      have heq : M true i \ B true i = {i₂} := by
        ext x; simp only [B, switchM, ite_true, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hnot⟩
          by_contra hne
          exact hnot (Or.inr ⟨hne, hx⟩)
        · rintro rfl; exact ⟨hi2_mem_T1', fun h => h.elim hi12.symm (fun h => h.1 rfl)⟩
      rw [heq, Finset.card_singleton]
    · by_cases hj2 : i = j₂
      · subst hj2; simp only [hj1, false_or, ite_true]
        have heq : M true i \ B true i = {i₁} := by
          ext x; simp only [B, switchM, hj1, ite_false, ite_true, Finset.mem_sdiff,
            Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, hnot⟩
            by_contra hne
            exact hnot (Or.inr ⟨hne, hx⟩)
          · rintro rfl; exact ⟨hi1_mem_T2, fun h => h.elim hi12 (fun h => h.1 rfl)⟩
        rw [heq, Finset.card_singleton]
      · simp only [hj1, hj2, or_self, ite_false]
        simp [B, switchM, hj1, hj2]
  have hsumF : ∑ i : Fin n, (M false i \ B false i).card = 2 := by
    calc ∑ i : Fin n, (M false i \ B false i).card
        = ∑ i : Fin n, (if i = i₁ ∨ i = i₂ then 1 else 0) := Finset.sum_congr rfl fun i _ => hF_diff i
      _ = ({i₁, i₂} : Finset (Fin n)).card := by
          rw [← Finset.card_filter]
          congr 1; ext i; simp
      _ = 2 := Finset.card_pair hi12
  have hsumT : ∑ i : Fin n, (M true i \ B true i).card = 2 := by
    calc ∑ i : Fin n, (M true i \ B true i).card
        = ∑ i : Fin n, (if i = j₁ ∨ i = j₂ then 1 else 0) := Finset.sum_congr rfl fun i _ => hT_diff i
      _ = ({j₁, j₂} : Finset (Fin n)).card := by
          rw [← Finset.card_filter]
          congr 1; ext i; simp
      _ = 2 := Finset.card_pair hj12
  rw [Finset.sum_add_distrib, hsumF, hsumT]

noncomputable def smat {n : Nat} (M : Bool → Fin n → Finset (Fin n)) (i j : Fin n) : Int :=
  if i = j then 0 else if j ∈ M false i then 1 else -1

lemma smat_row_sum {n d : Nat} (hn_eq : n = 2 * d + 1)
    (M : Bool → Fin n → Finset (Fin n))
    (hcard : ∀ b i, i ∈ M b i ∧ (M b i).card = d + 1) (i : Fin n) :
    ∑ j : Fin n, smat M i j = 0 := by
  let P1 := (M false i).erase i
  let P2 := Finset.univ.filter (fun j : Fin n => j ≠ i ∧ j ∉ M false i)
  have hP1 : P1.card = d := by
    rw [Finset.card_erase_of_mem (hcard false i).1, (hcard false i).2]; omega
  have hdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [P1, P2, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    exact hj2.2 hj1.2
  have huniv : P1 ∪ P2 ∪ {i} = Finset.univ := by
    ext j
    simp only [Finset.mem_union, P1, P2, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      Finset.mem_singleton, true_and, iff_true]
    by_cases hji : j = i
    · right; exact hji
    · left; by_cases hm : j ∈ M false i
      · left; exact ⟨hji, hm⟩
      · right; exact ⟨hji, hm⟩
  have hd2 : Disjoint (P1 ∪ P2) {i} := by
    rw [Finset.disjoint_right]; intro j hj
    rw [Finset.mem_singleton] at hj; subst hj
    simp [P1, P2]
  have hcard_tot : P1.card + P2.card + 1 = n := by
    have := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hdisj,
        Finset.card_singleton, Finset.card_fin] at this
    exact this
  have hP2 : P2.card = d := by omega
  have hsum : ∑ j : Fin n, smat M i j =
      (∑ j ∈ P1, smat M i j) + (∑ j ∈ P2, smat M i j) + smat M i i := by
    rw [← huniv, Finset.sum_union hd2, Finset.sum_union hdisj, Finset.sum_singleton]
  have s1 : ∑ j ∈ P1, smat M i j = (d : Int) := by
    calc ∑ j ∈ P1, smat M i j = ∑ _j ∈ P1, (1 : Int) := Finset.sum_congr rfl fun j hj => by
          simp only [P1, Finset.mem_erase] at hj
          simp [smat, hj.1.symm, hj.2]
      _ = (d : Int) := by simp [hP1]
  have s2 : ∑ j ∈ P2, smat M i j = -(d : Int) := by
    calc ∑ j ∈ P2, smat M i j = ∑ _j ∈ P2, (-1 : Int) := Finset.sum_congr rfl fun j hj => by
          simp only [P2, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp [smat, hj.1.symm, hj.2]
      _ = -(d : Int) := by simp [hP2]
  have s3 : smat M i i = 0 := by simp [smat]
  rw [hsum, s1, s2, s3]; omega

lemma smat_col_sum {n d : Nat} (hn_eq : n = 2 * d + 1)
    (M : Bool → Fin n → Finset (Fin n))
    (hcard : ∀ b i, i ∈ M b i ∧ (M b i).card = d + 1)
    (hfits_sat : ∀ i z : Fin n, i ≠ z → (z ∈ M false i ↔ i ∉ M true z)) (j : Fin n) :
    ∑ i : Fin n, smat M i j = 0 := by
  let P1 := Finset.univ.filter (fun i : Fin n => i ≠ j ∧ j ∈ M false i)
  let P2 := (M true j).erase j
  have hP2 : P2.card = d := by
    rw [Finset.card_erase_of_mem (hcard true j).1, (hcard true j).2]; omega
  have hdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [P1, P2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hi1 hi2
    exact (hfits_sat i j hi1.1).mp hi1.2 hi2.2
  have huniv : P1 ∪ P2 ∪ {j} = Finset.univ := by
    ext i
    simp only [Finset.mem_union, P1, P2, Finset.mem_filter, Finset.mem_univ, Finset.mem_erase,
      Finset.mem_singleton, true_and, iff_true]
    by_cases hij : i = j
    · right; exact hij
    · left; by_cases hm : j ∈ M false i
      · left; exact ⟨hij, hm⟩
      · right; exact ⟨hij, by by_contra hnot; exact hm ((hfits_sat i j hij).mpr hnot)⟩
  have hd2 : Disjoint (P1 ∪ P2) {j} := by
    rw [Finset.disjoint_right]; intro i hi
    rw [Finset.mem_singleton] at hi; subst hi
    simp [P1, P2]
  have hcard_tot : P1.card + P2.card + 1 = n := by
    have := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hdisj,
        Finset.card_singleton, Finset.card_fin] at this
    exact this
  have hP1 : P1.card = d := by omega
  have hsum : ∑ i : Fin n, smat M i j =
      (∑ i ∈ P1, smat M i j) + (∑ i ∈ P2, smat M i j) + smat M j j := by
    rw [← huniv, Finset.sum_union hd2, Finset.sum_union hdisj, Finset.sum_singleton]
  have s1 : ∑ i ∈ P1, smat M i j = (d : Int) := by
    calc ∑ i ∈ P1, smat M i j = ∑ _i ∈ P1, (1 : Int) := Finset.sum_congr rfl fun i hi => by
          simp only [P1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp [smat, hi.1, hi.2]
      _ = (d : Int) := by simp [hP1]
  have s2 : ∑ i ∈ P2, smat M i j = -(d : Int) := by
    calc ∑ i ∈ P2, smat M i j = ∑ _i ∈ P2, (-1 : Int) := Finset.sum_congr rfl fun i hi => by
          simp only [P2, Finset.mem_erase] at hi
          have hnm : j ∉ M false i := fun hm => (hfits_sat i j hi.1).mp hm hi.2
          simp [smat, hi.1, hnm]
      _ = -(d : Int) := by simp [hP2]
  have s3 : smat M j j = 0 := by simp [smat]
  rw [hsum, s1, s2, s3]; omega

lemma gram_frob_bound {n t d h e : Nat} (hd_eq : d = 2 * t + 1) (hn_eq : n = 2 * d + 1)
    (hd2h : d + 1 ≤ 2 ^ h)
    (M : Bool → Fin n → Finset (Fin n))
    (hcard : ∀ b i, i ∈ M b i ∧ (M b i).card = d + 1)
    (hfits_sat : ∀ i z : Fin n, i ≠ z → (z ∈ M false i ↔ i ∉ M true z))
    (F : Finset (Bool → Fin n → Finset (Fin n)))
    (hnear : ∀ B, B ∈ F ↔
      ((∀ b i, i ∈ B b i ∧ (B b i).card ≤ d + 1) ∧
       (∀ i z, i ≠ z → ∃ j ∈ B false i, j ∈ B true z ∧ (j = i ↔ j ≠ z)) ∧
       ∃ C : Circuit,
         (ReadsBack (2 * n) C ∧
          (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
          ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
            (C.wires (List.ofFn (fun h : Fin (2 * n) => decide (h = l)))).getD w false =
              decide (∃ j ∈ B b i, l.val = 2 * j.val + (if j = i then 1 else 0))) ∧
         (∃ level : Nat → Nat, (∀ w < 2 * n, level w = 0) ∧
           ∀ j < C.size, level (2 * n + j) ≤ h ∧
             ∀ w ∈ (gateAt C j).inputs, level w < level (2 * n + j))) ∧
      Finset.univ.sum (fun i : Fin n =>
        (M false i \ B false i).card + (M true i \ B true i).card) = 4)
    (hFcard : F.card = (n.choose 2) * t * (t + 1) + e) :
    ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁),
      ((∑ j : Fin n, smat M i₁ j * smat M i₂ j) + 1) ^ 2 ≤ 32 * (e : Int) := by
  let K₁ : Fin n → Fin n → Finset (Fin n) := fun i₁ i₂ =>
    (M false i₁).filter (fun j => j ∉ M false i₂ ∧ j ≠ i₁ ∧ j ≠ i₂)
  let K₂ : Fin n → Fin n → Finset (Fin n) := fun i₁ i₂ =>
    (M false i₂).filter (fun j => j ∉ M false i₁ ∧ j ≠ i₁ ∧ j ≠ i₂)
  let swSet := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter (fun p =>
    p.1.1.val < p.1.2.val ∧ p.2.1 ∈ K₁ p.1.1 p.1.2 ∧ p.2.2 ∈ K₂ p.1.1 p.1.2)
  have hsw_inj : Set.InjOn (fun p : (Fin n × Fin n) × (Fin n × Fin n) =>
      switchM M p.1.1 p.1.2 p.2.1 p.2.2) (swSet : Set _) := by
    intro p hp q hq heq
    simp only [Finset.mem_coe, swSet, Finset.mem_filter, Finset.mem_univ, true_and, K₁, K₂] at hp hq
    rcases p with ⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩
    rcases q with ⟨⟨i₁', i₂'⟩, ⟨j₁', j₂'⟩⟩
    simp only at hp hq heq
    have hi12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (Nat.ne_of_lt hp.1)
    have hi12' : i₁' ≠ i₂' := Fin.ne_of_val_ne (Nat.ne_of_lt hq.1)
    have hdiff_eq : ∀ (a₁ a₂ b₁ b₂ : Fin n) (hab : a₁ ≠ a₂)
        (hb1m : b₁ ∈ M false a₁) (hb1nm : b₁ ∉ M false a₂) (hb1n1 : b₁ ≠ a₁) (hb1n2 : b₁ ≠ a₂)
        (hb2m : b₂ ∈ M false a₂) (hb2nm : b₂ ∉ M false a₁) (hb2n1 : b₂ ≠ a₁) (hb2n2 : b₂ ≠ a₂),
        Finset.univ.filter (fun i => (M false i \ switchM M a₁ a₂ b₁ b₂ false i).Nonempty) = {a₁, a₂} ∧
        M false a₁ \ switchM M a₁ a₂ b₁ b₂ false a₁ = {b₁} ∧
        M false a₂ \ switchM M a₁ a₂ b₁ b₂ false a₂ = {b₂} := by
      intro a₁ a₂ b₁ b₂ hab hb1m hb1nm hb1n1 hb1n2 hb2m hb2nm hb2n1 hb2n2
      have hb12 : b₁ ≠ b₂ := fun h => hb2nm (h ▸ hb1m)
      have s1 : M false a₁ \ switchM M a₁ a₂ b₁ b₂ false a₁ = {b₁} := by
        ext x; simp only [switchM, ite_true, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hnot⟩; by_contra hne; exact hnot (Or.inr ⟨hne, hx⟩)
        · rintro rfl; exact ⟨hb1m, fun h => h.elim (fun h1 => hb12 h1) (fun h => h.1 rfl)⟩
      have s2 : M false a₂ \ switchM M a₁ a₂ b₁ b₂ false a₂ = {b₂} := by
        ext x; simp only [switchM, hab.symm, ite_false, ite_true, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hnot⟩; by_contra hne; exact hnot (Or.inr ⟨hne, hx⟩)
        · rintro rfl; exact ⟨hb2m, fun h => h.elim (fun h1 => hb12 h1.symm) (fun h => h.1 rfl)⟩
      refine ⟨?_, s1, s2⟩
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨x, hx⟩
        by_contra hnot
        have h1 : i ≠ a₁ := fun h => hnot (Or.inl h)
        have h2 : i ≠ a₂ := fun h => hnot (Or.inr h)
        simp [switchM, h1, h2] at hx
      · rintro (rfl | rfl)
        · exact ⟨b₁, by rw [s1]; simp⟩
        · exact ⟨b₂, by rw [s2]; simp⟩
    have hd1 := hdiff_eq i₁ i₂ j₁ j₂ hi12 hp.2.1.1 hp.2.1.2.1 hp.2.1.2.2.1 hp.2.1.2.2.2
      hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2
    have hd2 := hdiff_eq i₁' i₂' j₁' j₂' hi12' hq.2.1.1 hq.2.1.2.1 hq.2.1.2.2.1 hq.2.1.2.2.2
      hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2
    have hset : ({i₁, i₂} : Finset (Fin n)) = {i₁', i₂'} := by
      rw [← hd1.1, ← hd2.1, heq]
    have hi1_mem : i₁ ∈ ({i₁', i₂'} : Finset (Fin n)) := by rw [← hset]; simp
    have hi2_mem : i₂ ∈ ({i₁', i₂'} : Finset (Fin n)) := by rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi1_mem hi2_mem
    have hi1_eq : i₁ = i₁' := by
      rcases hi1_mem with rfl | rfl
      · rfl
      · exfalso
        rcases hi2_mem with rfl | rfl
        · exact absurd hp.1 (by omega)
        · exact hi12 rfl
    subst hi1_eq
    have hi2_eq : i₂ = i₂' := by
      rcases hi2_mem with h1 | h2
      · exfalso; exact hi12 h1.symm
      · exact h2
    subst hi2_eq
    have hs1 : ({j₁} : Finset (Fin n)) = {j₁'} := by rw [← hd1.2.1, ← hd2.2.1, heq]
    have hs2 : ({j₂} : Finset (Fin n)) = {j₂'} := by rw [← hd1.2.2, ← hd2.2.2, heq]
    have hj1_eq : j₁ = j₁' := Finset.singleton_injective hs1
    have hj2_eq : j₂ = j₂' := Finset.singleton_injective hs2
    subst hj1_eq hj2_eq; rfl
  have hsw_sub : swSet.image (fun p : (Fin n × Fin n) × (Fin n × Fin n) =>
      switchM M p.1.1 p.1.2 p.2.1 p.2.2) ⊆ F := by
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩, hp, rfl⟩
    simp only [swSet, Finset.mem_filter, Finset.mem_univ, true_and, K₁, K₂] at hp
    have hi12 : i₁ ≠ i₂ := fun h => by subst h; omega
    rw [hnear]
    exact switchM_mem_F hd_eq hn_eq hd2h M hcard hfits_sat i₁ i₂ j₁ j₂ hi12
      hp.2.1.1 hp.2.1.2.1 hp.2.1.2.2.1 hp.2.1.2.2.2
      hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2
  have hsw_le : swSet.card ≤ F.card := by
    calc swSet.card = (swSet.image (fun p => switchM M p.1.1 p.1.2 p.2.1 p.2.2)).card :=
          (Finset.card_image_of_injOn hsw_inj).symm
      _ ≤ F.card := Finset.card_le_card hsw_sub
  have hsw_card : swSet.card =
      ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₁.val < i₂.val),
        (K₁ i₁ i₂).card * (K₂ i₁ i₂).card := by
    let g : Fin n → Finset ((Fin n × Fin n) × (Fin n × Fin n)) := fun i₁ =>
      (Finset.univ.filter (fun i₂ : Fin n => i₁.val < i₂.val)).biUnion (fun i₂ =>
        ((K₁ i₁ i₂) ×ˢ (K₂ i₁ i₂)).map ⟨fun q => ((i₁, i₂), q), fun a b h => (Prod.mk.inj h).2⟩)
    have hsw_eq : swSet = Finset.univ.biUnion g := by
      ext ⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩
      simp only [swSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, g,
        Finset.mem_map, Finset.mem_product]
      constructor
      · rintro ⟨hlt, hj1, hj2⟩
        exact ⟨i₁, i₂, hlt, ⟨j₁, j₂⟩, ⟨hj1, hj2⟩, rfl⟩
      · rintro ⟨i₁', i₂', hlt, ⟨j₁', j₂'⟩, ⟨hj1, hj2⟩, hmk⟩
        obtain ⟨h1, h2⟩ := Prod.mk.inj hmk
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        exact ⟨hlt, hj1, hj2⟩
    rw [hsw_eq, Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro i₁ _
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl; intro i₂ _
        simp [Finset.card_product]
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro x hx hy
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy
        rcases hx with ⟨_, _, rfl⟩
        rcases hy with ⟨_, _, hmk⟩
        exact hab (Prod.mk.inj (Prod.mk.inj hmk).1).2.symm
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro x hx hy
      simp only [g, Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy
      rcases hx with ⟨_, _, _, _, rfl⟩
      rcases hy with ⟨_, _, _, _, hmk⟩
      exact hab (Prod.mk.inj (Prod.mk.inj hmk).1).1.symm
  have hK_symm : ∀ i₁ i₂ : Fin n, K₁ i₁ i₂ = K₂ i₂ i₁ := fun i₁ i₂ => by
    ext j; simp only [K₁, K₂, Finset.mem_filter]; tauto
  have hdouble : 2 * swSet.card =
      ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁),
        (K₁ i₁ i₂).card * (K₂ i₁ i₂).card := by
    have hsplit : ∀ i₁ : Fin n,
        ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁), (K₁ i₁ i₂).card * (K₂ i₁ i₂).card =
        (∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₁.val < i₂.val), (K₁ i₁ i₂).card * (K₂ i₁ i₂).card) +
        (∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂.val < i₁.val), (K₁ i₁ i₂).card * (K₂ i₁ i₂).card) := by
      intro i₁
      have hd : Disjoint (Finset.univ.filter (fun i₂ : Fin n => i₁.val < i₂.val))
          (Finset.univ.filter (fun i₂ : Fin n => i₂.val < i₁.val)) := by
        rw [Finset.disjoint_left]; intro x hx hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; omega
      have hu : Finset.univ.filter (fun i₂ : Fin n => i₁.val < i₂.val) ∪
          Finset.univ.filter (fun i₂ : Fin n => i₂.val < i₁.val) =
          Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (h | h) <;> exact Fin.ne_of_val_ne (by omega)
        · intro hne; have := Fin.val_ne_of_ne hne; omega
      rw [← hu, Finset.sum_union hd]
    have hcomm_sum :
        ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂.val < i₁.val),
          (K₁ i₁ i₂).card * (K₂ i₁ i₂).card =
        ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₁.val < i₂.val),
          (K₁ i₁ i₂).card * (K₂ i₁ i₂).card := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i₁ _
      apply Finset.sum_congr rfl; intro i₂ _
      by_cases hlt : i₁.val < i₂.val
      · have hgt : ¬ i₂.val < i₁.val := by omega
        simp [hlt, hgt, hK_symm i₁ i₂, hK_symm i₂ i₁, Nat.mul_comm]
      · by_cases hgt : i₂.val < i₁.val
        · simp [hlt, hgt, hK_symm i₁ i₂, hK_symm i₂ i₁, Nat.mul_comm]
        · simp [hlt, hgt]
    calc 2 * swSet.card
        = swSet.card + swSet.card := by omega
      _ = (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₁.val < i₂.val),
            (K₁ i₁ i₂).card * (K₂ i₁ i₂).card) +
          (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂.val < i₁.val),
            (K₁ i₁ i₂).card * (K₂ i₁ i₂).card) := by rw [hsw_card, hcomm_sum]
      _ = ∑ i₁ : Fin n,
          ((∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₁.val < i₂.val), (K₁ i₁ i₂).card * (K₂ i₁ i₂).card) +
           (∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂.val < i₁.val), (K₁ i₁ i₂).card * (K₂ i₁ i₂).card)) := by
          rw [← Finset.sum_add_distrib]
      _ = ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁),
            (K₁ i₁ i₂).card * (K₂ i₁ i₂).card := Finset.sum_congr rfl fun i₁ _ => (hsplit i₁).symm
  have hpair_id : ∀ i₁ i₂ : Fin n, i₂ ≠ i₁ →
      let k₁ := ((K₁ i₁ i₂).card : Int)
      let k₂ := ((K₂ i₁ i₂).card : Int)
      let ip := ∑ j : Fin n, smat M i₁ j * smat M i₂ j
      ip = (n : Int) - 2 - 2 * (k₁ + k₂) ∧ (k₁ - k₂) ^ 2 ≤ 1 := by
    intro i₁ i₂ hi21 k₁ k₂ ip
    let A := Finset.univ.filter (fun j : Fin n => j ∈ M false i₁ ∧ j ∈ M false i₂ ∧ j ≠ i₁ ∧ j ≠ i₂)
    let D := Finset.univ.filter (fun j : Fin n => j ∉ M false i₁ ∧ j ∉ M false i₂ ∧ j ≠ i₁ ∧ j ≠ i₂)
    have hdAK1 : Disjoint A (K₁ i₁ i₂) := by
      rw [Finset.disjoint_left]; intro j ha hk
      simp only [A, K₁, Finset.mem_filter] at ha hk; exact hk.2.1 ha.2.2.1
    have hdAK2 : Disjoint (A ∪ K₁ i₁ i₂) (K₂ i₁ i₂) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_union, A, K₁, K₂, Finset.mem_filter] at h1 h2
      rcases h1 with ha | hk1
      · exact h2.2.1 ha.2.1
      · exact h2.2.1 hk1.1
    have hdD : Disjoint (A ∪ K₁ i₁ i₂ ∪ K₂ i₁ i₂) D := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_union, A, K₁, K₂, D, Finset.mem_filter] at h1 h2
      rcases h1 with (ha | hk1) | hk2
      · exact h2.2.1 ha.2.1
      · exact h2.2.1 hk1.1
      · exact h2.2.2.1 hk2.1
    have hdI : Disjoint (A ∪ K₁ i₁ i₂ ∪ K₂ i₁ i₂ ∪ D) ({i₁, i₂} : Finset (Fin n)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_union, A, K₁, K₂, D, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton] at h1 h2
      rcases h1 with ((ha | hk1) | hk2) | hd
      · rcases h2 with rfl | rfl <;> [exact ha.2.2.2.1 rfl; exact ha.2.2.2.2 rfl]
      · rcases h2 with rfl | rfl <;> [exact hk1.2.2.1 rfl; exact hk1.2.2.2 rfl]
      · rcases h2 with rfl | rfl <;> [exact hk2.2.2.1 rfl; exact hk2.2.2.2 rfl]
      · rcases h2 with rfl | rfl <;> [exact hd.2.2.2.1 rfl; exact hd.2.2.2.2 rfl]
    have huniv : A ∪ K₁ i₁ i₂ ∪ K₂ i₁ i₂ ∪ D ∪ {i₁, i₂} = Finset.univ := by
      ext j
      simp only [Finset.mem_union, A, K₁, K₂, D, Finset.mem_filter, Finset.mem_univ,
        Finset.mem_insert, Finset.mem_singleton, true_and, iff_true]
      by_cases hji1 : j = i₁
      · right; left; exact hji1
      · by_cases hji2 : j = i₂
        · right; right; exact hji2
        · left
          by_cases hm1 : j ∈ M false i₁ <;> by_cases hm2 : j ∈ M false i₂
          · left; left; left; exact ⟨hm1, hm2, hji1, hji2⟩
          · left; left; right; exact ⟨hm1, hm2, hji1, hji2⟩
          · left; right; exact ⟨hm2, hm1, hji1, hji2⟩
          · right; exact ⟨hm1, hm2, hji1, hji2⟩
    have hcard_tot : A.card + (K₁ i₁ i₂).card + (K₂ i₁ i₂).card + D.card + 2 = n := by
      have hc := congrArg Finset.card huniv
      rw [Finset.card_union_of_disjoint hdI, Finset.card_union_of_disjoint hdD,
          Finset.card_union_of_disjoint hdAK2, Finset.card_union_of_disjoint hdAK1,
          Finset.card_pair hi21.symm, Finset.card_fin] at hc
      exact hc
    have hip_split : ip =
        (∑ j ∈ A, smat M i₁ j * smat M i₂ j) + (∑ j ∈ K₁ i₁ i₂, smat M i₁ j * smat M i₂ j) +
        (∑ j ∈ K₂ i₁ i₂, smat M i₁ j * smat M i₂ j) + (∑ j ∈ D, smat M i₁ j * smat M i₂ j) +
        (∑ j ∈ ({i₁, i₂} : Finset (Fin n)), smat M i₁ j * smat M i₂ j) := by
      dsimp [ip]
      rw [← huniv, Finset.sum_union hdI, Finset.sum_union hdD, Finset.sum_union hdAK2, Finset.sum_union hdAK1]
    have sA : ∑ j ∈ A, smat M i₁ j * smat M i₂ j = (A.card : Int) := by
      calc ∑ j ∈ A, smat M i₁ j * smat M i₂ j = ∑ _j ∈ A, (1 : Int) := Finset.sum_congr rfl fun j hj => by
            simp only [A, Finset.mem_filter] at hj
            simp [smat, hj.2.2.2.1.symm, hj.2.2.2.2.symm, hj.2.1, hj.2.2.1]
        _ = (A.card : Int) := by simp
    have sK1 : ∑ j ∈ K₁ i₁ i₂, smat M i₁ j * smat M i₂ j = -k₁ := by
      calc ∑ j ∈ K₁ i₁ i₂, smat M i₁ j * smat M i₂ j = ∑ _j ∈ K₁ i₁ i₂, (-1 : Int) := Finset.sum_congr rfl fun j hj => by
            simp only [K₁, Finset.mem_filter] at hj
            simp [smat, hj.2.2.1.symm, hj.2.2.2.symm, hj.1, hj.2.1]
        _ = -k₁ := by simp [k₁]
    have sK2 : ∑ j ∈ K₂ i₁ i₂, smat M i₁ j * smat M i₂ j = -k₂ := by
      calc ∑ j ∈ K₂ i₁ i₂, smat M i₁ j * smat M i₂ j = ∑ _j ∈ K₂ i₁ i₂, (-1 : Int) := Finset.sum_congr rfl fun j hj => by
            simp only [K₂, Finset.mem_filter] at hj
            simp [smat, hj.2.2.1.symm, hj.2.2.2.symm, hj.1, hj.2.1]
        _ = -k₂ := by simp [k₂]
    have sD : ∑ j ∈ D, smat M i₁ j * smat M i₂ j = (D.card : Int) := by
      calc ∑ j ∈ D, smat M i₁ j * smat M i₂ j = ∑ _j ∈ D, (1 : Int) := Finset.sum_congr rfl fun j hj => by
            simp only [D, Finset.mem_filter] at hj
            simp [smat, hj.2.2.2.1.symm, hj.2.2.2.2.symm, hj.2.1, hj.2.2.1]
        _ = (D.card : Int) := by simp
    have sI : ∑ j ∈ ({i₁, i₂} : Finset (Fin n)), smat M i₁ j * smat M i₂ j = 0 := by
      rw [Finset.sum_pair hi21.symm]
      simp [smat]
    have hAK1 : A.card + (K₁ i₁ i₂).card = d - (if i₂ ∈ M false i₁ then 1 else 0) := by
      have hd' : Disjoint A (K₁ i₁ i₂) := hdAK1
      have hu' : A ∪ K₁ i₁ i₂ = ((M false i₁).erase i₁).erase i₂ := by
        ext j; simp only [Finset.mem_union, A, K₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro (⟨hm1, _, h1, h2⟩ | ⟨hm1, _, h1, h2⟩) <;> exact ⟨h2, h1, hm1⟩
        · rintro ⟨h2, h1, hm1⟩
          by_cases hm2 : j ∈ M false i₂
          · left; exact ⟨hm1, hm2, h1, h2⟩
          · right; exact ⟨hm1, hm2, h1, h2⟩
      rw [← Finset.card_union_of_disjoint hd', hu']
      by_cases hi2m : i₂ ∈ M false i₁
      · have hmem : i₂ ∈ (M false i₁).erase i₁ := Finset.mem_erase.mpr ⟨hi21, hi2m⟩
        rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (hcard false i₁).1, (hcard false i₁).2]
        simp [hi2m]
      · have : ((M false i₁).erase i₁).erase i₂ = (M false i₁).erase i₁ := by
          ext x; simp only [Finset.mem_erase]
          exact ⟨fun h => h.2, fun h => ⟨fun he => hi2m (he ▸ h.2), h.1, h.2⟩⟩
        rw [this, Finset.card_erase_of_mem (hcard false i₁).1, (hcard false i₁).2]
        simp [hi2m]
    have hAK2 : A.card + (K₂ i₁ i₂).card = d - (if i₁ ∈ M false i₂ then 1 else 0) := by
      have hd' : Disjoint A (K₂ i₁ i₂) := by
        rw [Finset.disjoint_left]; intro j ha hk
        simp only [A, K₂, Finset.mem_filter] at ha hk; exact hk.2.1 ha.2.1
      have hu' : A ∪ K₂ i₁ i₂ = ((M false i₂).erase i₂).erase i₁ := by
        ext j; simp only [Finset.mem_union, A, K₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro (⟨hm1, hm2, h1, h2⟩ | ⟨hm2, _, h1, h2⟩) <;> exact ⟨h1, h2, hm2⟩
        · rintro ⟨h1, h2, hm2⟩
          by_cases hm1 : j ∈ M false i₁
          · left; exact ⟨hm1, hm2, h1, h2⟩
          · right; exact ⟨hm2, hm1, h1, h2⟩
      rw [← Finset.card_union_of_disjoint hd', hu']
      by_cases hi1m : i₁ ∈ M false i₂
      · have hmem : i₁ ∈ (M false i₂).erase i₂ := Finset.mem_erase.mpr ⟨hi21.symm, hi1m⟩
        rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (hcard false i₂).1, (hcard false i₂).2]
        simp [hi1m]
      · have : ((M false i₂).erase i₂).erase i₁ = (M false i₂).erase i₂ := by
          ext x; simp only [Finset.mem_erase]
          exact ⟨fun h => h.2, fun h => ⟨fun he => hi1m (he ▸ h.2), h.1, h.2⟩⟩
        rw [this, Finset.card_erase_of_mem (hcard false i₂).1, (hcard false i₂).2]
        simp [hi1m]
    constructor
    · rw [hip_split, sA, sK1, sK2, sD, sI]
      omega
    · have hdiff : k₁ - k₂ = (if i₁ ∈ M false i₂ then 1 else 0) - (if i₂ ∈ M false i₁ then 1 else 0) := by
        by_cases h1 : i₁ ∈ M false i₂ <;> by_cases h2 : i₂ ∈ M false i₁ <;>
          simp only [h1, h2, ite_true, ite_false] at hAK1 hAK2 ⊢ <;> omega
      rw [hdiff]
      by_cases h1 : i₁ ∈ M false i₂ <;> by_cases h2 : i₂ ∈ M false i₁ <;>
        simp [h1, h2]
  have hsum_ip_zero : ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁),
      ((∑ j : Fin n, smat M i₁ j * smat M i₂ j) + 1) = 0 := by
    have htot : ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ j : Fin n, smat M i₁ j * smat M i₂ j = 0 := by
      calc ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ j : Fin n, smat M i₁ j * smat M i₂ j
          = ∑ i₁ : Fin n, ∑ j : Fin n, ∑ i₂ : Fin n, smat M i₁ j * smat M i₂ j := by
            apply Finset.sum_congr rfl; intro i₁ _; exact Finset.sum_comm
        _ = ∑ j : Fin n, ∑ i₁ : Fin n, ∑ i₂ : Fin n, smat M i₁ j * smat M i₂ j := Finset.sum_comm
        _ = ∑ j : Fin n, (∑ i₁ : Fin n, smat M i₁ j) * (∑ i₂ : Fin n, smat M i₂ j) := by
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro i₁ _
            rw [Finset.mul_sum]
        _ = 0 := by
            apply Finset.sum_eq_zero; intro j _
            rw [smat_col_sum hn_eq M hcard hfits_sat j]; simp
    have hdiag : ∀ i₁ : Fin n, ∑ j : Fin n, smat M i₁ j * smat M i₁ j = (n : Int) - 1 := by
      intro i₁
      have hs : ∑ j : Fin n, smat M i₁ j * smat M i₁ j =
          (∑ j ∈ Finset.univ.erase i₁, (1 : Int)) + 0 := by
        calc ∑ j : Fin n, smat M i₁ j * smat M i₁ j
            = (∑ j ∈ Finset.univ.erase i₁, smat M i₁ j * smat M i₁ j) + smat M i₁ i₁ * smat M i₁ i₁ := by
              rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₁)]
          _ = (∑ _j ∈ Finset.univ.erase i₁, (1 : Int)) + 0 := by
              congr 1
              · apply Finset.sum_congr rfl; intro j hj
                have hne : j ≠ i₁ := (Finset.mem_erase.mp hj).1
                by_cases hm : j ∈ M false i₁ <;> simp [smat, hne.symm, hm]
              · simp [smat]
      rw [hs, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_fin]
      simp; omega
    have hsplit_all : ∀ i₁ : Fin n,
        (∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁),
          ((∑ j : Fin n, smat M i₁ j * smat M i₂ j) + 1)) =
        (∑ i₂ : Fin n, ∑ j : Fin n, smat M i₁ j * smat M i₂ j) := by
      intro i₁
      have hfil : Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁) = Finset.univ.erase i₁ := by
        ext x; simp [Finset.mem_erase]
      rw [hfil, Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₁),
          Finset.card_fin]
      have hs_all := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
        (fun i₂ => ∑ j : Fin n, smat M i₁ j * smat M i₂ j) (Finset.mem_univ i₁)
      rw [hdiag i₁] at hs_all
      simp at hs_all ⊢
      omega
    calc ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁),
          ((∑ j : Fin n, smat M i₁ j * smat M i₂ j) + 1)
        = ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ j : Fin n, smat M i₁ j * smat M i₂ j :=
          Finset.sum_congr rfl fun i₁ _ => hsplit_all i₁
      _ = 0 := htot
  have hpoint : ∀ i₁ : Fin n, ∀ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁),
      ((∑ j : Fin n, smat M i₁ j * smat M i₂ j) + 1) ^ 2 ≤
      16 * (((K₁ i₁ i₂).card : Int) * ((K₂ i₁ i₂).card : Int) - (t : Int) * ((t : Int) + 1)) +
      2 * (4 * (t : Int) + 2) * ((∑ j : Fin n, smat M i₁ j * smat M i₂ j) + 1) := by
    intro i₁ i₂ hi21
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi21
    rcases hpair_id i₁ i₂ hi21 with ⟨hip_eq, hdiff_le⟩
    have hn_int : (n : Int) = 4 * (t : Int) + 3 := by omega
    nlinarith
  have hsum_le := Finset.sum_le_sum fun i₁ (_ : i₁ ∈ Finset.univ) =>
    Finset.sum_le_sum (hpoint i₁)
  have hzero_lin : (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁),
      2 * (4 * (t : Int) + 2) * ((∑ j : Fin n, smat M i₁ j * smat M i₂ j) + 1)) = 0 := by
    calc (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁),
          2 * (4 * (t : Int) + 2) * ((∑ j : Fin n, smat M i₁ j * smat M i₂ j) + 1))
        = (∑ i₁ : Fin n, 2 * (4 * (t : Int) + 2) *
            ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁),
              ((∑ j : Fin n, smat M i₁ j * smat M i₂ j) + 1)) := by
          apply Finset.sum_congr rfl; intro i₁ _; rw [Finset.mul_sum]
      _ = 2 * (4 * (t : Int) + 2) *
            ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁),
              ((∑ j : Fin n, smat M i₁ j * smat M i₂ j) + 1) := by rw [← Finset.mul_sum]
      _ = 0 := by rw [hsum_ip_zero, mul_zero]
  have hsum_le' : ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁),
      ((∑ j : Fin n, smat M i₁ j * smat M i₂ j) + 1) ^ 2 ≤
      16 * ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁),
        (((K₁ i₁ i₂).card : Int) * ((K₂ i₁ i₂).card : Int) - (t : Int) * ((t : Int) + 1)) := by
    have h16 : (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁),
          16 * (((K₁ i₁ i₂).card : Int) * ((K₂ i₁ i₂).card : Int) - (t : Int) * ((t : Int) + 1))) =
        16 * ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁),
          (((K₁ i₁ i₂).card : Int) * ((K₂ i₁ i₂).card : Int) - (t : Int) * ((t : Int) + 1)) := by
      simp_rw [← Finset.mul_sum]
    have hsplit : (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁),
          (16 * (((K₁ i₁ i₂).card : Int) * ((K₂ i₁ i₂).card : Int) - (t : Int) * ((t : Int) + 1)) +
            2 * (4 * (t : Int) + 2) * ((∑ j : Fin n, smat M i₁ j * smat M i₂ j) + 1))) =
        (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁),
          16 * (((K₁ i₁ i₂).card : Int) * ((K₂ i₁ i₂).card : Int) - (t : Int) * ((t : Int) + 1))) +
        (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁),
          2 * (4 * (t : Int) + 2) * ((∑ j : Fin n, smat M i₁ j * smat M i₂ j) + 1)) := by
      simp_rw [Finset.sum_add_distrib]
    rw [hsplit, h16, hzero_lin, add_zero] at hsum_le
    exact hsum_le
  have hchoose_all : ∀ k : Nat, 2 * k.choose 2 = k * (k - 1) := by
    intro k
    induction k with
    | zero => simp
    | succ m ihm =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ihm]
      cases m with
      | zero => simp
      | succ r => simp only [Nat.succ_sub_one]; ring
  have hchoose : 2 * n.choose 2 = n * (n - 1) := hchoose_all n
  have hcount_pairs : (∑ i₁ : Fin n, ∑ _i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁), (1 : Int)) =
      (n : Int) * ((n : Int) - 1) := by
    have hfil : ∀ i₁ : Fin n, (Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁)).card = n - 1 := fun i₁ => by
      have : Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁) = Finset.univ.erase i₁ := by
        ext x; simp [Finset.mem_erase]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_fin]
    have h1 : 1 ≤ n := by omega
    have hsub_cast : ((n - 1 : Nat) : Int) = (n : Int) - 1 := Int.ofNat_sub h1
    calc (∑ i₁ : Fin n, ∑ _i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁), (1 : Int))
        = ∑ _i₁ : Fin n, ((n - 1 : Nat) : Int) := by
          apply Finset.sum_congr rfl; intro i₁ _; simp [hfil i₁]
      _ = (n : Int) * ((n - 1 : Nat) : Int) := by simp
      _ = (n : Int) * ((n : Int) - 1) := by rw [hsub_cast]
  have hsw_int : (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁),
      ((K₁ i₁ i₂).card : Int) * ((K₂ i₁ i₂).card : Int)) ≤
      2 * ((n.choose 2 : Int) * (t : Int) * ((t : Int) + 1) + (e : Int)) := by
    have : 2 * (swSet.card : Int) ≤ 2 * (F.card : Int) := by exact_mod_cast Nat.mul_le_mul_left 2 hsw_le
    have hd_int : (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁),
        ((K₁ i₁ i₂).card : Int) * ((K₂ i₁ i₂).card : Int)) = 2 * (swSet.card : Int) := by
      exact_mod_cast hdouble.symm
    rw [hd_int]
    have hf_int : (F.card : Int) = (n.choose 2 : Int) * (t : Int) * ((t : Int) + 1) + (e : Int) := by
      exact_mod_cast hFcard
    linarith
  have hsub_sum : (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁),
      (((K₁ i₁ i₂).card : Int) * ((K₂ i₁ i₂).card : Int) - (t : Int) * ((t : Int) + 1))) =
      (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁),
        ((K₁ i₁ i₂).card : Int) * ((K₂ i₁ i₂).card : Int)) -
      (n : Int) * ((n : Int) - 1) * (t : Int) * ((t : Int) + 1) := by
    simp only [Finset.sum_sub_distrib]
    have hconst : (∑ i₁ : Fin n, ∑ _i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁),
        (t : Int) * ((t : Int) + 1)) =
        (n : Int) * ((n : Int) - 1) * ((t : Int) * ((t : Int) + 1)) := by
      calc ∑ i₁ : Fin n, ∑ _i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁), (t : Int) * ((t : Int) + 1)
          = (∑ i₁ : Fin n, ∑ _i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁), (1 : Int)) * ((t : Int) * ((t : Int) + 1)) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro i₁ _
            rw [Finset.sum_mul]; simp
        _ = (n : Int) * ((n : Int) - 1) * ((t : Int) * ((t : Int) + 1)) := by rw [hcount_pairs]
    rw [hconst]; ring
  rw [hsub_sum] at hsum_le'
  have h2ch : 2 * (n.choose 2 : Int) = (n : Int) * ((n : Int) - 1) := by
    have h1 : 1 ≤ n := by omega
    have hsub_cast : ((n - 1 : Nat) : Int) = (n : Int) - 1 := Int.ofNat_sub h1
    have h2 : (2 : Int) * (n.choose 2 : Int) = (n : Int) * ((n - 1 : Nat) : Int) := by
      exact_mod_cast hchoose
    rw [hsub_cast] at h2; exact h2
  nlinarith

noncomputable def sreal {n : Nat} (M : Bool → Fin n → Finset (Fin n)) (i j : Fin n) : ℝ :=
  (smat M i j : ℝ)

lemma sreal_op_norm {n d z e : Nat} (hn_eq : n = 2 * d + 1) (hz : n ≤ z ^ 2)
    (he : 32 * e ≤ (z ^ 2 - n) ^ 2)
    (M : Bool → Fin n → Finset (Fin n))
    (hcard : ∀ b i, i ∈ M b i ∧ (M b i).card = d + 1)
    (hfits_sat : ∀ i z : Fin n, i ≠ z → (z ∈ M false i ↔ i ∉ M true z))
    (hfrob : ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁),
      ((∑ j : Fin n, smat M i₁ j * smat M i₂ j) + 1) ^ 2 ≤ 32 * (e : Int)) :
    (∀ v : Fin n → ℝ, ∑ j : Fin n, (∑ i : Fin n, sreal M i j * v i) ^ 2 ≤ (z : ℝ) ^ 2 * ∑ i : Fin n, v i ^ 2) ∧
    (∀ u : Fin n → ℝ, ∑ i : Fin n, (∑ j : Fin n, sreal M i j * u j) ^ 2 ≤ (z : ℝ) ^ 2 * ∑ j : Fin n, u j ^ 2) := by
  have hcol_bound : ∀ v : Fin n → ℝ,
      ∑ j : Fin n, (∑ i : Fin n, sreal M i j * v i) ^ 2 ≤ (z : ℝ) ^ 2 * ∑ i : Fin n, v i ^ 2 := by
    intro v
    let E : Fin n × Fin n → ℝ := fun p =>
      if p.1 = p.2 then 0 else ((∑ j : Fin n, smat M p.1 j * smat M p.2 j : Int) : ℝ) + 1
    have hdiag : ∀ i : Fin n, ∑ j : Fin n, sreal M i j * sreal M i j = (n : ℝ) - 1 := by
      intro i
      have hi_int : ∑ j : Fin n, smat M i j * smat M i j = (n : Int) - 1 := by
        have hs : ∑ j : Fin n, smat M i j * smat M i j =
            (∑ j ∈ Finset.univ.erase i, (1 : Int)) + 0 := by
          calc ∑ j : Fin n, smat M i j * smat M i j
              = (∑ j ∈ Finset.univ.erase i, smat M i j * smat M i j) + smat M i i * smat M i i := by
                rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
            _ = (∑ _j ∈ Finset.univ.erase i, (1 : Int)) + 0 := by
                congr 1
                · apply Finset.sum_congr rfl; intro j hj
                  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
                  by_cases hm : j ∈ M false i <;> simp [smat, hne.symm, hm]
                · simp [smat]
        rw [hs, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
        simp; omega
      have : (∑ j : Fin n, sreal M i j * sreal M i j) = ((∑ j : Fin n, smat M i j * smat M i j : Int) : ℝ) := by
        simp [sreal]
      rw [this, hi_int]; push_cast; ring
    have hexpand : ∑ j : Fin n, (∑ i : Fin n, sreal M i j * v i) ^ 2 =
        (n : ℝ) * (∑ i : Fin n, v i ^ 2) - (∑ i : Fin n, v i) ^ 2 +
        ∑ p : Fin n × Fin n, (v p.1 * v p.2) * E p := by
      have hsq : ∑ j : Fin n, (∑ i : Fin n, sreal M i j * v i) ^ 2 =
          ∑ i₁ : Fin n, ∑ i₂ : Fin n, v i₁ * v i₂ * ∑ j : Fin n, sreal M i₁ j * sreal M i₂ j := by
        calc ∑ j : Fin n, (∑ i : Fin n, sreal M i j * v i) ^ 2
            = ∑ j : Fin n, ∑ i₁ : Fin n, ∑ i₂ : Fin n, v i₁ * v i₂ * (sreal M i₁ j * sreal M i₂ j) := by
              apply Finset.sum_congr rfl; intro j _
              rw [sq, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro i₁ _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro i₂ _; ring
          _ = ∑ i₁ : Fin n, ∑ j : Fin n, ∑ i₂ : Fin n, v i₁ * v i₂ * (sreal M i₁ j * sreal M i₂ j) := Finset.sum_comm
          _ = ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ j : Fin n, v i₁ * v i₂ * (sreal M i₁ j * sreal M i₂ j) := by
              apply Finset.sum_congr rfl; intro i₁ _; exact Finset.sum_comm
          _ = ∑ i₁ : Fin n, ∑ i₂ : Fin n, v i₁ * v i₂ * ∑ j : Fin n, sreal M i₁ j * sreal M i₂ j := by
              apply Finset.sum_congr rfl; intro i₁ _; apply Finset.sum_congr rfl; intro i₂ _
              rw [← Finset.mul_sum]
      have hE_eq : ∑ p : Fin n × Fin n, (v p.1 * v p.2) * E p =
          ∑ i₁ : Fin n, ∑ i₂ : Fin n, v i₁ * v i₂ *
            ((∑ j : Fin n, sreal M i₁ j * sreal M i₂ j) - (if i₁ = i₂ then (n : ℝ) - 1 else -1)) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro i₁ _
        apply Finset.sum_congr rfl; intro i₂ _
        by_cases h12 : i₁ = i₂
        · subst h12; simp [E, hdiag i₁]
        · simp [E, h12, sreal]
      have hbase : ∑ i₁ : Fin n, ∑ i₂ : Fin n, v i₁ * v i₂ * (if i₁ = i₂ then (n : ℝ) - 1 else -1) =
          (n : ℝ) * (∑ i : Fin n, v i ^ 2) - (∑ i : Fin n, v i) ^ 2 := by
        have hif : ∀ i₁ i₂ : Fin n, v i₁ * v i₂ * (if i₁ = i₂ then (n : ℝ) - 1 else -1) =
            (if i₁ = i₂ then (n : ℝ) * v i₁ ^ 2 else 0) - v i₁ * v i₂ := fun i₁ i₂ => by
          by_cases h12 : i₁ = i₂ <;> simp [h12, sq] <;> ring
        simp_rw [hif, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        have hv2 : ∑ i₁ : Fin n, ∑ i₂ : Fin n, v i₁ * v i₂ = (∑ i : Fin n, v i) ^ 2 := by
          rw [sq, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i₁ _; rw [Finset.mul_sum]
        rw [hv2, ← Finset.mul_sum]
      rw [hsq, hE_eq, ← hbase]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    have hE_frob : ∑ p : Fin n × Fin n, E p ^ 2 ≤ ((z : ℝ) ^ 2 - (n : ℝ)) ^ 2 := by
      have hE_int : ∑ p : Fin n × Fin n, E p ^ 2 =
          ((∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁),
            ((∑ j : Fin n, smat M i₁ j * smat M i₂ j) + 1) ^ 2 : Int) : ℝ) := by
        rw [Fintype.sum_prod_type]
        push_cast
        apply Finset.sum_congr rfl; intro i₁ _
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (fun i₂ => i₂ ≠ i₁)]
        have hzero : ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => ¬ i₂ ≠ i₁), E (i₁, i₂) ^ 2 = 0 := by
          apply Finset.sum_eq_zero; intro i₂ hi₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi₂
          simp [E, hi₂]
        rw [hzero, add_zero]
        apply Finset.sum_congr rfl; intro i₂ hi₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₂
        simp [E, hi₂.symm]
      rw [hE_int]
      have h1 : ((∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin n => i₂ ≠ i₁),
          ((∑ j : Fin n, smat M i₁ j * smat M i₂ j) + 1) ^ 2 : Int) : ℝ) ≤ 32 * (e : ℝ) := by
        exact_mod_cast hfrob
      have h2 : (32 : ℝ) * (e : ℝ) ≤ ((z : ℝ) ^ 2 - (n : ℝ)) ^ 2 := by
        have he' : ((32 * e : Nat) : ℝ) ≤ (((z ^ 2 - n) ^ 2 : Nat) : ℝ) := by exact_mod_cast he
        rw [Nat.cast_pow, Nat.cast_sub hz] at he'
        push_cast at he' ⊢
        exact he'
      exact h1.trans h2
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
      (fun p => v p.1 * v p.2) E
    have hvv : ∑ p : Fin n × Fin n, (v p.1 * v p.2) ^ 2 = (∑ i : Fin n, v i ^ 2) ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hvv] at hCS
    have hCS2 : (∑ p : Fin n × Fin n, (v p.1 * v p.2) * E p) ^ 2 ≤
        ((∑ i : Fin n, v i ^ 2) * ((z : ℝ) ^ 2 - (n : ℝ))) ^ 2 := by
      calc (∑ p : Fin n × Fin n, (v p.1 * v p.2) * E p) ^ 2
          ≤ (∑ i : Fin n, v i ^ 2) ^ 2 * ∑ p : Fin n × Fin n, E p ^ 2 := hCS
        _ ≤ (∑ i : Fin n, v i ^ 2) ^ 2 * ((z : ℝ) ^ 2 - (n : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hE_frob (sq_nonneg _)
        _ = ((∑ i : Fin n, v i ^ 2) * ((z : ℝ) ^ 2 - (n : ℝ))) ^ 2 := by ring
    have hzn : (0 : ℝ) ≤ (z : ℝ) ^ 2 - (n : ℝ) := by
      have : (n : ℝ) ≤ (z : ℝ) ^ 2 := by exact_mod_cast hz
      linarith
    have hnonneg : 0 ≤ (∑ i : Fin n, v i ^ 2) * ((z : ℝ) ^ 2 - (n : ℝ)) :=
      mul_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) hzn
    have hE_le : ∑ p : Fin n × Fin n, (v p.1 * v p.2) * E p ≤
        (∑ i : Fin n, v i ^ 2) * ((z : ℝ) ^ 2 - (n : ℝ)) := by
      by_contra hlt
      push_neg at hlt
      have hsq_lt : ((∑ i : Fin n, v i ^ 2) * ((z : ℝ) ^ 2 - (n : ℝ))) ^ 2 <
          (∑ p : Fin n × Fin n, (v p.1 * v p.2) * E p) ^ 2 := by
        nlinarith
      linarith
    have hsq_sum_nn : 0 ≤ (∑ i : Fin n, v i) ^ 2 := sq_nonneg _
    rw [hexpand]
    linarith
  refine ⟨hcol_bound, ?_⟩
  intro u
  set w : Fin n → ℝ := fun i => ∑ j : Fin n, sreal M i j * u j
  have hw_nn : 0 ≤ ∑ i : Fin n, w i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  by_cases hw0 : ∑ i : Fin n, w i ^ 2 = 0
  · rw [hw0]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  · have hw_pos : 0 < ∑ i : Fin n, w i ^ 2 := lt_of_le_of_ne hw_nn (Ne.symm hw0)
    have hswap : ∑ i : Fin n, w i ^ 2 = ∑ j : Fin n, u j * (∑ i : Fin n, sreal M i j * w i) := by
      calc ∑ i : Fin n, w i ^ 2
          = ∑ i : Fin n, w i * (∑ j : Fin n, sreal M i j * u j) := by
            apply Finset.sum_congr rfl; intro i _; simp [w, sq]
        _ = ∑ i : Fin n, ∑ j : Fin n, w i * (sreal M i j * u j) := by
            apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
        _ = ∑ j : Fin n, ∑ i : Fin n, w i * (sreal M i j * u j) := Finset.sum_comm
        _ = ∑ j : Fin n, u j * (∑ i : Fin n, sreal M i j * w i) := by
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _; ring
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      u (fun j => ∑ i : Fin n, sreal M i j * w i)
    rw [← hswap] at hCS
    have hcol := hcol_bound w
    have hle : (∑ i : Fin n, w i ^ 2) ^ 2 ≤ (∑ j : Fin n, u j ^ 2) * ((z : ℝ) ^ 2 * ∑ i : Fin n, w i ^ 2) :=
      hCS.trans (mul_le_mul_of_nonneg_left hcol (Finset.sum_nonneg fun j _ => sq_nonneg _))
    have hle' : (∑ i : Fin n, w i ^ 2) * (∑ i : Fin n, w i ^ 2) ≤
        ((z : ℝ) ^ 2 * ∑ j : Fin n, u j ^ 2) * (∑ i : Fin n, w i ^ 2) := by
      linarith [hle]
    exact le_of_mul_le_mul_right hle' hw_pos

lemma exists_defining_Q {n d : Nat} (hn_eq : n = 2 * d + 1)
    (c : Bool) (M : Bool → Fin n → Finset (Fin n))
    (hcard : ∀ b i, i ∈ M b i ∧ (M b i).card = d + 1)
    (hfits_sat : ∀ i z : Fin n, i ≠ z → (z ∈ M false i ↔ i ∉ M true z))
    (hc_eq : c = true → M false = M true) :
    ∃ Q : Bool → Fin n → Finset (Fin n),
      (∀ b i, Q b i ⊆ M b i) ∧
      (∀ B : Bool → Fin n → Finset (Fin n),
        ((∀ b i, i ∈ B b i ∧ (B b i).card ≤ d + 1) ∧
         (∀ i z : Fin n, i ≠ z → (z ∈ B false i ↔ i ∉ B true z)) ∧
         (c = true → B false = B true)) →
        (∀ b i, Q b i ⊆ B b i) → B = M) ∧
      2 * Finset.univ.sum (fun i : Fin n =>
        if c then ((Q false i ∪ Q true i).erase i).card
        else ((Q false i).erase i).card + ((Q true i).erase i).card) ≤
      (if c then n else 2 * n) * d := by
  let Q1 : Bool → Fin n → Finset (Fin n) := fun b i =>
    insert i ((if c then M false i else M b i).filter (fun j => i.val < j.val))
  let Q2 : Bool → Fin n → Finset (Fin n) := fun b i =>
    insert i ((if c then M false i else M b i).filter (fun j => j.val < i.val))
  have hQ_pins : ∀ (Q : Bool → Fin n → Finset (Fin n)),
      (Q = Q1 ∨ Q = Q2) → ∀ b i, Q b i ⊆ M b i := by
    intro Q hQ b i x hx
    rcases hQ with rfl | rfl <;>
    · simp only [Q1, Q2, Finset.mem_insert, Finset.mem_filter] at hx
      rcases hx with hxi | ⟨hxM, _⟩
      · rw [hxi]; exact (hcard b i).1
      · by_cases hc : c = true
        · rw [if_pos hc] at hxM; cases b
          · exact hxM
          · rw [← hc_eq hc]; exact hxM
        · have hcf : c = false := Bool.eq_false_iff.mpr hc
          rw [hcf] at hxM; exact hxM
  have hQ_def_aux : ∀ (cmp : Nat → Nat → Prop) [DecidableRel cmp]
      (Q : Bool → Fin n → Finset (Fin n))
      (hQ_def : ∀ b i, Q b i = insert i ((if c then M false i else M b i).filter (fun j => cmp i.val j.val)))
      (horder : ∀ i j : Fin n, i ≠ j → cmp i.val j.val ∨ cmp j.val i.val)
      (hwf : ∃ f : Fin n → Nat, ∀ i j : Fin n, cmp j.val i.val → f j < f i),
      ∀ B : Bool → Fin n → Finset (Fin n),
        ((∀ b i, i ∈ B b i ∧ (B b i).card ≤ d + 1) ∧
         (∀ i z : Fin n, i ≠ z → (z ∈ B false i ↔ i ∉ B true z)) ∧
         (c = true → B false = B true)) →
        (∀ b i, Q b i ⊆ B b i) → B = M := by
    intro cmp _ Q hQ_def horder hwf B ⟨hBc, hBsat, _⟩ hpins
    rcases hwf with ⟨f, hf⟩
    have hrow_eq : ∀ k : Nat, ∀ i : Fin n, f i < k → B false i = M false i ∧ B true i = M true i := by
      intro k
      induction k with
      | zero => intro i hi; omega
      | succ k ih =>
        intro i hi
        by_cases hik : f i < k
        · exact ih i hik
        · have hsubF : M false i ⊆ B false i := by
            intro j hj
            by_cases hji : j = i
            · rw [hji]; exact (hBc false i).1
            · by_cases hcmp : cmp i.val j.val
              · apply hpins false i
                rw [hQ_def false i]
                simp only [Finset.mem_insert, Finset.mem_filter]
                right; refine ⟨?_, hcmp⟩
                by_cases hc : c = true <;> simp [hc, hj]
              · have hji_cmp : cmp j.val i.val := (horder i j (Ne.symm hji)).resolve_left hcmp
                have hij := ih j (by have := hf i j hji_cmp; omega)
                have hi_not_MT : i ∉ M true j := (hfits_sat i j (Ne.symm hji)).mp hj
                rw [← hij.2] at hi_not_MT
                exact (hBsat i j (Ne.symm hji)).mpr hi_not_MT
          have hsubT : M true i ⊆ B true i := by
            intro j hj
            by_cases hji : j = i
            · rw [hji]; exact (hBc true i).1
            · by_cases hcmp : cmp i.val j.val
              · apply hpins true i
                rw [hQ_def true i]
                simp only [Finset.mem_insert, Finset.mem_filter]
                right; refine ⟨?_, hcmp⟩
                by_cases hc : c = true
                · simp [hc]; rw [hc_eq hc]; exact hj
                · have hcf : c = false := Bool.eq_false_iff.mpr hc
                  simp [hcf, hj]
              · have hji_cmp : cmp j.val i.val := (horder i j (Ne.symm hji)).resolve_left hcmp
                have hij := ih j (by have := hf i j hji_cmp; omega)
                by_contra hjB
                have hi_mem_BF : i ∈ B false j := (hBsat j i hji).mpr hjB
                rw [hij.1] at hi_mem_BF
                exact ((hfits_sat j i hji).mp hi_mem_BF) hj
          constructor
          · exact (Finset.eq_of_subset_of_card_le hsubF
              (by rw [(hcard false i).2]; exact (hBc false i).2)).symm
          · exact (Finset.eq_of_subset_of_card_le hsubT
              (by rw [(hcard true i).2]; exact (hBc true i).2)).symm
    funext b i
    have hi := hrow_eq (f i + 1) i (Nat.lt_succ_self _)
    cases b <;> [exact hi.1; exact hi.2]
  have hQ1_def := hQ_def_aux (· < ·) Q1 (fun _ _ => rfl)
    (fun i j hij => by
      have := Fin.val_ne_of_ne hij
      omega)
    ⟨fun i => i.val, fun _ _ h => h⟩
  have hQ2_def := hQ_def_aux (fun a b => b < a) Q2 (fun _ _ => rfl)
    (fun i j hij => by
      have := Fin.val_ne_of_ne hij
      omega)
    ⟨fun i => n - 1 - i.val, fun i j h => by
      dsimp only at h ⊢
      have hi := i.isLt
      have hj := j.isLt
      omega⟩
  have hQ1_erase : ∀ b i, (Q1 b i).erase i = (if c then M false i else M b i).filter (fun j => i.val < j.val) := by
    intro b i; ext j
    simp only [Q1, Finset.mem_erase, Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro ⟨hne, rfl | ⟨hm, hlt⟩⟩
      · exact False.elim (hne rfl)
      · exact ⟨hm, hlt⟩
    · rintro ⟨hm, hlt⟩
      exact ⟨Fin.ne_of_val_ne (Nat.ne_of_gt hlt), Or.inr ⟨hm, hlt⟩⟩
  have hQ2_erase : ∀ b i, (Q2 b i).erase i = (if c then M false i else M b i).filter (fun j => j.val < i.val) := by
    intro b i; ext j
    simp only [Q2, Finset.mem_erase, Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro ⟨hne, rfl | ⟨hm, hlt⟩⟩
      · exact False.elim (hne rfl)
      · exact ⟨hm, hlt⟩
    · rintro ⟨hm, hlt⟩
      exact ⟨Fin.ne_of_val_ne (Nat.ne_of_lt hlt), Or.inr ⟨hm, hlt⟩⟩
  have hQ_part : ∀ b i,
      ((Q1 b i).erase i).card + ((Q2 b i).erase i).card = d := by
    intro b i
    rw [hQ1_erase b i, hQ2_erase b i]
    let S := if c then M false i else M b i
    have hS : S = M b i := by
      by_cases hc : c = true
      · simp [S, hc]; cases b <;> [rfl; rw [hc_eq hc]]
      · have hcf : c = false := Bool.eq_false_iff.mpr hc
        simp [S, hcf]
    change (S.filter (fun j => i.val < j.val)).card + (S.filter (fun j => j.val < i.val)).card = d
    have hdisj : Disjoint (S.filter (fun j => i.val < j.val)) (S.filter (fun j => j.val < i.val)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
    have hunion : S.filter (fun j => i.val < j.val) ∪ S.filter (fun j => j.val < i.val) = S.erase i := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨hm, h1⟩ | ⟨hm, h2⟩)
        · exact ⟨Fin.ne_of_val_ne (Nat.ne_of_gt h1), hm⟩
        · exact ⟨Fin.ne_of_val_ne (Nat.ne_of_lt h2), hm⟩
      · rintro ⟨hne, hm⟩
        have hv := Fin.val_ne_of_ne hne
        rcases Nat.lt_or_gt_of_ne hv with hlt | hgt
        · right; exact ⟨hm, hlt⟩
        · left; exact ⟨hm, hgt⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hS, Finset.card_erase_of_mem (hcard b i).1, (hcard b i).2]
    omega
  have hcost_sum :
      Finset.univ.sum (fun i : Fin n =>
        if c then ((Q1 false i ∪ Q1 true i).erase i).card
        else ((Q1 false i).erase i).card + ((Q1 true i).erase i).card) +
      Finset.univ.sum (fun i : Fin n =>
        if c then ((Q2 false i ∪ Q2 true i).erase i).card
        else ((Q2 false i).erase i).card + ((Q2 true i).erase i).card) =
      (if c then n else 2 * n) * d := by
    rw [← Finset.sum_add_distrib]
    by_cases hc : c = true
    · simp only [hc, ite_true]
      have hterm : ∀ i : Fin n,
          ((Q1 false i ∪ Q1 true i).erase i).card + ((Q2 false i ∪ Q2 true i).erase i).card = d := by
        intro i
        have h1 : Q1 false i = Q1 true i := by simp only [Q1, hc, ite_true]
        have h2 : Q2 false i = Q2 true i := by simp only [Q2, hc, ite_true]
        rw [← h1, Finset.union_idempotent, ← h2, Finset.union_idempotent]
        exact hQ_part false i
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    · have hcf : c = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ite_false]
      have hterm : ∀ i : Fin n,
          (((Q1 false i).erase i).card + ((Q1 true i).erase i).card) +
          (((Q2 false i).erase i).card + ((Q2 true i).erase i).card) = 2 * d := by
        intro i
        have hf := hQ_part false i
        have ht := hQ_part true i
        omega
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, smul_eq_mul]
      ring
  by_cases h1 :
      2 * Finset.univ.sum (fun i : Fin n =>
        if c then ((Q1 false i ∪ Q1 true i).erase i).card
        else ((Q1 false i).erase i).card + ((Q1 true i).erase i).card) ≤
      (if c then n else 2 * n) * d
  · exact ⟨Q1, hQ_pins Q1 (Or.inl rfl), hQ1_def, h1⟩
  · refine ⟨Q2, hQ_pins Q2 (Or.inr rfl), hQ2_def, ?_⟩
    omega

lemma cycle_of_all_succ {α : Type*} [DecidableEq α]
    (E : α → α → Prop) (S : Finset α) (hs_ne : S.Nonempty)
    (hsucc : ∀ u ∈ S, ∃ v ∈ S, E u v) :
    ∃ L : List α, L.Nodup ∧ 1 ≤ L.length ∧ (∀ u ∈ L, u ∈ S) ∧
      ∀ k : Fin L.length, E (L[k]) (L[(k.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
  classical
  let f : α → α := fun u =>
    if hu : u ∈ S then (hsucc u hu).choose else u
  have hf_mem : ∀ u ∈ S, f u ∈ S := fun u hu => by
    simp only [f, dif_pos hu]
    exact (hsucc u hu).choose_spec.1
  have hf_edge : ∀ u ∈ S, E u (f u) := fun u hu => by
    simp only [f, dif_pos hu]
    exact (hsucc u hu).choose_spec.2
  let x0 : α := hs_ne.choose
  have hx0 : x0 ∈ S := hs_ne.choose_spec
  let seq : Nat → α := fun k => (f^[k]) x0
  have hseq_mem : ∀ k, seq k ∈ S := by
    intro k
    induction k with
    | zero => exact hx0
    | succ k ih =>
      simp only [seq, Function.iterate_succ_apply']
      exact hf_mem (seq k) ih
  have hseq_edge : ∀ k, E (seq k) (seq (k + 1)) := by
    intro k
    have : seq (k + 1) = f (seq k) := Function.iterate_succ_apply' f k x0
    rw [this]
    exact hf_edge (seq k) (hseq_mem k)
  have hpig : ∃ a b : Fin (S.card + 1), a ≠ b ∧ seq a.val = seq b.val := by
    have hp := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (show S.card < (Finset.univ : Finset (Fin (S.card + 1))).card by simp)
      (fun (k : Fin (S.card + 1)) _ => hseq_mem k.val)
    rcases hp with ⟨a, _, b, _, hab, heq⟩
    exact ⟨a, b, hab, heq⟩
  have hrep : ∃ m : Nat, 1 ≤ m ∧ ∃ a : Nat, seq a = seq (a + m) := by
    rcases hpig with ⟨a, b, hab, heq⟩
    have hne : a.val ≠ b.val := Fin.val_ne_of_ne hab
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨b.val - a.val, by omega, a.val, ?_⟩
      have : a.val + (b.val - a.val) = b.val := by omega
      rw [this]; exact heq
    · refine ⟨a.val - b.val, by omega, b.val, ?_⟩
      have : b.val + (a.val - b.val) = a.val := by omega
      rw [this]; exact heq.symm
  let m := Nat.find hrep
  have hm_spec := Nat.find_spec hrep
  have hm_pos : 1 ≤ m := hm_spec.1
  rcases hm_spec.2 with ⟨a, ha⟩
  let L : List α := List.ofFn (fun i : Fin m => seq (a + i.val))
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.val < m := by simpa [L] using i.isLt
    have hj : j.val < m := by simpa [L] using j.isLt
    have hseq_eq : seq (a + i.val) = seq (a + j.val) := by
      simpa [L] using hij
    by_contra hne
    have hne_val : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
    · have hmin : j.val - i.val < m := by omega
      have hcontr := Nat.find_min hrep hmin
      exact hcontr ⟨by omega, a + i.val, by
        have : a + i.val + (j.val - i.val) = a + j.val := by omega
        rw [this]; exact hseq_eq⟩
    · have hmin : i.val - j.val < m := by omega
      have hcontr := Nat.find_min hrep hmin
      exact hcontr ⟨by omega, a + j.val, by
        have : a + j.val + (i.val - j.val) = a + i.val := by omega
        rw [this]; exact hseq_eq.symm⟩
  · simp [L, hm_pos]
  · intro u hu
    rw [List.mem_ofFn] at hu
    rcases hu with ⟨i, rfl⟩
    exact hseq_mem _
  · intro k
    have hk_lt : k.val < m := by simpa [L] using k.isLt
    have hk1_lt : (k.val + 1) % m < m := Nat.mod_lt _ (by omega)
    have hlen : L.length = m := by simp [L]
    have hL1 : L[k] = seq (a + k.val) := by
      simp [L]
    have hL2 : (L[(k.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) = seq (a + k.val + 1) := by
      simp only [L, List.getElem_ofFn, List.length_ofFn]
      by_cases hlast : k.val + 1 < m
      · rw [Nat.mod_eq_of_lt hlast, Nat.add_assoc]
      · have heqm : k.val + 1 = m := by omega
        rw [heqm, Nat.mod_self, Nat.add_zero, Nat.add_assoc, heqm]
        exact ha
    rw [hL1, hL2]
    exact hseq_edge (a + k.val)

lemma dag_top_order_aux {α : Type*} [DecidableEq α] (E : α → α → Prop)
    (hacyc : ∀ L : List α, L.Nodup → 1 ≤ L.length →
      (∀ k : Fin L.length, E L[k] (L[(k.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) → False) :
    ∀ (m : Nat) (S : Finset α), S.card = m →
      ∃ π : {x // x ∈ S} ≃ Fin m,
        ∀ u v : {x // x ∈ S}, E u.1 v.1 → (π u).val < (π v).val := by
  intro m
  induction m with
  | zero =>
    intro S hS
    have hEmpty : IsEmpty {x // x ∈ S} := by
      refine ⟨fun x => ?_⟩
      rw [Finset.card_eq_zero.mp hS] at x
      exact Finset.notMem_empty x.1 x.2
    exact ⟨Equiv.equivOfIsEmpty _ _, fun u => (hEmpty.false u).elim⟩
  | succ m ih =>
    intro S hS
    have hs_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hsink : ∃ s ∈ S, ∀ v ∈ S, ¬ E s v := by
      by_contra hno
      have hsucc : ∀ u ∈ S, ∃ v ∈ S, E u v := by
        intro u hu
        by_contra hnone
        exact hno ⟨u, hu, fun v hv he => hnone ⟨v, hv, he⟩⟩
      rcases cycle_of_all_succ E S hs_ne hsucc with ⟨L, hnd, hlen, _, hedge⟩
      exact hacyc L hnd hlen hedge
    rcases hsink with ⟨s, hs, hs_out⟩
    let S' := S.erase s
    have hS' : S'.card = m := by
      rw [Finset.card_erase_of_mem hs, hS]; omega
    rcases ih S' hS' with ⟨π', hπ'⟩
    classical
    refine ⟨{
      toFun := fun x =>
        if h : x.1 = s then ⟨m, Nat.lt_succ_self m⟩
        else (π' ⟨x.1, Finset.mem_erase.mpr ⟨h, x.2⟩⟩).castSucc
      invFun := fun k =>
        if h : k.val < m then
          let y := π'.symm ⟨k.val, h⟩
          ⟨y.1, Finset.mem_of_mem_erase y.2⟩
        else ⟨s, hs⟩
      left_inv := fun x => by
        by_cases hx : x.1 = s
        · have hnot : ¬ (m < m) := Nat.lt_irrefl m
          simp only [dif_pos hx]
          change (if h : m < m then _ else ⟨s, hs⟩) = x
          rw [dif_neg hnot]
          exact Subtype.ext hx.symm
        · simp only [dif_neg hx]
          have hlt : ((π' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).castSucc).val < m :=
            Fin.isLt (π' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩)
          change (if h : _ < m then _ else ⟨s, hs⟩) = x
          rw [dif_pos hlt]
          have hsymm : π'.symm ⟨((π' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).castSucc).val, hlt⟩ =
              ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩ := by
            rw [show (⟨((π' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).castSucc).val, hlt⟩ : Fin m) =
              π' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩ from Fin.ext rfl]
            exact Equiv.symm_apply_apply _ _
          have hval : (π'.symm ⟨((π' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).castSucc).val, hlt⟩).1 = x.1 :=
            congrArg (fun z : {y // y ∈ S'} => z.1) hsymm
          exact Subtype.ext hval
      right_inv := fun k => by
        dsimp only
        by_cases hk : k.val < m
        · rw [dif_pos hk]
          let y := π'.symm ⟨k.val, hk⟩
          have hy_ne : y.1 ≠ s := (Finset.mem_erase.mp y.2).1
          change (if h : y.1 = s then ⟨m, Nat.lt_succ_self m⟩
            else (π' ⟨y.1, Finset.mem_erase.mpr ⟨h, Finset.mem_of_mem_erase y.2⟩⟩).castSucc) = k
          rw [dif_neg hy_ne]
          have hy_sub : (⟨y.1, Finset.mem_erase.mpr ⟨hy_ne, Finset.mem_of_mem_erase y.2⟩⟩ : {x // x ∈ S'}) = y :=
            Subtype.ext rfl
          rw [hy_sub, Equiv.apply_symm_apply]
          exact Fin.ext rfl
        · have hkm : k.val = m := by omega
          rw [dif_neg hk]
          change (if h : s = s then ⟨m, Nat.lt_succ_self m⟩ else _) = k
          rw [dif_pos rfl]
          exact Fin.ext hkm.symm
    }, ?_⟩
    intro u v huv
    by_cases hus : u.1 = s
    · exfalso; rw [hus] at huv; exact hs_out v.1 v.2 huv
    · simp only [Equiv.coe_fn_mk]
      rw [dif_neg hus, Fin.val_castSucc]
      by_cases hvs : v.1 = s
      · rw [dif_pos hvs]
        exact (π' ⟨u.1, Finset.mem_erase.mpr ⟨hus, u.2⟩⟩).isLt
      · rw [dif_neg hvs, Fin.val_castSucc]
        exact hπ' ⟨u.1, Finset.mem_erase.mpr ⟨hus, u.2⟩⟩
          ⟨v.1, Finset.mem_erase.mpr ⟨hvs, v.2⟩⟩ huv

lemma dag_top_order {α : Type*} [Fintype α] [DecidableEq α] {N : Nat}
    (hcard : Fintype.card α = N) (E : α → α → Prop)
    (hacyc : ∀ L : List α, L.Nodup → 1 ≤ L.length →
      (∀ k : Fin L.length, E L[k] (L[(k.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) → False) :
    ∃ π : α ≃ Fin N, ∀ u v : α, E u v → (π u).val < (π v).val := by
  have hS : (Finset.univ : Finset α).card = N := by simpa using hcard
  rcases dag_top_order_aux E hacyc N Finset.univ hS with ⟨π0, hπ0⟩
  let e : α ≃ {x : α // x ∈ (Finset.univ : Finset α)} := {
    toFun := fun x => ⟨x, Finset.mem_univ x⟩
    invFun := fun x => x.1
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  refine ⟨e.trans π0, fun u v huv => hπ0 ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩ huv⟩

noncomputable def cycNext {α : Type*} [DecidableEq α] (L : List α) (u : α) : α :=
  if hu : ∃ k : Fin L.length, L[k] = u then
    L[(hu.choose.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hu.choose.isLt))
  else u

noncomputable def cycPrev {α : Type*} [DecidableEq α] (L : List α) (u : α) : α :=
  if hu : ∃ k : Fin L.length, L[k] = u then
    L[(hu.choose.val + L.length - 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hu.choose.isLt))
  else u

lemma cycNext_at {α : Type*} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (k : Fin L.length) :
    cycNext L L[k] = L[(k.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) := by
  have hex : ∃ j : Fin L.length, L[j] = L[k] := ⟨k, rfl⟩
  dsimp only [cycNext]
  rw [dif_pos hex]
  have hch : hex.choose = k :=
    Fin.ext (congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd hex.choose_spec))
  simp_rw [hch]

lemma cycPrev_at {α : Type*} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (k : Fin L.length) :
    cycPrev L L[k] = L[(k.val + L.length - 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) := by
  have hex : ∃ j : Fin L.length, L[j] = L[k] := ⟨k, rfl⟩
  dsimp only [cycPrev]
  rw [dif_pos hex]
  have hch : hex.choose = k :=
    Fin.ext (congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd hex.choose_spec))
  simp_rw [hch]

noncomputable def flipTrue {n : Nat} (M : Bool → Fin n → Finset (Fin n)) (L : List (Fin n)) :
    Bool → Fin n → Finset (Fin n) := fun _ u =>
  if u ∈ L then insert (cycPrev L u) ((M false u).erase (cycNext L u)) else M false u

noncomputable def flipFalse {n : Nat} (M : Bool → Fin n → Finset (Fin n)) (L : List (Bool × Fin n)) :
    Bool → Fin n → Finset (Fin n) := fun b i =>
  if (b, i) ∈ L then insert (cycPrev L (b, i)).2 ((M b i).erase (cycNext L (b, i)).2) else M b i

lemma flipTrue_card {n d : Nat} (M : Bool → Fin n → Finset (Fin n))
    (L : List (Fin n)) (hnd : L.Nodup)
    (hcard : ∀ b i, i ∈ M b i ∧ (M b i).card = d + 1)
    (hedge : ∀ k : Fin L.length, L[k] ≠ (L[(k.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ∧
      (L[(k.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ∈ M false L[k]) :
    ∀ b i, i ∈ flipTrue M L b i ∧ (flipTrue M L b i).card ≤ d + 1 := by
  intro b i
  by_cases hi : i ∈ L
  · obtain ⟨k, hki⟩ : ∃ k : Fin L.length, L[k] = i := by
      rw [List.mem_iff_getElem] at hi
      rcases hi with ⟨idx, hidx, rfl⟩
      exact ⟨⟨idx, hidx⟩, rfl⟩
    subst hki
    have hmemL : L[k] ∈ L := List.getElem_mem k.isLt
    have hnk := cycNext_at L hnd k
    have hk_edge := hedge k
    have hne_next : cycNext L L[k] ≠ L[k] := by rw [hnk]; exact hk_edge.1.symm
    have hnext_mem : cycNext L L[k] ∈ M false L[k] := by rw [hnk]; exact hk_edge.2
    dsimp only [flipTrue]; rw [if_pos hmemL]
    constructor
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_next.symm, (hcard false L[k]).1⟩)
    · calc (insert (cycPrev L L[k]) ((M false L[k]).erase (cycNext L L[k]))).card
          ≤ ((M false L[k]).erase (cycNext L L[k])).card + 1 := Finset.card_insert_le _ _
        _ = (M false L[k]).card - 1 + 1 := by rw [Finset.card_erase_of_mem hnext_mem]
        _ = d + 1 := by rw [(hcard false L[k]).2]; omega
  · dsimp only [flipTrue]; rw [if_neg hi]
    refine ⟨(hcard false i).1, by rw [(hcard false i).2]⟩

lemma flipTrue_fits {n d : Nat} (M : Bool → Fin n → Finset (Fin n))
    (L : List (Fin n)) (hnd : L.Nodup)
    (hfits_sat : ∀ i z : Fin n, i ≠ z → (z ∈ M false i ↔ i ∉ M true z))
    (hc_eq : M false = M true)
    (hB_card : ∀ b i, i ∈ flipTrue M L b i ∧ (flipTrue M L b i).card ≤ d + 1) :
    ∀ i z : Fin n, i ≠ z → ∃ j ∈ flipTrue M L false i, j ∈ flipTrue M L true z ∧ (j = i ↔ j ≠ z) := by
  intro i z hiz
  have hsat : z ∈ M false i ∨ i ∈ M true z := by
    have := hfits_sat i z hiz; tauto
  let succIdx : Fin L.length → Fin L.length := fun k =>
    ⟨(k.val + 1) % L.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
  let prevIdx : Fin L.length → Fin L.length := fun k =>
    ⟨(k.val + L.length - 1) % L.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
  have hprev_succ : ∀ k : Fin L.length, prevIdx (succIdx k) = k := by
    intro k; apply Fin.ext; dsimp [prevIdx, succIdx]
    have hklt : k.val < L.length := k.isLt
    have : (k.val + 1) % L.length + L.length - 1 =
        (k.val + 1) % L.length + (L.length - 1) := by omega
    rw [this, Nat.mod_add_mod, show k.val + 1 + (L.length - 1) = k.val + L.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hklt]
  by_cases he1 : ∃ k : Fin L.length, L[k] = i ∧ L[succIdx k] = z
  · rcases he1 with ⟨k, hki, hkz⟩
    let k1 : Fin L.length := succIdx k
    have hprev_k1 : cycPrev L L[k1] = L[k] := by
      rw [cycPrev_at L hnd k1]
      change L[prevIdx k1] = L[k]; dsimp [k1]; rw [hprev_succ k]
    have hmL : L[k1] ∈ L := List.getElem_mem k1.isLt
    have hiz_mem : L[k] ∈ flipTrue M L true z := by
      rw [← hkz]; change L[k] ∈ flipTrue M L true L[k1]
      dsimp only [flipTrue]; rw [if_pos hmL, hprev_k1]
      exact Finset.mem_insert_self _ _
    have hi_eq : i = L[k] := hki.symm
    rw [hi_eq]
    exact ⟨L[k], (hB_card false L[k]).1, hiz_mem, by rw [← hi_eq]; simp [hiz]⟩
  · by_cases he2 : ∃ k : Fin L.length, L[k] = z ∧ L[succIdx k] = i
    · rcases he2 with ⟨k, hkz, hki⟩
      let k1 : Fin L.length := succIdx k
      have hprev_k1 : cycPrev L L[k1] = L[k] := by
        rw [cycPrev_at L hnd k1]
        change L[prevIdx k1] = L[k]; dsimp [k1]; rw [hprev_succ k]
      have hmL : L[k1] ∈ L := List.getElem_mem k1.isLt
      have hzi_mem : L[k] ∈ flipTrue M L false i := by
        rw [← hki]; change L[k] ∈ flipTrue M L false L[k1]
        dsimp only [flipTrue]; rw [if_pos hmL, hprev_k1]
        exact Finset.mem_insert_self _ _
      have hz_eq : z = L[k] := hkz.symm
      rw [hz_eq]
      exact ⟨L[k], hzi_mem, (hB_card true L[k]).1, by rw [← hz_eq]; simp [hiz.symm]⟩
    · rcases hsat with hzM | hiM
      · have hzB : z ∈ flipTrue M L false i := by
          by_cases hiL : i ∈ L
          · dsimp only [flipTrue]; rw [if_pos hiL]
            apply Finset.mem_insert_of_mem
            apply Finset.mem_erase.mpr
            refine ⟨?_, hzM⟩
            intro hzn
            obtain ⟨k, hki⟩ : ∃ k : Fin L.length, L[k] = i := by
              rw [List.mem_iff_getElem] at hiL
              rcases hiL with ⟨idx, hidx, rfl⟩
              exact ⟨⟨idx, hidx⟩, rfl⟩
            rw [← hki, cycNext_at L hnd k] at hzn
            exact he1 ⟨k, hki, hzn.symm⟩
          · dsimp only [flipTrue]; rw [if_neg hiL]; exact hzM
        exact ⟨z, hzB, (hB_card true z).1, by simp [hiz.symm]⟩
      · have hiB : i ∈ flipTrue M L true z := by
          rw [← hc_eq] at hiM
          by_cases hzL : z ∈ L
          · dsimp only [flipTrue]; rw [if_pos hzL]
            apply Finset.mem_insert_of_mem
            apply Finset.mem_erase.mpr
            refine ⟨?_, hiM⟩
            intro hin
            obtain ⟨k, hkz⟩ : ∃ k : Fin L.length, L[k] = z := by
              rw [List.mem_iff_getElem] at hzL
              rcases hzL with ⟨idx, hidx, rfl⟩
              exact ⟨⟨idx, hidx⟩, rfl⟩
            rw [← hkz, cycNext_at L hnd k] at hin
            exact he2 ⟨k, hkz, hin.symm⟩
          · dsimp only [flipTrue]; rw [if_neg hzL]; exact hiM
        exact ⟨i, (hB_card false i).1, hiB, by simp [hiz]⟩

lemma acyclic_true_free {n d h : Nat} (hn_eq : n = 2 * d + 1) (hd_pow : d + 1 ≤ 2 ^ h)
    (M P : Bool → Fin n → Finset (Fin n))
    (hcard : ∀ b i, i ∈ M b i ∧ (M b i).card = d + 1)
    (hfits_sat : ∀ i z : Fin n, i ≠ z → (z ∈ M false i ↔ i ∉ M true z))
    (hc_eq : M false = M true)
    (hpinsM : ∀ b i, P b i ⊆ M b i)
    (hdef : ∀ B : Bool → Fin n → Finset (Fin n),
      ((∀ b i, i ∈ B b i ∧ (B b i).card ≤ d + 1) ∧
       (∀ i z : Fin n, i ≠ z → ∃ j ∈ B false i, j ∈ B true z ∧ (j = i ↔ j ≠ z)) ∧
       (∃ C, (PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C ∧
         (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
         ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
           (C.wires (List.ofFn (fun h : Fin (2 * n) => decide (h = l)))).getD w false =
             decide (∃ j ∈ B b i, l.val = 2 * j.val + (if j = i then 1 else 0))) ∧
         (∃ level : Nat → Nat, (∀ w < 2 * n, level w = 0) ∧
           ∀ j < C.size, level (2 * n + j) ≤ h ∧
             ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j))) ∧
       B false = B true) →
      (∀ b i, P b i ⊆ B b i) → B = M) :
    let E := fun u v : Fin n => u ≠ v ∧ v ∈ M false u ∧ v ∉ P false u ∪ P true u
    ∀ L : List (Fin n), L.Nodup → 1 ≤ L.length →
      (∀ k : Fin L.length, E L[k] (L[(k.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) → False := by
  intro E L hnd hlen hedge
  let succIdx : Fin L.length → Fin L.length := fun k =>
    ⟨(k.val + 1) % L.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
  let prevIdx : Fin L.length → Fin L.length := fun k =>
    ⟨(k.val + L.length - 1) % L.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
  have hsucc_prev : ∀ k : Fin L.length, succIdx (prevIdx k) = k := by
    intro k; apply Fin.ext
    dsimp [succIdx, prevIdx]
    have h1 : k.val + L.length - 1 + 1 = k.val + L.length := by omega
    rw [Nat.mod_add_mod, h1, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
  have hne_prev_next : ∀ k : Fin L.length, L[succIdx k] ≠ L[prevIdx k] := by
    intro k heq
    have hk := hedge k
    have hprev := hedge (prevIdx k)
    change E (L[prevIdx k]) (L[succIdx (prevIdx k)]) at hprev
    rw [hsucc_prev k, ← heq] at hprev
    have hmem1 : L[succIdx k] ∈ M false L[k] := hk.2.1
    have hmem2 : L[k] ∈ M false L[succIdx k] := hprev.2.1
    rw [hc_eq] at hmem2
    exact ((hfits_sat L[k] L[succIdx k] hk.1).mp hmem1) hmem2
  have hB_card := flipTrue_card M L hnd hcard (fun k => ⟨(hedge k).1, (hedge k).2.1⟩)
  have hB_fits := flipTrue_fits M L hnd hfits_sat hc_eq hB_card
  have hB_valid := valid_of_fits_card hd_pow (flipTrue M L) hB_card hB_fits
  have hB_pins : ∀ b i, P b i ⊆ flipTrue M L b i := by
    intro b i x hx
    have hxM : x ∈ M false i := by
      have := hpinsM b i hx
      cases b
      · exact this
      · rw [hc_eq]; exact this
    by_cases hiL : i ∈ L
    · dsimp only [flipTrue]; rw [if_pos hiL]
      apply Finset.mem_insert_of_mem
      apply Finset.mem_erase.mpr
      refine ⟨?_, hxM⟩
      intro hxn
      obtain ⟨k, hki⟩ : ∃ k : Fin L.length, L[k] = i := by
        rw [List.mem_iff_getElem] at hiL
        rcases hiL with ⟨idx, hidx, rfl⟩
        exact ⟨⟨idx, hidx⟩, rfl⟩
      rw [← hki, cycNext_at L hnd k] at hxn
      have hk := hedge k
      rw [hki, ← hxn] at hk
      apply hk.2.2
      cases b <;> simp [Finset.mem_union, hx]
    · dsimp only [flipTrue]; rw [if_neg hiL]; exact hxM
  have hB_eq : flipTrue M L = M := hdef (flipTrue M L) ⟨hB_card, hB_fits, hB_valid.2.2, rfl⟩ hB_pins
  let k0 : Fin L.length := ⟨0, by omega⟩
  have hk0_edge := hedge k0
  have h0_memL : L[k0] ∈ L := List.getElem_mem k0.isLt
  have hnext_not_B : cycNext L L[k0] ∉ flipTrue M L false L[k0] := by
    intro hmem
    dsimp only [flipTrue] at hmem; rw [if_pos h0_memL] at hmem
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · rw [cycNext_at L hnd k0, cycPrev_at L hnd k0] at h1
      exact hne_prev_next k0 h1
    · exact (Finset.mem_erase.mp h2).1 rfl
  rw [hB_eq, cycNext_at L hnd k0] at hnext_not_B
  exact hnext_not_B hk0_edge.2.1

lemma flipFalse_card {n d : Nat} (M : Bool → Fin n → Finset (Fin n))
    (L : List (Bool × Fin n)) (hnd : L.Nodup)
    (hcard : ∀ b i, i ∈ M b i ∧ (M b i).card = d + 1)
    (hedge : ∀ k : Fin L.length,
      L[k].2 ≠ (L[(k.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))).2 ∧
      (L[(k.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))).2 ∈ M L[k].1 L[k].2) :
    ∀ b i, i ∈ flipFalse M L b i ∧ (flipFalse M L b i).card ≤ d + 1 := by
  intro b i
  by_cases hi : (b, i) ∈ L
  · obtain ⟨k, hbi⟩ : ∃ k : Fin L.length, L[k] = (b, i) := by
      rw [List.mem_iff_getElem] at hi
      rcases hi with ⟨idx, hidx, he⟩
      exact ⟨⟨idx, hidx⟩, he⟩
    have hmemL : (b, i) ∈ L := by rw [← hbi]; exact List.getElem_mem k.isLt
    have hk_edge := hedge k
    have hnk := cycNext_at L hnd k
    have hne_next : (cycNext L (b, i)).2 ≠ i := by
      have hsnd : L[k].2 = i := congrArg Prod.snd hbi
      rw [← hbi, hnk, ← hsnd]; exact hk_edge.1.symm
    have hnext_mem : (cycNext L (b, i)).2 ∈ M b i := by
      have hm := hk_edge.2
      have heq1 : L[k].1 = b := congrArg Prod.fst hbi
      have heq2 : L[k].2 = i := congrArg Prod.snd hbi
      rw [← hbi, hnk]; rw [heq1, heq2] at hm; exact hm
    dsimp only [flipFalse]; rw [if_pos hmemL]
    constructor
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_next.symm, (hcard b i).1⟩)
    · calc (insert (cycPrev L (b, i)).2 ((M b i).erase (cycNext L (b, i)).2)).card
          ≤ ((M b i).erase (cycNext L (b, i)).2).card + 1 := Finset.card_insert_le _ _
        _ = (M b i).card - 1 + 1 := by rw [Finset.card_erase_of_mem hnext_mem]
        _ = d + 1 := by rw [(hcard b i).2]; omega
  · dsimp only [flipFalse]; rw [if_neg hi]
    refine ⟨(hcard b i).1, by rw [(hcard b i).2]⟩

lemma flipFalse_fits {n d : Nat} (M : Bool → Fin n → Finset (Fin n))
    (L : List (Bool × Fin n)) (hnd : L.Nodup)
    (hfits_sat : ∀ i z : Fin n, i ≠ z → (z ∈ M false i ↔ i ∉ M true z))
    (hedge : ∀ k : Fin L.length, L[k].1 ≠ (L[(k.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))).1)
    (hB_card : ∀ b i, i ∈ flipFalse M L b i ∧ (flipFalse M L b i).card ≤ d + 1) :
    ∀ i z : Fin n, i ≠ z → ∃ j ∈ flipFalse M L false i, j ∈ flipFalse M L true z ∧ (j = i ↔ j ≠ z) := by
  intro i z hiz
  have hsat : z ∈ M false i ∨ i ∈ M true z := by
    have := hfits_sat i z hiz; tauto
  let succIdx : Fin L.length → Fin L.length := fun k =>
    ⟨(k.val + 1) % L.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
  let prevIdx : Fin L.length → Fin L.length := fun k =>
    ⟨(k.val + L.length - 1) % L.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
  have hprev_succ : ∀ k : Fin L.length, prevIdx (succIdx k) = k := by
    intro k; apply Fin.ext; dsimp [prevIdx, succIdx]
    have hklt : k.val < L.length := k.isLt
    have : (k.val + 1) % L.length + L.length - 1 =
        (k.val + 1) % L.length + (L.length - 1) := by omega
    rw [this, Nat.mod_add_mod, show k.val + 1 + (L.length - 1) = k.val + L.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hklt]
  by_cases he1 : ∃ k : Fin L.length, L[k] = (false, i) ∧ L[succIdx k] = (true, z)
  · rcases he1 with ⟨k, hk0, hkz⟩
    let k1 : Fin L.length := succIdx k
    have hprev_k1 : cycPrev L L[k1] = L[k] := by
      rw [cycPrev_at L hnd k1]
      change L[prevIdx k1] = L[k]; dsimp [k1]; rw [hprev_succ k]
    have hmL : (true, z) ∈ L := by rw [← hkz]; exact List.getElem_mem k1.isLt
    have hiz_mem : i ∈ flipFalse M L true z := by
      dsimp only [flipFalse]; rw [if_pos hmL]
      have hprev_snd : (cycPrev L (true, z)).2 = i := by
        rw [← hkz]; change (cycPrev L L[k1]).2 = i; rw [hprev_k1, hk0]
      rw [hprev_snd]; exact Finset.mem_insert_self _ _
    exact ⟨i, (hB_card false i).1, hiz_mem, by simp [hiz]⟩
  · by_cases he2 : ∃ k : Fin L.length, L[k] = (true, z) ∧ L[succIdx k] = (false, i)
    · rcases he2 with ⟨k, hk0, hki⟩
      let k1 : Fin L.length := succIdx k
      have hprev_k1 : cycPrev L L[k1] = L[k] := by
        rw [cycPrev_at L hnd k1]
        change L[prevIdx k1] = L[k]; dsimp [k1]; rw [hprev_succ k]
      have hmL : (false, i) ∈ L := by rw [← hki]; exact List.getElem_mem k1.isLt
      have hzi_mem : z ∈ flipFalse M L false i := by
        dsimp only [flipFalse]; rw [if_pos hmL]
        have hprev_snd : (cycPrev L (false, i)).2 = z := by
          rw [← hki]; change (cycPrev L L[k1]).2 = z; rw [hprev_k1, hk0]
        rw [hprev_snd]; exact Finset.mem_insert_self _ _
      exact ⟨z, hzi_mem, (hB_card true z).1, by simp [hiz.symm]⟩
    · rcases hsat with hzM | hiM
      · have hzB : z ∈ flipFalse M L false i := by
          by_cases hiL : (false, i) ∈ L
          · dsimp only [flipFalse]; rw [if_pos hiL]
            apply Finset.mem_insert_of_mem
            apply Finset.mem_erase.mpr
            refine ⟨?_, hzM⟩
            intro hzn
            obtain ⟨k, hbi⟩ : ∃ k : Fin L.length, L[k] = (false, i) := by
              rw [List.mem_iff_getElem] at hiL
              rcases hiL with ⟨idx, hidx, he⟩
              exact ⟨⟨idx, hidx⟩, he⟩
            have hbne := hedge k
            have hnk : cycNext L (false, i) = L[succIdx k] := by
              rw [← hbi]; exact cycNext_at L hnd k
            have hfst : L[succIdx k].1 = true := by
              rw [hbi] at hbne
              exact Bool.eq_true_of_ne_false (Ne.symm hbne)
            have hsnd : L[succIdx k].2 = z := by
              rw [← hnk]; exact hzn.symm
            exact he1 ⟨k, hbi, Prod.ext hfst hsnd⟩
          · dsimp only [flipFalse]; rw [if_neg hiL]; exact hzM
        exact ⟨z, hzB, (hB_card true z).1, by simp [hiz.symm]⟩
      · have hiB : i ∈ flipFalse M L true z := by
          by_cases hzL : (true, z) ∈ L
          · dsimp only [flipFalse]; rw [if_pos hzL]
            apply Finset.mem_insert_of_mem
            apply Finset.mem_erase.mpr
            refine ⟨?_, hiM⟩
            intro hin
            obtain ⟨k, hbz⟩ : ∃ k : Fin L.length, L[k] = (true, z) := by
              rw [List.mem_iff_getElem] at hzL
              rcases hzL with ⟨idx, hidx, he⟩
              exact ⟨⟨idx, hidx⟩, he⟩
            have hbne := hedge k
            have hnk : cycNext L (true, z) = L[succIdx k] := by
              rw [← hbz]; exact cycNext_at L hnd k
            have hfst : L[succIdx k].1 = false := by
              rw [hbz] at hbne
              exact Bool.eq_false_of_ne_true (Ne.symm hbne)
            have hsnd : L[succIdx k].2 = i := by
              rw [← hnk]; exact hin.symm
            exact he2 ⟨k, hbz, Prod.ext hfst hsnd⟩
          · dsimp only [flipFalse]; rw [if_neg hzL]; exact hiM
        exact ⟨i, (hB_card false i).1, hiB, by simp [hiz]⟩

lemma acyclic_false_free {n d h : Nat} (hn_eq : n = 2 * d + 1) (hd_pow : d + 1 ≤ 2 ^ h)
    (M P : Bool → Fin n → Finset (Fin n))
    (hcard : ∀ b i, i ∈ M b i ∧ (M b i).card = d + 1)
    (hfits_sat : ∀ i z : Fin n, i ≠ z → (z ∈ M false i ↔ i ∉ M true z))
    (hpinsM : ∀ b i, P b i ⊆ M b i)
    (hdef : ∀ B : Bool → Fin n → Finset (Fin n),
      ((∀ b i, i ∈ B b i ∧ (B b i).card ≤ d + 1) ∧
       (∀ i z : Fin n, i ≠ z → ∃ j ∈ B false i, j ∈ B true z ∧ (j = i ↔ j ≠ z)) ∧
       (∃ C, (PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C ∧
         (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
         ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
           (C.wires (List.ofFn (fun h : Fin (2 * n) => decide (h = l)))).getD w false =
             decide (∃ j ∈ B b i, l.val = 2 * j.val + (if j = i then 1 else 0))) ∧
         (∃ level : Nat → Nat, (∀ w < 2 * n, level w = 0) ∧
           ∀ j < C.size, level (2 * n + j) ≤ h ∧
             ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j)))) →
      (∀ b i, P b i ⊆ B b i) → B = M) :
    let E := fun u v : Bool × Fin n =>
      u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ v.2 ∈ M u.1 u.2 ∧ v.2 ∉ P u.1 u.2
    ∀ L : List (Bool × Fin n), L.Nodup → 1 ≤ L.length →
      (∀ k : Fin L.length, E L[k] (L[(k.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) → False := by
  intro E L hnd hlen hedge
  let succIdx : Fin L.length → Fin L.length := fun k =>
    ⟨(k.val + 1) % L.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
  let prevIdx : Fin L.length → Fin L.length := fun k =>
    ⟨(k.val + L.length - 1) % L.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
  have hsucc_prev : ∀ k : Fin L.length, succIdx (prevIdx k) = k := by
    intro k; apply Fin.ext
    dsimp [succIdx, prevIdx]
    have h1 : k.val + L.length - 1 + 1 = k.val + L.length := by omega
    rw [Nat.mod_add_mod, h1, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
  have hne_prev_next : ∀ k : Fin L.length, L[succIdx k] ≠ L[prevIdx k] := by
    intro k heq
    have hk := hedge k
    have hprev := hedge (prevIdx k)
    change E (L[prevIdx k]) (L[succIdx (prevIdx k)]) at hprev
    rw [hsucc_prev k, ← heq] at hprev
    rcases hk with ⟨hb1, hi1, hm1, _⟩
    rcases hprev with ⟨_, _, hm2, _⟩
    cases hbu : L[k].1
    · have hbv : L[succIdx k].1 = true := by
        rw [hbu] at hb1; exact Bool.eq_true_of_ne_false (Ne.symm hb1)
      rw [hbu] at hm1; rw [hbv] at hm2
      exact ((hfits_sat L[k].2 L[succIdx k].2 hi1).mp hm1) hm2
    · have hbv : L[succIdx k].1 = false := by
        rw [hbu] at hb1; exact Bool.eq_false_of_ne_true (Ne.symm hb1)
      rw [hbu] at hm1; rw [hbv] at hm2
      exact ((hfits_sat L[succIdx k].2 L[k].2 hi1.symm).mp hm2) hm1
  have hB_card := flipFalse_card M L hnd hcard (fun k => ⟨(hedge k).2.1, (hedge k).2.2.1⟩)
  have hB_fits := flipFalse_fits M L hnd hfits_sat (fun k => (hedge k).1) hB_card
  have hB_valid := valid_of_fits_card hd_pow (flipFalse M L) hB_card hB_fits
  have hB_pins : ∀ b i, P b i ⊆ flipFalse M L b i := by
    intro b i x hx
    have hxM := hpinsM b i hx
    by_cases hiL : (b, i) ∈ L
    · dsimp only [flipFalse]; rw [if_pos hiL]
      apply Finset.mem_insert_of_mem
      apply Finset.mem_erase.mpr
      refine ⟨?_, hxM⟩
      intro hxn
      obtain ⟨k, hbi⟩ : ∃ k : Fin L.length, L[k] = (b, i) := by
        rw [List.mem_iff_getElem] at hiL
        rcases hiL with ⟨idx, hidx, he⟩
        exact ⟨⟨idx, hidx⟩, he⟩
      have hnk : cycNext L (b, i) = L[succIdx k] := by
        rw [← hbi]; exact cycNext_at L hnd k
      have hk := hedge k
      have hnotP := hk.2.2.2
      rw [hbi] at hnotP
      rw [hnk] at hxn
      rw [hxn] at hx
      exact hnotP hx
    · dsimp only [flipFalse]; rw [if_neg hiL]; exact hxM
  have hB_eq : flipFalse M L = M := hdef (flipFalse M L) ⟨hB_card, hB_fits, hB_valid.2.2⟩ hB_pins
  let k0 : Fin L.length := ⟨0, by omega⟩
  have hk0_edge := hedge k0
  have h0_memL : L[k0] ∈ L := List.getElem_mem k0.isLt
  rcases hpair : L[k0] with ⟨b0, i0⟩
  have h0_memL' : (b0, i0) ∈ L := by rw [← hpair]; exact h0_memL
  have hnext_mem_M : (L[succIdx k0]).2 ∈ M b0 i0 := by
    have := hk0_edge.2.2.1; rw [hpair] at this; exact this
  have hnext_not_B : (L[succIdx k0]).2 ∉ flipFalse M L b0 i0 := by
    have hnk : cycNext L (b0, i0) = L[succIdx k0] := by
      rw [← hpair]; exact cycNext_at L hnd k0
    have hpk : cycPrev L (b0, i0) = L[prevIdx k0] := by
      rw [← hpair]; exact cycPrev_at L hnd k0
    intro hmem
    dsimp only [flipFalse] at hmem; rw [if_pos h0_memL'] at hmem
    rcases Finset.mem_insert.mp hmem with heq | h2
    · have hfst1 : L[succIdx k0].1 = !b0 := by
        have hb := hk0_edge.1
        rw [hpair] at hb
        cases b0
        · exact Bool.eq_true_of_ne_false (Ne.symm hb)
        · exact Bool.eq_false_of_ne_true (Ne.symm hb)
      have hprev_edge := hedge (prevIdx k0)
      have hfst2 : L[prevIdx k0].1 = !b0 := by
        have hb := hprev_edge.1
        change L[prevIdx k0].1 ≠ L[succIdx (prevIdx k0)].1 at hb
        rw [hsucc_prev k0, hpair] at hb
        cases b0
        · exact Bool.eq_true_of_ne_false hb
        · exact Bool.eq_false_of_ne_true hb
      rw [hpk] at heq
      exact hne_prev_next k0 (Prod.ext (hfst1.trans hfst2.symm) heq)
    · have hne := (Finset.mem_erase.mp h2).1
      rw [hnk] at hne
      exact hne rfl
  rw [hB_eq] at hnext_not_B
  exact hnext_not_B hnext_mem_M

lemma bisect_bound :
    ∀ (k b : Nat) (z : ℝ), 0 ≤ z →
    ∀ (N : Nat), N ≤ 2 ^ k * b →
    ∀ (T : Fin N → Fin N → ℝ),
      (∀ x y, |T x y| ≤ 1) →
      (∀ v : Fin N → ℝ, ∑ x : Fin N, (∑ y : Fin N, T x y * v y) ^ 2 ≤ z ^ 2 * ∑ y : Fin N, v y ^ 2) →
      2 * |∑ x : Fin N, ∑ y : Fin N, if y.val < x.val then T x y else 0| ≤
        (N : ℝ) * ((k : ℝ) * z + ((b - 1 : Nat) : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro b z hz N hNb T hT1 _
    by_cases hN0 : N = 0
    · subst hN0; simp
    · have hNb' : N ≤ b := by simpa using hNb
      have hsub : N - 1 ≤ b - 1 := Nat.sub_le_sub_right hNb' 1
      have hcount_nat : 2 * (∑ x : Fin N, ∑ y : Fin N, if y.val < x.val then (1 : Nat) else 0) = N * (N - 1) := by
        have hswap : (∑ x : Fin N, ∑ y : Fin N, if y.val < x.val then (1 : Nat) else 0) =
            ∑ x : Fin N, ∑ y : Fin N, if x.val < y.val then (1 : Nat) else 0 := by
          rw [Finset.sum_comm]
        have hadd : (∑ x : Fin N, ∑ y : Fin N, if y.val < x.val then (1 : Nat) else 0) +
            (∑ x : Fin N, ∑ y : Fin N, if x.val < y.val then (1 : Nat) else 0) =
            ∑ x : Fin N, ∑ y : Fin N, if x = y then (0 : Nat) else 1 := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro x _
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro y _
          by_cases hxy : x = y
          · subst hxy; simp
          · have hv := Fin.val_ne_of_ne hxy
            rcases Nat.lt_or_gt_of_ne hv with hlt | hgt
            · simp [hxy, hlt, Nat.not_lt_of_gt hlt]
            · simp [hxy, hgt, Nat.not_lt_of_gt hgt]
        have hrhs : (∑ x : Fin N, ∑ y : Fin N, if x = y then (0 : Nat) else 1) = N * (N - 1) := by
          have hrow : ∀ x : Fin N, (∑ y : Fin N, if x = y then (0 : Nat) else 1) = N - 1 := by
            intro x
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
            simp only [ite_true, add_zero]
            calc ∑ y ∈ Finset.univ.erase x, (if x = y then 0 else 1)
                = ∑ _y ∈ Finset.univ.erase x, 1 := Finset.sum_congr rfl fun y hy => by
                  simp [(Finset.mem_erase.mp hy).1.symm]
              _ = N - 1 := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin, smul_eq_mul, mul_one]
          simp_rw [hrow, Finset.sum_const, Finset.card_fin, smul_eq_mul]
        omega
      have habs : |∑ x : Fin N, ∑ y : Fin N, if y.val < x.val then T x y else 0| ≤
          ∑ x : Fin N, ∑ y : Fin N, if y.val < x.val then (1 : ℝ) else 0 := by
        calc |∑ x : Fin N, ∑ y : Fin N, if y.val < x.val then T x y else 0|
            ≤ ∑ x : Fin N, |∑ y : Fin N, if y.val < x.val then T x y else 0| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x : Fin N, ∑ y : Fin N, |if y.val < x.val then T x y else 0| := by
              apply Finset.sum_le_sum; intro x _; exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x : Fin N, ∑ y : Fin N, if y.val < x.val then (1 : ℝ) else 0 := by
              apply Finset.sum_le_sum; intro x _
              apply Finset.sum_le_sum; intro y _
              split_ifs
              · exact hT1 x y
              · simp
      have hcount_real : 2 * (∑ x : Fin N, ∑ y : Fin N, if y.val < x.val then (1 : ℝ) else 0) =
          (N : ℝ) * ((N - 1 : Nat) : ℝ) := by
        exact_mod_cast hcount_nat
      have hle_b : (N : ℝ) * ((N - 1 : Nat) : ℝ) ≤ (N : ℝ) * ((b - 1 : Nat) : ℝ) := by
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsub) (Nat.cast_nonneg N)
      have h2 := mul_le_mul_of_nonneg_left habs (by norm_num : (0 : ℝ) ≤ 2)
      rw [hcount_real] at h2
      simpa using h2.trans hle_b
  | succ k ih =>
    intro b z hz N hNb T hT1 hTop
    let m1 : Nat := N / 2
    let m2 : Nat := N - m1
    have hN_split : N = m1 + m2 := by omega
    have hm1_le : m1 ≤ 2 ^ k * b := by
      have : 2 ^ (k + 1) * b = 2 * (2 ^ k * b) := by ring
      omega
    have hm2_le : m2 ≤ 2 ^ k * b := by
      have : 2 ^ (k + 1) * b = 2 * (2 ^ k * b) := by ring
      omega
    let e1 : Fin m1 → Fin N := fun i => ⟨i.val, by omega⟩
    let e2 : Fin m2 → Fin N := fun i => ⟨m1 + i.val, by omega⟩
    let T1 : Fin m1 → Fin m1 → ℝ := fun i j => T (e1 i) (e1 j)
    let T2 : Fin m2 → Fin m2 → ℝ := fun i j => T (e2 i) (e2 j)
    have hT1_1 : ∀ i j, |T1 i j| ≤ 1 := fun i j => hT1 (e1 i) (e1 j)
    have hT2_1 : ∀ i j, |T2 i j| ≤ 1 := fun i j => hT1 (e2 i) (e2 j)
    have hsplit_sum : ∀ f : Fin N → ℝ, ∑ x : Fin N, f x =
        (∑ i : Fin m1, f (e1 i)) + (∑ i : Fin m2, f (e2 i)) := by
      intro f
      let L : Finset (Fin N) := Finset.univ.filter (fun x : Fin N => x.val < m1)
      let R : Finset (Fin N) := Finset.univ.filter (fun x : Fin N => m1 ≤ x.val)
      have hdisj : Disjoint L R := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [L, R, Finset.mem_filter] at hx1 hx2; omega
      have huniv : L ∪ R = Finset.univ := by
        ext x; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      rw [← huniv, Finset.sum_union hdisj]
      congr 1
      · apply Eq.symm
        refine Finset.sum_bij (fun i _ => e1 i) (fun i _ => by simp [L, e1, i.isLt])
          (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin N → Nat) h)) ?_ (fun _ _ => rfl)
        intro x hx; simp only [L, Finset.mem_filter] at hx
        exact ⟨⟨x.val, hx.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · apply Eq.symm
        refine Finset.sum_bij (fun i _ => e2 i) (fun i _ => by simp [R, e2])
          (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [e2] at this; omega)) ?_ (fun _ _ => rfl)
        intro x hx; simp only [R, Finset.mem_filter] at hx
        refine ⟨⟨x.val - m1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
        dsimp [e2]; omega
    have hT1_op : ∀ v1 : Fin m1 → ℝ,
        ∑ i : Fin m1, (∑ j : Fin m1, T1 i j * v1 j) ^ 2 ≤ z ^ 2 * ∑ j : Fin m1, v1 j ^ 2 := by
      intro v1
      let v : Fin N → ℝ := fun y => if hy : y.val < m1 then v1 ⟨y.val, hy⟩ else 0
      have hrow : ∀ i : Fin m1, ∑ y : Fin N, T (e1 i) y * v y = ∑ j : Fin m1, T1 i j * v1 j := by
        intro i
        rw [hsplit_sum (fun y => T (e1 i) y * v y)]
        have hL : ∑ j : Fin m1, T (e1 i) (e1 j) * v (e1 j) = ∑ j : Fin m1, T1 i j * v1 j := by
          apply Finset.sum_congr rfl; intro j _
          simp only [v, e1, dif_pos j.isLt]; rfl
        have hR : ∑ j : Fin m2, T (e1 i) (e2 j) * v (e2 j) = 0 := by
          apply Finset.sum_eq_zero; intro j _
          have hnot : ¬ (e2 j).val < m1 := by dsimp [e2]; omega
          simp [v, dif_neg hnot]
        rw [hL, hR, add_zero]
      have hv2 : ∑ y : Fin N, v y ^ 2 = ∑ j : Fin m1, v1 j ^ 2 := by
        rw [hsplit_sum (fun y => v y ^ 2)]
        have hL : ∑ j : Fin m1, v (e1 j) ^ 2 = ∑ j : Fin m1, v1 j ^ 2 :=
          Finset.sum_congr rfl fun j _ => by simp [v, e1, dif_pos j.isLt]
        have hR : ∑ j : Fin m2, v (e2 j) ^ 2 = 0 :=
          Finset.sum_eq_zero fun j _ => by
            have hnot : ¬ (e2 j).val < m1 := by dsimp [e2]; omega
            simp [v, dif_neg hnot]
        rw [hL, hR, add_zero]
      have htop := hTop v
      rw [hsplit_sum (fun x => (∑ y : Fin N, T x y * v y) ^ 2), hv2] at htop
      have hR_nn : 0 ≤ ∑ i : Fin m2, (∑ y : Fin N, T (e2 i) y * v y) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hL_eq : ∑ i : Fin m1, (∑ y : Fin N, T (e1 i) y * v y) ^ 2 =
          ∑ i : Fin m1, (∑ j : Fin m1, T1 i j * v1 j) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [hrow i]
      linarith
    have hT2_op : ∀ v2 : Fin m2 → ℝ,
        ∑ i : Fin m2, (∑ j : Fin m2, T2 i j * v2 j) ^ 2 ≤ z ^ 2 * ∑ j : Fin m2, v2 j ^ 2 := by
      intro v2
      let v : Fin N → ℝ := fun y => if hy : m1 ≤ y.val then v2 ⟨y.val - m1, by omega⟩ else 0
      have hrow : ∀ i : Fin m2, ∑ y : Fin N, T (e2 i) y * v y = ∑ j : Fin m2, T2 i j * v2 j := by
        intro i
        rw [hsplit_sum (fun y => T (e2 i) y * v y)]
        have hL : ∑ j : Fin m1, T (e2 i) (e1 j) * v (e1 j) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            have hnot : ¬ m1 ≤ (e1 j).val := by dsimp [e1]; omega
            simp [v, dif_neg hnot]
        have hR : ∑ j : Fin m2, T (e2 i) (e2 j) * v (e2 j) = ∑ j : Fin m2, T2 i j * v2 j := by
          apply Finset.sum_congr rfl; intro j _
          have hge : m1 ≤ (e2 j).val := by dsimp [e2]; omega
          simp only [v, dif_pos hge]
          have hidx : (⟨(e2 j).val - m1, by omega⟩ : Fin m2) = j := Fin.ext (by dsimp [e2]; omega)
          rw [hidx]
        rw [hL, hR, zero_add]
      have hv2 : ∑ y : Fin N, v y ^ 2 = ∑ j : Fin m2, v2 j ^ 2 := by
        rw [hsplit_sum (fun y => v y ^ 2)]
        have hL : ∑ j : Fin m1, v (e1 j) ^ 2 = 0 :=
          Finset.sum_eq_zero fun j _ => by
            have hnot : ¬ m1 ≤ (e1 j).val := by dsimp [e1]; omega
            simp [v, dif_neg hnot]
        have hR : ∑ j : Fin m2, v (e2 j) ^ 2 = ∑ j : Fin m2, v2 j ^ 2 := by
          apply Finset.sum_congr rfl; intro j _
          have hge : m1 ≤ (e2 j).val := by dsimp [e2]; omega
          simp only [v, dif_pos hge]
          have hidx : (⟨(e2 j).val - m1, by omega⟩ : Fin m2) = j := Fin.ext (by dsimp [e2]; omega)
          rw [hidx]
        rw [hL, hR, zero_add]
      have htop := hTop v
      rw [hsplit_sum (fun x => (∑ y : Fin N, T x y * v y) ^ 2), hv2] at htop
      have hL_nn : 0 ≤ ∑ i : Fin m1, (∑ y : Fin N, T (e1 i) y * v y) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hR_eq : ∑ i : Fin m2, (∑ y : Fin N, T (e2 i) y * v y) ^ 2 =
          ∑ i : Fin m2, (∑ j : Fin m2, T2 i j * v2 j) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [hrow i]
      linarith
    let S1 := ∑ i : Fin m1, ∑ j : Fin m1, if j.val < i.val then T1 i j else 0
    let S2 := ∑ i : Fin m2, ∑ j : Fin m2, if j.val < i.val then T2 i j else 0
    let C := ∑ i : Fin m2, ∑ j : Fin m1, T (e2 i) (e1 j)
    have hS_decomp : (∑ x : Fin N, ∑ y : Fin N, if y.val < x.val then T x y else 0) = S1 + S2 + C := by
      rw [hsplit_sum (fun x => ∑ y : Fin N, if y.val < x.val then T x y else 0)]
      have h1 : (∑ i : Fin m1, ∑ y : Fin N, if y.val < (e1 i).val then T (e1 i) y else 0) = S1 := by
        apply Finset.sum_congr rfl; intro i _
        rw [hsplit_sum (fun y => if y.val < (e1 i).val then T (e1 i) y else 0)]
        have hR : ∑ j : Fin m2, (if (e2 j).val < (e1 i).val then T (e1 i) (e2 j) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            have : ¬ (e2 j).val < (e1 i).val := by dsimp [e1, e2]; omega
            simp [this]
        rw [hR, add_zero]
      have h2 : (∑ i : Fin m2, ∑ y : Fin N, if y.val < (e2 i).val then T (e2 i) y else 0) = C + S2 := by
        calc ∑ i : Fin m2, ∑ y : Fin N, (if y.val < (e2 i).val then T (e2 i) y else 0)
            = ∑ i : Fin m2, ((∑ j : Fin m1, if (e1 j).val < (e2 i).val then T (e2 i) (e1 j) else 0) +
                (∑ j : Fin m2, if (e2 j).val < (e2 i).val then T (e2 i) (e2 j) else 0)) := by
              apply Finset.sum_congr rfl; intro i _
              exact hsplit_sum (fun y => if y.val < (e2 i).val then T (e2 i) y else 0)
          _ = (∑ i : Fin m2, ∑ j : Fin m1, T (e2 i) (e1 j)) +
              (∑ i : Fin m2, ∑ j : Fin m2, if j.val < i.val then T2 i j else 0) := by
              rw [Finset.sum_add_distrib]
              congr 1
              · apply Finset.sum_congr rfl; intro i _
                apply Finset.sum_congr rfl; intro j _
                have hlt : (e1 j).val < (e2 i).val := by dsimp [e1, e2]; omega
                simp [hlt]
              · apply Finset.sum_congr rfl; intro i _
                apply Finset.sum_congr rfl; intro j _
                have hiff : (e2 j).val < (e2 i).val ↔ j.val < i.val := by dsimp [e2]; omega
                simp [hiff, T2]
      rw [h1, h2]; ring
    have hC_bound : 2 * |C| ≤ (N : ℝ) * z := by
      let v : Fin N → ℝ := fun y => if y.val < m1 then 1 else 0
      have hv2 : ∑ y : Fin N, v y ^ 2 = (m1 : ℝ) := by
        rw [hsplit_sum (fun y => v y ^ 2)]
        have hL : ∑ j : Fin m1, v (e1 j) ^ 2 = (m1 : ℝ) := by
          calc ∑ j : Fin m1, v (e1 j) ^ 2
              = ∑ _j : Fin m1, (1 : ℝ) := Finset.sum_congr rfl fun j _ => by simp [v, e1, j.isLt]
            _ = (m1 : ℝ) := by simp
        have hR : ∑ j : Fin m2, v (e2 j) ^ 2 = 0 :=
          Finset.sum_eq_zero fun j _ => by
            have hnot : ¬ (e2 j).val < m1 := by dsimp [e2]; omega
            simp [v, hnot]
        rw [hL, hR, add_zero]
      have hrow_v : ∀ i : Fin m2, ∑ y : Fin N, T (e2 i) y * v y = ∑ j : Fin m1, T (e2 i) (e1 j) := by
        intro i
        rw [hsplit_sum (fun y => T (e2 i) y * v y)]
        have hL : ∑ j : Fin m1, T (e2 i) (e1 j) * v (e1 j) = ∑ j : Fin m1, T (e2 i) (e1 j) :=
          Finset.sum_congr rfl fun j _ => by simp [v, e1, j.isLt]
        have hR : ∑ j : Fin m2, T (e2 i) (e2 j) * v (e2 j) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            have hnot : ¬ (e2 j).val < m1 := by dsimp [e2]; omega
            simp [v, hnot]
        rw [hL, hR, add_zero]
      have htop_v := hTop v
      rw [hsplit_sum (fun x => (∑ y : Fin N, T x y * v y) ^ 2), hv2] at htop_v
      have hL_nn : 0 ≤ ∑ i : Fin m1, (∑ y : Fin N, T (e1 i) y * v y) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hR_sum_le : ∑ i : Fin m2, (∑ j : Fin m1, T (e2 i) (e1 j)) ^ 2 ≤ z ^ 2 * (m1 : ℝ) := by
        have hR_eq : ∑ i : Fin m2, (∑ y : Fin N, T (e2 i) y * v y) ^ 2 =
            ∑ i : Fin m2, (∑ j : Fin m1, T (e2 i) (e1 j)) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [hrow_v i]
        linarith
      have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m2))
        (fun _ => (1 : ℝ)) (fun i => ∑ j : Fin m1, T (e2 i) (e1 j))
      have hCS_lhs : (∑ i : Fin m2, (1 : ℝ) * (∑ j : Fin m1, T (e2 i) (e1 j))) ^ 2 = C ^ 2 := by
        simp [C]
      have hCS_ones : (∑ _i : Fin m2, (1 : ℝ) ^ 2) = (m2 : ℝ) := by simp
      rw [hCS_lhs, hCS_ones] at hCS
      have hC_sq : C ^ 2 ≤ (m2 : ℝ) * (z ^ 2 * (m1 : ℝ)) :=
        hCS.trans (mul_le_mul_of_nonneg_left hR_sum_le (Nat.cast_nonneg m2))
      have h4m : 4 * (m2 : ℝ) * (m1 : ℝ) ≤ (N : ℝ) ^ 2 := by
        have hN_real : (N : ℝ) = (m1 : ℝ) + (m2 : ℝ) := by exact_mod_cast hN_split
        rw [hN_real]
        nlinarith [sq_nonneg ((m1 : ℝ) - (m2 : ℝ))]
      have hsq_bound : (2 * C) ^ 2 ≤ ((N : ℝ) * z) ^ 2 := by
        calc (2 * C) ^ 2 = 4 * C ^ 2 := by ring
          _ ≤ 4 * ((m2 : ℝ) * (z ^ 2 * (m1 : ℝ))) := by linarith
          _ = (4 * (m2 : ℝ) * (m1 : ℝ)) * z ^ 2 := by ring
          _ ≤ (N : ℝ) ^ 2 * z ^ 2 := mul_le_mul_of_nonneg_right h4m (sq_nonneg z)
          _ = ((N : ℝ) * z) ^ 2 := by ring
      have hNz_nn : 0 ≤ (N : ℝ) * z := mul_nonneg (Nat.cast_nonneg N) hz
      have habs2 : |2 * C| ≤ (N : ℝ) * z := abs_le.mpr (abs_le_of_sq_le_sq' hsq_bound hNz_nn)
      simpa [abs_mul] using habs2
    have hIH1 := ih b z hz m1 hm1_le T1 hT1_1 hT1_op
    have hIH2 := ih b z hz m2 hm2_le T2 hT2_1 hT2_op
    have htri : |S1 + S2 + C| ≤ |S1| + |S2| + |C| :=
      (abs_add_le (S1 + S2) C).trans (add_le_add (abs_add_le S1 S2) le_rfl)
    have hN_real : (N : ℝ) = (m1 : ℝ) + (m2 : ℝ) := by exact_mod_cast hN_split
    rw [hS_decomp]
    calc 2 * |S1 + S2 + C|
        ≤ 2 * |S1| + 2 * |S2| + 2 * |C| := by linarith [htri]
      _ ≤ (m1 : ℝ) * ((k : ℝ) * z + ((b - 1 : Nat) : ℝ)) +
          (m2 : ℝ) * ((k : ℝ) * z + ((b - 1 : Nat) : ℝ)) + (N : ℝ) * z := by linarith [hIH1, hIH2, hC_bound]
      _ = (N : ℝ) * (((k + 1 : Nat) : ℝ) * z + ((b - 1 : Nat) : ℝ)) := by
          rw [hN_real]; push_cast; ring

lemma main_proof : (∀ n : Nat, 1 ≤ n →
  let fits := fun (M : Bool → Fin n → Finset (Fin n)) =>
    ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)
  let makes := fun (M : Bool → Fin n → Finset (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n) C ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
      (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))
  let shallow := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (h : Nat) =>
    ∃ level : Nat → Nat, (∀ w < 2*n, level w = 0) ∧
      ∀ j < C.size, level (2*n+j) ≤ h ∧
        ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2*n+j)
  ∀ t h : Nat, 1 ≤ t →
    let d := 2*t+1
    n = 2*d+1 → d+1 ≤ 2^h →
    let valid := fun (M : Bool → Fin n → Finset (Fin n)) =>
      (∀ b i, i ∈ M b i ∧ (M b i).card ≤ d+1) ∧ fits M ∧
        ∃ C, makes M C ∧ shallow C h
    let lost := fun (M B : Bool → Fin n → Finset (Fin n)) =>
      Finset.univ.sum (fun i : Fin n =>
        (M false i \ B false i).card + (M true i \ B true i).card)
    let near := fun (M : Bool → Fin n → Finset (Fin n))
        (F : Finset (Bool → Fin n → Finset (Fin n))) =>
      ∀ B, B ∈ F ↔ valid B ∧ lost M B = 4
    let allowed := fun (c : Bool) (M : Bool → Fin n → Finset (Fin n)) =>
      valid M ∧ (c = true → M false = M true)
    let pins := fun (P M : Bool → Fin n → Finset (Fin n)) => ∀ b i, P b i ⊆ M b i
    let defines := fun (c : Bool) (P M : Bool → Fin n → Finset (Fin n)) =>
      pins P M ∧ ∀ B, allowed c B → pins P B → B = M
    let cost := fun (c : Bool) (P : Bool → Fin n → Finset (Fin n)) =>
      Finset.univ.sum (fun i : Fin n =>
        if c then ((P false i ∪ P true i).erase i).card
        else ((P false i).erase i).card + ((P true i).erase i).card)
    ∀ c M, allowed c M → ∀ F, near M F → ∀ e : Nat, F.card = (n.choose 2)*t*(t+1)+e →
      let m := if c then n else 2*n
      (∃ Q, defines c Q M ∧ 2*cost c Q ≤ m*d) ∧
      ∀ P, defines c P M → ∀ k b z : Nat, m ≤ 2^k*b →
        n ≤ z^2 → 32*e ≤ (z^2-n)^2 →
        2*m*d ≤ 4*cost c P + m*(k*z+(b-1))) := by
  intro n hn fits makes shallow t h ht d hn_eq hd_pow valid lost near allowed pins defines cost
  intro c M hM F hnear e hFcard m
  rcases hM with ⟨hMvalid, hc_eq⟩
  rcases hMvalid with ⟨hMcard_le, hMfits, _⟩
  have hMsat := m_saturated hn_eq M hMcard_le hMfits
  rcases hMsat with ⟨hMcard_eq, hMfits_sat⟩
  have hMcard : ∀ b i, i ∈ M b i ∧ (M b i).card = d + 1 := fun b i => ⟨(hMcard_le b i).1, hMcard_eq b i⟩
  constructor
  · have hQ := exists_defining_Q hn_eq c M hMcard hMfits_sat hc_eq
    rcases hQ with ⟨Q, hQpins, hQdef, hQcost⟩
    refine ⟨Q, ⟨hQpins, ?_⟩, hQcost⟩
    intro B ⟨hBvalid, hBc⟩ hBpins
    rcases hBvalid with ⟨hBcard, hBfits, _⟩
    have hBsat := m_saturated hn_eq B hBcard hBfits
    exact hQdef B ⟨hBcard, hBsat.2, hBc⟩ hBpins
  · intro P ⟨hPpins, hPdef⟩ k b z hm_le hz_sq he_bound
    have hfrob := gram_frob_bound rfl hn_eq hd_pow M hMcard hMfits_sat F hnear hFcard
    have hop := sreal_op_norm hn_eq hz_sq he_bound M hMcard hMfits_sat hfrob
    by_cases hc : c = true
    · subst hc
      have hm_eq : m = n := rfl
      have hMc : M false = M true := hc_eq rfl
      let E : Fin n → Fin n → Prop := fun u v =>
        u ≠ v ∧ v ∈ M false u ∧ v ∉ P false u ∪ P true u
      have hPdef' : ∀ B : Bool → Fin n → Finset (Fin n),
          ((∀ b i, i ∈ B b i ∧ (B b i).card ≤ d + 1) ∧
           (∀ i z : Fin n, i ≠ z → ∃ j ∈ B false i, j ∈ B true z ∧ (j = i ↔ j ≠ z)) ∧
           (∃ C, makes B C ∧ shallow C h) ∧ B false = B true) →
          (∀ b i, P b i ⊆ B b i) → B = M :=
        fun B hB hpins => hPdef B ⟨⟨hB.1, hB.2.1, hB.2.2.1⟩, fun _ => hB.2.2.2⟩ hpins
      have hacyc := acyclic_true_free hn_eq hd_pow M P hMcard hMfits_sat hMc hPpins hPdef'
      rcases dag_top_order (Fintype.card_fin n) E hacyc with ⟨π, hπ⟩
      let T : Fin n → Fin n → ℝ := fun x y => sreal M (π.symm x) (π.symm y)
      have hT1 : ∀ x y, |T x y| ≤ 1 := by
        intro x y
        dsimp [T, sreal, smat]
        split_ifs <;> norm_num
      have hTop : ∀ v : Fin n → ℝ,
          ∑ x : Fin n, (∑ y : Fin n, T x y * v y) ^ 2 ≤ (z : ℝ) ^ 2 * ∑ y : Fin n, v y ^ 2 := by
        intro v
        let u : Fin n → ℝ := fun j => v (π j)
        have hsum_v : ∑ y : Fin n, v y ^ 2 = ∑ j : Fin n, u j ^ 2 := by
          refine Fintype.sum_equiv π.symm _ _ fun x => ?_
          simp [u]
        have hrow_eq : ∀ x : Fin n, ∑ y : Fin n, T x y * v y = ∑ j : Fin n, sreal M (π.symm x) j * u j := by
          intro x
          refine Fintype.sum_equiv π.symm _ _ fun y => ?_
          simp [T, u]
        have hsum_x : ∑ x : Fin n, (∑ y : Fin n, T x y * v y) ^ 2 =
            ∑ i : Fin n, (∑ j : Fin n, sreal M i j * u j) ^ 2 := by
          refine Fintype.sum_equiv π.symm _ _ fun x => ?_
          rw [hrow_eq x]
        rw [hsum_x, hsum_v]
        exact hop.2 u
      have hbis := bisect_bound k b (z : ℝ) (Nat.cast_nonneg z) n hm_le T hT1 hTop
      let nPlus : Finset (Fin n × Fin n) :=
        Finset.univ.filter (fun p : Fin n × Fin n => p.2.val < p.1.val ∧ T p.1 p.2 = 1)
      let nMinus : Finset (Fin n × Fin n) :=
        Finset.univ.filter (fun p : Fin n × Fin n => p.2.val < p.1.val ∧ T p.1 p.2 = -1)
      have hT_cases : ∀ x y : Fin n, y.val < x.val → T x y = 1 ∨ T x y = -1 := by
        intro x y hyx
        have hne : π.symm x ≠ π.symm y := by
          intro heq
          have := congrArg π heq
          simp only [Equiv.apply_symm_apply] at this
          rw [this] at hyx
          exact Nat.lt_irrefl _ hyx
        dsimp [T, sreal, smat]
        split_ifs with h1 h2
        · exact False.elim (hne h1)
        · left; norm_num
        · right; norm_num
      have hsum_eq_diff : ∑ x : Fin n, (∑ y : Fin n, if y.val < x.val then T x y else 0) =
          (nPlus.card : ℝ) - (nMinus.card : ℝ) := by
        rw [← Fintype.sum_prod_type']
        have hdisj : Disjoint nPlus nMinus := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          simp only [nPlus, nMinus, Finset.mem_filter] at hp1 hp2
          linarith
        have hsub : nPlus ∪ nMinus = Finset.univ.filter (fun p : Fin n × Fin n => p.2.val < p.1.val) := by
          ext p
          simp only [nPlus, nMinus, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
          · intro hlt
            rcases hT_cases p.1 p.2 hlt with h1 | h2
            · left; exact ⟨hlt, h1⟩
            · right; exact ⟨hlt, h2⟩
        have hsum_filt : ∑ p : Fin n × Fin n, (if p.2.val < p.1.val then T p.1 p.2 else 0) =
            ∑ p ∈ nPlus ∪ nMinus, T p.1 p.2 := by
          rw [hsub, Finset.sum_filter]
        rw [hsum_filt, Finset.sum_union hdisj]
        have hs1 : ∑ p ∈ nPlus, T p.1 p.2 = (nPlus.card : ℝ) := by
          calc ∑ p ∈ nPlus, T p.1 p.2
              = ∑ _p ∈ nPlus, (1 : ℝ) := Finset.sum_congr rfl fun p hp => (Finset.mem_filter.mp hp).2.2
            _ = (nPlus.card : ℝ) := by simp
        have hs2 : ∑ p ∈ nMinus, T p.1 p.2 = -(nMinus.card : ℝ) := by
          calc ∑ p ∈ nMinus, T p.1 p.2
              = ∑ _p ∈ nMinus, (-1 : ℝ) := Finset.sum_congr rfl fun p hp => (Finset.mem_filter.mp hp).2.2
            _ = -(nMinus.card : ℝ) := by simp
        rw [hs1, hs2]; ring
      have htot_nat : nPlus.card + nMinus.card = n * d := by
        have hdisj : Disjoint nPlus nMinus := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          simp only [nPlus, nMinus, Finset.mem_filter] at hp1 hp2
          linarith
        have hsub : nPlus ∪ nMinus = Finset.univ.filter (fun p : Fin n × Fin n => p.2.val < p.1.val) := by
          ext p
          simp only [nPlus, nMinus, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
          · intro hlt
            rcases hT_cases p.1 p.2 hlt with h1 | h2
            · left; exact ⟨hlt, h1⟩
            · right; exact ⟨hlt, h2⟩
        rw [← Finset.card_union_of_disjoint hdisj, hsub]
        have h2nd : 2 * (Finset.univ.filter (fun p : Fin n × Fin n => p.2.val < p.1.val)).card =
            n * (n - 1) := by
          have hs : (Finset.univ.filter (fun p : Fin n × Fin n => p.2.val < p.1.val)).card =
              ∑ x : Fin n, ∑ y : Fin n, if y.val < x.val then 1 else 0 := by
            rw [Finset.card_filter, Fintype.sum_prod_type]
          rw [hs]
          have hswap : (∑ x : Fin n, ∑ y : Fin n, if y.val < x.val then (1 : Nat) else 0) =
              ∑ x : Fin n, ∑ y : Fin n, if x.val < y.val then (1 : Nat) else 0 := by
            rw [Finset.sum_comm]
          have hadd : (∑ x : Fin n, ∑ y : Fin n, if y.val < x.val then (1 : Nat) else 0) +
              (∑ x : Fin n, ∑ y : Fin n, if x.val < y.val then (1 : Nat) else 0) =
              ∑ x : Fin n, ∑ y : Fin n, if x = y then (0 : Nat) else 1 := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro x _
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro y _
            by_cases hxy : x = y
            · subst hxy; simp
            · have hv := Fin.val_ne_of_ne hxy
              rcases Nat.lt_or_gt_of_ne hv with hlt | hgt
              · simp [hxy, hlt, Nat.not_lt_of_gt hlt]
              · simp [hxy, hgt, Nat.not_lt_of_gt hgt]
          have hrhs : (∑ x : Fin n, ∑ y : Fin n, if x = y then (0 : Nat) else 1) = n * (n - 1) := by
            have hrow : ∀ x : Fin n, (∑ y : Fin n, if x = y then (0 : Nat) else 1) = n - 1 := by
              intro x
              rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
              simp only [ite_true, add_zero]
              calc ∑ y ∈ Finset.univ.erase x, (if x = y then 0 else 1)
                  = ∑ _y ∈ Finset.univ.erase x, 1 := Finset.sum_congr rfl fun y hy => by
                    simp [(Finset.mem_erase.mp hy).1.symm]
                _ = n - 1 := by
                    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin, smul_eq_mul, mul_one]
            simp_rw [hrow, Finset.sum_const, Finset.card_fin, smul_eq_mul]
          omega
        have hn1 : n - 1 = 2 * d := by omega
        rw [hn1] at h2nd
        have hmul : n * (2 * d) = 2 * (n * d) := by ring
        linarith
      have hnPlus_le_cost : nPlus.card ≤ cost true P := by
        let f : Fin n × Fin n → Fin n × Fin n := fun p => (π.symm p.1, π.symm p.2)
        let S_pins : Finset (Fin n × Fin n) :=
          Finset.univ.filter (fun p : Fin n × Fin n => p.2 ∈ (P false p.1 ∪ P true p.1).erase p.1)
        have hS_card : S_pins.card = cost true P := by
          simp only [cost, ite_true]
          rw [Finset.card_filter, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro i _
          rw [← Finset.card_filter]
          congr 1; ext j; simp
        have hmap : ∀ p ∈ nPlus, f p ∈ S_pins := by
          intro p hp
          simp only [nPlus, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rcases hp with ⟨hlt, hT1_eq⟩
          have hne : π.symm p.1 ≠ π.symm p.2 := by
            intro heq
            have := congrArg π heq
            simp only [Equiv.apply_symm_apply] at this
            rw [this] at hlt
            exact Nat.lt_irrefl _ hlt
          have hmemM : π.symm p.2 ∈ M false (π.symm p.1) := by
            by_contra hnm
            dsimp [T, sreal, smat] at hT1_eq
            simp [hne, hnm] at hT1_eq
            norm_num at hT1_eq
          have hnotE : ¬ E (π.symm p.1) (π.symm p.2) := by
            intro hE
            have := hπ _ _ hE
            simp only [Equiv.apply_symm_apply] at this
            omega
          have hinP : π.symm p.2 ∈ P false (π.symm p.1) ∪ P true (π.symm p.1) := by
            by_contra hnp
            exact hnotE ⟨hne, hmemM, hnp⟩
          simp only [S_pins, f, Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and]
          exact ⟨hne.symm, hinP⟩
        have hinj : ∀ a ∈ nPlus, ∀ b ∈ nPlus, f a = f b → a = b := by
          intro a _ b _ hab
          have h1 := congrArg Prod.fst hab
          have h2 := congrArg Prod.snd hab
          exact Prod.ext (π.symm.injective h1) (π.symm.injective h2)
        rw [← hS_card]
        exact Finset.card_le_card_of_injOn f hmap hinj
      rw [hsum_eq_diff] at hbis
      have hneg_le_abs : -(nPlus.card : ℝ) + (nMinus.card : ℝ) ≤ |(nPlus.card : ℝ) - (nMinus.card : ℝ)| := by
        have := neg_le_abs ((nPlus.card : ℝ) - (nMinus.card : ℝ))
        linarith
      have htot_real : (nPlus.card : ℝ) + (nMinus.card : ℝ) = (n : ℝ) * (d : ℝ) := by
        exact_mod_cast htot_nat
      have hcost_real : (nPlus.card : ℝ) ≤ (cost true P : ℝ) := Nat.cast_le.mpr hnPlus_le_cost
      have hreal : (2 : ℝ) * (n : ℝ) * (d : ℝ) ≤
          4 * (cost true P : ℝ) + (n : ℝ) * ((k : ℝ) * (z : ℝ) + ((b - 1 : Nat) : ℝ)) := by
        linarith
      exact_mod_cast hreal
    · have hcf : c = false := Bool.eq_false_iff.mpr hc
      subst hcf
      have hm_eq : m = 2 * n := rfl
      let E : Bool × Fin n → Bool × Fin n → Prop := fun u v =>
        u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ v.2 ∈ M u.1 u.2 ∧ v.2 ∉ P u.1 u.2
      have hPdef' : ∀ B : Bool → Fin n → Finset (Fin n),
          ((∀ b i, i ∈ B b i ∧ (B b i).card ≤ d + 1) ∧
           (∀ i z : Fin n, i ≠ z → ∃ j ∈ B false i, j ∈ B true z ∧ (j = i ↔ j ≠ z)) ∧
           (∃ C, makes B C ∧ shallow C h)) →
          (∀ b i, P b i ⊆ B b i) → B = M :=
        fun B hB hpins => hPdef B ⟨hB, fun h => False.elim (Bool.false_ne_true h)⟩ hpins
      have hacyc := acyclic_false_free hn_eq hd_pow M P hMcard hMfits_sat hPpins hPdef'
      have hcard_prod : Fintype.card (Bool × Fin n) = 2 * n := by
        rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      rcases dag_top_order hcard_prod E hacyc with ⟨π, hπ⟩
      let T : Fin (2 * n) → Fin (2 * n) → ℝ := fun x y =>
        let u := π.symm x
        let v := π.symm y
        if u.1 = false ∧ v.1 = true then sreal M u.2 v.2
        else if u.1 = true ∧ v.1 = false then - sreal M v.2 u.2
        else 0
      have hT1 : ∀ x y, |T x y| ≤ 1 := by
        intro x y
        dsimp [T, sreal, smat]
        split_ifs <;> norm_num
      have hTop : ∀ v : Fin (2 * n) → ℝ,
          ∑ x : Fin (2 * n), (∑ y : Fin (2 * n), T x y * v y) ^ 2 ≤
            (z : ℝ) ^ 2 * ∑ y : Fin (2 * n), v y ^ 2 := by
        intro v
        let vF : Fin n → ℝ := fun i => v (π (false, i))
        let vT : Fin n → ℝ := fun j => v (π (true, j))
        have hsplit_bool : ∀ f : Fin (2 * n) → ℝ,
            ∑ x : Fin (2 * n), f x =
              (∑ i : Fin n, f (π (false, i))) + (∑ j : Fin n, f (π (true, j))) := by
          intro f
          calc ∑ x : Fin (2 * n), f x
              = ∑ u : Bool × Fin n, f (π u) := by
                refine Fintype.sum_equiv π.symm _ _ fun x => by simp
            _ = ∑ b0 : Bool, ∑ i : Fin n, f (π (b0, i)) := Fintype.sum_prod_type _
            _ = (∑ i : Fin n, f (π (false, i))) + (∑ j : Fin n, f (π (true, j))) := by
                rw [Fintype.sum_bool]; ring
        have hv2 : ∑ y : Fin (2 * n), v y ^ 2 = (∑ i : Fin n, vF i ^ 2) + (∑ j : Fin n, vT j ^ 2) :=
          hsplit_bool (fun y => v y ^ 2)
        have hrowF : ∀ i : Fin n,
            ∑ y : Fin (2 * n), T (π (false, i)) y * v y = ∑ j : Fin n, sreal M i j * vT j := by
          intro i
          rw [hsplit_bool (fun y => T (π (false, i)) y * v y)]
          have h0 : ∑ i' : Fin n, T (π (false, i)) (π (false, i')) * v (π (false, i')) = 0 := by
            apply Finset.sum_eq_zero; intro i' _
            simp [T]
          have h1 : ∑ j : Fin n, T (π (false, i)) (π (true, j)) * v (π (true, j)) =
              ∑ j : Fin n, sreal M i j * vT j := by
            apply Finset.sum_congr rfl; intro j _
            simp [T, vT]
          rw [h0, h1, zero_add]
        have hrowT : ∀ j : Fin n,
            ∑ y : Fin (2 * n), T (π (true, j)) y * v y = - ∑ i : Fin n, sreal M i j * vF i := by
          intro j
          rw [hsplit_bool (fun y => T (π (true, j)) y * v y)]
          have h0 : ∑ i : Fin n, T (π (true, j)) (π (false, i)) * v (π (false, i)) =
              - ∑ i : Fin n, sreal M i j * vF i := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro i _
            simp [T, vF]
          have h1 : ∑ j' : Fin n, T (π (true, j)) (π (true, j')) * v (π (true, j')) = 0 := by
            apply Finset.sum_eq_zero; intro j' _
            simp [T]
          rw [h0, h1, add_zero]
        rw [hsplit_bool (fun x => (∑ y : Fin (2 * n), T x y * v y) ^ 2), hv2]
        have hF_eq : ∑ i : Fin n, (∑ y : Fin (2 * n), T (π (false, i)) y * v y) ^ 2 =
            ∑ i : Fin n, (∑ j : Fin n, sreal M i j * vT j) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [hrowF i]
        have hT_eq : ∑ j : Fin n, (∑ y : Fin (2 * n), T (π (true, j)) y * v y) ^ 2 =
            ∑ j : Fin n, (∑ i : Fin n, sreal M i j * vF i) ^ 2 :=
          Finset.sum_congr rfl fun j _ => by rw [hrowT j, neg_sq]
        rw [hF_eq, hT_eq]
        have h1 := hop.2 vT
        have h2 := hop.1 vF
        linarith
      have hbis := bisect_bound k b (z : ℝ) (Nat.cast_nonneg z) (2 * n) hm_le T hT1 hTop
      let active : Finset (Fin (2 * n) × Fin (2 * n)) :=
        Finset.univ.filter (fun p : Fin (2 * n) × Fin (2 * n) =>
          p.2.val < p.1.val ∧ (π.symm p.1).1 ≠ (π.symm p.2).1 ∧ (π.symm p.1).2 ≠ (π.symm p.2).2)
      let nPlus : Finset (Fin (2 * n) × Fin (2 * n)) :=
        active.filter (fun p => T p.1 p.2 = 1)
      let nMinus : Finset (Fin (2 * n) × Fin (2 * n)) :=
        active.filter (fun p => T p.1 p.2 = -1)
      have hT_active : ∀ p ∈ active, T p.1 p.2 = 1 ∨ T p.1 p.2 = -1 := by
        intro p hp
        simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨_, hbne, hine⟩
        dsimp [T, sreal, smat]
        cases hbu : (π.symm p.1).1 <;> cases hbv : (π.symm p.2).1
        · rw [hbu, hbv] at hbne; exact False.elim (hbne rfl)
        · simp only [hbu, hbv, and_self, ite_true]
          by_cases hm : (π.symm p.2).2 ∈ M false (π.symm p.1).2
          · left; simp [hine, hm]
          · right; simp [hine, hm]
        · simp only [hbu, hbv, and_self, ite_false]
          by_cases hm : (π.symm p.1).2 ∈ M false (π.symm p.2).2
          · right; simp [hine.symm, hm]
          · left; simp [hine.symm, hm]
        · rw [hbu, hbv] at hbne; exact False.elim (hbne rfl)
      have hT_inactive : ∀ p : Fin (2 * n) × Fin (2 * n),
          p.2.val < p.1.val → p ∉ active → T p.1 p.2 = 0 := by
        intro p hlt hna
        have hlt2 : ¬ ((π.symm p.1).1 ≠ (π.symm p.2).1 ∧ (π.symm p.1).2 ≠ (π.symm p.2).2) :=
          fun h => hna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, h⟩)
        dsimp [T, sreal, smat]
        cases hbu : (π.symm p.1).1 <;> cases hbv : (π.symm p.2).1
        · simp [hbu, hbv]
        · have heq : (π.symm p.1).2 = (π.symm p.2).2 := by
            by_contra hne
            exact hlt2 ⟨by rw [hbu, hbv]; decide, hne⟩
          simp [hbu, hbv, heq]
        · have heq : (π.symm p.1).2 = (π.symm p.2).2 := by
            by_contra hne
            exact hlt2 ⟨by rw [hbu, hbv]; decide, hne⟩
          simp [hbu, hbv, heq]
        · simp [hbu, hbv]
      have hsum_eq_diff : ∑ x : Fin (2 * n), (∑ y : Fin (2 * n), if y.val < x.val then T x y else 0) =
          (nPlus.card : ℝ) - (nMinus.card : ℝ) := by
        rw [← Fintype.sum_prod_type']
        have hdisj : Disjoint nPlus nMinus := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          simp only [nPlus, nMinus, Finset.mem_filter] at hp1 hp2
          linarith
        have hsub : nPlus ∪ nMinus = active := by
          ext p; simp only [nPlus, nMinus, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
          · intro hp
            rcases hT_active p hp with h1 | h2
            · left; exact ⟨hp, h1⟩
            · right; exact ⟨hp, h2⟩
        have hsum_filt : ∑ p : Fin (2 * n) × Fin (2 * n), (if p.2.val < p.1.val then T p.1 p.2 else 0) =
            ∑ p ∈ active, T p.1 p.2 := by
          calc ∑ p : Fin (2 * n) × Fin (2 * n), (if p.2.val < p.1.val then T p.1 p.2 else 0)
              = ∑ p : Fin (2 * n) × Fin (2 * n), (if p ∈ active then T p.1 p.2 else 0) := by
                apply Finset.sum_congr rfl; intro p _
                by_cases hp : p ∈ active
                · have hlt := (Finset.mem_filter.mp hp).2.1; simp [hp, hlt]
                · by_cases hlt : p.2.val < p.1.val
                  · simp [hp, hlt, hT_inactive p hlt hp]
                  · simp [hp, hlt]
            _ = ∑ p ∈ active, T p.1 p.2 := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [hsum_filt, ← hsub, Finset.sum_union hdisj]
        have hs1 : ∑ p ∈ nPlus, T p.1 p.2 = (nPlus.card : ℝ) := by
          calc ∑ p ∈ nPlus, T p.1 p.2
              = ∑ _p ∈ nPlus, (1 : ℝ) := Finset.sum_congr rfl fun p hp => (Finset.mem_filter.mp hp).2
            _ = (nPlus.card : ℝ) := by simp
        have hs2 : ∑ p ∈ nMinus, T p.1 p.2 = -(nMinus.card : ℝ) := by
          calc ∑ p ∈ nMinus, T p.1 p.2
              = ∑ _p ∈ nMinus, (-1 : ℝ) := Finset.sum_congr rfl fun p hp => (Finset.mem_filter.mp hp).2
            _ = -(nMinus.card : ℝ) := by simp
        rw [hs1, hs2]; ring
      have htot_nat : nPlus.card + nMinus.card = 2 * n * d := by
        have hdisj : Disjoint nPlus nMinus := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          simp only [nPlus, nMinus, Finset.mem_filter] at hp1 hp2
          linarith
        have hsub : nPlus ∪ nMinus = active := by
          ext p; simp only [nPlus, nMinus, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
          · intro hp
            rcases hT_active p hp with h1 | h2
            · left; exact ⟨hp, h1⟩
            · right; exact ⟨hp, h2⟩
        rw [← Finset.card_union_of_disjoint hdisj, hsub]
        let offDiag : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
        have hoff_card : offDiag.card = 2 * n * d := by
          have h1 : offDiag.card = n * (n - 1) := by
            rw [Finset.card_filter, Fintype.sum_prod_type]
            have hrow : ∀ i : Fin n, (∑ j : Fin n, if i ≠ j then 1 else 0) = n - 1 := by
              intro i
              rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
              simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
              calc ∑ j ∈ Finset.univ.erase i, (if i ≠ j then 1 else 0)
                  = ∑ _j ∈ Finset.univ.erase i, 1 := Finset.sum_congr rfl fun j hj => by
                    simp [(Finset.mem_erase.mp hj).1.symm]
                _ = n - 1 := by
                    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, smul_eq_mul, mul_one]
            simp_rw [hrow, Finset.sum_const, Finset.card_fin, smul_eq_mul]
          have hn1 : n - 1 = 2 * d := by omega
          rw [h1, hn1]; ring
        rw [← hoff_card]
        let g : Fin n × Fin n → Fin (2 * n) × Fin (2 * n) := fun p =>
          let x := π (false, p.1)
          let y := π (true, p.2)
          if y.val < x.val then (x, y) else (y, x)
        apply Eq.symm
        refine Finset.card_bij (fun p _ => g p) (fun p hp => ?_) (fun a ha b hb hab => ?_) (fun q hq => ?_)
        · simp only [offDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          dsimp [g]
          have hne_xy : π (false, p.1) ≠ π (true, p.2) := by
            intro heq
            have := π.injective heq
            simp at this
          split_ifs with hlt
          · simp only [active, Finset.mem_filter, Finset.mem_univ, Equiv.symm_apply_apply, true_and]
            exact ⟨hlt, by decide, hp⟩
          · have hlt2 : (π (false, p.1)).val < (π (true, p.2)).val := by
              have := Fin.val_ne_of_ne hne_xy
              omega
            simp only [active, Finset.mem_filter, Finset.mem_univ, Equiv.symm_apply_apply, true_and]
            exact ⟨hlt2, by decide, hp.symm⟩
        · simp only [offDiag, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          dsimp [g] at hab
          split_ifs at hab with h1 h2
          · have hx := π.injective (congrArg Prod.fst hab)
            have hy := π.injective (congrArg Prod.snd hab)
            exact Prod.ext (Prod.mk.inj hx).2 (Prod.mk.inj hy).2
          · have hx := π.injective (congrArg Prod.fst hab)
            simp at hx
          · have hx := π.injective (congrArg Prod.fst hab)
            simp at hx
          · have hx := π.injective (congrArg Prod.fst hab)
            have hy := π.injective (congrArg Prod.snd hab)
            exact Prod.ext (Prod.mk.inj hy).2 (Prod.mk.inj hx).2
        · simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          rcases hq with ⟨hlt, hbne, hine⟩
          cases hbu : (π.symm q.1).1 <;> cases hbv : (π.symm q.2).1
          · rw [hbu, hbv] at hbne; exact False.elim (hbne rfl)
          · refine ⟨((π.symm q.1).2, (π.symm q.2).2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hine⟩, ?_⟩
            dsimp [g]
            have hx_eq : π (false, (π.symm q.1).2) = q.1 := by
              have : (false, (π.symm q.1).2) = π.symm q.1 := Prod.ext hbu.symm rfl
              rw [this, Equiv.apply_symm_apply]
            have hy_eq : π (true, (π.symm q.2).2) = q.2 := by
              have : (true, (π.symm q.2).2) = π.symm q.2 := Prod.ext hbv.symm rfl
              rw [this, Equiv.apply_symm_apply]
            rw [hx_eq, hy_eq, if_pos hlt]
          · refine ⟨((π.symm q.2).2, (π.symm q.1).2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hine.symm⟩, ?_⟩
            dsimp [g]
            have hx_eq : π (false, (π.symm q.2).2) = q.2 := by
              have : (false, (π.symm q.2).2) = π.symm q.2 := Prod.ext hbv.symm rfl
              rw [this, Equiv.apply_symm_apply]
            have hy_eq : π (true, (π.symm q.1).2) = q.1 := by
              have : (true, (π.symm q.1).2) = π.symm q.1 := Prod.ext hbu.symm rfl
              rw [this, Equiv.apply_symm_apply]
            rw [hx_eq, hy_eq]
            have hnot : ¬ q.1.val < q.2.val := by omega
            rw [if_neg hnot]
          · rw [hbu, hbv] at hbne; exact False.elim (hbne rfl)
      have hnPlus_le_cost : nPlus.card ≤ cost false P := by
        let f : Fin (2 * n) × Fin (2 * n) → Bool × Fin n × Fin n := fun p =>
          ((π.symm p.1).1, (π.symm p.1).2, (π.symm p.2).2)
        let S_pins : Finset (Bool × Fin n × Fin n) :=
          Finset.univ.filter (fun t : Bool × Fin n × Fin n => t.2.2 ∈ (P t.1 t.2.1).erase t.2.1)
        have hS_card : S_pins.card = cost false P := by
          simp only [cost, Bool.false_eq_true, ite_false]
          rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
          have hs_b : ∀ b0 : Bool,
              (∑ x : Fin n × Fin n, if x.2 ∈ (P b0 x.1).erase x.1 then 1 else 0) =
              ∑ i : Fin n, ((P b0 i).erase i).card := by
            intro b0
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl; intro i _
            rw [← Finset.card_filter]
            congr 1; ext j; simp
          rw [hs_b true, hs_b false, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _; omega
        have hmap : ∀ p ∈ nPlus, f p ∈ S_pins := by
          intro p hp
          simp only [nPlus, active, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rcases hp with ⟨⟨hlt, hbne, hine⟩, hT1_eq⟩
          have hnotE : ¬ E (π.symm p.1) (π.symm p.2) := by
            intro hE
            have := hπ _ _ hE
            simp only [Equiv.apply_symm_apply] at this
            omega
          have hmemM : (π.symm p.2).2 ∈ M (π.symm p.1).1 (π.symm p.1).2 := by
            dsimp [T, sreal, smat] at hT1_eq
            cases hbu : (π.symm p.1).1 <;> cases hbv : (π.symm p.2).1
            · rw [hbu, hbv] at hbne; exact False.elim (hbne rfl)
            · simp only [hbu, hbv, and_self, ite_true] at hT1_eq
              by_contra hnm
              simp [hine, hnm] at hT1_eq
              norm_num at hT1_eq
            · simp only [hbu, hbv, and_self, ite_false, ite_true] at hT1_eq
              have hne' : (π.symm p.2).2 ≠ (π.symm p.1).2 := hine.symm
              by_contra hnm
              have hmemF : (π.symm p.1).2 ∈ M false (π.symm p.2).2 :=
                (hMfits_sat (π.symm p.2).2 (π.symm p.1).2 hne').mpr hnm
              simp [hne', hmemF] at hT1_eq
              norm_num at hT1_eq
            · rw [hbu, hbv] at hbne; exact False.elim (hbne rfl)
          have hinP : (π.symm p.2).2 ∈ P (π.symm p.1).1 (π.symm p.1).2 := by
            by_contra hnp
            exact hnotE ⟨hbne, hine, hmemM, hnp⟩
          simp only [S_pins, f, Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and]
          exact ⟨hine.symm, hinP⟩
        have hinj : ∀ a ∈ nPlus, ∀ b ∈ nPlus, f a = f b → a = b := by
          intro a ha b hb hab
          simp only [nPlus, active, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have hf1 : (π.symm a.1).1 = (π.symm b.1).1 := congrArg (fun x : Bool × Fin n × Fin n => x.1) hab
          have hf2 : (π.symm a.1).2 = (π.symm b.1).2 := congrArg (fun x : Bool × Fin n × Fin n => x.2.1) hab
          have hf3 : (π.symm a.2).2 = (π.symm b.2).2 := congrArg (fun x : Bool × Fin n × Fin n => x.2.2) hab
          have ha1 : π.symm a.1 = π.symm b.1 := Prod.ext hf1 hf2
          have ha2_fst : (π.symm a.2).1 = (π.symm b.2).1 := by
            have ha' := ha.1.2.1
            have hb' := hb.1.2.1
            rw [← hf1] at hb'
            cases h1 : (π.symm a.1).1 <;> cases h2 : (π.symm a.2).1 <;> cases h3 : (π.symm b.2).1 <;>
              first
              | exact rfl
              | (exfalso; simp only [h1, h2, h3, Bool.false_eq_true, Bool.true_eq_false] at ha' hb';
                  first | exact ha' rfl | exact hb' rfl)
          have ha2 : π.symm a.2 = π.symm b.2 := Prod.ext ha2_fst hf3
          exact Prod.ext (π.symm.injective ha1) (π.symm.injective ha2)
        rw [← hS_card]
        exact Finset.card_le_card_of_injOn f hmap hinj
      rw [hsum_eq_diff] at hbis
      have hneg_le_abs : -(nPlus.card : ℝ) + (nMinus.card : ℝ) ≤ |(nPlus.card : ℝ) - (nMinus.card : ℝ)| := by
        have := neg_le_abs ((nPlus.card : ℝ) - (nMinus.card : ℝ))
        linarith
      have htot_real : (nPlus.card : ℝ) + (nMinus.card : ℝ) = ((2 * n : Nat) : ℝ) * (d : ℝ) := by
        have : nPlus.card + nMinus.card = (2 * n) * d := htot_nat
        exact_mod_cast this
      have hcost_real : (nPlus.card : ℝ) ≤ (cost false P : ℝ) := Nat.cast_le.mpr hnPlus_le_cost
      have hreal : (2 : ℝ) * ((2 * n : Nat) : ℝ) * (d : ℝ) ≤
          4 * (cost false P : ℝ) + ((2 * n : Nat) : ℝ) * ((k : ℝ) * (z : ℝ) + ((b - 1 : Nat) : ℝ)) := by
        linarith
      exact_mod_cast hreal

end PEqualNP.Outside.L_lib_1962

theorem PEqualNP.Outside.L_lib_1962 : (∀ n : Nat, 1 ≤ n →
  let fits := fun (M : Bool → Fin n → Finset (Fin n)) =>
    ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)
  let makes := fun (M : Bool → Fin n → Finset (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n) C ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
      (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))
  let shallow := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (h : Nat) =>
    ∃ level : Nat → Nat, (∀ w < 2*n, level w = 0) ∧
      ∀ j < C.size, level (2*n+j) ≤ h ∧
        ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2*n+j)
  ∀ t h : Nat, 1 ≤ t →
    let d := 2*t+1
    n = 2*d+1 → d+1 ≤ 2^h →
    let valid := fun (M : Bool → Fin n → Finset (Fin n)) =>
      (∀ b i, i ∈ M b i ∧ (M b i).card ≤ d+1) ∧ fits M ∧
        ∃ C, makes M C ∧ shallow C h
    let lost := fun (M B : Bool → Fin n → Finset (Fin n)) =>
      Finset.univ.sum (fun i : Fin n =>
        (M false i \ B false i).card + (M true i \ B true i).card)
    let near := fun (M : Bool → Fin n → Finset (Fin n))
        (F : Finset (Bool → Fin n → Finset (Fin n))) =>
      ∀ B, B ∈ F ↔ valid B ∧ lost M B = 4
    let allowed := fun (c : Bool) (M : Bool → Fin n → Finset (Fin n)) =>
      valid M ∧ (c = true → M false = M true)
    let pins := fun (P M : Bool → Fin n → Finset (Fin n)) => ∀ b i, P b i ⊆ M b i
    let defines := fun (c : Bool) (P M : Bool → Fin n → Finset (Fin n)) =>
      pins P M ∧ ∀ B, allowed c B → pins P B → B = M
    let cost := fun (c : Bool) (P : Bool → Fin n → Finset (Fin n)) =>
      Finset.univ.sum (fun i : Fin n =>
        if c then ((P false i ∪ P true i).erase i).card
        else ((P false i).erase i).card + ((P true i).erase i).card)
    ∀ c M, allowed c M → ∀ F, near M F → ∀ e : Nat, F.card = (n.choose 2)*t*(t+1)+e →
      let m := if c then n else 2*n
      (∃ Q, defines c Q M ∧ 2*cost c Q ≤ m*d) ∧
      ∀ P, defines c P M → ∀ k b z : Nat, m ≤ 2^k*b →
        n ≤ z^2 → 32*e ≤ (z^2-n)^2 →
        2*m*d ≤ 4*cost c P + m*(k*z+(b-1))) :=
  PEqualNP.Outside.L_lib_1962.main_proof
