import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1690_aux

open Classical
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Represents

private def stepWires (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private lemma foldl_step_len (gs : List Gate) (w : List Bool) :
    (gs.foldl stepWires w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, stepWires, List.length_append, List.length_cons, List.length_nil]
    omega

private lemma foldl_step_prefix (gs : List Gate) (w : List Bool) {i : Nat} (hi : i < w.length) :
    (gs.foldl stepWires w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hi' : i < (stepWires w g).length := by simp [stepWires]; omega
    rw [ih (stepWires w g) hi']
    rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hi]
    simp only [stepWires]
    exact List.getElem_append_left hi

private lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepWires x := rfl

private lemma wires_len (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.size := by
  exact foldl_step_len C.gates x

private lemma wires_getD_input (C : Circuit) (x : List Bool) {i : Nat} (hi : i < x.length) :
    (C.wires x).getD i false = x.getD i false :=
  foldl_step_prefix C.gates x hi

private lemma wires_getD_gate (C : Circuit) (x : List Bool) {j : Nat} (hj : j < C.size)
    (hback : ∀ u ∈ (gateAt C j).inputs, u < x.length + j) :
    (C.wires x).getD (x.length + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun u => (C.wires x).getD u false) := by
  have hj' : j < C.gates.length := hj
  have hsplit : C.gates = C.gates.take j ++ [C.gates[j]] ++ C.gates.drop (j + 1) := by
    have h1 := (List.take_append_drop j C.gates).symm
    have h2 : C.gates.drop j = C.gates[j] :: C.gates.drop (j + 1) := List.drop_eq_getElem_cons hj'
    rw [h2] at h1
    simp at h1 ⊢
  have hgate : gateAt C j = C.gates[j] := by
    unfold gateAt
    rw [List.getD_eq_getElem _ _ hj']
  set pre := C.gates.take j
  set suf := C.gates.drop (j + 1)
  have hpre_len : pre.length = j := List.length_take_of_le (Nat.le_of_lt hj')
  set w0 := pre.foldl stepWires x
  have hw0_len : w0.length = x.length + j := by
    rw [foldl_step_len, hpre_len]
  set w1 := stepWires w0 (C.gates[j])
  have hw1_len : w1.length = x.length + j + 1 := by
    simp [w1, stepWires, hw0_len]
  have hw_eq : C.wires x = suf.foldl stepWires w1 := by
    rw [wires_eq_foldl, hsplit, List.foldl_append, List.foldl_append]
    rfl
  rw [hw_eq, foldl_step_prefix suf w1 (by omega)]
  have hget : w1.getD (x.length + j) false =
      (C.gates[j]).op.eval ((C.gates[j]).inputs.map fun u => w0.getD u false) := by
    have hlt : x.length + j < w1.length := by omega
    rw [List.getD_eq_getElem _ _ hlt]
    simp only [w1, stepWires]
    rw [List.getElem_append_right (by omega : w0.length ≤ x.length + j)]
    have hsub : x.length + j - w0.length = 0 := by omega
    simp [hsub]
  rw [hget, hgate]
  congr 1
  apply List.map_congr_left
  intro u hu
  rw [hgate] at hback
  have hult : u < w0.length := by rw [hw0_len]; exact hback u hu
  have hult1 : u < w1.length := by omega
  rw [foldl_step_prefix suf w1 hult1]
  rw [List.getD_eq_getElem _ _ hult1, List.getD_eq_getElem _ _ hult]
  simp only [w1, stepWires]
  exact (List.getElem_append_left hult).symm

private def unitVec (m : Nat) (u : Fin m) : List Bool :=
  List.ofFn (fun h : Fin m => decide (h = u))

private lemma unitVec_len (m : Nat) (u : Fin m) : (unitVec m u).length = m := by
  simp [unitVec]

private lemma unitVec_getD (m : Nat) (u : Fin m) {i : Nat} (hi : i < m) :
    (unitVec m u).getD i false = decide (i = u.val) := by
  have hi' : i < (unitVec m u).length := by rw [unitVec_len]; exact hi
  rw [List.getD_eq_getElem _ _ hi']
  simp only [unitVec, List.getElem_ofFn, Fin.ext_iff]

private lemma oneEach_len {n : Nat} (i j : Fin n) : (oneEach i j).length = n + n := by
  simp [oneEach]

private lemma oneEach_getD {n : Nat} (i j : Fin n) {w : Nat} (hw : w < n + n) :
    (oneEach i j).getD w false = decide (w = i.val ∨ w = n + j.val) := by
  unfold oneEach
  have hw' : w < (List.ofFn (fun i' : Fin n => decide (i' = i)) ++
      List.ofFn (fun j' : Fin n => decide (j' = j))).length := by simp; omega
  rw [List.getD_eq_getElem _ _ hw']
  by_cases hwn : w < n
  · rw [List.getElem_append_left (by simp [hwn])]
    simp only [List.getElem_ofFn, Fin.ext_iff]
    by_cases hwi : w = i.val
    · simp [hwi]
    · have hne : w ≠ n + j.val := by omega
      simp [hwi, hne]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_ofFn, List.getElem_ofFn, Fin.ext_iff]
    have hne : w ≠ i.val := by omega
    by_cases hwj : w = n + j.val
    · have _hsub : w - n = j.val := by omega
      simp [hwj]
    · have hsub : w - n ≠ j.val := by omega
      simp [hne, hwj, hsub]

private def IsPureOr (m : Nat) (C : Circuit) : Prop :=
  ReadsBack m C ∧ ∀ g ∈ C.gates, g.op = .or ∧ g.inputs.length = 2

private lemma pureOr_gate {m : Nat} {C : Circuit} (hP : IsPureOr m C) {j : Nat} (hj : j < C.size) :
    (gateAt C j).op = .or ∧ (gateAt C j).inputs.length = 2 := by
  have hj' : j < C.gates.length := hj
  have hmem : gateAt C j ∈ C.gates := by
    unfold gateAt
    rw [List.getD_eq_getElem _ _ hj']
    exact List.getElem_mem hj'
  exact hP.2 _ hmem

private inductive OrReach (m : Nat) (C : Circuit) : Nat → Nat → Prop where
  | refl (w : Nat) : OrReach m C w w
  | step {u j w : Nat} (hj : j < C.size) (hu : u ∈ (gateAt C j).inputs)
      (hr : OrReach m C (m + j) w) : OrReach m C u w

private lemma orReach_trans {m : Nat} {C : Circuit} {a b c : Nat}
    (h1 : OrReach m C a b) (h2 : OrReach m C b c) : OrReach m C a c := by
  induction h1 with
  | refl _ => exact h2
  | step hj hu _ ih => exact OrReach.step hj hu (ih h2)

private lemma orReach_le {m : Nat} {C : Circuit} (hRB : ReadsBack m C) {u w : Nat}
    (hr : OrReach m C u w) : u ≤ w := by
  induction hr with
  | refl _ => exact le_rfl
  | step hj hu _ ih =>
    have hlt := hRB _ hj _ hu
    omega

private lemma orReach_iff_step {m : Nat} {C : Circuit} (_hRB : ReadsBack m C) {u w : Nat} :
    OrReach m C u w ↔
      u = w ∨ ∃ j < C.size, u ∈ (gateAt C j).inputs ∧ OrReach m C (m + j) w := by
  constructor
  · intro hr
    cases hr with
    | refl _ => exact Or.inl rfl
    | step hj hu hr' => exact Or.inr ⟨_, hj, hu, hr'⟩
  · rintro (rfl | ⟨j, hj, hu, hr'⟩)
    · exact OrReach.refl _
    · exact OrReach.step hj hu hr'

private lemma orReach_to_gate_iff {m : Nat} {C : Circuit} (hRB : ReadsBack m C)
    {u j : Nat} (hj : j < C.size) (huj : u < m + j) :
    OrReach m C u (m + j) ↔ ∃ v ∈ (gateAt C j).inputs, OrReach m C u v := by
  constructor
  · have hgen : ∀ {u w : Nat}, OrReach m C u w → w = m + j → u < m + j →
        ∃ v ∈ (gateAt C j).inputs, OrReach m C u v := by
      intro u w hr
      induction hr with
      | refl _ => intro h1 h2; omega
      | step hj' hu hr' ih =>
        rename_i a j' b
        intro hb _
        subst hb
        have hle := orReach_le hRB hr'
        by_cases hjeq : j' = j
        · subst hjeq; exact ⟨a, hu, OrReach.refl a⟩
        · rcases ih rfl (by omega) with ⟨v, hv, hrv⟩
          exact ⟨v, hv, OrReach.step hj' hu hrv⟩
    exact fun hr => hgen hr rfl huj
  · rintro ⟨v, hv, hrv⟩
    exact orReach_trans hrv (OrReach.step hj hv (OrReach.refl _))

private lemma pureOr_eval_iff {m : Nat} {C : Circuit} (hP : IsPureOr m C)
    (x : List Bool) (hx : x.length = m) :
    ∀ w < m + C.size,
      (C.wires x).getD w false = true ↔
        ∃ u : Fin m, x.getD u.val false = true ∧ OrReach m C u.val w := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw
    by_cases hwm : w < m
    · rw [wires_getD_input C x (by omega)]
      constructor
      · intro htrue
        exact ⟨⟨w, hwm⟩, htrue, OrReach.refl w⟩
      · rintro ⟨u, hu, hr⟩
        have hle := orReach_le hP.1 hr
        cases hr with
        | refl _ => exact hu
        | step hj hmem hr' =>
          have hle2 := orReach_le hP.1 hr'
          omega
    · set j := w - m
      have hj : j < C.size := by omega
      have hweq : w = m + j := by omega
      rw [hweq]
      have hgate_back : ∀ u ∈ (gateAt C j).inputs, u < x.length + j := by
        intro u hu; rw [hx]; exact hP.1 j hj u hu
      have hgw := wires_getD_gate C x hj hgate_back
      rw [hx] at hgw
      rw [hgw, (pureOr_gate hP hj).1]
      simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, hvtrue⟩
        have hvlt : v < m + j := hP.1 j hj v hv
        rw [ih v (by omega) (by omega)] at hvtrue
        rcases hvtrue with ⟨u, hu, hru⟩
        exact ⟨u, hu, orReach_trans hru (OrReach.step hj hv (OrReach.refl _))⟩
      · rintro ⟨u, hu, hru⟩
        have hult : u.val < m + j := by omega
        rw [orReach_to_gate_iff hP.1 hj hult] at hru
        rcases hru with ⟨v, hv, hruv⟩
        have hvlt : v < m + j := hP.1 j hj v hv
        refine ⟨true, ⟨v, hv, ?_⟩, rfl⟩
        rw [ih v (by omega) (by omega)]
        exact ⟨u, hu, hruv⟩

private lemma pureOr_unit_iff {m : Nat} {C : Circuit} (hP : IsPureOr m C)
    (u : Fin m) {w : Nat} (hw : w < m + C.size) :
    (C.wires (unitVec m u)).getD w false = true ↔ OrReach m C u.val w := by
  rw [pureOr_eval_iff hP (unitVec m u) (unitVec_len m u) w hw]
  constructor
  · rintro ⟨u', hu', hr⟩
    rw [unitVec_getD m u u'.isLt] at hu'
    have heq : u'.val = u.val := by simpa using hu'
    rwa [heq] at hr
  · intro hr
    refine ⟨u, ?_, hr⟩
    rw [unitVec_getD m u u.isLt]; simp

private lemma pureOr_eval_iff_unit {m : Nat} {C : Circuit} (hP : IsPureOr m C)
    (x : List Bool) (hx : x.length = m) {w : Nat} (hw : w < m + C.size) :
    (C.wires x).getD w false = true ↔
      ∃ u : Fin m, x.getD u.val false = true ∧ (C.wires (unitVec m u)).getD w false = true := by
  rw [pureOr_eval_iff hP x hx w hw]
  constructor
  · rintro ⟨u, hu, hr⟩; exact ⟨u, hu, (pureOr_unit_iff hP u hw).mpr hr⟩
  · rintro ⟨u, hu, hv⟩; exact ⟨u, hu, (pureOr_unit_iff hP u hw).mp hv⟩

private def OrBld (r : Nat) : Type :=
  { C : Circuit // IsPureOr r C }

private def OrBld.empty (r : Nat) : OrBld r :=
  ⟨⟨[], 0⟩, ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩⟩

private def OrBld.addOr {r : Nat} (B : OrBld r) (u v : Nat)
    (hu : u < r + B.1.size) (hv : v < r + B.1.size) : OrBld r :=
  ⟨⟨B.1.gates ++ [(⟨.or, [u, v]⟩ : Gate)], 0⟩, by
    refine ⟨?_, ?_⟩
    · intro j hj w hw
      have hlen : (B.1.gates ++ [(⟨.or, [u, v]⟩ : Gate)]).length = B.1.size + 1 := by
        simp [Circuit.size]
      have hj' : j < B.1.size + 1 := by simpa [Circuit.size] using hj
      unfold gateAt at hw
      rw [List.getD_eq_getElem _ _ (by omega : j < (B.1.gates ++ [(⟨.or, [u, v]⟩ : Gate)]).length)] at hw
      by_cases hlt : j < B.1.size
      · rw [List.getElem_append_left hlt] at hw
        have hw' : w ∈ (gateAt B.1 j).inputs := by
          unfold gateAt; rw [List.getD_eq_getElem _ _ hlt]; exact hw
        exact B.2.1 j hlt w hw'
      · have hjeq : j = B.1.size := by omega
        rw [List.getElem_append_right (by unfold Circuit.size at hjeq; omega)] at hw
        have hsub : j - B.1.gates.length = 0 := by unfold Circuit.size at hjeq; omega
        simp only [hsub, List.getElem_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> omega
    · intro g hg
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with h1 | rfl
      · exact B.2.2 g h1
      · exact ⟨rfl, rfl⟩⟩

private lemma OrBld.addOr_size {r : Nat} (B : OrBld r) (u v : Nat) (hu) (hv) :
    (B.addOr u v hu hv).1.size = B.1.size + 1 := by
  simp [OrBld.addOr, Circuit.size]

private lemma OrBld.addOr_val_old {r : Nat} (B : OrBld r) (u v : Nat) (hu) (hv)
    (x : List Bool) (hx : x.length = r) {w : Nat} (hw : w < r + B.1.size) :
    ((B.addOr u v hu hv).1.wires x).getD w false = (B.1.wires x).getD w false := by
  have h1 : (B.addOr u v hu hv).1.wires x = [⟨.or, [u, v]⟩].foldl stepWires (B.1.wires x) := by
    simp [wires_eq_foldl, OrBld.addOr, List.foldl_append]
  rw [h1]
  apply foldl_step_prefix
  rw [wires_len, hx]; exact hw

private lemma OrBld.addOr_val_new {r : Nat} (B : OrBld r) (u v : Nat) (hu) (hv)
    (x : List Bool) (hx : x.length = r) :
    ((B.addOr u v hu hv).1.wires x).getD (r + B.1.size) false =
      ((B.1.wires x).getD u false || (B.1.wires x).getD v false) := by
  set B' := B.addOr u v hu hv
  have hj : B.1.size < B'.1.size := by rw [OrBld.addOr_size]; omega
  have hback : ∀ w ∈ (gateAt B'.1 B.1.size).inputs, w < x.length + B.1.size := by
    rw [hx]; exact B'.2.1 B.1.size hj
  have hgw := wires_getD_gate B'.1 x hj hback
  rw [hx] at hgw
  have hget : gateAt B'.1 B.1.size = ⟨.or, [u, v]⟩ := by
    unfold gateAt
    dsimp only [B', OrBld.addOr]
    rw [List.getD_eq_getElem _ _ (by simp [Circuit.size])]
    change (B.1.gates ++ [⟨.or, [u, v]⟩])[B.1.gates.length]'(by simp) = _
    rw [List.getElem_append_right (le_refl B.1.gates.length)]
    simp
  rw [hgw, hget]
  simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
  rw [OrBld.addOr_val_old B u v hu hv x hx hu, OrBld.addOr_val_old B u v hu hv x hx hv]

private def ExtendsOr {r : Nat} (B₁ B₂ : OrBld r) : Prop :=
  ∃ ext : List Gate, B₂.1.gates = B₁.1.gates ++ ext

private lemma ExtendsOr.refl {r : Nat} (B : OrBld r) : ExtendsOr B B :=
  ⟨[], by simp⟩

private lemma ExtendsOr.trans {r : Nat} {A B C : OrBld r}
    (h1 : ExtendsOr A B) (h2 : ExtendsOr B C) : ExtendsOr A C := by
  rcases h1 with ⟨e1, he1⟩
  rcases h2 with ⟨e2, he2⟩
  exact ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩

private lemma ExtendsOr.size_le {r : Nat} {A B : OrBld r} (h : ExtendsOr A B) :
    A.1.size ≤ B.1.size := by
  rcases h with ⟨e, he⟩
  simp [Circuit.size, he]

private lemma ExtendsOr.val_eq {r : Nat} {A B : OrBld r} (h : ExtendsOr A B)
    (x : List Bool) (hx : x.length = r) {w : Nat} (hw : w < r + A.1.size) :
    (B.1.wires x).getD w false = (A.1.wires x).getD w false := by
  rcases h with ⟨e, he⟩
  have h1 : B.1.wires x = e.foldl stepWires (A.1.wires x) := by
    simp [wires_eq_foldl, he, List.foldl_append]
  rw [h1]
  apply foldl_step_prefix
  rw [wires_len, hx]; exact hw

private lemma OrBld.addOr_extends {r : Nat} (B : OrBld r) (u v : Nat) (hu) (hv) :
    ExtendsOr B (B.addOr u v hu hv) := ⟨[⟨.or, [u, v]⟩], rfl⟩

private lemma orBld_fold_nonempty {r : Nat} (B₀ : OrBld r) :
    ∀ (L : List Nat), L ≠ [] → (∀ w ∈ L, w < r + B₀.1.size) →
      ∃ (B : OrBld r) (outW : Nat),
        ExtendsOr B₀ B ∧
        B.1.size = B₀.1.size + (L.length - 1) ∧
        outW < r + B.1.size ∧
        ∀ (x : List Bool), x.length = r →
          ((B.1.wires x).getD outW false = true ↔ ∃ w ∈ L, (B₀.1.wires x).getD w false = true) := by
  intro L
  induction L with
  | nil => intro hne; exact absurd rfl hne
  | cons a tl ih =>
    intro _ hlt
    cases tl with
    | nil =>
      refine ⟨B₀, a, ExtendsOr.refl B₀, by simp, hlt a (by simp), fun x _ => ?_⟩
      simp
    | cons b tl2 =>
      have hne' : b :: tl2 ≠ [] := List.cons_ne_nil _ _
      have hlt' : ∀ w ∈ b :: tl2, w < r + B₀.1.size := fun w hw => hlt w (List.mem_cons_of_mem a hw)
      rcases ih hne' hlt' with ⟨B₁, w₁, hext₁, hsz₁, hw₁_lt, hw₁_val⟩
      have ha_lt : a < r + B₁.1.size := by have := hext₁.size_le; have := hlt a (by simp); omega
      let B₂ := B₁.addOr a w₁ ha_lt hw₁_lt
      refine ⟨B₂, r + B₁.1.size, hext₁.trans (B₁.addOr_extends a w₁ ha_lt hw₁_lt), ?_, ?_, fun x hx => ?_⟩
      · rw [OrBld.addOr_size, hsz₁]; simp; omega
      · rw [OrBld.addOr_size]; omega
      · rw [OrBld.addOr_val_new B₁ a w₁ ha_lt hw₁_lt x hx]
        rw [Bool.or_eq_true, hext₁.val_eq x hx (hlt a (by simp)), hw₁_val x hx]
        simp only [List.mem_cons]
        constructor
        · rintro (ha | ⟨w, hw, hwt⟩)
          · exact ⟨a, Or.inl rfl, ha⟩
          · exact ⟨w, Or.inr hw, hwt⟩
        · rintro ⟨w, (rfl | hw), hwt⟩
          · exact Or.inl hwt
          · exact Or.inr ⟨w, hw, hwt⟩

private lemma trimPureOr {m r : Nat} {C : Circuit} (hP : IsPureOr m C)
    (taps : Fin r → Nat) (htaps : ∀ y, taps y < m + C.size) :
    ∃ (C' : Circuit) (taps' : Fin r → Nat),
      IsPureOr m C' ∧
      C'.size ≤ C.size ∧
      (∀ y, taps' y < m + C'.size) ∧
      (∀ j < C'.size, ∃ y : Fin r, OrReach m C' (m + j) (taps' y)) ∧
      (∀ (u : Fin m) (y : Fin r), OrReach m C' u.val (taps' y) ↔ OrReach m C u.val (taps y)) := by
  let live (j : Nat) : Bool := decide (∃ y : Fin r, OrReach m C (m + j) (taps y))
  let liveIdxs : List Nat := (List.range C.size).filter live
  have hlive_lt : ∀ j ∈ liveIdxs, j < C.size := by
    intro j hj; simp [liveIdxs] at hj; exact hj.1
  have hlive_nd : liveIdxs.Nodup := List.Nodup.filter _ List.nodup_range
  have hlive_sorted : liveIdxs.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have hlive_mem : ∀ j, j ∈ liveIdxs ↔ j < C.size ∧ ∃ y : Fin r, OrReach m C (m + j) (taps y) := by
    intro j; simp [liveIdxs, live]
  have hlive_len : liveIdxs.length ≤ C.size := by
    calc liveIdxs.length ≤ (List.range C.size).length := List.length_filter_le _ _
      _ = C.size := List.length_range
  let posOf (j : Nat) : Nat := liveIdxs.idxOf j
  have hpos_lt : ∀ {j : Nat}, j ∈ liveIdxs → posOf j < liveIdxs.length :=
    fun hj => List.idxOf_lt_length_of_mem hj
  have hget_pos : ∀ {j : Nat} (hj : j ∈ liveIdxs), liveIdxs[posOf j]'(hpos_lt hj) = j :=
    fun hj => List.getElem_idxOf (hpos_lt hj)
  have hpos_mono : ∀ {a b : Nat}, a ∈ liveIdxs → b ∈ liveIdxs → a < b → posOf a < posOf b := by
    intro a b ha hb hab
    have hpa := hpos_lt ha
    have hpb := hpos_lt hb
    by_contra hge
    have hle : posOf b ≤ posOf a := by omega
    by_cases heq : posOf b = posOf a
    · have h1 := hget_pos ha
      have h2 := hget_pos hb
      have h3 : liveIdxs[posOf a]'hpa = liveIdxs[posOf b]'hpb := by congr 1; exact heq.symm
      rw [h1, h2] at h3; omega
    · have hlt : posOf b < posOf a := by omega
      have hrel := List.pairwise_iff_getElem.mp hlive_sorted (posOf b) (posOf a) hpb hpa hlt
      rw [hget_pos hb, hget_pos ha] at hrel
      omega
  let mapW (w : Nat) : Nat := if w < m then w else m + posOf (w - m)
  let C' : Circuit :=
    { gates := liveIdxs.map (fun j => ⟨.or, (gateAt C j).inputs.map mapW⟩), output := 0 }
  let taps' : Fin r → Nat := fun y => mapW (taps y)
  have hsz' : C'.size = liveIdxs.length := by simp [C', Circuit.size]
  have hgate' : ∀ {k : Nat} (hk : k < C'.size),
      gateAt C' k = ⟨.or, (gateAt C (liveIdxs[k]'(by rw [← hsz']; exact hk))).inputs.map mapW⟩ := by
    intro k hk
    conv_lhs => unfold gateAt
    dsimp only [C']
    have hk' : k < liveIdxs.length := by rw [← hsz']; exact hk
    rw [List.getD_eq_getElem _ _ (by simp [hk']), List.getElem_map]
  have hpos_get : ∀ {k : Nat} (hk : k < liveIdxs.length), posOf (liveIdxs[k]'hk) = k := by
    intro k hk
    have hmem : liveIdxs[k]'hk ∈ liveIdxs := List.getElem_mem hk
    have h1 : liveIdxs[posOf (liveIdxs[k]'hk)]'(hpos_lt hmem) = liveIdxs[k]'hk := hget_pos hmem
    exact (List.Nodup.getElem_inj_iff hlive_nd).mp h1
  have hback_live : ∀ {j w : Nat}, j ∈ liveIdxs → w ∈ (gateAt C j).inputs →
      w < m ∨ (w - m) ∈ liveIdxs := by
    intro j w hj hw
    by_cases hwm : w < m
    · exact Or.inl hwm
    · right
      rcases (hlive_mem j).mp hj with ⟨hjlt, y, hry⟩
      have hwlt : w < m + j := hP.1 j hjlt w hw
      have hsub_lt : w - m < C.size := by omega
      have hweq : m + (w - m) = w := by omega
      rw [hlive_mem]
      refine ⟨hsub_lt, y, ?_⟩
      rw [hweq]
      exact OrReach.step hjlt hw hry
  have hP' : IsPureOr m C' := by
    refine ⟨?_, ?_⟩
    · intro k hk u hu
      rw [hgate' hk] at hu
      simp only [List.mem_map] at hu
      rcases hu with ⟨w, hw, rfl⟩
      have hk' : k < liveIdxs.length := by rw [← hsz']; exact hk
      set j := liveIdxs[k]'hk'
      have hj_mem : j ∈ liveIdxs := List.getElem_mem hk'
      have hj_lt : j < C.size := hlive_lt j hj_mem
      have hwlt : w < m + j := hP.1 j hj_lt w hw
      by_cases hwm : w < m
      · simp only [mapW, hwm, ↓reduceIte]; omega
      · simp only [mapW, hwm, ↓reduceIte]
        have hsub_mem : w - m ∈ liveIdxs := (hback_live hj_mem hw).resolve_left hwm
        have hsub_lt : w - m < j := by omega
        have hpk : posOf j = k := hpos_get hk'
        have hmono := hpos_mono hsub_mem hj_mem hsub_lt
        omega
    · intro g hg
      simp only [C', List.mem_map] at hg
      rcases hg with ⟨j, hj, rfl⟩
      exact ⟨rfl, by simp [(pureOr_gate hP (hlive_lt j hj)).2]⟩
  have htaps_live : ∀ y, taps y < m ∨ (taps y - m) ∈ liveIdxs := by
    intro y
    by_cases htm : taps y < m
    · exact Or.inl htm
    · right
      have hlt := htaps y
      rw [hlive_mem]
      refine ⟨by omega, y, ?_⟩
      have : m + (taps y - m) = taps y := by omega
      rw [this]; exact OrReach.refl _
  have htaps'_lt : ∀ y, taps' y < m + C'.size := by
    intro y
    dsimp only [taps', mapW]
    by_cases htm : taps y < m
    · simp only [htm, ↓reduceIte]; omega
    · simp only [htm, ↓reduceIte]
      have hmem := (htaps_live y).resolve_left htm
      have := hpos_lt hmem
      omega
  have hreach_fwd : ∀ {a b : Nat}, OrReach m C a b →
      (b < m ∨ (b - m) ∈ liveIdxs) → OrReach m C' (mapW a) (mapW b) := by
    intro a b hr
    induction hr with
    | refl _ => intro _; exact OrReach.refl _
    | step hj hu hr' ih =>
      rename_i a0 j0 b0
      intro hb_live
      have hj0_live : j0 ∈ liveIdxs := by
        rcases hb_live with hbm | hbm
        · have hle := orReach_le hP.1 hr'; omega
        · rcases (hlive_mem (b0 - m)).mp hbm with ⟨_, y, hry⟩
          have hbe : m + (b0 - m) = b0 := by
            have hle := orReach_le hP.1 hr'; omega
          rw [hbe] at hry
          exact (hlive_mem j0).mpr ⟨hj, y, orReach_trans hr' hry⟩
      have hpk : posOf j0 < C'.size := by rw [hsz']; exact hpos_lt hj0_live
      have hmap_mj : mapW (m + j0) = m + posOf j0 := by
        simp only [mapW, show ¬(m + j0 < m) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      have hmem' : mapW a0 ∈ (gateAt C' (posOf j0)).inputs := by
        rw [hgate' hpk]
        simp only [List.mem_map]
        refine ⟨a0, ?_, rfl⟩
        rw [hget_pos hj0_live]; exact hu
      have hrest := ih hb_live
      rw [hmap_mj] at hrest
      exact OrReach.step hpk hmem' hrest
  let unmapW (w : Nat) : Nat :=
    if w < m then w else if h : w - m < liveIdxs.length then m + liveIdxs[w - m]'h else w
  have hunmap_map : ∀ {w : Nat}, (w < m ∨ (w - m) ∈ liveIdxs) → unmapW (mapW w) = w := by
    intro w hw
    by_cases hwm : w < m
    · simp [mapW, unmapW, hwm]
    · have hmem := hw.resolve_left hwm
      have hlt := hpos_lt hmem
      simp only [mapW, hwm, ↓reduceIte, unmapW, show ¬(m + posOf (w - m) < m) by omega,
        Nat.add_sub_cancel_left, hlt, ↓reduceDIte, hget_pos hmem]
      omega
  have hreach_bwd : ∀ {a b : Nat}, OrReach m C' a b →
      b < m + C'.size → OrReach m C (unmapW a) (unmapW b) := by
    intro a b hr
    induction hr with
    | refl _ => intro _; exact OrReach.refl _
    | step hk hu hr' ih =>
      rename_i a0 k0 b0
      intro hb_lt
      have hk0 : k0 < liveIdxs.length := by rw [← hsz']; exact hk
      rw [hgate' hk] at hu
      simp only [List.mem_map] at hu
      rcases hu with ⟨w, hw, rfl⟩
      have hj_mem : liveIdxs[k0]'hk0 ∈ liveIdxs := List.getElem_mem hk0
      have hw_live := hback_live hj_mem hw
      rw [hunmap_map hw_live]
      have hrest := ih hb_lt
      have hunm : unmapW (m + k0) = m + liveIdxs[k0]'hk0 := by
        simp [unmapW, show ¬(m + k0 < m) by omega, hk0]
      rw [hunm] at hrest
      exact OrReach.step (hlive_lt _ hj_mem) hw hrest
  refine ⟨C', taps', hP', by omega, htaps'_lt, ?_, ?_⟩
  · intro k hk
    have hk' : k < liveIdxs.length := by rw [← hsz']; exact hk
    set j := liveIdxs[k]'hk'
    have hj_mem : j ∈ liveIdxs := List.getElem_mem hk'
    rcases (hlive_mem j).mp hj_mem with ⟨_, y, hry⟩
    refine ⟨y, ?_⟩
    have hfwd := hreach_fwd hry (htaps_live y)
    have hmap_mj : mapW (m + j) = m + k := by
      have hpk : posOf j = k := hpos_get hk'
      simp only [mapW, show ¬(m + j < m) by omega, ↓reduceIte, Nat.add_sub_cancel_left, hpk]
    rw [hmap_mj] at hfwd
    exact hfwd
  · intro u y
    constructor
    · intro hr'
      have hbwd := hreach_bwd hr' (htaps'_lt y)
      have hu1 : unmapW u.val = u.val := by simp [unmapW, u.isLt]
      have hy1 : unmapW (taps' y) = taps y := hunmap_map (htaps_live y)
      rw [hu1, hy1] at hbwd
      exact hbwd
    · intro hr
      have hfwd := hreach_fwd hr (htaps_live y)
      have hu1 : mapW u.val = u.val := by simp [mapW, u.isLt]
      rw [hu1] at hfwd
      exact hfwd

private lemma reverseOrDag {m r : Nat} {C : Circuit} (hP : IsPureOr m C)
    (taps : Fin r → Nat) (htaps : ∀ y, taps y < m + C.size)
    (hused : ∀ u : Fin m, ∃ y : Fin r, OrReach m C u.val (taps y)) :
    ∃ (D : Circuit) (outs : Fin m → Nat),
      IsPureOr r D ∧
      D.size + m ≤ C.size + r ∧
      (∀ u : Fin m, outs u < r + D.size) ∧
      ∀ (u : Fin m) (y : Fin r),
        (D.wires (unitVec r y)).getD (outs u) false = true ↔ OrReach m C u.val (taps y) := by
  rcases trimPureOr hP taps htaps with ⟨C', taps', hP', hsz', htaps', hlive', hreach_eq⟩
  have hused' : ∀ v < m + C'.size, ∃ y : Fin r, OrReach m C' v (taps' y) := by
    intro v hv
    by_cases hvm : v < m
    · rcases hused ⟨v, hvm⟩ with ⟨y, hy⟩
      exact ⟨y, (hreach_eq ⟨v, hvm⟩ y).mpr hy⟩
    · have hj : v - m < C'.size := by omega
      have hveq : m + (v - m) = v := by omega
      rw [← hveq]
      exact hlive' (v - m) hj
  set V := m + C'.size
  let tapList (v : Nat) : List Nat :=
    ((List.finRange r).filter (fun y => decide (taps' y = v))).map (fun y => y.val)
  let slot0List (v : Nat) : List Nat :=
    (List.range C'.size).filter (fun j => decide ((gateAt C' j).inputs.getD 0 (V + 1) = v))
  let slot1List (v : Nat) : List Nat :=
    (List.range C'.size).filter (fun j => decide ((gateAt C' j).inputs.getD 1 (V + 1) = v))
  have hgate_inputs_eq : ∀ j < C'.size,
      (gateAt C' j).inputs = [(gateAt C' j).inputs.getD 0 (V + 1), (gateAt C' j).inputs.getD 1 (V + 1)] := by
    intro j hj
    have hlen := (pureOr_gate hP' hj).2
    cases h : (gateAt C' j).inputs with
    | nil => rw [h] at hlen; simp at hlen
    | cons a tl =>
      cases tl with
      | nil => rw [h] at hlen; simp at hlen
      | cons b tl2 =>
        cases tl2 with
        | nil => simp
        | cons _ _ => rw [h] at hlen; simp at hlen
  have hmem_slots : ∀ {j v : Nat} (hj : j < C'.size),
      v ∈ (gateAt C' j).inputs ↔ j ∈ slot0List v ∨ j ∈ slot1List v := by
    intro j v hj
    have heq := hgate_inputs_eq j hj
    conv_lhs => rw [heq]
    simp only [slot0List, slot1List, List.mem_filter, List.mem_range, decide_eq_true_eq,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl ⟨hj, rfl⟩
      · exact Or.inr ⟨hj, rfl⟩
    · rintro (⟨_, h0⟩ | ⟨_, h1⟩)
      · exact Or.inl h0.symm
      · exact Or.inr h1.symm
  have hslot_gt : ∀ {v j : Nat}, (j ∈ slot0List v ∨ j ∈ slot1List v) → v < m + j ∧ j < C'.size := by
    intro v j h
    have hj : j < C'.size := by
      rcases h with h0 | h1
      · simp [slot0List] at h0; exact h0.1
      · simp [slot1List] at h1; exact h1.1
    have hmem : v ∈ (gateAt C' j).inputs := (hmem_slots hj).mpr h
    exact ⟨hP'.1 j hj v hmem, hj⟩
  have hdeg_pos : ∀ v < V,
      0 < (tapList v).length + (slot0List v).length + (slot1List v).length := by
    intro v hv
    rcases hused' v hv with ⟨y, hy⟩
    rw [orReach_iff_step hP'.1] at hy
    rcases hy with heq | ⟨j, hj, hmem, _⟩
    · have hmem_t : y.val ∈ tapList v := by
        simp only [tapList, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact ⟨y, heq.symm, rfl⟩
      have hpos : 0 < (tapList v).length := List.length_pos_of_mem hmem_t
      omega
    · rcases (hmem_slots hj).mp hmem with h0 | h1
      · have := List.length_pos_of_mem h0; omega
      · have := List.length_pos_of_mem h1; omega
  have hbuild : ∀ k ≤ V,
      ∃ (B : OrBld r) (revW : Nat → Nat),
        B.1.size =
          ∑ i ∈ Finset.range k,
            ((tapList (V - 1 - i)).length + (slot0List (V - 1 - i)).length +
              (slot1List (V - 1 - i)).length - 1) ∧
        ∀ v, V - k ≤ v → v < V →
          revW v < r + B.1.size ∧
          ∀ y : Fin r, (B.1.wires (unitVec r y)).getD (revW v) false = true ↔
            OrReach m C' v (taps' y) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨OrBld.empty r, fun _ => 0, by simp [OrBld.empty, Circuit.size], fun v h1 h2 => by omega⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨B, revW, hszB, hokB⟩
      set v := V - 1 - k
      have hv_lt : v < V := by omega
      have hgt_ok : ∀ j, (j ∈ slot0List v ∨ j ∈ slot1List v) →
          V - k ≤ m + j ∧ m + j < V := by
        intro j hj
        rcases hslot_gt hj with ⟨h1, h2⟩
        omega
      let L : List Nat :=
        tapList v ++ (slot0List v).map (fun j => revW (m + j)) ++
          (slot1List v).map (fun j => revW (m + j))
      have hL_len : L.length = (tapList v).length + (slot0List v).length + (slot1List v).length := by
        simp [L]; omega
      have hL_ne : L ≠ [] := by
        intro hnil
        have hpos := hdeg_pos v hv_lt
        rw [← hL_len, hnil] at hpos
        simp at hpos
      have hL_lt : ∀ w ∈ L, w < r + B.1.size := by
        intro w hw
        simp only [L, List.mem_append, List.mem_map] at hw
        rcases hw with (ht | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
        · simp only [tapList, List.mem_map, List.mem_filter] at ht
          rcases ht with ⟨y, _, rfl⟩
          have := y.isLt; omega
        · rcases hgt_ok j (Or.inl hj) with ⟨h1, h2⟩
          exact (hokB (m + j) h1 h2).1
        · rcases hgt_ok j (Or.inr hj) with ⟨h1, h2⟩
          exact (hokB (m + j) h1 h2).1
      rcases orBld_fold_nonempty B L hL_ne hL_lt with ⟨B', wv, hext, hsz', hwv_lt, hwv_val⟩
      let revW' : Nat → Nat := fun u => if u = v then wv else revW u
      refine ⟨B', revW', ?_, fun u hu1 hu2 => ?_⟩
      · rw [Finset.sum_range_succ, hsz', hszB, hL_len]
      · by_cases huv : u = v
        · rw [huv]
          refine ⟨by simp [revW']; exact hwv_lt, fun y => ?_⟩
          simp only [revW', ↓reduceIte]
          rw [hwv_val (unitVec r y) (unitVec_len r y)]
          rw [orReach_iff_step hP'.1]
          constructor
          · rintro ⟨w, hwL, hwtrue⟩
            simp only [L, List.mem_append, List.mem_map] at hwL
            rcases hwL with (ht | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
            · simp only [tapList, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
                decide_eq_true_eq] at ht
              rcases ht with ⟨y', hy', rfl⟩
              rw [wires_getD_input B.1 (unitVec r y) (by rw [unitVec_len]; exact y'.isLt),
                unitVec_getD r y y'.isLt] at hwtrue
              have hyy : y' = y := by ext; simpa using hwtrue
              rw [hyy] at hy'
              exact Or.inl hy'.symm
            · rcases hgt_ok j (Or.inl hj) with ⟨h1, h2⟩
              have hjlt : j < C'.size := (hslot_gt (Or.inl hj)).2
              have hreach := (hokB (m + j) h1 h2).2 y |>.mp hwtrue
              exact Or.inr ⟨j, hjlt, (hmem_slots hjlt).mpr (Or.inl hj), hreach⟩
            · rcases hgt_ok j (Or.inr hj) with ⟨h1, h2⟩
              have hjlt : j < C'.size := (hslot_gt (Or.inr hj)).2
              have hreach := (hokB (m + j) h1 h2).2 y |>.mp hwtrue
              exact Or.inr ⟨j, hjlt, (hmem_slots hjlt).mpr (Or.inr hj), hreach⟩
          · rintro (heq | ⟨j, hj, hmem, hreach⟩)
            · refine ⟨y.val, ?_, ?_⟩
              · simp only [L, List.mem_append, tapList, List.mem_map, List.mem_filter,
                  List.mem_finRange, true_and, decide_eq_true_eq]
                exact Or.inl (Or.inl ⟨y, heq.symm, rfl⟩)
              · rw [wires_getD_input B.1 (unitVec r y) (by rw [unitVec_len]; exact y.isLt),
                  unitVec_getD r y y.isLt]
                simp
            · rcases (hmem_slots hj).mp hmem with h0 | h1
              · rcases hgt_ok j (Or.inl h0) with ⟨ha, hb⟩
                refine ⟨revW (m + j), ?_, (hokB (m + j) ha hb).2 y |>.mpr hreach⟩
                simp only [L, List.mem_append, List.mem_map]
                exact Or.inl (Or.inr ⟨j, h0, rfl⟩)
              · rcases hgt_ok j (Or.inr h1) with ⟨ha, hb⟩
                refine ⟨revW (m + j), ?_, (hokB (m + j) ha hb).2 y |>.mpr hreach⟩
                simp only [L, List.mem_append, List.mem_map]
                exact Or.inr ⟨j, h1, rfl⟩
        · have hu_old : V - k ≤ u := by omega
          rcases hokB u hu_old hu2 with ⟨hult, huval⟩
          have hle := hext.size_le
          refine ⟨by simp [revW', huv]; omega, fun y => ?_⟩
          simp only [revW', huv, ↓reduceIte]
          rw [hext.val_eq (unitVec r y) (unitVec_len r y) hult]
          exact huval y
  rcases hbuild V le_rfl with ⟨B, revW, hszB, hokB⟩
  have hsum_deg :
      (∑ v ∈ Finset.range V, ((tapList v).length + (slot0List v).length + (slot1List v).length)) =
        r + 2 * C'.size := by
    have hsum_tap : (∑ v ∈ Finset.range V, (tapList v).length) = r := by
      have h1 : ∀ v, (tapList v).length = ((Finset.univ : Finset (Fin r)).filter (fun y => taps' y = v)).card := by
        intro v
        dsimp only [tapList]
        rw [List.length_map]
        have hnd : ((List.finRange r).filter (fun y => decide (taps' y = v))).Nodup :=
          List.Nodup.filter _ (List.nodup_finRange r)
        rw [← List.toFinset_card_of_nodup hnd]
        congr 1
        ext y
        simp
      simp_rw [h1]
      have hpart := Finset.card_eq_sum_card_fiberwise (f := taps')
        (s := (Finset.univ : Finset (Fin r))) (t := Finset.range V)
        (fun y _ => Finset.mem_range.mpr (htaps' y))
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      exact hpart.symm
    have hsum_slot0 : (∑ v ∈ Finset.range V, (slot0List v).length) = C'.size := by
      have h1 : ∀ v, (slot0List v).length =
          ((Finset.range C'.size).filter (fun j => (gateAt C' j).inputs.getD 0 (V + 1) = v)).card := by
        intro v
        dsimp only [slot0List]
        have hnd : ((List.range C'.size).filter (fun j => decide ((gateAt C' j).inputs.getD 0 (V + 1) = v))).Nodup :=
          List.Nodup.filter _ List.nodup_range
        rw [← List.toFinset_card_of_nodup hnd]
        congr 1; ext j; simp
      simp_rw [h1]
      have hmap : ∀ j ∈ Finset.range C'.size, (gateAt C' j).inputs.getD 0 (V + 1) ∈ Finset.range V := by
        intro j hj
        have hj' : j < C'.size := Finset.mem_range.mp hj
        have hmem : (gateAt C' j).inputs.getD 0 (V + 1) ∈ (gateAt C' j).inputs := by
          rw [hgate_inputs_eq j hj']; simp
        have hlt := hP'.1 j hj' _ hmem
        exact Finset.mem_range.mpr (by omega)
      have hpart := Finset.card_eq_sum_card_fiberwise hmap
      rw [Finset.card_range] at hpart
      exact hpart.symm
    have hsum_slot1 : (∑ v ∈ Finset.range V, (slot1List v).length) = C'.size := by
      have h1 : ∀ v, (slot1List v).length =
          ((Finset.range C'.size).filter (fun j => (gateAt C' j).inputs.getD 1 (V + 1) = v)).card := by
        intro v
        dsimp only [slot1List]
        have hnd : ((List.range C'.size).filter (fun j => decide ((gateAt C' j).inputs.getD 1 (V + 1) = v))).Nodup :=
          List.Nodup.filter _ List.nodup_range
        rw [← List.toFinset_card_of_nodup hnd]
        congr 1; ext j; simp
      simp_rw [h1]
      have hmap : ∀ j ∈ Finset.range C'.size, (gateAt C' j).inputs.getD 1 (V + 1) ∈ Finset.range V := by
        intro j hj
        have hj' : j < C'.size := Finset.mem_range.mp hj
        have hmem : (gateAt C' j).inputs.getD 1 (V + 1) ∈ (gateAt C' j).inputs := by
          rw [hgate_inputs_eq j hj']; simp
        have hlt := hP'.1 j hj' _ hmem
        exact Finset.mem_range.mpr (by omega)
      have hpart := Finset.card_eq_sum_card_fiberwise hmap
      rw [Finset.card_range] at hpart
      exact hpart.symm
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_tap, hsum_slot0, hsum_slot1]
    omega
  have hsum_rev :
      B.1.size + V =
        ∑ v ∈ Finset.range V, ((tapList v).length + (slot0List v).length + (slot1List v).length) := by
    have h1 : B.1.size =
        ∑ v ∈ Finset.range V, ((tapList v).length + (slot0List v).length + (slot1List v).length - 1) := by
      rw [hszB]
      exact Finset.sum_range_reflect (fun v => (tapList v).length + (slot0List v).length + (slot1List v).length - 1) V
    rw [h1]
    have h2 : V = ∑ _v ∈ Finset.range V, 1 := by simp
    conv_lhs => rhs; rw [h2]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    have hpos := hdeg_pos v (Finset.mem_range.mp hv)
    omega
  have hB_sz : B.1.size + m ≤ C.size + r := by omega
  refine ⟨B.1, fun u => revW u.val, B.2, hB_sz, fun u => (hokB u.val (by omega) (by omega)).1, fun u y => ?_⟩
  rw [(hokB u.val (by omega) (by omega)).2 y, hreach_eq u y]

private lemma suffix_leaf_bound {m : Nat} :
    ∀ (gs : List Gate),
      IsPureOr m ⟨gs, 0⟩ →
      ∀ (W : Finset Nat), (∀ w ∈ W, w < m + gs.length) →
        ((Finset.univ : Finset (Fin m)).filter (fun u => ∃ w ∈ W, OrReach m ⟨gs, 0⟩ u.val w)).card ≤
          W.card + gs.length := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ W hW
    have hsub : (Finset.univ : Finset (Fin m)).filter (fun u => ∃ w ∈ W, OrReach m ⟨[], 0⟩ u.val w) ⊆
        (Finset.univ : Finset (Fin m)).filter (fun u => u.val ∈ W) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rcases hu with ⟨w, hw, hr⟩
      cases hr with
      | refl _ => exact hw
      | step hj => simp [Circuit.size] at hj
    have hcard_le : ((Finset.univ : Finset (Fin m)).filter (fun u => u.val ∈ W)).card ≤ W.card := by
      have hinj : Set.InjOn (fun u : Fin m => u.val) ↑((Finset.univ : Finset (Fin m)).filter (fun u => u.val ∈ W)) :=
        fun _ _ _ _ h => Fin.ext h
      calc ((Finset.univ : Finset (Fin m)).filter (fun u => u.val ∈ W)).card
          = (((Finset.univ : Finset (Fin m)).filter (fun u => u.val ∈ W)).image (fun u => u.val)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ W.card := Finset.card_le_card (by intro x hx; simp at hx; rcases hx with ⟨u, hu, rfl⟩; exact hu)
    have := Finset.card_le_card hsub
    simp; omega
  | append_singleton gs g ih =>
    intro hP W hW
    set C1 : Circuit := ⟨gs ++ [g], 0⟩
    set C0 : Circuit := ⟨gs, 0⟩
    have hlen1 : C1.size = gs.length + 1 := by simp [C1, Circuit.size]
    have hlen1' : C1.gates.length = gs.length + 1 := hlen1
    have hP0 : IsPureOr m C0 := by
      refine ⟨?_, ?_⟩
      · intro j hj u hu
        have hj' : j < gs.length := hj
        have hj1 : j < C1.gates.length := by rw [hlen1']; omega
        have hgat : gateAt C1 j = gateAt C0 j := by
          unfold gateAt; dsimp only [C1, C0]
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hj',
            List.getElem_append_left hj']
        exact hP.1 j hj1 u (by rw [hgat]; exact hu)
      · intro g' hg'
        exact hP.2 g' (by dsimp only [C1]; exact List.mem_append_left _ hg')
    have hreach_eq : ∀ {a b : Nat}, b < m + gs.length → (OrReach m C1 a b ↔ OrReach m C0 a b) := by
      intro a b hb
      constructor
      · intro hr
        induction hr with
        | refl _ => exact OrReach.refl _
        | step hj hu hr' ih_r =>
          rename_i a0 j0 b0
          have hle := orReach_le hP.1 hr'
          have hj0 : j0 < gs.length := by omega
          have hgat : gateAt C1 j0 = gateAt C0 j0 := by
            unfold gateAt; dsimp only [C1, C0]
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hj0,
              List.getElem_append_left hj0]
          rw [hgat] at hu
          exact OrReach.step hj0 hu (ih_r hb)
      · intro hr
        induction hr with
        | refl _ => exact OrReach.refl _
        | step hj hu hr' ih_r =>
          rename_i a0 j0 b0
          have hj' : j0 < gs.length := hj
          have hj1 : j0 < C1.size := by rw [hlen1]; omega
          have hgat : gateAt C1 j0 = gateAt C0 j0 := by
            unfold gateAt; dsimp only [C1, C0]
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hj',
              List.getElem_append_left hj']
          exact OrReach.step hj1 (by rw [hgat]; exact hu) (ih_r hb)
    by_cases hmem : m + gs.length ∈ W
    · have hg_len : g.inputs.length = 2 := (hP.2 g (by simp [C1])).2
      cases hgin : g.inputs with
      | nil => rw [hgin] at hg_len; simp at hg_len
      | cons a tl =>
        cases tl with
        | nil => rw [hgin] at hg_len; simp at hg_len
        | cons b tl2 =>
          cases tl2 with
          | cons _ _ => rw [hgin] at hg_len; simp at hg_len
          | nil =>
            have hgat_last : gateAt C1 gs.length = g := by
              unfold gateAt
              rw [List.getD_eq_getElem _ _ (by simp [C1])]
              simp [C1]
            have ha_lt : a < m + gs.length :=
              hP.1 gs.length (by rw [hlen1']; omega) a (by rw [hgat_last, hgin]; simp)
            have hb_lt : b < m + gs.length :=
              hP.1 gs.length (by rw [hlen1']; omega) b (by rw [hgat_last, hgin]; simp)
            let W' : Finset Nat := (W.erase (m + gs.length)) ∪ {a, b}
            have hW'_lt : ∀ w ∈ W', w < m + gs.length := by
              intro w hw
              simp only [W', Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
                Finset.mem_singleton] at hw
              rcases hw with ⟨hne, hwW⟩ | rfl | rfl
              · have := hW w hwW; simp at this; omega
              · exact ha_lt
              · exact hb_lt
            have hW'_card : W'.card ≤ W.card + 1 := by
              have h1 : W'.card ≤ (W.erase (m + gs.length)).card + ({a, b} : Finset Nat).card :=
                Finset.card_union_le _ _
              have h2 : (W.erase (m + gs.length)).card = W.card - 1 := Finset.card_erase_of_mem hmem
              have h3 : ({a, b} : Finset Nat).card ≤ 2 := Finset.card_le_two
              have hpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨_, hmem⟩
              omega
            have hsub :
                (Finset.univ : Finset (Fin m)).filter (fun u => ∃ w ∈ W, OrReach m C1 u.val w) ⊆
                (Finset.univ : Finset (Fin m)).filter (fun u => ∃ w ∈ W', OrReach m C0 u.val w) := by
              intro u hu
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
              rcases hu with ⟨w, hwW, hr⟩
              by_cases hweq : w = m + gs.length
              · rw [hweq] at hr
                rw [orReach_to_gate_iff hP.1 (by rw [hlen1]; omega) (by omega : u.val < m + gs.length)] at hr
                rw [hgat_last, hgin] at hr
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with ⟨v, hv_eq, hrv⟩
                rcases hv_eq with rfl | rfl
                · exact ⟨v, by simp [W'], (hreach_eq ha_lt).mp hrv⟩
                · exact ⟨v, by simp [W'], (hreach_eq hb_lt).mp hrv⟩
              · have hwlt : w < m + gs.length := by have := hW w hwW; simp at this; omega
                exact ⟨w, by simp [W', hweq, hwW], (hreach_eq hwlt).mp hr⟩
            have hih := ih hP0 W' hW'_lt
            have hle := Finset.card_le_card hsub
            simp; omega
    · have hW_lt : ∀ w ∈ W, w < m + gs.length := by
        intro w hw
        have := hW w hw
        have hne : w ≠ m + gs.length := fun heq => hmem (heq ▸ hw)
        simp at this; omega
      have hsub :
          (Finset.univ : Finset (Fin m)).filter (fun u => ∃ w ∈ W, OrReach m C1 u.val w) ⊆
          (Finset.univ : Finset (Fin m)).filter (fun u => ∃ w ∈ W, OrReach m C0 u.val w) := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        rcases hu with ⟨w, hwW, hr⟩
        exact ⟨w, hwW, (hreach_eq (hW_lt w hwW)).mp hr⟩
      have hih := ih hP0 W hW_lt
      have hle := Finset.card_le_card hsub
      simp; omega

private def layerSpec (n k s : Nat) : Prop :=
  ∃ (C : Circuit) (p q : Nat),
    C.size ≤ s ∧ 0 < q ∧ q ≤ k ∧ p + q ≤ C.size ∧
    n + n + p ≤ C.output ∧ C.output < n + n + C.size ∧
    ReadsBack (n + n) C ∧
    (∀ j < C.size,
      let g := gateAt C j
      g.inputs.length = 2 ∧
      (if j < p then g.op = GateOp.or
       else if j < p + q then g.op = GateOp.and ∧ ∀ w ∈ g.inputs, w < n + n + p
       else g.op = GateOp.or ∧ ∀ w ∈ g.inputs, n + n + p ≤ w)) ∧
    ∀ i j : Fin n, C.eval (oneEach i j) = decide (i ≠ j)

private def decoderSpec (q d : Nat) (targets : Finset (Finset (Fin (2 * q)))) : Prop :=
  ∃ D : Circuit, D.size ≤ d ∧
    ReadsBack (2 * q) D ∧
    (∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
    ∀ T ∈ targets, ∃ w < 2 * q + D.size, ∀ l : Fin (2 * q),
      (D.wires (List.ofFn (fun h : Fin (2 * q) => decide (h = l)))).getD w false = decide (l ∈ T)

private def targetOf (q : Nat) (code : Fin n → Fin q → Bool)
    (keep : Bool → Fin n → Finset (Fin q)) (a : Bool × Fin n) : Finset (Fin (2 * q)) :=
  Finset.univ.filter (fun l : Fin (2 * q) =>
    ∃ j ∈ keep a.1 a.2, l.val = 2 * j.val + (if code a.2 j then 1 else 0))

private lemma layer_to_decoder {n k s : Nat} (hn : 2 ≤ n) (hL : layerSpec n k s) :
    ∃ (q d : Nat) (code : Fin n → Fin q → Bool) (keep : Bool → Fin n → Finset (Fin q)),
      0 < q ∧ q ≤ k ∧ 2 * n + d ≤ s + 1 ∧
      (∀ j : Fin q, ∀ b : Bool, ∃ i : Fin n, code i j = b ∧ (j ∈ keep false i ∨ j ∈ keep true i)) ∧
      (∀ i l : Fin n, i ≠ l → ∃ j : Fin q,
        j ∈ keep false i ∧ j ∈ keep true l ∧ code i j ≠ code l j) ∧
      decoderSpec q d (Finset.univ.image (targetOf q code keep)) := by
  rcases hL with ⟨C, p, q, hCs, hq_pos, hqk, hpq, hout_lo, hout_hi, hRB, hlay, heval⟩
  have hClen : C.gates.length = C.size := rfl
  let P : Circuit := ⟨C.gates.take p, 0⟩
  have hP_sz : P.size = p := by
    simp only [P, Circuit.size]
    exact List.length_take_of_le (by omega)
  have hP_len : P.gates.length = p := hP_sz
  have hP_gate : ∀ j < p, gateAt P j = gateAt C j := by
    intro j hj
    unfold gateAt
    rw [List.getD_eq_getElem _ _ (by rw [hP_len]; exact hj),
      List.getD_eq_getElem _ _ (by omega : j < C.gates.length)]
    simp [P]
  have hP_or : IsPureOr (n + n) P := by
    refine ⟨?_, ?_⟩
    · intro j hj u hu
      have hj' : j < p := by rw [hP_len] at hj; exact hj
      rw [hP_gate j hj'] at hu
      exact hRB j (by omega) u hu
    · intro g hg
      simp only [P, List.mem_iff_getElem] at hg
      rcases hg with ⟨j, hj, rfl⟩
      have hjp : j < p := (by simpa [P] using hj : j < p ∧ j < C.gates.length).1
      have hgat : (C.gates.take p)[j]'hj = gateAt C j := by
        unfold gateAt
        rw [List.getD_eq_getElem _ _ (by omega : j < C.gates.length)]
        simp
      rw [hgat]
      have hl := hlay j (by omega)
      simp only [hjp, ↓reduceIte] at hl
      exact ⟨hl.2, hl.1⟩
  have hC_prefix_val : ∀ (x : List Bool), x.length = n + n → ∀ w < n + n + p,
      (C.wires x).getD w false = (P.wires x).getD w false := by
    intro x hx w hw
    have hsplit : C.gates = P.gates ++ C.gates.drop p := (List.take_append_drop p C.gates).symm
    have h1 : C.wires x = (C.gates.drop p).foldl stepWires (P.wires x) := by
      conv_lhs => rw [wires_eq_foldl, hsplit, List.foldl_append]
      rfl
    rw [h1]
    apply foldl_step_prefix
    rw [wires_len, hx, hP_sz]; exact hw
  let sufLen := C.size - (p + q)
  let S : Circuit :=
    ⟨(C.gates.drop (p + q)).map (fun g => ⟨g.op, g.inputs.map (fun w => w - (n + n + p))⟩), 0⟩
  have hS_sz : S.size = sufLen := by
    simp only [S, Circuit.size, sufLen, List.length_map, List.length_drop]
  have hS_len : S.gates.length = sufLen := hS_sz
  have hS_gate : ∀ t < sufLen,
      gateAt S t = ⟨(gateAt C (p + q + t)).op, (gateAt C (p + q + t)).inputs.map (fun w => w - (n + n + p))⟩ := by
    intro t ht
    unfold gateAt
    rw [List.getD_eq_getElem _ _ (by rw [hS_len]; exact ht),
      List.getD_eq_getElem _ _ (by omega : p + q + t < C.gates.length)]
    simp [S]
  have hS_or : IsPureOr q S := by
    refine ⟨?_, ?_⟩
    · intro t ht u hu
      rw [hS_len] at ht
      rw [hS_gate t ht] at hu
      simp only [List.mem_map] at hu
      rcases hu with ⟨w, hw, rfl⟩
      have hl := hlay (p + q + t) (by omega)
      have h1 : ¬ (p + q + t < p) := by omega
      have h2 : ¬ (p + q + t < p + q) := by omega
      simp only [h1, h2, ↓reduceIte] at hl
      have hw_lo := hl.2.2 w hw
      have hw_hi := hRB (p + q + t) (by omega) w hw
      omega
    · intro g hg
      simp only [S, List.mem_map] at hg
      rcases hg with ⟨g0, hg0, rfl⟩
      rw [List.mem_iff_getElem] at hg0
      rcases hg0 with ⟨t, ht, rfl⟩
      have ht' : t < sufLen := by simpa [sufLen, Circuit.size] using ht
      have hgat : (C.gates.drop (p + q))[t]'ht = gateAt C (p + q + t) := by
        unfold gateAt
        rw [List.getD_eq_getElem _ _ (by omega : p + q + t < C.gates.length)]
        simp
      rw [hgat]
      have hl := hlay (p + q + t) (by omega)
      have h1 : ¬ (p + q + t < p) := by omega
      have h2 : ¬ (p + q + t < p + q) := by omega
      simp only [h1, h2, ↓reduceIte] at hl
      exact ⟨hl.2.1, by simp [hl.1]⟩
  have hC_suf_val : ∀ (x : List Bool), x.length = n + n → ∀ z < q + sufLen,
      (C.wires x).getD (n + n + p + z) false =
        (S.wires (List.ofFn fun r : Fin q => (C.wires x).getD (n + n + p + r.val) false)).getD z false := by
    intro x hx z
    set yS := List.ofFn (fun r : Fin q => (C.wires x).getD (n + n + p + r.val) false)
    have hyS_len : yS.length = q := by simp [yS]
    induction z using Nat.strongRecOn with
    | ind z ih =>
      intro hz
      by_cases hzq : z < q
      · rw [wires_getD_input S yS (by omega)]
        have hlt : z < yS.length := by omega
        rw [List.getD_eq_getElem _ _ hlt]
        simp [yS]
      · set t := z - q
        have ht : t < sufLen := by omega
        have hzeq : z = q + t := by omega
        have hC_back : ∀ u ∈ (gateAt C (p + q + t)).inputs, u < x.length + (p + q + t) := by
          intro u hu; rw [hx]; exact hRB (p + q + t) (by omega) u hu
        have hgwC := wires_getD_gate C x (by omega : p + q + t < C.size) hC_back
        rw [hx] at hgwC
        have hidx : n + n + p + z = n + n + (p + q + t) := by omega
        rw [hidx, hgwC]
        have hS_back : ∀ u ∈ (gateAt S t).inputs, u < yS.length + t := by
          intro u hu; rw [hyS_len]; exact hS_or.1 t (by rw [hS_len]; exact ht) u hu
        have hgwS := wires_getD_gate S yS (by rw [hS_sz]; exact ht) hS_back
        rw [hyS_len] at hgwS
        rw [hzeq, hgwS, hS_gate t ht]
        simp only [List.map_map]
        congr 1
        apply List.map_congr_left
        intro w hw
        have hl := hlay (p + q + t) (by omega)
        have h1 : ¬ (p + q + t < p) := by omega
        have h2 : ¬ (p + q + t < p + q) := by omega
        simp only [h1, h2, ↓reduceIte] at hl
        have hw_lo := hl.2.2 w hw
        have hw_hi := hRB (p + q + t) (by omega) w hw
        have hsub_lt : w - (n + n + p) < z := by omega
        have hback_eq : n + n + p + (w - (n + n + p)) = w := by omega
        have hih := ih (w - (n + n + p)) hsub_lt (by omega)
        rw [hback_eq] at hih
        exact hih
  set outS := C.output - (n + n + p)
  have houtS_lt : outS < q + sufLen := by omega
  have houtS_eq : C.output = n + n + p + outS := by omega
  have hC_eval_iff : ∀ (x : List Bool), x.length = n + n →
      (C.eval x = true ↔ ∃ r : Fin q,
        (C.wires x).getD (n + n + p + r.val) false = true ∧ OrReach q S r.val outS) := by
    intro x hx
    unfold Circuit.eval
    rw [houtS_eq, hC_suf_val x hx outS houtS_lt]
    set yS := List.ofFn (fun r : Fin q => (C.wires x).getD (n + n + p + r.val) false)
    rw [pureOr_eval_iff hS_or yS (by simp [yS]) outS (by rw [hS_sz]; exact houtS_lt)]
    constructor
    · rintro ⟨r, hr1, hr2⟩
      have hlt : r.val < yS.length := by simp [yS]
      rw [List.getD_eq_getElem _ _ hlt] at hr1
      simp only [yS, List.getElem_ofFn] at hr1
      exact ⟨r, hr1, hr2⟩
    · rintro ⟨r, hr1, hr2⟩
      refine ⟨r, ?_, hr2⟩
      have hlt : r.val < yS.length := by simp [yS]
      rw [List.getD_eq_getElem _ _ hlt]
      simp only [yS, List.getElem_ofFn]
      exact hr1
  let andIn0 (r : Fin q) : Nat := (gateAt C (p + r.val)).inputs.getD 0 0
  let andIn1 (r : Fin q) : Nat := (gateAt C (p + r.val)).inputs.getD 1 0
  have hand_spec : ∀ r : Fin q,
      (gateAt C (p + r.val)).op = .and ∧
      (gateAt C (p + r.val)).inputs = [andIn0 r, andIn1 r] ∧
      andIn0 r < n + n + p ∧ andIn1 r < n + n + p := by
    intro r
    have hl := hlay (p + r.val) (by omega)
    have h1 : ¬ (p + r.val < p) := by omega
    have h2 : p + r.val < p + q := by omega
    simp only [h1, h2, ↓reduceIte] at hl
    have hlen := hl.1
    have heq : (gateAt C (p + r.val)).inputs = [andIn0 r, andIn1 r] := by
      dsimp only [andIn0, andIn1]
      cases h : (gateAt C (p + r.val)).inputs with
      | nil => rw [h] at hlen; simp at hlen
      | cons a tl =>
        cases tl with
        | nil => rw [h] at hlen; simp at hlen
        | cons b tl2 =>
          cases tl2 with
          | nil => simp
          | cons _ _ => rw [h] at hlen; simp at hlen
    refine ⟨hl.2.1, heq, ?_, ?_⟩
    · exact hl.2.2 (andIn0 r) (by rw [heq]; simp)
    · exact hl.2.2 (andIn1 r) (by rw [heq]; simp)
  have hand_val_iff : ∀ (r : Fin q) (x : List Bool), x.length = n + n →
      ((C.wires x).getD (n + n + p + r.val) false = true ↔
        (P.wires x).getD (andIn0 r) false = true ∧ (P.wires x).getD (andIn1 r) false = true) := by
    intro r x hx
    rcases hand_spec r with ⟨hop, hin, h0lt, h1lt⟩
    have hback : ∀ u ∈ (gateAt C (p + r.val)).inputs, u < x.length + (p + r.val) := by
      intro u hu; rw [hx]; exact hRB (p + r.val) (by omega) u hu
    have hgw := wires_getD_gate C x (by omega : p + r.val < C.size) hback
    rw [hx] at hgw
    have hidx : n + n + p + r.val = n + n + (p + r.val) := by omega
    rw [hidx, hgw, hop, hin]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq,
      Bool.and_true, Bool.and_eq_true]
    rw [hC_prefix_val x hx (andIn0 r) h0lt, hC_prefix_val x hx (andIn1 r) h1lt]
  let A_all : Finset (Fin q) := Finset.univ.filter (fun r => OrReach q S r.val outS)
  have hA_all_card : A_all.card ≤ sufLen + 1 := by
    have hbd := suffix_leaf_bound S.gates hS_or {outS} (by intro w hw; simp at hw; subst hw; rw [hS_len]; exact houtS_lt)
    have hset : A_all = (Finset.univ : Finset (Fin q)).filter
        (fun r => ∃ w ∈ ({outS} : Finset Nat), OrReach q ⟨S.gates, 0⟩ r.val w) := by
      ext r; simp [A_all, S]
    rw [hset]
    rw [Finset.card_singleton, hS_len] at hbd
    omega
  let LiveAnd : Finset (Fin q) :=
    A_all.filter (fun r => ∃ i l : Fin n, i ≠ l ∧ (C.wires (oneEach i l)).getD (n + n + p + r.val) false = true)
  set q' := LiveAnd.card
  have hq'_le_q : q' ≤ q := by
    calc q' ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = q := by simp
  have hq'_le_suf : q' ≤ sufLen + 1 :=
    le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hA_all_card
  have hq'_pos : 0 < q' := by
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    have htrue : C.eval (oneEach i0 i1) = true := by
      rw [heval]; simp [h01]
    rw [hC_eval_iff _ (oneEach_len _ _)] at htrue
    rcases htrue with ⟨r, hr1, hr2⟩
    exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2⟩,
      i0, i1, h01, hr1⟩⟩
  let eLive : Fin q' ≃ LiveAnd := (Fintype.equivFinOfCardEq (by simp [q'])).symm
  let rOf (j : Fin q') : Fin q := (eLive j).1
  have hrOf_live : ∀ j : Fin q', rOf j ∈ LiveAnd := fun j => (eLive j).2
  have hreach_P_oneEach : ∀ (i l : Fin n) {w : Nat} (hw : w < n + n + p),
      (P.wires (oneEach i l)).getD w false = true ↔
        OrReach (n + n) P i.val w ∨ OrReach (n + n) P (n + l.val) w := by
    intro i l w hw
    rw [pureOr_eval_iff hP_or (oneEach i l) (oneEach_len i l) w (by rw [hP_sz]; exact hw)]
    constructor
    · rintro ⟨u, hu, hru⟩
      rw [oneEach_getD i l u.isLt] at hu
      simp only [decide_eq_true_eq] at hu
      rcases hu with h1 | h2
      · rw [h1] at hru; exact Or.inl hru
      · rw [h2] at hru; exact Or.inr hru
    · rintro (h1 | h2)
      · refine ⟨⟨i.val, by omega⟩, ?_, h1⟩
        rw [oneEach_getD i l (by omega)]; simp
      · refine ⟨⟨n + l.val, by omega⟩, ?_, h2⟩
        rw [oneEach_getD i l (by omega)]; simp
  let reachesSide0 (i : Fin n) (j : Fin q') : Prop :=
    OrReach (n + n) P i.val (andIn0 (rOf j)) ∨ OrReach (n + n) P (n + i.val) (andIn0 (rOf j))
  let reachesSide1 (i : Fin n) (j : Fin q') : Prop :=
    OrReach (n + n) P i.val (andIn1 (rOf j)) ∨ OrReach (n + n) P (n + i.val) (andIn1 (rOf j))
  have hdiag_excl : ∀ (i : Fin n) (j : Fin q'), ¬ (reachesSide0 i j ∧ reachesSide1 i j) := by
    intro i j ⟨h0, h1⟩
    rcases hand_spec (rOf j) with ⟨_, _, h0lt, h1lt⟩
    have h0v : (P.wires (oneEach i i)).getD (andIn0 (rOf j)) false = true :=
      (hreach_P_oneEach i i h0lt).mpr h0
    have h1v : (P.wires (oneEach i i)).getD (andIn1 (rOf j)) false = true :=
      (hreach_P_oneEach i i h1lt).mpr h1
    have hand_true : (C.wires (oneEach i i)).getD (n + n + p + (rOf j).val) false = true :=
      (hand_val_iff (rOf j) (oneEach i i) (oneEach_len i i)).mpr ⟨h0v, h1v⟩
    have hreach_out : OrReach q S (rOf j).val outS :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp (hrOf_live j)).1).2
    have hC_true : C.eval (oneEach i i) = true :=
      (hC_eval_iff _ (oneEach_len i i)).mpr ⟨rOf j, hand_true, hreach_out⟩
    rw [heval] at hC_true
    simp at hC_true
  let code : Fin n → Fin q' → Bool := fun i j => decide (reachesSide1 i j)
  let keep : Bool → Fin n → Finset (Fin q') := fun b i =>
    Finset.univ.filter (fun j : Fin q' =>
      if b then
        OrReach (n + n) P (n + i.val) (andIn0 (rOf j)) ∨ OrReach (n + n) P (n + i.val) (andIn1 (rOf j))
      else
        OrReach (n + n) P i.val (andIn0 (rOf j)) ∨ OrReach (n + n) P i.val (andIn1 (rOf j)))
  have hcond_used : ∀ j : Fin q', ∀ b : Bool,
      ∃ i : Fin n, code i j = b ∧ (j ∈ keep false i ∨ j ∈ keep true i) := by
    intro j b
    rcases (Finset.mem_filter.mp (hrOf_live j)).2 with ⟨i0, l0, _, hfire⟩
    rcases hand_spec (rOf j) with ⟨_, _, h0lt, h1lt⟩
    rcases (hand_val_iff (rOf j) (oneEach i0 l0) (oneEach_len i0 l0)).mp hfire with ⟨h0v, h1v⟩
    cases b with
    | false =>
      rcases (hreach_P_oneEach i0 l0 h0lt).mp h0v with hi0 | hl0
      · have hnot1 : ¬ reachesSide1 i0 j := fun h1 => hdiag_excl i0 j ⟨Or.inl hi0, h1⟩
        refine ⟨i0, by simp [code, hnot1], Or.inl ?_⟩
        simp [keep, hi0]
      · have hnot1 : ¬ reachesSide1 l0 j := fun h1 => hdiag_excl l0 j ⟨Or.inr hl0, h1⟩
        refine ⟨l0, by simp [code, hnot1], Or.inr ?_⟩
        simp [keep, hl0]
    | true =>
      rcases (hreach_P_oneEach i0 l0 h1lt).mp h1v with hi0 | hl0
      · have h1 : reachesSide1 i0 j := Or.inl hi0
        refine ⟨i0, by simp [code, h1], Or.inl ?_⟩
        simp [keep, hi0]
      · have h1 : reachesSide1 l0 j := Or.inr hl0
        refine ⟨l0, by simp [code, h1], Or.inr ?_⟩
        simp [keep, hl0]
  have hcond_sep : ∀ i l : Fin n, i ≠ l →
      ∃ j : Fin q', j ∈ keep false i ∧ j ∈ keep true l ∧ code i j ≠ code l j := by
    intro i l hil
    have htrue : C.eval (oneEach i l) = true := by rw [heval]; simp [hil]
    rw [hC_eval_iff _ (oneEach_len i l)] at htrue
    rcases htrue with ⟨r, hr1, hr2⟩
    have hr_live : r ∈ LiveAnd :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2⟩, i, l, hil, hr1⟩
    set j := eLive.symm ⟨r, hr_live⟩
    have hrOf_j : rOf j = r := by simp [rOf, j]
    rcases hand_spec r with ⟨_, _, h0lt, h1lt⟩
    rcases (hand_val_iff r (oneEach i l) (oneEach_len i l)).mp hr1 with ⟨h0v, h1v⟩
    have h0r := (hreach_P_oneEach i l h0lt).mp h0v
    have h1r := (hreach_P_oneEach i l h1lt).mp h1v
    rcases h0r with hi0 | hl0
    · rcases h1r with hi1 | hl1
      · exfalso; exact hdiag_excl i j ⟨Or.inl (by rw [hrOf_j]; exact hi0), Or.inl (by rw [hrOf_j]; exact hi1)⟩
      · have hci : code i j = false := by
          have hnot1 : ¬ reachesSide1 i j := fun h => hdiag_excl i j ⟨Or.inl (by rw [hrOf_j]; exact hi0), h⟩
          simp [code, hnot1]
        have hcl : code l j = true := by
          have h1 : reachesSide1 l j := Or.inr (by rw [hrOf_j]; exact hl1)
          simp [code, h1]
        refine ⟨j, ?_, ?_, by rw [hci, hcl]; decide⟩
        · simp [keep, hrOf_j, hi0]
        · simp [keep, hrOf_j, hl1]
    · rcases h1r with hi1 | hl1
      · have hci : code i j = true := by
          have h1 : reachesSide1 i j := Or.inl (by rw [hrOf_j]; exact hi1)
          simp [code, h1]
        have hcl : code l j = false := by
          have hnot1 : ¬ reachesSide1 l j := fun h => hdiag_excl l j ⟨Or.inr (by rw [hrOf_j]; exact hl0), h⟩
          simp [code, hnot1]
        refine ⟨j, ?_, ?_, by rw [hci, hcl]; decide⟩
        · simp [keep, hrOf_j, hi1]
        · simp [keep, hrOf_j, hl0]
      · exfalso; exact hdiag_excl l j ⟨Or.inr (by rw [hrOf_j]; exact hl0), Or.inr (by rw [hrOf_j]; exact hl1)⟩
  let taps : Fin (2 * q') → Nat := fun y =>
    if y.val % 2 = 0 then andIn0 (rOf ⟨y.val / 2, by omega⟩)
    else andIn1 (rOf ⟨y.val / 2, by omega⟩)
  have htaps_lt : ∀ y : Fin (2 * q'), taps y < n + n + P.size := by
    intro y
    rw [hP_sz]
    dsimp only [taps]
    split_ifs
    · exact (hand_spec _).2.2.1
    · exact (hand_spec _).2.2.2
  have hused_P : ∀ u : Fin (n + n), ∃ y : Fin (2 * q'), OrReach (n + n) P u.val (taps y) := by
    intro u
    by_cases hun : u.val < n
    · let i : Fin n := ⟨u.val, hun⟩
      let l : Fin n := ⟨if u.val = 0 then 1 else 0, by split_ifs <;> omega⟩
      have hil : i ≠ l := by intro h; have := congrArg Fin.val h; dsimp [i, l] at this; split_ifs at this <;> omega
      rcases hcond_sep i l hil with ⟨j, hji, _, _⟩
      simp only [keep, Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true, ↓reduceIte] at hji
      rcases hji with h0 | h1
      · refine ⟨⟨2 * j.val, by omega⟩, ?_⟩
        have hmod : (2 * j.val) % 2 = 0 := by omega
        have hdiv : (2 * j.val) / 2 = j.val := by omega
        simp only [taps, hmod, ↓reduceIte]
        convert h0 using 3; ext; exact hdiv
      · refine ⟨⟨2 * j.val + 1, by omega⟩, ?_⟩
        have hmod : (2 * j.val + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
        simp only [taps, hmod, ↓reduceIte]
        convert h1 using 3; ext; exact hdiv
    · let l : Fin n := ⟨u.val - n, by omega⟩
      let i : Fin n := ⟨if u.val - n = 0 then 1 else 0, by split_ifs <;> omega⟩
      have hil : i ≠ l := by intro h; have := congrArg Fin.val h; dsimp [i, l] at this; split_ifs at this <;> omega
      rcases hcond_sep i l hil with ⟨j, _, hjl, _⟩
      simp only [keep, Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte] at hjl
      have hu_eq : n + l.val = u.val := by dsimp [l]; omega
      rw [hu_eq] at hjl
      rcases hjl with h0 | h1
      · refine ⟨⟨2 * j.val, by omega⟩, ?_⟩
        have hmod : (2 * j.val) % 2 = 0 := by omega
        have hdiv : (2 * j.val) / 2 = j.val := by omega
        simp only [taps, hmod, ↓reduceIte]
        convert h0 using 3; ext; exact hdiv
      · refine ⟨⟨2 * j.val + 1, by omega⟩, ?_⟩
        have hmod : (2 * j.val + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
        simp only [taps, hmod, ↓reduceIte]
        convert h1 using 3; ext; exact hdiv
  rcases reverseOrDag hP_or taps htaps_lt hused_P with ⟨D, outs, hPD, hD_sz, houts_lt, houts_val⟩
  have hbudget : 2 * n + D.size ≤ s + 1 := by
    rw [hP_sz] at hD_sz
    have : sufLen = C.size - (p + q) := rfl
    omega
  refine ⟨q', D.size, code, keep, hq'_pos, by omega, hbudget, hcond_used, hcond_sep, ?_⟩
  refine ⟨D, le_rfl, hPD.1, hPD.2, ?_⟩
  intro T hT
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hT
  rcases hT with ⟨⟨a, i⟩, rfl⟩
  let u : Fin (n + n) := ⟨if a then n + i.val else i.val, by split_ifs <;> omega⟩
  refine ⟨outs u, houts_lt u, fun y => ?_⟩
  rw [Bool.eq_iff_iff]
  have h1 : (D.wires (List.ofFn fun h : Fin (2 * q') => decide (h = y))).getD (outs u) false = true ↔
      OrReach (n + n) P u.val (taps y) := houts_val u y
  rw [h1, decide_eq_true_eq]
  simp only [targetOf, Finset.mem_filter, Finset.mem_univ, true_and]
  let j : Fin q' := ⟨y.val / 2, by omega⟩
  by_cases hpar : y.val % 2 = 0
  · have htap : taps y = andIn0 (rOf j) := by simp [taps, hpar, j]
    rw [htap]
    constructor
    · intro hr
      refine ⟨j, ?_, ?_⟩
      · cases a with
        | false =>
          have hu : u.val = i.val := by simp [u]
          rw [hu] at hr; simp [keep, hr]
        | true =>
          have hu : u.val = n + i.val := by simp [u]
          rw [hu] at hr; simp [keep, hr]
      · have hnot1 : ¬ reachesSide1 i j := by
          intro h1r
          cases a with
          | false =>
            have hu : u.val = i.val := by simp [u]
            rw [hu] at hr; exact hdiag_excl i j ⟨Or.inl hr, h1r⟩
          | true =>
            have hu : u.val = n + i.val := by simp [u]
            rw [hu] at hr; exact hdiag_excl i j ⟨Or.inr hr, h1r⟩
        have hc : code i j = false := by simp [code, hnot1]
        rw [hc]; simp [j]; omega
    · rintro ⟨j', hj', hyeq⟩
      have hj'eq : j' = j := by
        ext; dsimp [j]
        cases hc : code i j' <;> rw [hc] at hyeq <;> simp at hyeq <;> omega
      subst hj'eq
      have hcf : code i j = false := by
        cases hc : code i j with
        | false => rfl
        | true => rw [hc] at hyeq; simp at hyeq; omega
      have hnot1 : ¬ reachesSide1 i j := by
        intro h1r; simp [code, h1r] at hcf
      cases a with
      | false =>
        have hu : u.val = i.val := by simp [u]
        rw [hu]
        simp only [keep, Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true, ↓reduceIte] at hj'
        rcases hj' with h0 | h1r
        · exact h0
        · exact absurd (Or.inl h1r) hnot1
      | true =>
        have hu : u.val = n + i.val := by simp [u]
        rw [hu]
        simp only [keep, Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte] at hj'
        rcases hj' with h0 | h1r
        · exact h0
        · exact absurd (Or.inr h1r) hnot1
  · have htap : taps y = andIn1 (rOf j) := by simp [taps, hpar, j]
    rw [htap]
    constructor
    · intro hr
      refine ⟨j, ?_, ?_⟩
      · cases a with
        | false =>
          have hu : u.val = i.val := by simp [u]
          rw [hu] at hr; simp [keep, hr]
        | true =>
          have hu : u.val = n + i.val := by simp [u]
          rw [hu] at hr; simp [keep, hr]
      · have h1r : reachesSide1 i j := by
          cases a with
          | false =>
            have hu : u.val = i.val := by simp [u]
            rw [hu] at hr; exact Or.inl hr
          | true =>
            have hu : u.val = n + i.val := by simp [u]
            rw [hu] at hr; exact Or.inr hr
        have hc : code i j = true := by simp [code, h1r]
        rw [hc]; simp [j]; omega
    · rintro ⟨j', hj', hyeq⟩
      have hj'eq : j' = j := by
        ext; dsimp [j]
        cases hc : code i j' <;> rw [hc] at hyeq <;> simp at hyeq <;> omega
      subst hj'eq
      have hct : code i j = true := by
        cases hc : code i j with
        | true => rfl
        | false => rw [hc] at hyeq; simp at hyeq; omega
      have h1r : reachesSide1 i j := by simpa [code] using hct
      have hnot0 : ¬ reachesSide0 i j := fun h0 => hdiag_excl i j ⟨h0, h1r⟩
      cases a with
      | false =>
        have hu : u.val = i.val := by simp [u]
        rw [hu]
        simp only [keep, Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true, ↓reduceIte] at hj'
        rcases hj' with h0 | h1
        · exact absurd (Or.inl h0) hnot0
        · exact h1
      | true =>
        have hu : u.val = n + i.val := by simp [u]
        rw [hu]
        simp only [keep, Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte] at hj'
        rcases hj' with h0 | h1
        · exact absurd (Or.inr h0) hnot0
        · exact h1

private lemma decoder_to_layer {n k s : Nat} (_hn : 2 ≤ n)
    {q d : Nat} {code : Fin n → Fin q → Bool} {keep : Bool → Fin n → Finset (Fin q)}
    (hq_pos : 0 < q) (hqk : q ≤ k) (hbudget : 2 * n + d ≤ s + 1)
    (hused : ∀ j : Fin q, ∀ b : Bool, ∃ i : Fin n, code i j = b ∧ (j ∈ keep false i ∨ j ∈ keep true i))
    (hsep : ∀ i l : Fin n, i ≠ l → ∃ j : Fin q, j ∈ keep false i ∧ j ∈ keep true l ∧ code i j ≠ code l j)
    (hdec : decoderSpec q d (Finset.univ.image (targetOf q code keep))) :
    layerSpec n k s := by
  rcases hdec with ⟨D, hDd, hDRB, hDor, hDtargets⟩
  have hDP : IsPureOr (2 * q) D := ⟨hDRB, hDor⟩
  have hex_wire : ∀ a : Bool × Fin n, ∃ w < 2 * q + D.size, ∀ l : Fin (2 * q),
      (D.wires (unitVec (2 * q) l)).getD w false = decide (l ∈ targetOf q code keep a) := by
    intro a
    exact hDtargets (targetOf q code keep a) (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  choose wOf hwOf_lt hwOf_val using hex_wire
  let taps : Fin (n + n) → Nat := fun x =>
    if hx : x.val < n then wOf (false, ⟨x.val, hx⟩) else wOf (true, ⟨x.val - n, by omega⟩)
  have htaps_lt : ∀ x : Fin (n + n), taps x < 2 * q + D.size := by
    intro x; dsimp only [taps]; split_ifs with hx
    · exact hwOf_lt (false, ⟨x.val, hx⟩)
    · exact hwOf_lt (true, ⟨x.val - n, by omega⟩)
  have hused_D : ∀ u : Fin (2 * q), ∃ x : Fin (n + n), OrReach (2 * q) D u.val (taps x) := by
    intro u
    let j : Fin q := ⟨u.val / 2, by omega⟩
    let b : Bool := decide (u.val % 2 = 1)
    rcases hused j b with ⟨i, hci, hkeep⟩
    have hu_eq : u.val = 2 * j.val + (if code i j then 1 else 0) := by
      rw [hci]; by_cases hpar : u.val % 2 = 1 <;> simp [j, b, hpar] <;> omega
    rcases hkeep with hf | ht
    · refine ⟨⟨i.val, by omega⟩, ?_⟩
      have htap : taps ⟨i.val, by omega⟩ = wOf (false, i) := by simp [taps, i.isLt]
      rw [htap, ← pureOr_unit_iff hDP u (hwOf_lt (false, i)), hwOf_val (false, i) u]
      simp only [decide_eq_true_eq, targetOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j, hf, hu_eq⟩
    · refine ⟨⟨n + i.val, by omega⟩, ?_⟩
      have htap : taps ⟨n + i.val, by omega⟩ = wOf (true, i) := by
        simp [taps, show ¬ (n + i.val < n) by omega]
      rw [htap, ← pureOr_unit_iff hDP u (hwOf_lt (true, i)), hwOf_val (true, i) u]
      simp only [decide_eq_true_eq, targetOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j, ht, hu_eq⟩
  rcases reverseOrDag hDP taps htaps_lt hused_D with ⟨P, outs, hPP, hP_sz_le, houts_lt, houts_val⟩
  set p := P.size
  let andGates : List Gate :=
    (List.finRange q).map (fun j : Fin q =>
      ⟨.and, [outs ⟨2 * j.val, by omega⟩, outs ⟨2 * j.val + 1, by omega⟩]⟩)
  have hand_len : andGates.length = q := by simp [andGates]
  let orGates : List Gate :=
    (List.range (q - 1)).map (fun t =>
      ⟨.or, [if t = 0 then n + n + p else n + n + p + q + (t - 1), n + n + p + (t + 1)]⟩)
  have hor_len : orGates.length = q - 1 := by simp [orGates]
  let outWire : Nat := if q = 1 then n + n + p else n + n + p + q + (q - 2)
  let C : Circuit := ⟨P.gates ++ andGates ++ orGates, outWire⟩
  have hC_sz : C.size = p + q + (q - 1) := by
    simp [C, Circuit.size, p, hand_len, hor_len]; omega
  have hC_len : C.gates.length = p + q + (q - 1) := hC_sz
  have hP_len : P.gates.length = p := rfl
  have hC_sz_le : C.size ≤ s := by
    have : p + 2 * q ≤ d + (n + n) := by omega
    omega
  have hget_P : ∀ j < p, gateAt C j = gateAt P j := by
    intro j hj
    unfold gateAt; dsimp only [C]
    rw [List.getD_eq_getElem _ _ (by simp [hP_len, hand_len, hor_len]; omega),
      List.getD_eq_getElem _ _ (by rw [hP_len]; exact hj)]
    rw [List.getElem_append_left (by simp [hP_len, hand_len]; omega),
      List.getElem_append_left (by rw [hP_len]; exact hj)]
  have hget_and : ∀ (r : Nat) (hr : r < q),
      gateAt C (p + r) = ⟨.and, [outs ⟨2 * r, by omega⟩, outs ⟨2 * r + 1, by omega⟩]⟩ := by
    intro r hr
    unfold gateAt; dsimp only [C]
    rw [List.getD_eq_getElem _ _ (by simp [hP_len, hand_len, hor_len]; omega)]
    rw [List.getElem_append_left (by simp [hP_len, hand_len]; omega),
      List.getElem_append_right (by rw [hP_len]; omega)]
    have hsub : p + r - P.gates.length = r := by rw [hP_len]; omega
    simp only [hsub, andGates, List.getElem_map, List.getElem_finRange, Fin.val_cast]
  have hget_or : ∀ t < q - 1,
      gateAt C (p + q + t) =
        ⟨.or, [if t = 0 then n + n + p else n + n + p + q + (t - 1), n + n + p + (t + 1)]⟩ := by
    intro t ht
    unfold gateAt; dsimp only [C]
    rw [List.getD_eq_getElem _ _ (by simp [hP_len, hand_len, hor_len]; omega)]
    rw [List.getElem_append_right (by simp [hP_len, hand_len])]
    have hsub : p + q + t - (P.gates ++ andGates).length = t := by
      simp [hP_len, hand_len]
    simp only [hsub, orGates, List.getElem_map, List.getElem_range]
  have hCRB : ReadsBack (n + n) C := by
    intro j hj w hw
    rw [hC_len] at hj
    by_cases hjp : j < p
    · rw [hget_P j hjp] at hw
      exact hPP.1 j hjp w hw
    · by_cases hjpq : j < p + q
      · set r := j - p
        have hr : r < q := by omega
        have hjeq : j = p + r := by omega
        rw [hjeq, hget_and r hr] at hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · have := houts_lt ⟨2 * r, by omega⟩; omega
        · have := houts_lt ⟨2 * r + 1, by omega⟩; omega
      · set t := j - (p + q)
        have ht : t < q - 1 := by omega
        have hjeq : j = p + q + t := by omega
        rw [hjeq, hget_or t ht] at hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · split_ifs <;> omega
        · omega
  have hClay : ∀ j < C.size,
      let g := gateAt C j
      g.inputs.length = 2 ∧
      (if j < p then g.op = GateOp.or
       else if j < p + q then g.op = GateOp.and ∧ ∀ w ∈ g.inputs, w < n + n + p
       else g.op = GateOp.or ∧ ∀ w ∈ g.inputs, n + n + p ≤ w) := by
    intro j hj
    rw [hC_sz] at hj
    by_cases hjp : j < p
    · simp only [hjp, ↓reduceIte]
      rw [hget_P j hjp]
      have hg := pureOr_gate hPP hjp
      exact ⟨hg.2, hg.1⟩
    · by_cases hjpq : j < p + q
      · simp only [hjp, hjpq, ↓reduceIte]
        set r := j - p
        have hr : r < q := by omega
        have hjeq : j = p + r := by omega
        rw [hjeq, hget_and r hr]
        refine ⟨rfl, rfl, fun w hw => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact houts_lt ⟨2 * r, by omega⟩
        · exact houts_lt ⟨2 * r + 1, by omega⟩
      · simp only [hjp, hjpq, ↓reduceIte]
        set t := j - (p + q)
        have ht : t < q - 1 := by omega
        have hjeq : j = p + q + t := by omega
        rw [hjeq, hget_or t ht]
        refine ⟨rfl, rfl, fun w hw => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · split_ifs <;> omega
        · omega
  have hC_P_val : ∀ (x : List Bool), x.length = n + n → ∀ w < n + n + p,
      (C.wires x).getD w false = (P.wires x).getD w false := by
    intro x hx w hw
    have h1 : C.wires x = (andGates ++ orGates).foldl stepWires (P.wires x) := by
      simp [C, wires_eq_foldl, List.append_assoc, List.foldl_append]
    rw [h1]
    apply foldl_step_prefix
    rw [wires_len, hx]; exact hw
  have hC_and_val : ∀ (x : List Bool), x.length = n + n → ∀ r : Fin q,
      (C.wires x).getD (n + n + p + r.val) false =
        ((P.wires x).getD (outs ⟨2 * r.val, by omega⟩) false &&
         (P.wires x).getD (outs ⟨2 * r.val + 1, by omega⟩) false) := by
    intro x hx r
    have hback : ∀ u ∈ (gateAt C (p + r.val)).inputs, u < x.length + (p + r.val) := by
      intro u hu; rw [hx]; exact hCRB (p + r.val) (by rw [hC_len]; omega) u hu
    have hgw := wires_getD_gate C x (by rw [hC_sz]; omega) hback
    rw [hx] at hgw
    have hidx : n + n + p + r.val = n + n + (p + r.val) := by omega
    rw [hidx, hgw, hget_and r.val r.isLt]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
    rw [hC_P_val x hx _ (houts_lt ⟨2 * r.val, by omega⟩),
      hC_P_val x hx _ (houts_lt ⟨2 * r.val + 1, by omega⟩)]
  have hC_or_fold : ∀ (x : List Bool), x.length = n + n → ∀ t < q - 1,
      ((C.wires x).getD (n + n + p + q + t) false = true ↔
        ∃ r : Fin q, r.val ≤ t + 1 ∧ (C.wires x).getD (n + n + p + r.val) false = true) := by
    intro x hx t
    induction t with
    | zero =>
      intro ht
      have hback : ∀ u ∈ (gateAt C (p + q + 0)).inputs, u < x.length + (p + q + 0) := by
        intro u hu; rw [hx]; exact hCRB (p + q + 0) (by rw [hC_len]; omega) u hu
      have hgw := wires_getD_gate C x (by rw [hC_sz]; omega) hback
      rw [hx] at hgw
      have hidx : n + n + p + q + 0 = n + n + (p + q + 0) := by omega
      rw [hidx, hgw, hget_or 0 ht]
      simp only [↓reduceIte, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
        id_eq, Bool.or_false, Bool.or_eq_true]
      constructor
      · rintro (h0 | h1)
        · exact ⟨⟨0, by omega⟩, by dsimp; omega, h0⟩
        · exact ⟨⟨1, by omega⟩, by dsimp; omega, h1⟩
      · rintro ⟨r, hr, hv⟩
        by_cases hr0 : r.val = 0
        · rw [hr0] at hv; exact Or.inl hv
        · have hr1 : r.val = 1 := by omega
          rw [hr1] at hv; exact Or.inr hv
    | succ t iht =>
      intro ht
      have hback : ∀ u ∈ (gateAt C (p + q + (t + 1))).inputs, u < x.length + (p + q + (t + 1)) := by
        intro u hu; rw [hx]; exact hCRB (p + q + (t + 1)) (by rw [hC_len]; omega) u hu
      have hgw := wires_getD_gate C x (by rw [hC_sz]; omega) hback
      rw [hx] at hgw
      have hidx : n + n + p + q + (t + 1) = n + n + (p + q + (t + 1)) := by omega
      rw [hidx, hgw, hget_or (t + 1) ht]
      simp only [show t + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel, GateOp.eval,
        List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false, Bool.or_eq_true]
      rw [iht (by omega)]
      constructor
      · rintro (⟨r, hr, hv⟩ | hlast)
        · exact ⟨r, by omega, hv⟩
        · exact ⟨⟨t + 2, by omega⟩, by dsimp; omega, hlast⟩
      · rintro ⟨r, hr, hv⟩
        by_cases hle : r.val ≤ t + 1
        · exact Or.inl ⟨r, hle, hv⟩
        · have heq : r.val = t + 2 := by omega
          rw [heq] at hv; exact Or.inr hv
  have hC_eval : ∀ (i l : Fin n), C.eval (oneEach i l) = decide (i ≠ l) := by
    intro i l
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    have hC_any : C.eval (oneEach i l) = true ↔
        ∃ r : Fin q, (C.wires (oneEach i l)).getD (n + n + p + r.val) false = true := by
      unfold Circuit.eval
      have hout : C.output = outWire := rfl
      rw [hout]; dsimp only [outWire]
      by_cases hq1 : q = 1
      · simp only [hq1, ↓reduceIte]
        constructor
        · intro h; exact ⟨⟨0, by omega⟩, h⟩
        · rintro ⟨r, hr⟩
          have hr0 : r.val = 0 := by omega
          rw [hr0] at hr; exact hr
      · simp only [hq1, ↓reduceIte]
        rw [hC_or_fold (oneEach i l) (oneEach_len i l) (q - 2) (by omega)]
        constructor
        · rintro ⟨r, _, hr⟩; exact ⟨r, hr⟩
        · rintro ⟨r, hr⟩; exact ⟨r, by omega, hr⟩
    rw [hC_any]
    have hP_bit : ∀ (u : Fin (2 * q)),
        (P.wires (oneEach i l)).getD (outs u) false = true ↔
          u ∈ targetOf q code keep (false, i) ∨ u ∈ targetOf q code keep (true, l) := by
      intro u
      rw [pureOr_eval_iff_unit hPP (oneEach i l) (oneEach_len i l) (houts_lt u)]
      constructor
      · rintro ⟨x, hx, hv⟩
        rw [oneEach_getD i l x.isLt] at hx
        simp only [decide_eq_true_eq] at hx
        rw [houts_val u x, ← pureOr_unit_iff hDP u (htaps_lt x)] at hv
        rcases hx with hxi | hxl
        · left
          have htap : taps x = wOf (false, i) := by
            simp only [taps, show x.val < n by omega, ↓reduceDIte]
            congr 2; ext; exact hxi
          rw [htap, hwOf_val (false, i) u] at hv
          simpa using hv
        · right
          have htap : taps x = wOf (true, l) := by
            simp only [taps, show ¬ (x.val < n) by omega, ↓reduceDIte]
            congr 2; ext; dsimp; omega
          rw [htap, hwOf_val (true, l) u] at hv
          simpa using hv
      · rintro (hu | hu)
        · refine ⟨⟨i.val, by omega⟩, ?_, ?_⟩
          · rw [oneEach_getD i l (by omega)]; simp
          · rw [houts_val u ⟨i.val, by omega⟩, ← pureOr_unit_iff hDP u (htaps_lt ⟨i.val, by omega⟩)]
            have htap : taps ⟨i.val, by omega⟩ = wOf (false, i) := by simp [taps, i.isLt]
            rw [htap, hwOf_val (false, i) u]; simp [hu]
        · refine ⟨⟨n + l.val, by omega⟩, ?_, ?_⟩
          · rw [oneEach_getD i l (by omega)]; simp
          · rw [houts_val u ⟨n + l.val, by omega⟩, ← pureOr_unit_iff hDP u (htaps_lt ⟨n + l.val, by omega⟩)]
            have htap : taps ⟨n + l.val, by omega⟩ = wOf (true, l) := by
              simp [taps, show ¬ (n + l.val < n) by omega]
            rw [htap, hwOf_val (true, l) u]; simp [hu]
    constructor
    · rintro ⟨r, hr⟩
      rw [hC_and_val (oneEach i l) (oneEach_len i l) r, Bool.and_eq_true,
        hP_bit ⟨2 * r.val, by omega⟩, hP_bit ⟨2 * r.val + 1, by omega⟩] at hr
      intro heq
      subst heq
      have hmem_parity : ∀ (a : Bool) (u : Fin (2 * q)), u ∈ targetOf q code keep (a, i) →
          u.val = 2 * r.val ∨ u.val = 2 * r.val + 1 →
          u.val % 2 = if code i r then 1 else 0 := by
        intro a u hu hval
        simp only [targetOf, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rcases hu with ⟨j, _, hjeq⟩
        have hjr : j = r := by
          ext; cases hc : code i j <;> rw [hc] at hjeq <;> simp at hjeq <;> omega
        rw [hjr] at hjeq
        rw [hjeq]
        cases code i r <;> simp
      rcases hr with ⟨h0 | h0, h1 | h1⟩
      · have p0 := hmem_parity false ⟨2 * r.val, by omega⟩ h0 (Or.inl rfl)
        have p1 := hmem_parity false ⟨2 * r.val + 1, by omega⟩ h1 (Or.inr rfl)
        dsimp at p0 p1; omega
      · have p0 := hmem_parity false ⟨2 * r.val, by omega⟩ h0 (Or.inl rfl)
        have p1 := hmem_parity true ⟨2 * r.val + 1, by omega⟩ h1 (Or.inr rfl)
        dsimp at p0 p1; omega
      · have p0 := hmem_parity true ⟨2 * r.val, by omega⟩ h0 (Or.inl rfl)
        have p1 := hmem_parity false ⟨2 * r.val + 1, by omega⟩ h1 (Or.inr rfl)
        dsimp at p0 p1; omega
      · have p0 := hmem_parity true ⟨2 * r.val, by omega⟩ h0 (Or.inl rfl)
        have p1 := hmem_parity true ⟨2 * r.val + 1, by omega⟩ h1 (Or.inr rfl)
        dsimp at p0 p1; omega
    · intro hil
      rcases hsep i l hil with ⟨r, hri, hrl, hne⟩
      refine ⟨r, ?_⟩
      rw [hC_and_val (oneEach i l) (oneEach_len i l) r, Bool.and_eq_true,
        hP_bit ⟨2 * r.val, by omega⟩, hP_bit ⟨2 * r.val + 1, by omega⟩]
      cases hci : code i r with
      | false =>
        have hcl : code l r = true := by cases h : code l r <;> simp [hci, h] at hne ⊢
        refine ⟨Or.inl ?_, Or.inr ?_⟩
        · simp only [targetOf, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨r, hri, by simp [hci]⟩
        · simp only [targetOf, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨r, hrl, by simp [hcl]⟩
      | true =>
        have hcl : code l r = false := by cases h : code l r <;> simp [hci, h] at hne ⊢
        refine ⟨Or.inr ?_, Or.inl ?_⟩
        · simp only [targetOf, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨r, hrl, by simp [hcl]⟩
        · simp only [targetOf, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨r, hri, by simp [hci]⟩
  refine ⟨C, p, q, hC_sz_le, hq_pos, hqk, by omega, ?_, ?_, hCRB, hClay, hC_eval⟩
  · dsimp only [C, outWire]; split_ifs <;> omega
  · dsimp only [C, outWire]; rw [hC_sz]; split_ifs <;> omega

private lemma main_core :
    ∀ n k s : Nat, 2 ≤ n →
      (layerSpec n k s ↔ ∃ (q d : Nat) (code : Fin n → Fin q → Bool)
        (keep : Bool → Fin n → Finset (Fin q)),
        0 < q ∧ q ≤ k ∧ 2 * n + d ≤ s + 1 ∧
        (∀ j : Fin q, ∀ b : Bool, ∃ i : Fin n, code i j = b ∧
          (j ∈ keep false i ∨ j ∈ keep true i)) ∧
        (∀ i l : Fin n, i ≠ l → ∃ j : Fin q,
          j ∈ keep false i ∧ j ∈ keep true l ∧ code i j ≠ code l j) ∧
        decoderSpec q d (Finset.univ.image (targetOf q code keep))) := by
  intro n k s hn
  constructor
  · exact layer_to_decoder hn
  · rintro ⟨q, d, code, keep, h1, h2, h3, h4, h5, h6⟩
    exact decoder_to_layer hn h1 h2 h3 h4 h5 h6

end PEqualNP.Outside.L_lib_1690_aux

theorem PEqualNP.Outside.L_lib_1690 :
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
    ∀ n k s : Nat, 2 ≤ n →
      (layer n k s ↔ ∃ (q d : Nat) (code : Fin n → Fin q → Bool)
        (keep : Bool → Fin n → Finset (Fin q)),
        0 < q ∧ q ≤ k ∧ 2*n+d ≤ s+1 ∧
        (∀ j : Fin q, ∀ b : Bool, ∃ i : Fin n, code i j = b ∧
          (j ∈ keep false i ∨ j ∈ keep true i)) ∧
        (∀ i l : Fin n, i ≠ l → ∃ j : Fin q,
          j ∈ keep false i ∧ j ∈ keep true l ∧ code i j ≠ code l j) ∧
        decoder q d (Finset.univ.image (fun a : Bool × Fin n =>
          Finset.univ.filter (fun l : Fin (2*q) => ∃ j ∈ keep a.1 a.2,
            l.val = 2*j.val + (if code a.2 j then 1 else 0))))) := by
  exact PEqualNP.Outside.L_lib_1690_aux.main_core
