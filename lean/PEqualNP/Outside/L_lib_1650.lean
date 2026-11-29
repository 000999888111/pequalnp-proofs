import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1650_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

noncomputable local instance instDecEqGateOp : DecidableEq GateOp := Classical.decEq GateOp

lemma wires_step (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      Circuit.wires ⟨gs, 0⟩ x ++ [g.op.eval (g.inputs.map fun i => (Circuit.wires ⟨gs, 0⟩ x).getD i false)] := by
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

lemma wires_monotone (C : Circuit) (hM : Monotone2 C) (hR : ReadsBack w C)
    (x y : List Bool) (hx : x.length = w) (hy : y.length = w)
    (hle : ∀ i < w, x.getD i false = true → y.getD i false = true) :
    ∀ k < w + C.size, (C.wires x).getD k false = true → (C.wires y).getD k false = true := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hkx
    by_cases hlt : k < w
    · rw [wires_getD_input C x (by omega)] at hkx
      rw [wires_getD_input C y (by omega)]
      exact hle k hlt hkx
    · let j := k - w
      have hj : j < C.size := by omega
      have hkeq : k = w + j := by omega
      rw [hkeq] at hkx ⊢
      have hx' := wires_getD_gate C x (hx ▸ hR) hj
      have hy' := wires_getD_gate C y (hy ▸ hR) hj
      rw [hx] at hx'
      rw [hy] at hy'
      rw [hx'] at hkx
      rw [hy']
      have hgmem : gateAt C j ∈ C.gates := by
        simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        exact List.getElem_mem hj
      have hgm := (hM _ hgmem).1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgm
      rcases hgm with hop | hop
      · rw [hop] at hkx ⊢
        simp only [GateOp.eval, List.all_eq_true, id_eq, List.mem_map] at hkx ⊢
        rintro b ⟨i, hi, rfl⟩
        have hilt : i < w + j := hR j hj i hi
        exact ih i (by omega) (by omega) (hkx _ ⟨i, hi, rfl⟩)
      · rw [hop] at hkx ⊢
        simp only [GateOp.eval, List.any_eq_true, id_eq, List.mem_map] at hkx ⊢
        rcases hkx with ⟨_, ⟨i, hi, rfl⟩, htrue⟩
        have hilt : i < w + j := hR j hj i hi
        exact ⟨_, ⟨i, hi, rfl⟩, ih i (by omega) (by omega) htrue⟩

noncomputable def andCount (C : Circuit) : Nat :=
  (C.gates.filter (fun g => decide (g.op = GateOp.and))).length

lemma andCount_eq_card_filter (C : Circuit) :
    andCount C = (Finset.univ.filter (fun j : Fin C.size => (gateAt C j.val).op = GateOp.and)).card := by
  unfold andCount
  rcases C with ⟨gs, out⟩
  change (gs.filter (fun g => decide (g.op = GateOp.and))).length =
    (Finset.univ.filter (fun j : Fin gs.length => (gateAt ⟨gs, out⟩ j.val).op = GateOp.and)).card
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.filter_append, List.length_append, ih]
    simp only [List.filter_cons, List.filter_nil, List.length_nil]
    have hsplit : (Finset.univ.filter (fun j : Fin (gs ++ [g]).length => (gateAt ⟨gs ++ [g], out⟩ j.val).op = .and)).card =
        (Finset.univ.filter (fun j : Fin gs.length => (gateAt ⟨gs, out⟩ j.val).op = .and)).card +
        (if g.op = .and then 1 else 0) := by
      have hlen : (gs ++ [g]).length = gs.length + 1 := by simp
      let last : Fin (gs ++ [g]).length := ⟨gs.length, by omega⟩
      have hlast_gat : gateAt ⟨gs ++ [g], out⟩ last.val = g := by
        simp [gateAt, last, List.getD_eq_getElem?_getD]
      let f : Fin gs.length → Fin (gs ++ [g]).length := fun j => ⟨j.val, by omega⟩
      have hfinj : Function.Injective f := fun a b h => Fin.ext (by simpa [f] using congrArg Fin.val h)
      have himg : ((Finset.univ.filter (fun j : Fin gs.length => (gateAt ⟨gs, out⟩ j.val).op = .and)).image f) =
          (Finset.univ.filter (fun j : Fin (gs ++ [g]).length => (gateAt ⟨gs ++ [g], out⟩ j.val).op = .and)).erase last := by
        ext j
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro ⟨j0, hj0, rfl⟩
          refine ⟨fun h => by have := congrArg Fin.val h; dsimp [f, last] at this; omega, ?_⟩
          have hgat : gateAt ⟨gs ++ [g], out⟩ j0.val = gateAt ⟨gs, out⟩ j0.val := by
            simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left j0.isLt]
          simpa [f, hgat] using hj0
        · rintro ⟨hne, hj⟩
          have hlt : j.val < gs.length := by
            have := j.isLt
            have : j.val ≠ gs.length := fun h => hne (Fin.ext h)
            omega
          refine ⟨⟨j.val, hlt⟩, ?_, Fin.ext rfl⟩
          have hgat : gateAt ⟨gs ++ [g], out⟩ j.val = gateAt ⟨gs, out⟩ j.val := by
            simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          simpa [hgat] using hj
      rw [← Finset.card_image_of_injective _ hfinj, himg]
      by_cases hg : g.op = .and
      · have hmem : last ∈ Finset.univ.filter (fun j : Fin (gs ++ [g]).length => (gateAt ⟨gs ++ [g], out⟩ j.val).op = .and) := by
          simp [hlast_gat, hg]
        rw [if_pos hg, Finset.card_erase_add_one hmem]
      · have hnmem : last ∉ Finset.univ.filter (fun j : Fin (gs ++ [g]).length => (gateAt ⟨gs ++ [g], out⟩ j.val).op = .and) := by
          simp [hlast_gat, hg]
        rw [if_neg hg, Finset.erase_eq_of_notMem hnmem, add_zero]
    rw [hsplit]
    by_cases hg : g.op = .and <;> simp [hg]

lemma andCount_le_size (C : Circuit) : andCount C ≤ C.size := by
  unfold andCount Circuit.size
  exact List.length_filter_le _ _

def Reach {α : Type*} (es : List (α × α)) : α → α → Prop :=
  Relation.ReflTransGen (fun a b => (a, b) ∈ es ∨ (b, a) ∈ es)

lemma reach_symm {α : Type*} {es : List (α × α)} {a b : α} (h : Reach es a b) : Reach es b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head hstep.symm ih

lemma reach_trans {α : Type*} {es : List (α × α)} {a b c : α} (h1 : Reach es a b) (h2 : Reach es b c) :
    Reach es a c := Relation.ReflTransGen.trans h1 h2

lemma reach_mono {α : Type*} {e : α × α} {es : List (α × α)} {a b : α} (h : Reach es a b) :
    Reach (e :: es) a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.tail ih (hstep.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _))

lemma reach_cons_cases {α : Type*} {u v : α} {es : List (α × α)} {a b : α}
    (h : Reach ((u, v) :: es) a b) :
    Reach es a b ∨ (Reach es a u ∧ Reach es v b) ∨ (Reach es a v ∧ Reach es u b) := by
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail c d _ hcd ih =>
    have hstep : (c = u ∧ d = v) ∨ (c = v ∧ d = u) ∨ ((c, d) ∈ es ∨ (d, c) ∈ es) := by
      simp only [List.mem_cons, Prod.mk.injEq] at hcd
      rcases hcd with (⟨rfl, rfl⟩ | h1) | (⟨rfl, rfl⟩ | h2)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr h2))
    rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hes
    · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.refl⟩)
      · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.refl⟩)
      · exact Or.inl h1
    · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.refl⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.refl⟩)
    · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Relation.ReflTransGen.tail h1 hes)
      · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.tail h2 hes⟩)
      · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.tail h2 hes⟩)

lemma connected_card_le_edges_add_one {α : Type*} [DecidableEq α]
    (es : List (α × α)) (S : Finset α)
    (hconn : ∀ a ∈ S, ∀ b ∈ S, Reach es a b) :
    S.card ≤ es.length + 1 := by
  classical
  have hcomp : ∀ (L : List (α × α)),
      S.card ≤ (S.image (fun a => S.filter (fun b => Reach L a b))).card + L.length := by
    intro L
    induction L with
    | nil =>
      have hcard : (S.image (fun a => S.filter (fun b => Reach ([] : List (α × α)) a b))).card = S.card := by
        apply Finset.card_image_of_injOn
        intro a ha b hb heq
        dsimp only at heq
        have h1 : ∀ x y : α, Reach ([] : List (α × α)) x y ↔ x = y := by
          intro x y; constructor
          · intro hr; induction hr with
            | refl => rfl
            | tail _ hstep _ => simp at hstep
          · rintro rfl; exact Relation.ReflTransGen.refl
        have ha_mem : a ∈ S.filter (fun x => Reach ([] : List (α × α)) a x) :=
          Finset.mem_filter.mpr ⟨ha, Relation.ReflTransGen.refl⟩
        rw [heq, Finset.mem_filter, h1] at ha_mem
        exact ha_mem.2.symm
      rw [hcard]; simp
    | cons e L' ih =>
      rcases e with ⟨u, v⟩
      let cls0 := S.image (fun a => S.filter (fun b => Reach L' a b))
      let cls1 := S.image (fun a => S.filter (fun b => Reach ((u, v) :: L') a b))
      have hle : cls0.card ≤ cls1.card + 1 := by
        let dropC : Finset α := S.filter (fun b => Reach L' u b)
        let f : Finset α → Finset α := fun C =>
          if hne : C.Nonempty then S.filter (fun b => Reach ((u, v) :: L') hne.choose b) else ∅
        have hsub : (cls0.erase dropC).image f ⊆ cls1 := by
          intro D hD
          obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hD
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hC)
          have hne : (S.filter (fun b => Reach L' a b)).Nonempty :=
            ⟨a, Finset.mem_filter.mpr ⟨ha, Relation.ReflTransGen.refl⟩⟩
          simp only [f, dif_pos hne]
          have hch : hne.choose ∈ S ∧ Reach L' a hne.choose := Finset.mem_filter.mp hne.choose_spec
          refine Finset.mem_image.mpr ⟨hne.choose, hch.1, rfl⟩
        have hinj : Set.InjOn f (cls0.erase dropC : Set (Finset α)) := by
          intro C1 hC1 C2 hC2 heq
          obtain ⟨hC1ne, hC1m⟩ := Finset.mem_erase.mp hC1
          obtain ⟨hC2ne, hC2m⟩ := Finset.mem_erase.mp hC2
          obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp hC1m
          obtain ⟨a2, ha2, rfl⟩ := Finset.mem_image.mp hC2m
          have hne1 : (S.filter (fun b => Reach L' a1 b)).Nonempty := ⟨a1, Finset.mem_filter.mpr ⟨ha1, Relation.ReflTransGen.refl⟩⟩
          have hne2 : (S.filter (fun b => Reach L' a2 b)).Nonempty := ⟨a2, Finset.mem_filter.mpr ⟨ha2, Relation.ReflTransGen.refl⟩⟩
          simp only [f, dif_pos hne1, dif_pos hne2] at heq
          have hch1 := Finset.mem_filter.mp hne1.choose_spec
          have hch2 := Finset.mem_filter.mp hne2.choose_spec
          have hmem : hne1.choose ∈ S.filter (fun b => Reach ((u, v) :: L') hne2.choose b) := by
            rw [← heq]; exact Finset.mem_filter.mpr ⟨hch1.1, Relation.ReflTransGen.refl⟩
          have hreach12 : Reach ((u, v) :: L') a1 a2 :=
            reach_trans (reach_mono hch1.2) (reach_trans (reach_symm (Finset.mem_filter.mp hmem).2) (reach_mono (reach_symm hch2.2)))
          have hnotu1 : ¬ Reach L' u a1 := by
            intro hu
            apply hC1ne
            ext b; simp only [dropC, Finset.mem_filter]
            exact ⟨fun ⟨hb, h⟩ => ⟨hb, reach_trans hu h⟩, fun ⟨hb, h⟩ => ⟨hb, reach_trans (reach_symm hu) h⟩⟩
          have hnotu2 : ¬ Reach L' u a2 := by
            intro hu
            apply hC2ne
            ext b; simp only [dropC, Finset.mem_filter]
            exact ⟨fun ⟨hb, h⟩ => ⟨hb, reach_trans hu h⟩, fun ⟨hb, h⟩ => ⟨hb, reach_trans (reach_symm hu) h⟩⟩
          have hreach_old : Reach L' a1 a2 := by
            rcases reach_cons_cases hreach12 with h | ⟨h1, _⟩ | ⟨_, h2⟩
            · exact h
            · exact absurd (reach_symm h1) hnotu1
            · exact absurd h2 hnotu2
          ext b; simp only [Finset.mem_filter]
          exact ⟨fun ⟨hb, h⟩ => ⟨hb, reach_trans (reach_symm hreach_old) h⟩,
            fun ⟨hb, h⟩ => ⟨hb, reach_trans hreach_old h⟩⟩
        have hcard_er : (cls0.erase dropC).card ≤ cls1.card := by
          rw [← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card hsub
        have : cls0.card ≤ (cls0.erase dropC).card + 1 := by
          by_cases h : dropC ∈ cls0
          · rw [Finset.card_erase_add_one h]
          · rw [Finset.erase_eq_of_notMem h]; omega
        omega
      dsimp only [cls0, cls1] at hle
      simp only [List.length_cons]
      omega
  have h1 := hcomp es
  have hcls : (S.image (fun a => S.filter (fun b => Reach es a b))).card ≤ 1 := by
    by_cases hne : S.Nonempty
    · obtain ⟨a0, ha0⟩ := hne
      have hsub : S.image (fun a => S.filter (fun b => Reach es a b)) ⊆ {S} := by
        intro C hC
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hC
        rw [Finset.mem_singleton]
        ext b; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hb; exact hconn a ha b hb
      exact le_trans (Finset.card_le_card hsub) (by simp)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  omega

def productBit {n : Nat} (x : Fin n → Bool) (e : Finset (Fin n)) : Bool :=
  decide (∀ i ∈ e, x i = true)

lemma productBit_eq_imp_eq {n : Nat} {e1 e2 : Finset (Fin n)}
    (h : ∀ x : Fin n → Bool, productBit x e1 = productBit x e2) : e1 = e2 := by
  ext i
  constructor
  · intro hi
    have h1 := h (fun j => decide (j ∈ e2))
    have hr : productBit (fun j => decide (j ∈ e2)) e2 = true := by
      simp [productBit]
    rw [hr] at h1
    simp only [productBit, decide_eq_true_eq] at h1
    exact h1 i hi
  · intro hi
    have h1 := h (fun j => decide (j ∈ e1))
    have hl : productBit (fun j => decide (j ∈ e1)) e1 = true := by
      simp [productBit]
    rw [hl] at h1
    have h2 : productBit (fun j => decide (j ∈ e1)) e2 = true := h1.symm
    simp only [productBit, decide_eq_true_eq] at h2
    exact h2 i hi

def chainAndAux (start : Nat) (acc : Nat) : List Nat → List Gate × Nat
  | [] => ([], acc)
  | w :: ws =>
    let res := chainAndAux (start + 1) start ws
    (⟨.and, [acc, w]⟩ :: res.1, res.2)

lemma chainAndAux_size (start acc : Nat) (ws : List Nat) :
    (chainAndAux start acc ws).1.length = ws.length := by
  induction ws generalizing start acc with
  | nil => rfl
  | cons w ws ih => simp [chainAndAux, ih]

lemma chainAndAux_monotone (start acc : Nat) (ws : List Nat) :
    Monotone2 ⟨(chainAndAux start acc ws).1, 0⟩ := by
  induction ws generalizing start acc with
  | nil => intro g hg; simp [chainAndAux] at hg
  | cons w ws ih =>
    intro g hg
    simp only [chainAndAux, List.mem_cons] at hg
    rcases hg with rfl | hg'
    · exact ⟨by simp, by simp⟩
    · exact ih (start + 1) start g hg'

lemma chainAndAux_readsBack (start acc : Nat) (ws : List Nat)
    (hacc : acc < start) (hws : ∀ w ∈ ws, w < start) :
    ReadsBack start ⟨(chainAndAux start acc ws).1, 0⟩ := by
  induction ws generalizing start acc with
  | nil => intro j hj; simp [chainAndAux] at hj
  | cons w ws ih =>
    intro j hj i hi
    cases j with
    | zero =>
      simp only [gateAt, chainAndAux, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
        List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · simpa using hacc
      · simpa using hws i List.mem_cons_self
    | succ j' =>
      have hih := ih (start + 1) start (by omega) (fun u hu => by have := hws u (List.mem_cons_of_mem _ hu); omega)
      have hj' : j' < (chainAndAux (start + 1) start ws).1.length := by
        simp only [chainAndAux, List.length_cons] at hj; omega
      have hgat : gateAt ⟨(chainAndAux start acc (w :: ws)).1, 0⟩ (j' + 1) =
          gateAt ⟨(chainAndAux (start + 1) start ws).1, 0⟩ j' := by
        simp [gateAt, chainAndAux]
      rw [hgat] at hi
      have h1 := hih j' hj' i hi
      omega

lemma chainAndAux_out_lt (start acc : Nat) (ws : List Nat) (hacc : acc < start) :
    (chainAndAux start acc ws).2 < start + ws.length := by
  induction ws generalizing start acc with
  | nil => simpa [chainAndAux] using hacc
  | cons w ws ih =>
    have := ih (start + 1) start (by omega)
    simp only [chainAndAux, List.length_cons]
    omega

lemma chainAndAux_eval (xs : List Bool) (acc : Nat) (ws : List Nat)
    (hacc : acc < xs.length) (hws : ∀ w ∈ ws, w < xs.length) :
    (Circuit.wires ⟨(chainAndAux xs.length acc ws).1, 0⟩ xs).getD (chainAndAux xs.length acc ws).2 false =
      (xs.getD acc false && ws.all (fun w => xs.getD w false)) := by
  induction ws generalizing xs acc with
  | nil =>
    simp [chainAndAux, Circuit.wires]
  | cons w ws ih =>
    let xs1 := xs ++ [xs.getD acc false && xs.getD w false]
    have hfold : Circuit.wires ⟨(chainAndAux xs.length acc (w :: ws)).1, 0⟩ xs =
        Circuit.wires ⟨(chainAndAux xs1.length xs.length ws).1, 0⟩ xs1 := by
      have hlen1 : xs1.length = xs.length + 1 := by simp [xs1]
      simp only [chainAndAux, Circuit.wires, List.foldl_cons, GateOp.eval, List.map_cons, List.map_nil,
        List.all_cons, List.all_nil, id_eq, Bool.and_true, hlen1]
      rfl
    have hres_eq : (chainAndAux xs.length acc (w :: ws)).2 = (chainAndAux xs1.length xs.length ws).2 := by
      have hlen1 : xs1.length = xs.length + 1 := by simp [xs1]
      simp [chainAndAux, hlen1]
    rw [hfold, hres_eq]
    have hih := ih xs1 xs.length (by simp [xs1]) (fun u hu => by have := hws u (List.mem_cons_of_mem _ hu); simp [xs1]; omega)
    rw [hih]
    have hget_last : xs1.getD xs.length false = (xs.getD acc false && xs.getD w false) := by
      simp [xs1, List.getD_eq_getElem?_getD]
    have hget_ws : ws.all (fun u => xs1.getD u false) = ws.all (fun u => xs.getD u false) := by
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true]
      constructor <;> intro h u hu
      · have hult : u < xs.length := hws u (List.mem_cons_of_mem _ hu)
        simpa [xs1, List.getD_eq_getElem?_getD, List.getElem?_append_left hult] using h u hu
      · have hult : u < xs.length := hws u (List.mem_cons_of_mem _ hu)
        simpa [xs1, List.getD_eq_getElem?_getD, List.getElem?_append_left hult] using h u hu
    rw [hget_last, hget_ws, List.all_cons, Bool.and_assoc]

lemma upper_bound (n q s : Nat) (E D : Finset (Finset (Fin n))) (hDE : D ⊆ E) (hE2 : ∀ e ∈ E, e.card = 2)
    (freeOr : Bool)
    (hs : n - 1 + E.card - min q ((D.powerset.filter (fun M => ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b)).sup Finset.card) ≤ s) :
    let matching := fun M : Finset (Finset (Fin n)) => ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b
    let legal := fun (w : Nat) (C : Circuit) => Monotone2 C ∧ ReadsBack w C
    let price := fun C : Circuit => if freeOr then (C.gates.filter (fun g => decide (g.op = .and))).length else C.size
    ∃ (k : Nat) (P A B : Circuit),
      k ≤ q ∧ legal (n+2) P ∧ legal (n+2+k) A ∧ legal (n+2+k) B ∧
      price P + price A + price B ≤ s ∧
      ∃ (ports : Fin k → Fin (n+2+P.size)) (f : Fin (n+2+k+A.size))
        (tap : {e // e ∈ E} → Fin (n+2+k+B.size)),
        let raw := fun x : Fin n → Bool => List.ofFn x ++ [false,true]
        let send := fun (x : Fin n → Bool) (j : Fin k) =>
          (P.wires (raw x)).getD (ports j).val false
        (∀ j, ∀ e ∈ E, (∀ x, send x j = productBit x e) → e ∈ D) ∧
        ∀ x : Fin n → Bool,
          let xs := raw x ++ List.ofFn (send x)
          (A.wires xs).getD f.val false = (List.ofFn x).all id ∧
          ∀ e, (B.wires xs).getD (tap e).val false = productBit x e.val := by
  classical
  let matching := fun M : Finset (Finset (Fin n)) => ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b
  let nu := (D.powerset.filter matching).sup Finset.card
  have hne_fam : (D.powerset.filter matching).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun _ ha => False.elim (Finset.notMem_empty _ ha)⟩⟩
  obtain ⟨M0, hM0mem, hM0card⟩ := Finset.exists_mem_eq_sup (D.powerset.filter matching) hne_fam Finset.card
  have hM0D : M0 ⊆ D := Finset.mem_powerset.mp (Finset.mem_filter.mp hM0mem).1
  have hM0m : matching M0 := (Finset.mem_filter.mp hM0mem).2
  let k := min q nu
  have hk_le_M0 : k ≤ M0.card := by rw [← hM0card]; exact Nat.min_le_right q nu
  obtain ⟨M, hMM0, hMcard⟩ := Finset.exists_subset_card_eq hk_le_M0
  have hMD : M ⊆ D := Finset.Subset.trans hMM0 hM0D
  have hME : M ⊆ E := Finset.Subset.trans hMD hDE
  have hMm : matching M := fun a ha b hb => hM0m a (hMM0 ha) b (hMM0 hb)
  have h2k_le_n : 2 * k ≤ n := by
    have hdisj : Set.PairwiseDisjoint (M : Set (Finset (Fin n))) id := fun a ha b hb hne => hMm a ha b hb hne
    have hbiu : (M.biUnion id).card = 2 * k := by
      rw [Finset.card_biUnion hdisj]
      simp only [id_eq]
      have h2 : ∀ e ∈ M, e.card = 2 := fun e he => hE2 e (hME he)
      rw [Finset.sum_congr rfl (fun e he => h2 e he), Finset.sum_const, smul_eq_mul, hMcard]
      ring
    have hle : (M.biUnion id).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
    simpa [hbiu] using hle
  let pairGate : Finset (Fin n) → Gate := fun e => ⟨.and, e.toList.map Fin.val⟩
  have hpairGate_eval : ∀ (e : Finset (Fin n)) (xs : List Bool) (x : Fin n → Bool),
      e.card = 2 → (∀ i : Fin n, xs.getD i.val false = x i) →
      (pairGate e).op.eval ((pairGate e).inputs.map fun i => xs.getD i false) = productBit x e := by
    intro e xs x _ hxs
    simp only [pairGate, GateOp.eval, List.map_map, Function.comp_def, productBit]
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_map, Finset.mem_toList, id_eq, decide_eq_true_eq]
    constructor
    · intro hall i hi
      have := hall (xs.getD i.val false) ⟨i, hi, rfl⟩
      rwa [hxs i] at this
    · rintro hall _ ⟨i, hi, rfl⟩
      rw [hxs i]; exact hall i hi
  let MList : List (Finset (Fin n)) := M.toList
  have hMList_len : MList.length = k := by rw [Finset.length_toList, hMcard]
  let P : Circuit := ⟨MList.map pairGate, 0⟩
  have hPsize : P.size = k := by simp [P, Circuit.size, hMList_len]
  have hPM : Monotone2 P := by
    intro g hg
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
    refine ⟨Or.inl rfl, ?_⟩
    simp only [pairGate, List.length_map, Finset.length_toList]
    have := hE2 e (hME (Finset.mem_toList.mp he)); omega
  have hPR : ReadsBack (n + 2) P := by
    intro j hj i hi
    have hj' : j < MList.length := by simpa [P] using hj
    have hgat : gateAt P j = pairGate (MList[j]) := by
      simp [P, gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    rw [hgat] at hi
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hi
    omega
  let ports : Fin k → Fin (n + 2 + P.size) := fun j => ⟨n + 2 + j.val, by omega⟩
  have hsend_eq : ∀ (x : Fin n → Bool) (j : Fin k),
      (P.wires (List.ofFn x ++ [false, true])).getD (ports j).val false = productBit x (MList[j.val]'(by omega)) := by
    intro x j
    have hraw_len : (List.ofFn x ++ [false, true]).length = n + 2 := by simp
    have hjP : j.val < P.size := by omega
    have h1 := wires_getD_gate P (List.ofFn x ++ [false, true]) (hraw_len ▸ hPR) hjP
    rw [hraw_len] at h1
    dsimp only [ports]
    rw [h1]
    have hgat : gateAt P j.val = pairGate (MList[j.val]'(by omega)) := by
      simp [P, gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j.val < MList.length)]
    rw [hgat]
    apply hpairGate_eval _ _ x (hE2 _ (hME (Finset.mem_toList.mp (List.getElem_mem _))))
    intro i
    rw [wires_getD_input P _ (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp : i.val < (List.ofFn x).length)]
  let Erem : List (Finset (Fin n)) := (E \ M).toList
  have hErem_len : Erem.length = E.card - k := by
    rw [Finset.length_toList]
    have := Finset.card_sdiff_add_card_eq_card hME
    omega
  let B : Circuit := ⟨Erem.map pairGate, 0⟩
  have hBsize : B.size = E.card - k := by simp [B, Circuit.size, hErem_len]
  have hBM : Monotone2 B := by
    intro g hg
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
    refine ⟨Or.inl rfl, ?_⟩
    simp only [pairGate, List.length_map, Finset.length_toList]
    have := hE2 e (Finset.mem_sdiff.mp (Finset.mem_toList.mp he)).1; omega
  have hBR : ReadsBack (n + 2 + k) B := by
    intro j hj i hi
    have hj' : j < Erem.length := by simpa [B] using hj
    have hgat : gateAt B j = pairGate (Erem[j]) := by
      simp [B, gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    rw [hgat] at hi
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hi
    omega
  have htap_ex : ∀ e : {e // e ∈ E}, ∃ w : Fin (n + 2 + k + B.size),
      ∀ x : Fin n → Bool,
        let raw := List.ofFn x ++ [false, true]
        let send : Fin k → Bool := fun j => (P.wires raw).getD (ports j).val false
        (B.wires (raw ++ List.ofFn send)).getD w.val false = productBit x e.val := by
    intro ⟨e, heE⟩
    by_cases heM : e ∈ M
    · obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr heM)
      have hidx_k : idx < k := by rw [← hMList_len]; exact hidx_lt
      change MList[idx] = e at hidx_eq
      refine ⟨⟨n + 2 + idx, by omega⟩, fun x => ?_⟩
      dsimp only
      rw [wires_getD_input B _ (by simp; omega)]
      have hraw_len : (List.ofFn x ++ [false, true]).length = n + 2 := by simp
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : (List.ofFn x ++ [false, true]).length ≤ n + 2 + idx),
        hraw_len, Nat.add_sub_cancel_left]
      simp only [List.getElem?_ofFn, dif_pos hidx_k, Option.getD_some]
      have hs := hsend_eq x ⟨idx, hidx_k⟩
      simpa [hidx_eq] using hs
    · have heS : e ∈ E \ M := Finset.mem_sdiff.mpr ⟨heE, heM⟩
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr heS)
      change idx < Erem.length at hidx_lt
      change Erem[idx] = e at hidx_eq
      have hidx_B : idx < B.size := by rw [hBsize, ← hErem_len]; exact hidx_lt
      refine ⟨⟨n + 2 + k + idx, by omega⟩, fun x => ?_⟩
      dsimp only
      have hxs_len : ((List.ofFn x ++ [false, true]) ++ List.ofFn (fun j : Fin k => (P.wires (List.ofFn x ++ [false, true])).getD (ports j).val false)).length = n + 2 + k := by
        simp; omega
      have h1 := wires_getD_gate B _ (hxs_len ▸ hBR) hidx_B
      rw [hxs_len] at h1
      rw [h1]
      have hgat : gateAt B idx = pairGate e := by
        simp [B, gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, hidx_eq]
      rw [hgat]
      apply hpairGate_eval e _ x (hE2 e heE)
      intro i
      rw [wires_getD_input B _ (by simp; omega)]
      have hlt1 : i.val < (List.ofFn x ++ [false, true]).length := by simp; omega
      have hlt2 : i.val < (List.ofFn x).length := by simp
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1, List.getElem?_append_left hlt2]
  choose tap htap using htap_ex
  have hA_ex : ∃ (A : Circuit) (f : Fin (n + 2 + k + A.size)),
      Monotone2 A ∧ ReadsBack (n + 2 + k) A ∧ A.size ≤ n - 1 - k ∧
      ∀ x : Fin n → Bool,
        let raw := List.ofFn x ++ [false, true]
        let send : Fin k → Bool := fun j => (P.wires raw).getD (ports j).val false
        (A.wires (raw ++ List.ofFn send)).getD f.val false = (List.ofFn x).all id := by
    by_cases hn0 : n = 0
    · refine ⟨⟨[], 0⟩, ⟨n + 1, by simp [Circuit.size]; omega⟩, fun _ h => False.elim (List.not_mem_nil h),
        fun _ h => False.elim (by simp [Circuit.size] at h), by simp [Circuit.size], fun x => ?_⟩
      dsimp only
      rw [wires_getD_input ⟨[], 0⟩ _ (by simp)]
      subst hn0
      simp [List.getD_eq_getElem?_getD]
    · have hn1 : 1 ≤ n := by omega
      let U : Finset (Fin n) := Finset.univ \ M.biUnion id
      have hUcard : U.card = n - 2 * k := by
        have hdisj : Set.PairwiseDisjoint (M : Set (Finset (Fin n))) id := fun a ha b hb hne => hMm a ha b hb hne
        have hbiu : (M.biUnion id).card = 2 * k := by
          rw [Finset.card_biUnion hdisj]
          simp only [id_eq]
          rw [Finset.sum_congr rfl (fun e he => hE2 e (hME he)), Finset.sum_const, smul_eq_mul, hMcard]
          ring
        have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (M.biUnion id))
        have huniv : (Finset.univ : Finset (Fin n)).card = n := by simp
        dsimp only [U]; omega
      let W : List Nat := (List.ofFn (fun j : Fin k => n + 2 + j.val)) ++ U.toList.map Fin.val
      have hWlen : W.length = n - k := by
        simp only [W, List.length_append, List.length_ofFn, List.length_map, Finset.length_toList, hUcard]
        omega
      have hWlt : ∀ w ∈ W, w < n + 2 + k := by
        intro w hw
        simp only [W, List.mem_append, List.mem_ofFn, List.mem_map, Finset.mem_toList] at hw
        rcases hw with ⟨j, rfl⟩ | ⟨u, _, rfl⟩ <;> omega
      cases hW : W with
      | nil =>
        have : W.length = 0 := by simp [hW]
        omega
      | cons w0 ws =>
        let res := chainAndAux (n + 2 + k) w0 ws
        let A : Circuit := ⟨res.1, 0⟩
        have hAsize : A.size = ws.length := chainAndAux_size (n + 2 + k) w0 ws
        have hws_len : ws.length = n - 1 - k := by
          have : W.length = ws.length + 1 := by simp [hW]
          omega
        refine ⟨A, ⟨res.2, by rw [hAsize]; exact chainAndAux_out_lt (n + 2 + k) w0 ws (hWlt w0 (by rw [hW]; simp))⟩,
          chainAndAux_monotone (n + 2 + k) w0 ws,
          chainAndAux_readsBack (n + 2 + k) w0 ws (hWlt w0 (by rw [hW]; simp)) (fun w hw => hWlt w (by rw [hW]; exact List.mem_cons_of_mem _ hw)),
          by omega, fun x => ?_⟩
        dsimp only
        let raw := List.ofFn x ++ [false, true]
        let send : Fin k → Bool := fun j => (P.wires raw).getD (ports j).val false
        let xs := raw ++ List.ofFn send
        have hxs_len : xs.length = n + 2 + k := by simp [xs, raw]; omega
        have hev := chainAndAux_eval xs w0 ws (by rw [hxs_len]; exact hWlt w0 (by rw [hW]; simp))
          (fun w hw => by rw [hxs_len]; exact hWlt w (by rw [hW]; exact List.mem_cons_of_mem _ hw))
        rw [hxs_len] at hev
        change (Circuit.wires ⟨(chainAndAux (n + 2 + k) w0 ws).1, 0⟩ xs).getD (chainAndAux (n + 2 + k) w0 ws).2 false = _
        rw [hev]
        have hall_W : (xs.getD w0 false && ws.all (fun w => xs.getD w false)) = W.all (fun w => xs.getD w false) := by
          rw [hW, List.all_cons]
        rw [hall_W]
        rw [Bool.eq_iff_iff]
        simp only [List.all_eq_true, id_eq, List.mem_ofFn]
        constructor
        · rintro hWtrue _ ⟨i, rfl⟩
          by_cases hiU : i ∈ U
          · have hmem : i.val ∈ W := List.mem_append_right _ (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hiU, rfl⟩)
            have h1 := hWtrue i.val hmem
            have hget : xs.getD i.val false = x i := by
              have hlt1 : i.val < raw.length := by simp [raw]; omega
              have hlt2 : i.val < (List.ofFn x).length := by simp
              simp [xs, raw, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1, List.getElem?_append_left hlt2]
            rwa [hget] at h1
          · have hiM : i ∈ M.biUnion id := by
              by_contra hnot
              exact hiU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩)
            obtain ⟨e, heM, hie⟩ := Finset.mem_biUnion.mp hiM
            obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr heM)
            have hidx_k : idx < k := by rw [← hMList_len]; exact hidx_lt
            change MList[idx] = e at hidx_eq
            have hmem : n + 2 + idx ∈ W := List.mem_append_left _ (List.mem_ofFn.mpr ⟨⟨idx, hidx_k⟩, rfl⟩)
            have h1 := hWtrue (n + 2 + idx) hmem
            have hraw_len : raw.length = n + 2 := by simp [raw]
            have hget : xs.getD (n + 2 + idx) false = send ⟨idx, hidx_k⟩ := by
              simp [xs, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : raw.length ≤ n + 2 + idx),
                hraw_len, List.getElem?_ofFn, dif_pos hidx_k]
            rw [hget] at h1
            have hs := hsend_eq x ⟨idx, hidx_k⟩
            rw [hidx_eq] at hs
            have hpb : productBit x e = true := by rw [← hs]; exact h1
            simp only [productBit, decide_eq_true_eq] at hpb
            exact hpb i hie
        · intro hxall w hw
          simp only [W, List.mem_append, List.mem_ofFn, List.mem_map, Finset.mem_toList] at hw
          rcases hw with ⟨j, rfl⟩ | ⟨u, _, rfl⟩
          · have hraw_len : raw.length = n + 2 := by simp [raw]
            have hget : xs.getD (n + 2 + j.val) false = send j := by
              simp [xs, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : raw.length ≤ n + 2 + j.val),
                hraw_len, List.getElem?_ofFn, dif_pos j.isLt]
            rw [hget]
            have hs := hsend_eq x j
            dsimp only [send, raw]; rw [hs]
            simp only [productBit, decide_eq_true_eq]
            intro i _
            exact hxall (x i) ⟨i, rfl⟩
          · have hget : xs.getD u.val false = x u := by
              have hlt1 : u.val < raw.length := by simp [raw]; omega
              have hlt2 : u.val < (List.ofFn x).length := by simp
              simp [xs, raw, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1, List.getElem?_append_left hlt2]
            rw [hget]
            exact hxall (x u) ⟨u, rfl⟩
  obtain ⟨A, f, hAM, hAR, hAsize, hAeval⟩ := hA_ex
  have hprice_le : ∀ C : Circuit, (if freeOr then (C.gates.filter (fun g => decide (g.op = .and))).length else C.size) ≤ C.size := by
    intro C; split_ifs; exact List.length_filter_le _ _; exact le_rfl
  have htot : (if freeOr then (P.gates.filter (fun g => decide (g.op = .and))).length else P.size) +
      (if freeOr then (A.gates.filter (fun g => decide (g.op = .and))).length else A.size) +
      (if freeOr then (B.gates.filter (fun g => decide (g.op = .and))).length else B.size) ≤ s := by
    have hp := hprice_le P
    have ha := hprice_le A
    have hb := hprice_le B
    have hs' : n - 1 + E.card - k ≤ s := hs
    have hkE : k ≤ E.card := by rw [← hMcard]; exact Finset.card_le_card hME
    by_cases hn0 : n = 0
    · have hk0 : k = 0 := by omega
      omega
    · have hk_lt : k ≤ n - 1 := by omega
      omega
  refine ⟨k, P, A, B, Nat.min_le_left q nu, ⟨hPM, hPR⟩, ⟨hAM, hAR⟩, ⟨hBM, hBR⟩, htot, ports, f, tap, ?_, ?_⟩
  · intro j e heE hsend
    have h1 : ∀ x, productBit x (MList[j.val]'(by omega)) = productBit x e := fun x => (hsend_eq x j).symm.trans (hsend x)
    have heq := productBit_eq_imp_eq h1
    rw [← heq]
    exact hMD (Finset.mem_toList.mp (List.getElem_mem _))
  · intro x
    exact ⟨hAeval x, fun e => htap e x⟩

lemma min_wire_is_and (w : Nat) (C : Circuit) (hM : Monotone2 C) (hR : ReadsBack w C)
    (n : Nat) (inp : (Fin n → Bool) → List Bool)
    (hLen : ∀ x, (inp x).length = w)
    (hMono : ∀ x y : Fin n → Bool, (∀ i, x i = true → y i = true) →
      ∀ r < w, (inp x).getD r false = true → (inp y).getD r false = true)
    (e : Finset (Fin n)) (he2 : e.card = 2)
    (hNoInp : ∀ r < w, ¬ (∀ x, (inp x).getD r false = productBit x e))
    (hExists : ∃ idx < w + C.size, ∀ x, (C.wires (inp x)).getD idx false = productBit x e) :
    ∃ j : Fin C.size, (gateAt C j.val).op = .and ∧
      ∀ x, (C.wires (inp x)).getD (w + j.val) false = productBit x e := by
  classical
  let idx0 := Nat.find hExists
  have hspec := Nat.find_spec hExists
  have hmin : ∀ r < idx0, ¬ (∀ x, (C.wires (inp x)).getD r false = productBit x e) := by
    intro r hr hcomp
    exact Nat.find_min hExists hr ⟨by omega, hcomp⟩
  have hge : w ≤ idx0 := by
    by_contra hlt
    apply hNoInp idx0 (by omega)
    intro x
    have := hspec.2 x
    rwa [wires_getD_input C (inp x) (by rw [hLen x]; omega)] at this
  let j : Fin C.size := ⟨idx0 - w, by omega⟩
  have hidx_eq : idx0 = w + j.val := by dsimp [j]; omega
  refine ⟨j, ?_, fun x => by rw [← hidx_eq]; exact hspec.2 x⟩
  have hgmem : gateAt C j.val ∈ C.gates := by
    simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
    exact List.getElem_mem j.isLt
  rcases (hM _ hgmem).1 with hop | hop
  · exact hop
  · exfalso
    let xe : Fin n → Bool := fun i => decide (i ∈ e)
    have hev : (C.wires (inp xe)).getD (w + j.val) false = true := by
      rw [← hidx_eq, hspec.2 xe]; simp [productBit, xe]
    have hgate_xe := wires_getD_gate C (inp xe) (hLen xe ▸ hR) j.isLt
    rw [hLen xe, hop] at hgate_xe
    rw [hgate_xe] at hev
    simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at hev
    rcases hev with ⟨_, ⟨c, hc_in, rfl⟩, hc_true⟩
    have hclt : c < w + j.val := hR j.val j.isLt c hc_in
    apply hmin c (by omega)
    intro x
    by_cases hpb : productBit x e = true
    · rw [hpb]
      have hle : ∀ i, xe i = true → x i = true := by
        intro i hi
        simp only [xe, decide_eq_true_eq] at hi
        simp only [productBit, decide_eq_true_eq] at hpb
        exact hpb i hi
      exact wires_monotone C hM hR (inp xe) (inp x) (hLen xe) (hLen x) (hMono xe x hle) c (by omega) hc_true
    · have hpbf : productBit x e = false := Bool.eq_false_iff.mpr hpb
      rw [hpbf]
      by_contra hct
      have hct' : (C.wires (inp x)).getD c false = true := Bool.eq_true_of_not_eq_false hct
      have hgx := wires_getD_gate C (inp x) (hLen x ▸ hR) j.isLt
      rw [hLen x, hop] at hgx
      have htrue : (C.wires (inp x)).getD (w + j.val) false = true := by
        rw [hgx]; simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
        exact ⟨_, ⟨c, hc_in, rfl⟩, hct'⟩
      have hfalse : (C.wires (inp x)).getD (w + j.val) false = false := by
        rw [← hidx_eq, hspec.2 x, hpbf]
      rw [htrue] at hfalse
      exact Bool.noConfusion hfalse

lemma lower_bound (n q s : Nat) (E D : Finset (Finset (Fin n))) (hDE : D ⊆ E) (hE2 : ∀ e ∈ E, e.card = 2)
    (freeOr : Bool)
    (k : Nat) (P A B : Circuit)
    (hkq : k ≤ q) (hPM : Monotone2 P) (hPR : ReadsBack (n + 2) P)
    (hAM : Monotone2 A) (hAR : ReadsBack (n + 2 + k) A)
    (hBM : Monotone2 B) (hBR : ReadsBack (n + 2 + k) B)
    (hprice : (if freeOr then (P.gates.filter (fun g => decide (g.op = .and))).length else P.size) +
              (if freeOr then (A.gates.filter (fun g => decide (g.op = .and))).length else A.size) +
              (if freeOr then (B.gates.filter (fun g => decide (g.op = .and))).length else B.size) ≤ s)
    (ports : Fin k → Fin (n + 2 + P.size)) (f : Fin (n + 2 + k + A.size))
    (tap : {e // e ∈ E} → Fin (n + 2 + k + B.size))
    (hD : ∀ j, ∀ e ∈ E, (∀ x : Fin n → Bool, (P.wires (List.ofFn x ++ [false, true])).getD (ports j).val false = productBit x e) → e ∈ D)
    (hEval : ∀ x : Fin n → Bool,
      let raw := List.ofFn x ++ [false, true]
      let send : Fin k → Bool := fun j => (P.wires raw).getD (ports j).val false
      let xs := raw ++ List.ofFn send
      (A.wires xs).getD f.val false = (List.ofFn x).all id ∧
      ∀ e, (B.wires xs).getD (tap e).val false = productBit x e.val) :
    n - 1 + E.card - min q ((D.powerset.filter (fun M => ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b)).sup Finset.card) ≤ s := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    have hE0 : E = ∅ := by
      ext e; simp only [Finset.notMem_empty, iff_false]
      intro he
      have := hE2 e he
      have : e.card ≤ 0 := by simpa using Finset.card_le_card (Finset.subset_univ e)
      omega
    rw [hE0]; simp
  have hAnd_le_s : andCount P + andCount A + andCount B ≤ s := by
    have hle : ∀ C : Circuit, andCount C ≤ if freeOr then (C.gates.filter (fun g => decide (g.op = .and))).length else C.size := by
      intro C; split_ifs; exact le_rfl; exact andCount_le_size C
    have := hle P; have := hle A; have := hle B; omega
  let raw : (Fin n → Bool) → List Bool := fun x => List.ofFn x ++ [false, true]
  let send : (Fin n → Bool) → Fin k → Bool := fun x j => (P.wires (raw x)).getD (ports j).val false
  let xs : (Fin n → Bool) → List Bool := fun x => raw x ++ List.ofFn (send x)
  have hraw_len : ∀ x, (raw x).length = n + 2 := fun x => by simp [raw]
  have hxs_len : ∀ x, (xs x).length = n + 2 + k := fun x => by simp [xs, raw]; omega
  have hxs_getD_port : ∀ (x : Fin n → Bool) (r : Nat) (hr1 : ¬ r < n + 2) (hr2 : r < n + 2 + k),
      (xs x).getD r false = send x ⟨r - (n + 2), by omega⟩ := by
    intro x r hr1 hr2
    have hge : (raw x).length ≤ r := by rw [hraw_len x]; omega
    have hlt : r - (n + 2) < k := by omega
    dsimp only [xs]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hraw_len x, List.getElem?_ofFn, dif_pos hlt]
    rfl
  have hraw_mono : ∀ x y : Fin n → Bool, (∀ i, x i = true → y i = true) →
      ∀ r < n + 2, (raw x).getD r false = true → (raw y).getD r false = true := by
    intro x y hle r hr hrx
    by_cases hrn : r < n
    · simp only [raw, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega : r < (List.ofFn x).length),
        List.getElem?_append_left (by simp; omega : r < (List.ofFn y).length), List.getElem?_ofFn, dif_pos hrn, Option.getD_some] at hrx ⊢
      exact hle ⟨r, hrn⟩ hrx
    · have : r = n ∨ r = n + 1 := by omega
      rcases this with rfl | rfl
      · simp [raw, List.getD_eq_getElem?_getD] at hrx
      · simp [raw, List.getD_eq_getElem?_getD]
  have hxs_mono : ∀ x y : Fin n → Bool, (∀ i, x i = true → y i = true) →
      ∀ r < n + 2 + k, (xs x).getD r false = true → (xs y).getD r false = true := by
    intro x y hle r hr hrx
    by_cases h1 : r < n + 2
    · simp only [xs, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hraw_len x]; omega),
        List.getElem?_append_left (by rw [hraw_len y]; omega)] at hrx ⊢
      exact hraw_mono x y hle r h1 (by simpa [List.getD_eq_getElem?_getD] using hrx)
    · have h2 : r - (n + 2) < k := by omega
      rw [hxs_getD_port x r h1 hr] at hrx
      rw [hxs_getD_port y r h1 hr]
      exact wires_monotone P hPM hPR (raw x) (raw y) (hraw_len x) (hraw_len y) (hraw_mono x y hle) (ports ⟨r - (n + 2), h2⟩).val (ports ⟨r - (n + 2), h2⟩).isLt hrx
  have hraw_no_edge : ∀ e ∈ E, ∀ r < n + 2, ¬ (∀ x, (raw x).getD r false = productBit x e) := by
    intro e heE r hr hcomp
    by_cases hrn : r < n
    · let xr : Fin n → Bool := fun i => decide (i.val = r)
      have h1 := hcomp xr
      have hl : (raw xr).getD r false = true := by
        simp [raw, xr, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega : r < (List.ofFn xr).length),
          List.getElem?_ofFn, dif_pos hrn]
      rw [hl] at h1
      have hpb : ∀ i ∈ e, i.val = r := by
        have : productBit xr e = true := h1.symm
        simpa [productBit, xr] using this
      have hsub : e ⊆ {⟨r, hrn⟩} := fun i hi => Finset.mem_singleton.mpr (Fin.ext (hpb i hi))
      have : e.card ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
      have := hE2 e heE; omega
    · have : r = n ∨ r = n + 1 := by omega
      rcases this with rfl | rfl
      · have h1 := hcomp (fun _ => true)
        simp [raw, productBit, List.getD_eq_getElem?_getD] at h1
      · have h1 := hcomp (fun _ => false)
        have hne : e.Nonempty := Finset.card_pos.mp (by have := hE2 e heE; omega)
        obtain ⟨i0, hi0⟩ := hne
        have hr0 : productBit (fun _ => false) e = false := by
          simp only [productBit, decide_eq_false_iff_not]; push Not; exact ⟨i0, hi0, by decide⟩
        simp [raw, hr0, List.getD_eq_getElem?_getD] at h1
  let H : Finset (Finset (Fin n)) := E.filter (fun e => ∃ j : Fin k, ∀ x, send x j = productBit x e)
  have hHE : H ⊆ E := Finset.filter_subset _ E
  have hHD : H ⊆ D := by
    intro e he
    obtain ⟨heE, j, hj⟩ := Finset.mem_filter.mp he
    exact hD j e heE hj
  have hHk : H.card ≤ k := by
    have hport : ∀ e : {e // e ∈ H}, ∃ j : Fin k, ∀ x, send x j = productBit x e.val :=
      fun ⟨e, he⟩ => (Finset.mem_filter.mp he).2
    choose jp hjp using hport
    have hinj : Function.Injective jp := by
      intro e1 e2 heq
      apply Subtype.ext
      apply productBit_eq_imp_eq
      intro x
      rw [← hjp e1 x, ← hjp e2 x, heq]
    have := Fintype.card_le_of_injective jp hinj
    simpa [Fintype.card_coe] using this
  have hB_ge : (E \ H).card ≤ andCount B := by
    have hgateB : ∀ e : {e // e ∈ E \ H}, ∃ j : Fin B.size, (gateAt B j.val).op = .and ∧
        ∀ x, (B.wires (xs x)).getD (n + 2 + k + j.val) false = productBit x e.val := by
      intro ⟨e, he⟩
      have heE := (Finset.mem_sdiff.mp he).1
      have heH := (Finset.mem_sdiff.mp he).2
      apply min_wire_is_and (n + 2 + k) B hBM hBR n xs hxs_len hxs_mono e (hE2 e heE)
      · intro r hr hcomp
        by_cases h1 : r < n + 2
        · apply hraw_no_edge e heE r h1
          intro x
          have := hcomp x
          simpa [xs, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hraw_len x]; omega)] using this
        · have h2 : r - (n + 2) < k := by omega
          apply heH
          refine Finset.mem_filter.mpr ⟨heE, ⟨r - (n + 2), h2⟩, fun x => ?_⟩
          have := hcomp x
          rwa [hxs_getD_port x r h1 hr] at this
      · exact ⟨(tap ⟨e, heE⟩).val, (tap ⟨e, heE⟩).isLt, fun x => (hEval x).2 ⟨e, heE⟩⟩
    choose gB hgB_and hgB_eval using hgateB
    have hinj : Function.Injective gB := by
      intro e1 e2 heq
      apply Subtype.ext
      apply productBit_eq_imp_eq
      intro x
      rw [← hgB_eval e1 x, ← hgB_eval e2 x, heq]
    rw [andCount_eq_card_filter]
    have hsub : (Finset.univ.image gB) ⊆ Finset.univ.filter (fun j : Fin B.size => (gateAt B j.val).op = .and) := by
      intro j hj
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgB_and e⟩
    calc (E \ H).card = Fintype.card {e // e ∈ E \ H} := (Fintype.card_coe _).symm
      _ = (Finset.univ.image gB).card := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      _ ≤ (Finset.univ.filter (fun j : Fin B.size => (gateAt B j.val).op = .and)).card := Finset.card_le_card hsub
  have hgateP : ∀ e : {e // e ∈ H}, ∃ j : Fin P.size, (gateAt P j.val).op = .and ∧
      ∀ x, (P.wires (raw x)).getD (n + 2 + j.val) false = productBit x e.val := by
    intro ⟨e, he⟩
    have heE := hHE he
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp he).2
    exact min_wire_is_and (n + 2) P hPM hPR n raw hraw_len hraw_mono e (hE2 e heE)
      (hraw_no_edge e heE) ⟨(ports j).val, (ports j).isLt, hj⟩
  choose gP hgP_and hgP_eval using hgateP
  have hgP_inj : Function.Injective gP := by
    intro e1 e2 heq
    apply Subtype.ext
    apply productBit_eq_imp_eq
    intro x
    rw [← hgP_eval e1 x, ← hgP_eval e2 x, heq]
  let GH : Finset (Fin P.size) := Finset.univ.image gP
  have hGH_card : GH.card = H.card := by
    rw [Finset.card_image_of_injective _ hgP_inj, Finset.card_univ, Fintype.card_coe]
  let Gfree : Finset (Fin P.size) := (Finset.univ.filter (fun j : Fin P.size => (gateAt P j.val).op = .and)) \ GH
  have hP_split : andCount P = H.card + Gfree.card := by
    rw [andCount_eq_card_filter, ← hGH_card]
    have hsub : GH ⊆ Finset.univ.filter (fun j : Fin P.size => (gateAt P j.val).op = .and) := by
      intro j hj
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgP_and e⟩
    have := Finset.card_sdiff_add_card_eq_card hsub
    dsimp only [Gfree]
    omega
  let Seeds : Finset (Finset (Fin n)) := (Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n)))) ∪ H
  let all1 : Fin n → Bool := fun _ => true
  have hP_cert : ∃ (certP : ∀ r : Fin (n + 2 + P.size), Finset (Finset (Fin n)))
      (esP : List (Finset (Fin n) × Finset (Fin n))),
      esP.length ≤ Gfree.card ∧
      ∀ r : Fin (n + 2 + P.size),
        (P.wires (raw all1)).getD r.val false = true →
        certP r ⊆ Seeds ∧
        (∀ x : Fin n → Bool, (∀ i ∈ (certP r).biUnion id, x i = true) → (P.wires (raw x)).getD r.val false = true) ∧
        (∀ a ∈ certP r, ∀ b ∈ certP r, Reach esP a b) := by
    have hind : ∀ (m : Nat), m ≤ P.size →
        ∃ (cert : ∀ r : Fin (n + 2 + P.size), Finset (Finset (Fin n)))
          (es : List (Finset (Fin n) × Finset (Fin n))),
          es.length ≤ (Gfree.filter (fun j : Fin P.size => j.val < m)).card ∧
          ∀ r : Fin (n + 2 + P.size), r.val < n + 2 + m →
            (P.wires (raw all1)).getD r.val false = true →
            cert r ⊆ Seeds ∧
            (∀ x : Fin n → Bool, (∀ i ∈ (cert r).biUnion id, x i = true) → (P.wires (raw x)).getD r.val false = true) ∧
            (∀ a ∈ cert r, ∀ b ∈ cert r, Reach es a b) := by
      intro m
      induction m with
      | zero =>
        intro _
        let cert0 : Fin (n + 2 + P.size) → Finset (Finset (Fin n)) := fun r =>
          if hr : r.val < n then {{⟨r.val, hr⟩}} else ∅
        refine ⟨cert0, [], by simp, fun r hr htrue => ?_⟩
        rw [wires_getD_input P (raw all1) (by rw [hraw_len]; omega)] at htrue
        by_cases hrn : r.val < n
        · simp only [cert0, dif_pos hrn]
          refine ⟨by intro s hs; rw [Finset.mem_singleton] at hs; subst hs; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨r.val, hrn⟩, Finset.mem_univ _, rfl⟩),
            fun x hx => ?_, fun a ha b hb => by rw [Finset.mem_singleton] at ha hb; subst ha hb; exact Relation.ReflTransGen.refl⟩
          rw [wires_getD_input P (raw x) (by rw [hraw_len]; omega)]
          have h1 := hx ⟨r.val, hrn⟩ (by simp)
          simpa [raw, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega : r.val < (List.ofFn x).length),
            List.getElem?_ofFn, dif_pos hrn] using h1
        · have : r.val = n ∨ r.val = n + 1 := by omega
          rcases this with h1 | h1
          · simp [raw, h1, List.getD_eq_getElem?_getD] at htrue
          · simp only [cert0, dif_neg hrn]
            refine ⟨Finset.empty_subset _, fun x _ => ?_, fun _ ha => False.elim (Finset.notMem_empty _ ha)⟩
            rw [wires_getD_input P (raw x) (by rw [hraw_len]; omega)]
            simp [raw, h1, List.getD_eq_getElem?_getD]
      | succ m' ih =>
        intro hm
        obtain ⟨cert, es, hes_len, hcert⟩ := ih (by omega)
        let j : Fin P.size := ⟨m', by omega⟩
        let rj : Fin (n + 2 + P.size) := ⟨n + 2 + m', by omega⟩
        have hstep_card : (Gfree.filter (fun g : Fin P.size => g.val < m' + 1)).card =
            (Gfree.filter (fun g : Fin P.size => g.val < m')).card + if j ∈ Gfree then 1 else 0 := by
          have heq : Gfree.filter (fun g : Fin P.size => g.val < m' + 1) =
              if j ∈ Gfree then insert j (Gfree.filter (fun g : Fin P.size => g.val < m'))
              else Gfree.filter (fun g : Fin P.size => g.val < m') := by
            ext g; split_ifs with hj
            · simp only [Finset.mem_filter, Finset.mem_insert]; constructor
              · rintro ⟨hg, hlt⟩; by_cases hgj : g = j; exact Or.inl hgj; exact Or.inr ⟨hg, by have : g.val ≠ m' := fun h => hgj (Fin.ext h); omega⟩
              · rintro (rfl | ⟨hg, hlt⟩); exact ⟨hj, by dsimp [j]; omega⟩; exact ⟨hg, by omega⟩
            · simp only [Finset.mem_filter]; constructor
              · rintro ⟨hg, hlt⟩; refine ⟨hg, ?_⟩
                have : g.val ≠ m' := fun h => hj ((Fin.ext h : g = j) ▸ hg)
                omega
              · rintro ⟨hg, hlt⟩; exact ⟨hg, by omega⟩
          rw [heq]; split_ifs with hj
          · rw [Finset.card_insert_of_notMem (by simp [j])]
          · simp
        by_cases htr : (P.wires (raw all1)).getD (n + 2 + m') false = true
        · by_cases hjH : j ∈ GH
          · obtain ⟨e, _, hje⟩ := Finset.mem_image.mp hjH
            refine ⟨Function.update cert rj {e.val}, es, by omega, fun r hr htrue => ?_⟩
            by_cases hrrj : r = rj
            · subst hrrj
              simp only [Function.update_self]
              refine ⟨by intro s hs; rw [Finset.mem_singleton] at hs; subst hs; exact Finset.mem_union_right _ e.2,
                fun x hx => ?_, fun a ha b hb => by rw [Finset.mem_singleton] at ha hb; subst ha hb; exact Relation.ReflTransGen.refl⟩
              have hev := hgP_eval e x
              rw [hje] at hev
              dsimp only [rj]; rw [hev]
              simp only [productBit, decide_eq_true_eq]
              intro i hi; exact hx i (by simp [hi])
            · simp only [Function.update_of_ne hrrj]
              have hrlt : r.val < n + 2 + m' := by have : r.val ≠ n + 2 + m' := fun h => hrrj (Fin.ext h); omega
              exact hcert r hrlt htrue
          · have hgmem : gateAt P m' ∈ P.gates := by
              change gateAt P j.val ∈ P.gates
              simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
              exact List.getElem_mem j.isLt
            have hgm := hPM _ hgmem
            rcases hgm.1 with hop | hop
            · have hjfree : j ∈ Gfree := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hop⟩, hjH⟩
              have hev1 := wires_getD_gate P (raw all1) (hraw_len all1 ▸ hPR) j.isLt
              rw [hraw_len all1, hop] at hev1
              rw [hev1] at htr
              simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq] at htr
              cases hinp : (gateAt P m').inputs with
              | nil =>
                refine ⟨Function.update cert rj ∅, es, by omega, fun r hr htrue => ?_⟩
                by_cases hrrj : r = rj
                · subst hrrj; simp only [Function.update_self]
                  refine ⟨Finset.empty_subset _, fun x _ => ?_, fun _ ha => False.elim (Finset.notMem_empty _ ha)⟩
                  have hevx := wires_getD_gate P (raw x) (hraw_len x ▸ hPR) j.isLt
                  rw [hraw_len x, hop, hinp] at hevx; dsimp [rj]; rw [hevx]; rfl
                · simp only [Function.update_of_ne hrrj]
                  exact hcert r (by have : r.val ≠ n + 2 + m' := fun h => hrrj (Fin.ext h); omega) htrue
              | cons c1 rest =>
                cases rest with
                | nil =>
                  have hc1lt : c1 < n + 2 + m' := hPR m' j.isLt c1 (by rw [hinp]; simp)
                  have hc1tr : (P.wires (raw all1)).getD c1 false = true := htr _ ⟨c1, by rw [hinp]; simp, rfl⟩
                  have hc1 := hcert ⟨c1, by omega⟩ hc1lt hc1tr
                  refine ⟨Function.update cert rj (cert ⟨c1, by omega⟩), es, by omega, fun r hr htrue => ?_⟩
                  by_cases hrrj : r = rj
                  · subst hrrj; simp only [Function.update_self]
                    refine ⟨hc1.1, fun x hx => ?_, hc1.2.2⟩
                    have hevx := wires_getD_gate P (raw x) (hraw_len x ▸ hPR) j.isLt
                    rw [hraw_len x, hop, hinp] at hevx; dsimp [rj]; rw [hevx]
                    simpa [GateOp.eval] using hc1.2.1 x hx
                  · simp only [Function.update_of_ne hrrj]
                    exact hcert r (by have : r.val ≠ n + 2 + m' := fun h => hrrj (Fin.ext h); omega) htrue
                | cons c2 rest2 =>
                  have hrest2 : rest2 = [] := by
                    have := hgm.2; rw [hinp] at this; simp at this; cases rest2; rfl; simp at this
                  subst hrest2
                  have hc1lt : c1 < n + 2 + m' := hPR m' j.isLt c1 (by rw [hinp]; simp)
                  have hc2lt : c2 < n + 2 + m' := hPR m' j.isLt c2 (by rw [hinp]; simp)
                  have hc1tr : (P.wires (raw all1)).getD c1 false = true := htr _ ⟨c1, by rw [hinp]; simp, rfl⟩
                  have hc2tr : (P.wires (raw all1)).getD c2 false = true := htr _ ⟨c2, by rw [hinp]; simp, rfl⟩
                  have hc1 := hcert ⟨c1, by omega⟩ hc1lt hc1tr
                  have hc2 := hcert ⟨c2, by omega⟩ hc2lt hc2tr
                  let S1 := cert ⟨c1, by omega⟩
                  let S2 := cert ⟨c2, by omega⟩
                  let es' : List (Finset (Fin n) × Finset (Fin n)) :=
                    if hne1 : S1.Nonempty then if hne2 : S2.Nonempty then (hne1.choose, hne2.choose) :: es else es else es
                  have hes'_len : es'.length ≤ es.length + 1 := by dsimp [es']; split_ifs <;> simp
                  have hmono : ∀ a b, Reach es a b → Reach es' a b := by
                    intro a b hab; dsimp [es']; split_ifs; exact reach_mono hab; exact hab; exact hab
                  refine ⟨Function.update cert rj (S1 ∪ S2), es', by rw [hstep_card, if_pos hjfree]; omega, fun r hr htrue => ?_⟩
                  by_cases hrrj : r = rj
                  · subst hrrj; simp only [Function.update_self]
                    refine ⟨Finset.union_subset hc1.1 hc2.1, fun x hx => ?_, fun a ha b hb => ?_⟩
                    · have hevx := wires_getD_gate P (raw x) (hraw_len x ▸ hPR) j.isLt
                      rw [hraw_len x, hop, hinp] at hevx; dsimp [rj]; rw [hevx]
                      have hx1 : (P.wires (raw x)).getD c1 false = true :=
                        hc1.2.1 x (fun i hi => hx i (by rw [Finset.union_biUnion, Finset.mem_union]; exact Or.inl hi))
                      have hx2 : (P.wires (raw x)).getD c2 false = true :=
                        hc2.2.1 x (fun i hi => hx i (by rw [Finset.union_biUnion, Finset.mem_union]; exact Or.inr hi))
                      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, hx1, hx2, Bool.and_true]
                    · rcases Finset.mem_union.mp ha with ha1 | ha2 <;> rcases Finset.mem_union.mp hb with hb1 | hb2
                      · exact hmono _ _ (hc1.2.2 a ha1 b hb1)
                      · have hne1 : S1.Nonempty := ⟨a, ha1⟩
                        have hne2 : S2.Nonempty := ⟨b, hb2⟩
                        have hlink : Reach es' hne1.choose hne2.choose := by
                          dsimp [es']; rw [dif_pos hne1, dif_pos hne2]
                          exact Relation.ReflTransGen.single (Or.inl List.mem_cons_self)
                        exact reach_trans (hmono _ _ (hc1.2.2 a ha1 hne1.choose hne1.choose_spec))
                          (reach_trans hlink (hmono _ _ (hc2.2.2 hne2.choose hne2.choose_spec b hb2)))
                      · have hne1 : S1.Nonempty := ⟨b, hb1⟩
                        have hne2 : S2.Nonempty := ⟨a, ha2⟩
                        have hlink : Reach es' hne2.choose hne1.choose := by
                          dsimp [es']; rw [dif_pos hne1, dif_pos hne2]
                          exact Relation.ReflTransGen.single (Or.inr List.mem_cons_self)
                        exact reach_trans (hmono _ _ (hc2.2.2 a ha2 hne2.choose hne2.choose_spec))
                          (reach_trans hlink (hmono _ _ (hc1.2.2 hne1.choose hne1.choose_spec b hb1)))
                      · exact hmono _ _ (hc2.2.2 a ha2 b hb2)
                  · simp only [Function.update_of_ne hrrj]
                    have hc' := hcert r (by have : r.val ≠ n + 2 + m' := fun h => hrrj (Fin.ext h); omega) htrue
                    exact ⟨hc'.1, hc'.2.1, fun a ha b hb => hmono a b (hc'.2.2 a ha b hb)⟩
            · have hev1 := wires_getD_gate P (raw all1) (hraw_len all1 ▸ hPR) j.isLt
              rw [hraw_len all1, hop] at hev1
              rw [hev1] at htr
              simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at htr
              rcases htr with ⟨_, ⟨c, hc_in, rfl⟩, hc_tr⟩
              have hclt : c < n + 2 + m' := hPR m' j.isLt c hc_in
              have hc := hcert ⟨c, by omega⟩ hclt hc_tr
              refine ⟨Function.update cert rj (cert ⟨c, by omega⟩), es, by omega, fun r hr htrue => ?_⟩
              by_cases hrrj : r = rj
              · subst hrrj; simp only [Function.update_self]
                refine ⟨hc.1, fun x hx => ?_, hc.2.2⟩
                have hevx := wires_getD_gate P (raw x) (hraw_len x ▸ hPR) j.isLt
                rw [hraw_len x, hop] at hevx; dsimp [rj]; rw [hevx]
                simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
                exact ⟨_, ⟨c, hc_in, rfl⟩, hc.2.1 x hx⟩
              · simp only [Function.update_of_ne hrrj]
                exact hcert r (by have : r.val ≠ n + 2 + m' := fun h => hrrj (Fin.ext h); omega) htrue
        · refine ⟨cert, es, by omega, fun r hr htrue => ?_⟩
          have hne : r.val ≠ n + 2 + m' := fun h => htr (h ▸ htrue)
          exact hcert r (by omega) htrue
    obtain ⟨cert, es, hes_len, hcert⟩ := hind P.size le_rfl
    have hfilt : Gfree.filter (fun j : Fin P.size => j.val < P.size) = Gfree := by
      ext j; simp [j.isLt]
    rw [hfilt] at hes_len
    exact ⟨cert, es, hes_len, fun r => hcert r r.isLt⟩
  obtain ⟨certP, esP, hesP_len, hcertP⟩ := hP_cert
  have hA_cert : ∃ (certA : ∀ r : Fin (n + 2 + k + A.size), Finset (Finset (Fin n)))
      (esA : List (Finset (Fin n) × Finset (Fin n))),
      esA.length ≤ Gfree.card + andCount A ∧
      ∀ r : Fin (n + 2 + k + A.size),
        (A.wires (xs all1)).getD r.val false = true →
        certA r ⊆ Seeds ∧
        (∀ x : Fin n → Bool, (∀ i ∈ (certA r).biUnion id, x i = true) → (A.wires (xs x)).getD r.val false = true) ∧
        (∀ a ∈ certA r, ∀ b ∈ certA r, Reach esA a b) := by
    let GA : Finset (Fin A.size) := Finset.univ.filter (fun j : Fin A.size => (gateAt A j.val).op = .and)
    have hind : ∀ (m : Nat), m ≤ A.size →
        ∃ (cert : ∀ r : Fin (n + 2 + k + A.size), Finset (Finset (Fin n)))
          (es : List (Finset (Fin n) × Finset (Fin n))),
          es.length ≤ Gfree.card + (GA.filter (fun j : Fin A.size => j.val < m)).card ∧
          ∀ r : Fin (n + 2 + k + A.size), r.val < n + 2 + k + m →
            (A.wires (xs all1)).getD r.val false = true →
            cert r ⊆ Seeds ∧
            (∀ x : Fin n → Bool, (∀ i ∈ (cert r).biUnion id, x i = true) → (A.wires (xs x)).getD r.val false = true) ∧
            (∀ a ∈ cert r, ∀ b ∈ cert r, Reach es a b) := by
      intro m
      induction m with
      | zero =>
        intro _
        let cert0 : Fin (n + 2 + k + A.size) → Finset (Finset (Fin n)) := fun r =>
          if hr : r.val < n + 2 then certP ⟨r.val, by omega⟩
          else if hr2 : r.val < n + 2 + k then certP (ports ⟨r.val - (n + 2), by omega⟩)
          else ∅
        refine ⟨cert0, esP, by simp; omega, fun r hr htrue => ?_⟩
        rw [wires_getD_input A (xs all1) (by rw [hxs_len]; omega)] at htrue
        by_cases h1 : r.val < n + 2
        · simp only [cert0, dif_pos h1]
          have hP1 : (P.wires (raw all1)).getD r.val false = true := by
            rw [wires_getD_input P (raw all1) (by rw [hraw_len]; omega)]
            simpa [xs, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hraw_len all1]; omega)] using htrue
          have hc := hcertP ⟨r.val, by omega⟩ hP1
          refine ⟨hc.1, fun x hx => ?_, hc.2.2⟩
          rw [wires_getD_input A (xs x) (by rw [hxs_len]; omega)]
          have hPx := hc.2.1 x hx
          rw [wires_getD_input P (raw x) (by rw [hraw_len]; omega)] at hPx
          simpa [xs, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hraw_len x]; omega)] using hPx
        · have h2 : r.val < n + 2 + k := by omega
          simp only [cert0, dif_neg h1, dif_pos h2]
          have hP1 : (P.wires (raw all1)).getD (ports ⟨r.val - (n + 2), by omega⟩).val false = true := by
            rwa [hxs_getD_port all1 r.val h1 h2] at htrue
          have hc := hcertP (ports ⟨r.val - (n + 2), by omega⟩) hP1
          refine ⟨hc.1, fun x hx => ?_, hc.2.2⟩
          rw [wires_getD_input A (xs x) (by rw [hxs_len]; omega), hxs_getD_port x r.val h1 h2]
          exact hc.2.1 x hx
      | succ m' ih =>
        intro hm
        obtain ⟨cert, es, hes_len, hcert⟩ := ih (by omega)
        let j : Fin A.size := ⟨m', by omega⟩
        let rj : Fin (n + 2 + k + A.size) := ⟨n + 2 + k + m', by omega⟩
        have hstep_card : (GA.filter (fun g : Fin A.size => g.val < m' + 1)).card =
            (GA.filter (fun g : Fin A.size => g.val < m')).card + if j ∈ GA then 1 else 0 := by
          have heq : GA.filter (fun g : Fin A.size => g.val < m' + 1) =
              if j ∈ GA then insert j (GA.filter (fun g : Fin A.size => g.val < m'))
              else GA.filter (fun g : Fin A.size => g.val < m') := by
            ext g; split_ifs with hj
            · simp only [Finset.mem_filter, Finset.mem_insert]; constructor
              · rintro ⟨hg, hlt⟩; by_cases hgj : g = j; exact Or.inl hgj; exact Or.inr ⟨hg, by have : g.val ≠ m' := fun h => hgj (Fin.ext h); omega⟩
              · rintro (rfl | ⟨hg, hlt⟩); exact ⟨hj, by dsimp [j]; omega⟩; exact ⟨hg, by omega⟩
            · simp only [Finset.mem_filter]; constructor
              · rintro ⟨hg, hlt⟩; refine ⟨hg, ?_⟩
                have : g.val ≠ m' := fun h => hj ((Fin.ext h : g = j) ▸ hg)
                omega
              · rintro ⟨hg, hlt⟩; exact ⟨hg, by omega⟩
          rw [heq]; split_ifs with hj
          · rw [Finset.card_insert_of_notMem (by simp [j])]
          · simp
        by_cases htr : (A.wires (xs all1)).getD (n + 2 + k + m') false = true
        · have hgmem : gateAt A m' ∈ A.gates := by
            change gateAt A j.val ∈ A.gates
            simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
            exact List.getElem_mem j.isLt
          have hgm := hAM _ hgmem
          rcases hgm.1 with hop | hop
          · have hjGA : j ∈ GA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hop⟩
            have hev1 := wires_getD_gate A (xs all1) (hxs_len all1 ▸ hAR) j.isLt
            rw [hxs_len all1, hop] at hev1
            rw [hev1] at htr
            simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq] at htr
            cases hinp : (gateAt A m').inputs with
            | nil =>
              refine ⟨Function.update cert rj ∅, es, by omega, fun r hr htrue => ?_⟩
              by_cases hrrj : r = rj
              · subst hrrj; simp only [Function.update_self]
                refine ⟨Finset.empty_subset _, fun x _ => ?_, fun _ ha => False.elim (Finset.notMem_empty _ ha)⟩
                have hevx := wires_getD_gate A (xs x) (hxs_len x ▸ hAR) j.isLt
                rw [hxs_len x, hop, hinp] at hevx; dsimp [rj]; rw [hevx]; rfl
              · simp only [Function.update_of_ne hrrj]
                exact hcert r (by have : r.val ≠ n + 2 + k + m' := fun h => hrrj (Fin.ext h); omega) htrue
            | cons c1 rest =>
              cases rest with
              | nil =>
                have hc1lt : c1 < n + 2 + k + m' := hAR m' j.isLt c1 (by rw [hinp]; simp)
                have hc1tr : (A.wires (xs all1)).getD c1 false = true := htr _ ⟨c1, by rw [hinp]; simp, rfl⟩
                have hc1 := hcert ⟨c1, by omega⟩ hc1lt hc1tr
                refine ⟨Function.update cert rj (cert ⟨c1, by omega⟩), es, by omega, fun r hr htrue => ?_⟩
                by_cases hrrj : r = rj
                · subst hrrj; simp only [Function.update_self]
                  refine ⟨hc1.1, fun x hx => ?_, hc1.2.2⟩
                  have hevx := wires_getD_gate A (xs x) (hxs_len x ▸ hAR) j.isLt
                  rw [hxs_len x, hop, hinp] at hevx; dsimp [rj]; rw [hevx]
                  simpa [GateOp.eval] using hc1.2.1 x hx
                · simp only [Function.update_of_ne hrrj]
                  exact hcert r (by have : r.val ≠ n + 2 + k + m' := fun h => hrrj (Fin.ext h); omega) htrue
              | cons c2 rest2 =>
                have hrest2 : rest2 = [] := by
                  have := hgm.2; rw [hinp] at this; simp at this; cases rest2; rfl; simp at this
                subst hrest2
                have hc1lt : c1 < n + 2 + k + m' := hAR m' j.isLt c1 (by rw [hinp]; simp)
                have hc2lt : c2 < n + 2 + k + m' := hAR m' j.isLt c2 (by rw [hinp]; simp)
                have hc1tr : (A.wires (xs all1)).getD c1 false = true := htr _ ⟨c1, by rw [hinp]; simp, rfl⟩
                have hc2tr : (A.wires (xs all1)).getD c2 false = true := htr _ ⟨c2, by rw [hinp]; simp, rfl⟩
                have hc1 := hcert ⟨c1, by omega⟩ hc1lt hc1tr
                have hc2 := hcert ⟨c2, by omega⟩ hc2lt hc2tr
                let S1 := cert ⟨c1, by omega⟩
                let S2 := cert ⟨c2, by omega⟩
                let es' : List (Finset (Fin n) × Finset (Fin n)) :=
                  if hne1 : S1.Nonempty then if hne2 : S2.Nonempty then (hne1.choose, hne2.choose) :: es else es else es
                have hes'_len : es'.length ≤ es.length + 1 := by dsimp [es']; split_ifs <;> simp
                have hmono : ∀ a b, Reach es a b → Reach es' a b := by
                  intro a b hab; dsimp [es']; split_ifs; exact reach_mono hab; exact hab; exact hab
                refine ⟨Function.update cert rj (S1 ∪ S2), es', by rw [hstep_card, if_pos hjGA]; omega, fun r hr htrue => ?_⟩
                by_cases hrrj : r = rj
                · subst hrrj; simp only [Function.update_self]
                  refine ⟨Finset.union_subset hc1.1 hc2.1, fun x hx => ?_, fun a ha b hb => ?_⟩
                  · have hevx := wires_getD_gate A (xs x) (hxs_len x ▸ hAR) j.isLt
                    rw [hxs_len x, hop, hinp] at hevx; dsimp [rj]; rw [hevx]
                    have hx1 : (A.wires (xs x)).getD c1 false = true :=
                      hc1.2.1 x (fun i hi => hx i (by rw [Finset.union_biUnion, Finset.mem_union]; exact Or.inl hi))
                    have hx2 : (A.wires (xs x)).getD c2 false = true :=
                      hc2.2.1 x (fun i hi => hx i (by rw [Finset.union_biUnion, Finset.mem_union]; exact Or.inr hi))
                    simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, hx1, hx2, Bool.and_true]
                  · rcases Finset.mem_union.mp ha with ha1 | ha2 <;> rcases Finset.mem_union.mp hb with hb1 | hb2
                    · exact hmono _ _ (hc1.2.2 a ha1 b hb1)
                    · have hne1 : S1.Nonempty := ⟨a, ha1⟩
                      have hne2 : S2.Nonempty := ⟨b, hb2⟩
                      have hlink : Reach es' hne1.choose hne2.choose := by
                        dsimp [es']; rw [dif_pos hne1, dif_pos hne2]
                        exact Relation.ReflTransGen.single (Or.inl List.mem_cons_self)
                      exact reach_trans (hmono _ _ (hc1.2.2 a ha1 hne1.choose hne1.choose_spec))
                        (reach_trans hlink (hmono _ _ (hc2.2.2 hne2.choose hne2.choose_spec b hb2)))
                    · have hne1 : S1.Nonempty := ⟨b, hb1⟩
                      have hne2 : S2.Nonempty := ⟨a, ha2⟩
                      have hlink : Reach es' hne2.choose hne1.choose := by
                        dsimp [es']; rw [dif_pos hne1, dif_pos hne2]
                        exact Relation.ReflTransGen.single (Or.inr List.mem_cons_self)
                      exact reach_trans (hmono _ _ (hc2.2.2 a ha2 hne2.choose hne2.choose_spec))
                        (reach_trans hlink (hmono _ _ (hc1.2.2 hne1.choose hne1.choose_spec b hb1)))
                    · exact hmono _ _ (hc2.2.2 a ha2 b hb2)
                · simp only [Function.update_of_ne hrrj]
                  have hc' := hcert r (by have : r.val ≠ n + 2 + k + m' := fun h => hrrj (Fin.ext h); omega) htrue
                  exact ⟨hc'.1, hc'.2.1, fun a ha b hb => hmono a b (hc'.2.2 a ha b hb)⟩
          · have hev1 := wires_getD_gate A (xs all1) (hxs_len all1 ▸ hAR) j.isLt
            rw [hxs_len all1, hop] at hev1
            rw [hev1] at htr
            simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at htr
            rcases htr with ⟨_, ⟨c, hc_in, rfl⟩, hc_tr⟩
            have hclt : c < n + 2 + k + m' := hAR m' j.isLt c hc_in
            have hc := hcert ⟨c, by omega⟩ hclt hc_tr
            refine ⟨Function.update cert rj (cert ⟨c, by omega⟩), es, by omega, fun r hr htrue => ?_⟩
            by_cases hrrj : r = rj
            · subst hrrj; simp only [Function.update_self]
              refine ⟨hc.1, fun x hx => ?_, hc.2.2⟩
              have hevx := wires_getD_gate A (xs x) (hxs_len x ▸ hAR) j.isLt
              rw [hxs_len x, hop] at hevx; dsimp [rj]; rw [hevx]
              simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
              exact ⟨_, ⟨c, hc_in, rfl⟩, hc.2.1 x hx⟩
            · simp only [Function.update_of_ne hrrj]
              exact hcert r (by have : r.val ≠ n + 2 + k + m' := fun h => hrrj (Fin.ext h); omega) htrue
        · refine ⟨cert, es, by omega, fun r hr htrue => ?_⟩
          have hne : r.val ≠ n + 2 + k + m' := fun h => htr (h ▸ htrue)
          exact hcert r (by omega) htrue
    obtain ⟨cert, es, hes_len, hcert⟩ := hind A.size le_rfl
    have hfilt : GA.filter (fun j : Fin A.size => j.val < A.size) = GA := by
      ext j; simp [j.isLt]
    rw [hfilt, ← andCount_eq_card_filter A] at hes_len
    exact ⟨cert, es, hes_len, fun r => hcert r r.isLt⟩
  obtain ⟨certA, esA, hesA_len, hcertA⟩ := hA_cert
  have hf_all1 : (A.wires (xs all1)).getD f.val false = true := by
    rw [(hEval all1).1]; simp [all1]
  obtain ⟨hSf_sub, hSf_cov, hSf_conn⟩ := hcertA f hf_all1
  let Sf := certA f
  have hSf_card : Sf.card ≤ Gfree.card + andCount A + 1 := by
    have := connected_card_le_edges_add_one esA Sf hSf_conn
    omega
  have hSf_univ : Sf.biUnion id = Finset.univ := by
    ext i; simp only [Finset.mem_univ, iff_true]
    let xU : Fin n → Bool := fun j => decide (j ∈ Sf.biUnion id)
    have h1 := hSf_cov xU (fun j hj => by simp only [xU, decide_eq_true_eq]; exact hj)
    rw [(hEval xU).1] at h1
    simp only [List.all_eq_true, List.mem_ofFn, id_eq] at h1
    have h2 := h1 (xU i) ⟨i, rfl⟩
    simpa [xU] using h2
  have howner : ∀ i : Fin n, ∃ s ∈ Sf, i ∈ s := by
    intro i
    have : i ∈ Sf.biUnion id := by rw [hSf_univ]; exact Finset.mem_univ i
    exact Finset.mem_biUnion.mp this
  choose owner howner_mem howner_in using howner
  let fiber : Finset (Fin n) → Finset (Fin n) := fun s => Finset.univ.filter (fun i => owner i = s)
  have hfiber_sub : ∀ s, fiber s ⊆ s := by
    intro s i hi
    have := (Finset.mem_filter.mp hi).2
    rw [← this]; exact howner_in i
  have hfiber_le2 : ∀ s ∈ Sf, (fiber s).card ≤ 2 := by
    intro s hs
    have hs2 : s.card ≤ 2 := by
      rcases Finset.mem_union.mp (hSf_sub hs) with h1 | h2
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1; simp
      · have := hE2 s (hHE h2); omega
    exact le_trans (Finset.card_le_card (hfiber_sub s)) hs2
  let M : Finset (Finset (Fin n)) := Sf.filter (fun s => (fiber s).card = 2)
  have hM_sub_H : M ⊆ H := by
    intro s hs
    obtain ⟨hsSf, hs2⟩ := Finset.mem_filter.mp hs
    rcases Finset.mem_union.mp (hSf_sub hsSf) with h1 | h2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      have : (fiber {i}).card ≤ 1 := le_trans (Finset.card_le_card (hfiber_sub {i})) (by simp)
      omega
    · exact h2
  have hM_eq_fiber : ∀ s ∈ M, fiber s = s := by
    intro s hs
    have hsH := hM_sub_H hs
    have hcard_eq : (fiber s).card = s.card := by
      rw [(Finset.mem_filter.mp hs).2, hE2 s (hHE hsH)]
    exact Finset.eq_of_subset_of_card_le (hfiber_sub s) (le_of_eq hcard_eq.symm)
  have hM_match : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b := by
    intro a ha b hb hne
    rw [← hM_eq_fiber a ha, ← hM_eq_fiber b hb, Finset.disjoint_left]
    intro i hia hib
    exact hne ((Finset.mem_filter.mp hia).2.symm.trans (Finset.mem_filter.mp hib).2)
  have hM_le_nu : M.card ≤ (D.powerset.filter (fun M => ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b)).sup Finset.card := by
    apply Finset.le_sup (f := Finset.card)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.trans hM_sub_H hHD), hM_match⟩
  have hM_le_q : M.card ≤ q := le_trans (Finset.card_le_card hM_sub_H) (le_trans hHk hkq)
  have hM_le_min : M.card ≤ min q ((D.powerset.filter (fun M => ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b)).sup Finset.card) :=
    le_min hM_le_q hM_le_nu
  have hsum_n : n = ∑ s ∈ Sf, (fiber s).card := by
    rw [← Finset.card_biUnion]
    · have : Sf.biUnion fiber = Finset.univ := by
        ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
        exact ⟨owner i, howner_mem i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
      rw [this, Finset.card_univ, Fintype.card_fin]
    · intro a _ b _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro i hia hib
      exact hne ((Finset.mem_filter.mp hia).2.symm.trans (Finset.mem_filter.mp hib).2)
  have hn_le : n ≤ Sf.card + M.card := by
    have hle : ∑ s ∈ Sf, (fiber s).card ≤ ∑ s ∈ Sf, (1 + if (fiber s).card = 2 then 1 else 0) := by
      apply Finset.sum_le_sum; intro s hs
      have := hfiber_le2 s hs
      split_ifs <;> omega
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter] at hle
    calc n = ∑ s ∈ Sf, (fiber s).card := hsum_n
      _ ≤ Sf.card + M.card := hle
  have hE_split : (E \ H).card + H.card = E.card := Finset.card_sdiff_add_card_eq_card hHE
  omega

def maxMatching {n : Nat} (D : Finset (Finset (Fin n))) : Nat :=
  (D.powerset.filter (fun M => ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b)).sup Finset.card

end PEqualNP.Outside.L_lib_1650_aux

theorem PEqualNP.Outside.L_lib_1650 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (n q s : Nat) (E D : Finset (Finset (Fin n))), D ⊆ E → (∀ e ∈ E, e.card = 2) →
  let matching := fun M : Finset (Finset (Fin n)) =>
    ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b
  let nu := (D.powerset.filter matching).sup Finset.card
  let productBit := fun (x : Fin n → Bool) (e : Finset (Fin n)) =>
    decide (∀ i ∈ e, x i = true)
  let legal := fun (w : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack w C
  ∀ freeOr : Bool,
    let price := fun C : PEqualNP.CircuitLowerBounds.Circuit =>
      if freeOr then (C.gates.filter (fun g => decide (g.op = .and))).length else C.size
    (∃ (k : Nat) (P A B : PEqualNP.CircuitLowerBounds.Circuit),
      k ≤ q ∧ legal (n+2) P ∧ legal (n+2+k) A ∧ legal (n+2+k) B ∧
      price P + price A + price B ≤ s ∧
      ∃ (ports : Fin k → Fin (n+2+P.size)) (f : Fin (n+2+k+A.size))
        (tap : {e // e ∈ E} → Fin (n+2+k+B.size)),
        let raw := fun x : Fin n → Bool => List.ofFn x ++ [false,true]
        let send := fun (x : Fin n → Bool) (j : Fin k) =>
          (P.wires (raw x)).getD (ports j).val false
        (∀ j, ∀ e ∈ E, (∀ x, send x j = productBit x e) → e ∈ D) ∧
        ∀ x : Fin n → Bool,
          let xs := raw x ++ List.ofFn (send x)
          (A.wires xs).getD f.val false = (List.ofFn x).all id ∧
          ∀ e, (B.wires xs).getD (tap e).val false = productBit x e.val)
    ↔ n-1 + E.card - min q nu ≤ s) := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  intro n q s E D hDE hE2 matching nu productBit legal freeOr price
  have hpb_eq : ∀ x e, productBit x e = PEqualNP.Outside.L_lib_1650_aux.productBit x e := fun x e =>
    congrArg (@decide (∀ i ∈ e, x i = true)) (Subsingleton.elim _ _)
  have hnu_eq : nu = PEqualNP.Outside.L_lib_1650_aux.maxMatching D := by
    dsimp only [nu, matching, PEqualNP.Outside.L_lib_1650_aux.maxMatching]
    congr 1
    ext M
    simp only [Finset.mem_filter]
  have hpr_eq : ∀ C, price C = (@ite Nat (freeOr = true) (instDecidableEqBool freeOr true)
      (C.gates.filter (fun g => @decide (g.op = PEqualNP.CircuitLowerBounds.GateOp.and)
        (PEqualNP.Outside.L_lib_1650_aux.instDecEqGateOp g.op PEqualNP.CircuitLowerBounds.GateOp.and))).length C.size) := by
    intro C
    dsimp only [price]
    cases freeOr <;> simp
  constructor
  · rintro ⟨k, P, A, B, hkq, hP, hA, hB, hpr, ports, f, tap, hD, hEv⟩
    rw [hnu_eq]
    exact PEqualNP.Outside.L_lib_1650_aux.lower_bound n q s E D hDE hE2 freeOr k P A B hkq hP.1 hP.2 hA.1 hA.2 hB.1 hB.2
      (by rw [← hpr_eq P, ← hpr_eq A, ← hpr_eq B]; exact hpr) ports f tap
      (fun j e he h => hD j e he (fun x => (h x).trans (hpb_eq x e).symm))
      (fun x => ⟨(hEv x).1, fun e => ((hEv x).2 e).trans (hpb_eq x e.val)⟩)
  · intro hs
    rw [hnu_eq] at hs
    obtain ⟨k, P, A, B, hkq, hP, hA, hB, hpr, ports, f, tap, hD, hEv⟩ :=
      PEqualNP.Outside.L_lib_1650_aux.upper_bound n q s E D hDE hE2 freeOr hs
    refine ⟨k, P, A, B, hkq, hP, hA, hB, ?_, ports, f, tap,
      fun j e he h => hD j e he (fun x => (h x).trans (hpb_eq x e)),
      fun x => ⟨(hEv x).1, fun e => ((hEv x).2 e).trans (hpb_eq x e.val).symm⟩⟩
    rw [hpr_eq P, hpr_eq A, hpr_eq B]
    exact hpr
