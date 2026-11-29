import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2545

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

def stepWires (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem foldl_step_len (gs : List Gate) (w : List Bool) :
    (gs.foldl stepWires w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, stepWires, List.length_append, List.length_cons, List.length_nil]
    omega

theorem foldl_step_prefix (gs : List Gate) (w : List Bool) {i : Nat} (hi : i < w.length) :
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

theorem wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepWires x := rfl

theorem wires_len (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.size :=
  foldl_step_len C.gates x

theorem wires_getD_gate (C : Circuit) (x : List Bool) {j : Nat} (hj : j < C.size)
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

structure Bld (b : Nat) where
  gates : List Gate
  hMono : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2
  hRB : ReadsBack b ⟨gates, 0⟩

def Bld.val {b : Nat} (B : Bld b) (x : List Bool) (w : Nat) : Bool :=
  ((⟨B.gates, 0⟩ : Circuit).wires x).getD w false

def Bld.add {b : Nat} (B : Bld b) (g : Gate)
    (hg : (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hback : ∀ i ∈ g.inputs, i < b + B.gates.length) : Bld b :=
  ⟨B.gates ++ [g],
    by
      intro g' hg'
      simp only [List.mem_append, List.mem_singleton] at hg'
      rcases hg' with h1 | rfl
      · exact B.hMono g' h1
      · exact hg,
    by
      intro j hj i hi
      have hj' : j < B.gates.length + 1 := by simpa using hj
      unfold gateAt at hi
      rw [List.getD_eq_getElem _ _ (by simp; omega)] at hi
      by_cases hlt : j < B.gates.length
      · rw [List.getElem_append_left hlt] at hi
        have hi' : i ∈ (gateAt ⟨B.gates, 0⟩ j).inputs := by
          unfold gateAt; rw [List.getD_eq_getElem _ _ hlt]; exact hi
        exact B.hRB j hlt i hi'
      · have hjeq : j = B.gates.length := by omega
        rw [List.getElem_append_right (by omega : B.gates.length ≤ j)] at hi
        have hsub : j - B.gates.length = 0 := by omega
        simp only [hsub, List.getElem_cons_zero] at hi
        have := hback i hi; omega⟩

def Extends {b : Nat} (B₁ B₂ : Bld b) : Prop :=
  ∃ ext : List Gate, B₂.gates = B₁.gates ++ ext

theorem Extends.refl {b : Nat} (B : Bld b) : Extends B B := ⟨[], by simp⟩

theorem Extends.trans {b : Nat} {A B C : Bld b} (h1 : Extends A B) (h2 : Extends B C) :
    Extends A C := by
  rcases h1 with ⟨e1, he1⟩
  rcases h2 with ⟨e2, he2⟩
  exact ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩

theorem Extends.size_le {b : Nat} {A B : Bld b} (h : Extends A B) :
    A.gates.length ≤ B.gates.length := by
  rcases h with ⟨e, he⟩; simp [he]

theorem Extends.val_eq {b : Nat} {A B : Bld b} (h : Extends A B) {x : List Bool}
    (hx : x.length = b) {w : Nat} (hw : w < b + A.gates.length) :
    B.val x w = A.val x w := by
  rcases h with ⟨e, he⟩
  unfold Bld.val
  have h1 : ({ gates := B.gates, output := 0 } : Circuit).wires x =
      e.foldl stepWires (({ gates := A.gates, output := 0 } : Circuit).wires x) := by
    simp [wires_eq_foldl, he, List.foldl_append]
  rw [h1]
  apply foldl_step_prefix
  rw [wires_len, hx]; exact hw

theorem Bld.add_val_new {b : Nat} (B : Bld b) (g : Gate) (hg) (hback) (x : List Bool)
    (hx : x.length = b) :
    (B.add g hg hback).val x (b + B.gates.length) =
      g.op.eval (g.inputs.map fun i => B.val x i) := by
  set B' := B.add g hg hback
  have hj : B.gates.length < (⟨B'.gates, 0⟩ : Circuit).size := by
    simp [B', Circuit.size, Bld.add]
  have hbk : ∀ u ∈ (gateAt ⟨B'.gates, 0⟩ B.gates.length).inputs, u < x.length + B.gates.length := by
    intro u hu; rw [hx]; exact B'.hRB _ hj u hu
  have h := wires_getD_gate ⟨B'.gates, 0⟩ x hj hbk
  rw [hx] at h
  unfold Bld.val
  rw [h]
  have hget : gateAt { gates := B'.gates, output := 0 } B.gates.length = g := by
    unfold gateAt; dsimp only [B', Bld.add]
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  rw [hget]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact (show Extends B B' from ⟨[g], rfl⟩).val_eq hx (hback i hi)

def Rep {b : Nat} {I : Type} (inp : I → List Bool) (B : Bld b) (w : Nat) (P : I → Prop) : Prop :=
  w < b + B.gates.length ∧ ∀ i, (B.val (inp i) w = true ↔ P i)

theorem Rep.ext {b : Nat} {I : Type} {inp : I → List Bool} {A B : Bld b} {w : Nat}
    {P : I → Prop} (hr : Rep inp A w P) (h : Extends A B) (hl : ∀ i, (inp i).length = b) :
    Rep inp B w P :=
  ⟨lt_of_lt_of_le hr.1 (Nat.add_le_add_left h.size_le b), fun i => by
    rw [h.val_eq (hl i) hr.1]; exact hr.2 i⟩

theorem Rep.congr {b : Nat} {I : Type} {inp : I → List Bool} {B : Bld b} {w : Nat}
    {P Q : I → Prop} (hr : Rep inp B w P) (h : ∀ i, P i ↔ Q i) : Rep inp B w Q :=
  ⟨hr.1, fun i => (hr.2 i).trans (h i)⟩

theorem bld_and {b : Nat} {I : Type} {inp : I → List Bool} (hl : ∀ i, (inp i).length = b)
    (B : Bld b) {u v : Nat} {P Q : I → Prop} (hu : Rep inp B u P) (hv : Rep inp B v Q) :
    ∃ (B' : Bld b) (w : Nat), Extends B B' ∧ B'.gates.length = B.gates.length + 1 ∧
      Rep inp B' w (fun i => P i ∧ Q i) := by
  let g : Gate := ⟨GateOp.and, [u, v]⟩
  have hg : (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 :=
    ⟨Or.inl rfl, by simp [g]⟩
  have hb : ∀ i ∈ g.inputs, i < b + B.gates.length := by
    intro i hi; simp [g] at hi; rcases hi with rfl | rfl
    · exact hu.1
    · exact hv.1
  refine ⟨B.add g hg hb, b + B.gates.length, ⟨[g], rfl⟩, by simp [Bld.add], ?_, fun i => ?_⟩
  · simp [Bld.add]
  · rw [B.add_val_new g hg hb _ (hl i)]
    simp [g, GateOp.eval, hu.2 i, hv.2 i]

theorem bld_or {b : Nat} {I : Type} {inp : I → List Bool} (hl : ∀ i, (inp i).length = b)
    (B : Bld b) {u v : Nat} {P Q : I → Prop} (hu : Rep inp B u P) (hv : Rep inp B v Q) :
    ∃ (B' : Bld b) (w : Nat), Extends B B' ∧ B'.gates.length = B.gates.length + 1 ∧
      Rep inp B' w (fun i => P i ∨ Q i) := by
  let g : Gate := ⟨GateOp.or, [u, v]⟩
  have hg : (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 :=
    ⟨Or.inr rfl, by simp [g]⟩
  have hb : ∀ i ∈ g.inputs, i < b + B.gates.length := by
    intro i hi; simp [g] at hi; rcases hi with rfl | rfl
    · exact hu.1
    · exact hv.1
  refine ⟨B.add g hg hb, b + B.gates.length, ⟨[g], rfl⟩, by simp [Bld.add], ?_, fun i => ?_⟩
  · simp [Bld.add]
  · rw [B.add_val_new g hg hb _ (hl i)]
    simp [g, GateOp.eval, hu.2 i, hv.2 i]

theorem bld_all {b : Nat} {I : Type} {inp : I → List Bool} (hl : ∀ i, (inp i).length = b)
    {ι : Type} (s : Finset ι) (ws : ι → Nat) (Ps : ι → I → Prop) (B : Bld b) {wT : Nat}
    (hT : Rep inp B wT (fun _ => True)) (h : ∀ k ∈ s, Rep inp B (ws k) (Ps k)) :
    ∃ (B' : Bld b) (w : Nat), Extends B B' ∧ B'.gates.length ≤ B.gates.length + s.card ∧
      Rep inp B' w (fun i => ∀ k ∈ s, Ps k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨B, wT, Extends.refl B, by simp, hT.congr (by simp)⟩
  | insert k s hk ih =>
    obtain ⟨B1, w1, e1, s1, r1⟩ := ih (fun k' hk' => h k' (Finset.mem_insert_of_mem hk'))
    obtain ⟨B2, w2, e2, s2, r2⟩ :=
      bld_and hl B1 ((h k (Finset.mem_insert_self k s)).ext e1 hl) r1
    refine ⟨B2, w2, e1.trans e2, ?_, r2.congr (fun i => ?_)⟩
    · rw [Finset.card_insert_of_notMem hk]; omega
    · rw [Finset.forall_mem_insert]

theorem bld_any {b : Nat} {I : Type} {inp : I → List Bool} (hl : ∀ i, (inp i).length = b)
    {ι : Type} (s : Finset ι) (ws : ι → Nat) (Ps : ι → I → Prop) (B : Bld b) {wF : Nat}
    (hF : Rep inp B wF (fun _ => False)) (h : ∀ k ∈ s, Rep inp B (ws k) (Ps k)) :
    ∃ (B' : Bld b) (w : Nat), Extends B B' ∧ B'.gates.length ≤ B.gates.length + s.card ∧
      Rep inp B' w (fun i => ∃ k ∈ s, Ps k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨B, wF, Extends.refl B, by simp, hF.congr (by simp)⟩
  | insert k s hk ih =>
    obtain ⟨B1, w1, e1, s1, r1⟩ := ih (fun k' hk' => h k' (Finset.mem_insert_of_mem hk'))
    obtain ⟨B2, w2, e2, s2, r2⟩ :=
      bld_or hl B1 ((h k (Finset.mem_insert_self k s)).ext e1 hl) r1
    refine ⟨B2, w2, e1.trans e2, ?_, r2.congr (fun i => ?_)⟩
    · rw [Finset.card_insert_of_notMem hk]; omega
    · rw [Finset.exists_mem_insert]

theorem bld_family {b : Nat} {I : Type} {inp : I → List Bool} (hl : ∀ i, (inp i).length = b)
    {ι κ : Type} (s : Finset ι) (dom : ι → κ → Prop) (c : ι → Nat) (Ps : ι → κ → I → Prop) :
    ∀ (B0 : Bld b),
    (∀ B : Bld b, Extends B0 B → ∀ k ∈ s, ∃ (B' : Bld b) (w : κ → Nat), Extends B B' ∧
        B'.gates.length ≤ B.gates.length + c k ∧ ∀ q, dom k q → Rep inp B' (w q) (Ps k q)) →
    ∃ (B' : Bld b) (ws : ι → κ → Nat), Extends B0 B' ∧
      B'.gates.length ≤ B0.gates.length + ∑ k ∈ s, c k ∧
      ∀ k ∈ s, ∀ q, dom k q → Rep inp B' (ws k q) (Ps k q) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro B0 _; exact ⟨B0, fun _ _ => 0, Extends.refl B0, by simp, by simp⟩
  | insert k s hk ih =>
    intro B0 step
    obtain ⟨B1, w, e1, s1, r1⟩ := step B0 (Extends.refl B0) k (Finset.mem_insert_self k s)
    obtain ⟨B2, ws, e2, s2, r2⟩ := ih B1 (fun B hB k' hk' =>
      step B (e1.trans hB) k' (Finset.mem_insert_of_mem hk'))
    refine ⟨B2, Function.update ws k w, e1.trans e2, ?_, ?_⟩
    · rw [Finset.sum_insert hk]; omega
    · intro k' hk' q hq
      rcases Finset.mem_insert.1 hk' with rfl | hk''
      · rw [Function.update_self]; exact (r1 q hq).ext e2 hl
      · have hne : k' ≠ k := fun h => hk (h ▸ hk'')
        rw [Function.update_of_ne hne]; exact r2 k' hk'' q hq

theorem bld_prod {b : Nat} {I : Type} {inp : I → List Bool} (hl : ∀ i, (inp i).length = b)
    {ι : Type} (s : Finset ι) (w : ι → Bool → Nat) (f : ι → Bool → I → Prop) :
    ∀ (B : Bld b) (wT : Nat), Rep inp B wT (fun _ => True) →
    ∀ (pre : Nat) (p : I → Prop), Rep inp B pre p →
    (∀ k ∈ s, ∀ o, Rep inp B (w k o) (f k o)) →
    ∃ (B' : Bld b) (suf : Nat) (S : ι → Bool → Nat), Extends B B' ∧
      B'.gates.length ≤ B.gates.length + 6 * s.card ∧
      Rep inp B' suf (fun i => ∀ k ∈ s, f k false i ∨ f k true i) ∧
      ∀ k ∈ s, ∀ o, Rep inp B' (S k o)
        (fun i => p i ∧ f k o i ∧ ∀ k' ∈ s, k' ≠ k → f k' false i ∨ f k' true i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro B wT hT pre p _ _
    exact ⟨B, wT, fun _ _ => 0, Extends.refl B, by simp, hT.congr (by simp), by simp⟩
  | insert k s hk ih =>
    intro B wT hT pre p hp hw
    have hks := Finset.mem_insert_self k s
    obtain ⟨B1, wk, e1, s1, r1⟩ := bld_or hl B (hw k hks false) (hw k hks true)
    obtain ⟨B2, pre', e2, s2, r2⟩ := bld_and hl B1 (hp.ext e1 hl) r1
    have e02 := e1.trans e2
    obtain ⟨B3, suf3, S3, e3, s3, r3, rS3⟩ := ih B2 wT (hT.ext e02 hl) pre' _ r2
      (fun k' hk' o => (hw k' (Finset.mem_insert_of_mem hk') o).ext e02 hl)
    have e03 := e02.trans e3
    obtain ⟨B4, x, e4, s4, r4⟩ := bld_and hl B3 (hp.ext e03 hl) r3
    have e04 := e03.trans e4
    obtain ⟨B5, y0, e5, s5, r5⟩ := bld_and hl B4 ((hw k hks false).ext e04 hl) r4
    have e05 := e04.trans e5
    obtain ⟨B6, y1, e6, s6, r6⟩ := bld_and hl B5 ((hw k hks true).ext e05 hl) (r4.ext e5 hl)
    have e06 := e05.trans e6
    obtain ⟨B7, suf, e7, s7, r7⟩ := bld_and hl B6 (r1.ext (((e2.trans e3).trans e4).trans (e5.trans e6)) hl)
      (r3.ext ((e4.trans e5).trans e6) hl)
    refine ⟨B7, suf, fun k' o => if k' = k then (if o = true then y1 else y0) else S3 k' o,
      e06.trans e7, ?_, r7.congr (fun i => ?_), ?_⟩
    · rw [Finset.card_insert_of_notMem hk]; omega
    · rw [Finset.forall_mem_insert]
    · intro k' hk' o
      have hiff : ∀ (k0 : ι) (i : I), (∀ k'' ∈ insert k s, k'' ≠ k0 → f k'' false i ∨ f k'' true i) ↔
          ((k ≠ k0 → f k false i ∨ f k true i) ∧ ∀ k'' ∈ s, k'' ≠ k0 → f k'' false i ∨ f k'' true i) := by
        intro k0 i; rw [Finset.forall_mem_insert]
      beta_reduce
      rcases Finset.mem_insert.1 hk' with rfl | hk''
      · rw [if_pos rfl]
        have hmain : ∀ i, (p i ∧ ∀ k'' ∈ s, f k'' false i ∨ f k'' true i) →
            (∀ k'' ∈ insert k' s, k'' ≠ k' → f k'' false i ∨ f k'' true i) := by
          intro i h; rw [hiff]; exact ⟨fun h' => absurd rfl h', fun k'' hk'' _ => h.2 k'' hk''⟩
        have hback : ∀ i, (∀ k'' ∈ insert k' s, k'' ≠ k' → f k'' false i ∨ f k'' true i) →
            ∀ k'' ∈ s, f k'' false i ∨ f k'' true i := by
          intro i h k'' hk''
          exact h k'' (Finset.mem_insert_of_mem hk'') (fun h' => hk (h' ▸ hk''))
        cases o
        · rw [if_neg (by simp)]
          exact ((r5.ext e6 hl).ext e7 hl).congr (fun i =>
            ⟨fun h => ⟨h.2.1, h.1, hmain i h.2⟩, fun h => ⟨h.2.1, h.1, hback i h.2.2⟩⟩)
        · rw [if_pos rfl]
          exact (r6.ext e7 hl).congr (fun i =>
            ⟨fun h => ⟨h.2.1, h.1, hmain i h.2⟩, fun h => ⟨h.2.1, h.1, hback i h.2.2⟩⟩)
      · have hne : k' ≠ k := fun h => hk (h ▸ hk'')
        rw [if_neg hne]
        refine (((((rS3 k' hk'' o).ext e4 hl).ext e5 hl).ext e6 hl).ext e7 hl).congr (fun i => ?_)
        rw [hiff]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩
          exact ⟨h1, h3, fun _ => h2, h4⟩
        · rintro ⟨h1, h3, h2, h4⟩
          exact ⟨⟨h1, h2 (fun h => hne h.symm)⟩, h3, h4⟩

theorem bool_of_prop (Q : Prop) : ∃ o : Bool, (o = true ↔ Q) := by
  classical exact ⟨decide Q, by simp⟩

theorem bool_ext {o o' : Bool} (h : o = true ↔ o' = true) : o = o' := by
  cases o <;> cases o' <;> simp at h ⊢

theorem exists_finset {α : Type} [Fintype α] (p : α → Prop) :
    ∃ S : Finset α, ∀ z, z ∈ S ↔ p z := by
  classical exact ⟨Finset.univ.filter p, fun z => by simp⟩

theorem exists_rep {α : Type} (r : α → α → Prop) (hr : Equivalence r) :
    ∃ cl : α → α, (∀ v, r v (cl v)) ∧ ∀ v w, r v w → cl v = cl w := by
  let s : Setoid α := ⟨r, hr⟩
  refine ⟨fun v => (Quotient.mk s v).out, fun v => ?_, fun v w h => ?_⟩
  · exact hr.symm (Quotient.mk_out (s := s) v)
  · have : Quotient.mk s v = Quotient.mk s w := Quotient.sound h
    show (Quotient.mk s v).out = (Quotient.mk s w).out
    rw [this]

theorem mem_pair_of_card_two {α : Type} {F : Finset α} (h : F.card = 2) {u w x : α}
    (hu : u ∈ F) (hw : w ∈ F) (huw : u ≠ w) (hx : x ∈ F) : x = u ∨ x = w := by
  classical
  by_contra hne
  have h1 : x ≠ u := fun h => hne (Or.inl h)
  have h2 : x ≠ w := fun h => hne (Or.inr h)
  have hsub : ({u, w, x} : Finset α) ⊆ F := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have hc : ({u, w, x} : Finset α).card = 3 :=
    Finset.card_eq_three.2 ⟨u, w, x, huw, fun h => h1 h.symm, fun h => h2 h.symm, rfl⟩
  have := Finset.card_le_card hsub
  omega

theorem card_three_of {α : Type} {F : Finset α} (h : F.card ≤ 3) {a b c : α}
    (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    F.card = 3 := by
  classical
  have hsub : ({a, b, c} : Finset α) ⊆ F := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have hc3 : ({a, b, c} : Finset α).card = 3 :=
    Finset.card_eq_three.2 ⟨a, b, c, hab, fun h => hca h.symm, fun h => hcb h.symm, rfl⟩
  have := Finset.card_le_card hsub
  omega

theorem third_unique {α : Type} {F : Finset α} (h : F.card ≤ 3) {a b c d : α}
    (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hd : d ∈ F) (hab : a ≠ b) (hca : c ≠ a)
    (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) : d = c := by
  classical
  by_contra hdc
  have hsub : (insert d ({a, b, c} : Finset α)) ⊆ F := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> assumption
  have hc3 : ({a, b, c} : Finset α).card = 3 :=
    Finset.card_eq_three.2 ⟨a, b, c, hab, fun h => hca h.symm, fun h => hcb h.symm, rfl⟩
  have hnot : d ∉ ({a, b, c} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · exact hda h
    · exact hdb h
    · exact hdc h
  have h4 := Finset.card_insert_of_notMem hnot
  have := Finset.card_le_card hsub
  omega

def Ex1 {m : Nat} (F S : Finset (Fin m)) : Prop :=
  ∃ v, v ∈ F ∧ v ∈ S ∧ ∀ w, w ∈ F → w ∈ S → w = v

def KK {m : Nat} {J : Type} (F : J → Finset (Fin m)) (S : Finset (Fin m)) : Prop :=
  ∀ j, Ex1 (F j) S

def tied {m : Nat} (G : Finset (Fin m) → Prop) (v w : Fin m) : Prop :=
  ∀ S S', G S → G S' → ((v ∈ S ↔ v ∈ S') ↔ (w ∈ S ↔ w ∈ S'))

def frozen {m : Nat} (G : Finset (Fin m) → Prop) (v : Fin m) : Prop :=
  ∀ S S', G S → G S' → (v ∈ S ↔ v ∈ S')

def adjF {m : Nat} {J : Type} (F : J → Finset (Fin m)) (u w : Fin m) : Prop :=
  u ≠ w ∧ ∃ j, (F j).card = 2 ∧ u ∈ F j ∧ w ∈ F j

theorem tied_equiv {m : Nat} (G : Finset (Fin m) → Prop) : Equivalence (tied G) :=
  ⟨fun _ _ _ _ _ => Iff.rfl, fun h S S' hS hS' => (h S S' hS hS').symm,
   fun h1 h2 S S' hS hS' => (h1 S S' hS hS').trans (h2 S S' hS hS')⟩

theorem tied_mono {m : Nat} {G G' : Finset (Fin m) → Prop} (h : ∀ S, G S → G' S) {v w : Fin m}
    (ht : tied G' v w) : tied G v w :=
  fun S S' hS hS' => ht S S' (h S hS) (h S' hS')

theorem frozen_tied {m : Nat} {G : Finset (Fin m) → Prop} {v w : Fin m} (ht : tied G v w)
    (hf : frozen G v) : frozen G w :=
  fun S S' hS hS' => (ht S S' hS hS').1 (hf S S' hS hS')

theorem adj_tied {m : Nat} {J : Type} {F : J → Finset (Fin m)} {G : Finset (Fin m) → Prop}
    (hG : ∀ S, G S → KK F S) {u w : Fin m} (h : adjF F u w) : tied G u w := by
  obtain ⟨huw, j, hc, hu, hw⟩ := h
  have key : ∀ S, G S → (u ∈ S ↔ w ∉ S) := by
    intro S hS
    obtain ⟨y, hyF, hyS, hyu⟩ := hG S hS j
    rcases mem_pair_of_card_two hc hu hw huw hyF with hy | hy
    · constructor
      · intro _ h2; exact huw ((hyu w hw h2).trans hy).symm
      · intro _; exact hy ▸ hyS
    · constructor
      · intro h1 _; exact huw ((hyu u hu h1).trans hy)
      · intro h; exact absurd (hy ▸ hyS) h
  intro S T hS hT
  have a := key S hS
  have b := key T hT
  tauto

theorem rtg_tied {m : Nat} {J : Type} {F : J → Finset (Fin m)} {G : Finset (Fin m) → Prop}
    (hG : ∀ S, G S → KK F S) {r u : Fin m} (h : Relation.ReflTransGen (adjF F) r u) :
    tied G r u := by
  induction h with
  | refl => exact (tied_equiv G).refl _
  | tail _ hbc ih => exact (tied_equiv G).trans ih (adj_tied hG hbc)

theorem flip_mem {m : Nat} {J : Type} (F : J → Finset (Fin m)) (hF3 : ∀ j, (F j).card ≤ 3)
    (G : Finset (Fin m) → Prop) (hG : ∀ S, G S → KK F S) (s0 : Finset (Fin m)) (h0 : G s0)
    (δ : Fin m → Prop) (hδt : ∀ v w, tied G v w → (δ v ↔ δ w)) (hδf : ∀ v, frozen G v → ¬ δ v)
    (hcub : ∀ j, (F j).card = 3 → (∃ u ∈ F j, frozen G u) ∨ ∀ v ∈ F j, ¬ δ v)
    (S' : Finset (Fin m)) (hS' : ∀ v, v ∈ S' ↔ ¬ (v ∈ s0 ↔ δ v)) : KK F S' := by
  intro j
  obtain ⟨v0, hv0F, hv0s, hv0u⟩ := hG s0 h0 j
  by_cases hB : ∀ v ∈ F j, ¬ δ v
  · refine ⟨v0, hv0F, ?_, ?_⟩
    · rw [hS']; have := hB v0 hv0F; tauto
    · intro w hwF hwS
      rw [hS'] at hwS
      have := hB w hwF
      exact hv0u w hwF (by tauto)
  · have hex : ∃ v1, v1 ∈ F j ∧ δ v1 := by
      by_contra h; exact hB (fun v hv hd => h ⟨v, hv, hd⟩)
    obtain ⟨v1, hv1F, hd1⟩ := hex
    have hnf1 : ¬ frozen G v1 := fun h => hδf v1 h hd1
    have hex2 : ∃ S1 S2, G S1 ∧ G S2 ∧ v1 ∈ S1 ∧ v1 ∉ S2 := by
      by_contra h
      apply hnf1
      intro S T hS hT
      constructor
      · intro hv; by_contra hv'; exact h ⟨S, T, hS, hT, hv, hv'⟩
      · intro hv; by_contra hv'; exact h ⟨T, S, hT, hS, hv, hv'⟩
    obtain ⟨S1, S2, hS1, hS2, h1in, h1out⟩ := hex2
    obtain ⟨v2, hv2F, hv2S, hv2u⟩ := hG S2 hS2 j
    have hne : v1 ≠ v2 := fun h => h1out (h ▸ hv2S)
    obtain ⟨x1, hx1F, hx1S, hx1u⟩ := hG S1 hS1 j
    have hx1 : v1 = x1 := hx1u v1 hv1F h1in
    have h1u : ∀ w, w ∈ F j → w ∈ S1 → w = v1 := fun w hw hwS => (hx1u w hw hwS).trans hx1.symm
    have hv2notS1 : v2 ∉ S1 := fun h => hne (h1u v2 hv2F h).symm
    have hrest : ∀ w ∈ F j, w ≠ v1 → w ≠ v2 → frozen G w := by
      intro w hwF hw1 hw2
      have hc3 : (F j).card = 3 := card_three_of (hF3 j) hv1F hv2F hwF hne hw1 hw2
      rcases hcub j hc3 with ⟨u, huF, huf⟩ | h
      · have hu1 : u ≠ v1 := fun h => hnf1 (h ▸ huf)
        have hu2 : u ≠ v2 := fun h => hv2notS1 (h ▸ (huf S2 S1 hS2 hS1).1 (h ▸ hv2S))
        have : u = w := third_unique (hF3 j) hv1F hv2F hwF huF hne hw1 hw2 hu1 hu2
        exact this ▸ huf
      · exact absurd hd1 (h v1 hv1F)
    have hsel : ∀ S, G S → (∀ w ∈ F j, w ≠ v1 → w ≠ v2 → w ∉ S) ∧ (v1 ∈ S ↔ v2 ∉ S) := by
      intro S hS
      have hr : ∀ w ∈ F j, w ≠ v1 → w ≠ v2 → w ∉ S := by
        intro w hwF hw1 hw2 hwS
        have : w ∈ S1 := (hrest w hwF hw1 hw2 S S1 hS hS1).1 hwS
        exact hw1 (h1u w hwF this)
      obtain ⟨y, hyF, hyS, hyu⟩ := hG S hS j
      refine ⟨hr, ?_⟩
      by_cases hy1 : y = v1
      · constructor
        · intro _ h2; exact hne ((hyu v2 hv2F h2).trans hy1).symm
        · intro _; exact hy1 ▸ hyS
      · by_cases hy2 : y = v2
        · constructor
          · intro h1 _; exact hy1 (hyu v1 hv1F h1).symm
          · intro h; exact absurd (hy2 ▸ hyS) h
        · exact absurd hyS (hr y hyF hy1 hy2)
    have ht : tied G v1 v2 := by
      intro S T hS hT
      have a := (hsel S hS).2
      have b := (hsel T hT).2
      tauto
    have hd2 : δ v2 := (hδt v1 v2 ht).1 hd1
    have h0sel := hsel s0 h0
    have hS'rest : ∀ w ∈ F j, w ≠ v1 → w ≠ v2 → w ∉ S' := by
      intro w hwF hw1 hw2
      rw [hS']
      have h1 := hδf w (hrest w hwF hw1 hw2)
      have h2 := h0sel.1 w hwF hw1 hw2
      tauto
    have h1S' : v1 ∈ S' ↔ v1 ∉ s0 := by rw [hS']; tauto
    have h2S' : v2 ∈ S' ↔ v2 ∉ s0 := by rw [hS']; tauto
    by_cases h10 : v1 ∈ s0
    · have h20 : v2 ∉ s0 := h0sel.2.1 h10
      refine ⟨v2, hv2F, h2S'.2 h20, ?_⟩
      intro w hwF hwS
      by_contra hw2
      by_cases hw1 : w = v1
      · exact (h1S'.1 (hw1 ▸ hwS)) h10
      · exact hS'rest w hwF hw1 hw2 hwS
    · have h20 : v2 ∈ s0 := by
        by_contra h; exact h10 (h0sel.2.2 h)
      refine ⟨v1, hv1F, h1S'.2 h10, ?_⟩
      intro w hwF hwS
      by_contra hw1
      by_cases hw2 : w = v2
      · exact (h2S'.1 (hw2 ▸ hwS)) h20
      · exact hS'rest w hwF hw1 hw2 hwS

def Pu {m : Nat} {I : Type} (pm : Fin m → Bool → I → Prop) (cl : Fin m → Fin m)
    (sS : Finset (Fin m)) (c : Fin m) (o : Bool) (i : I) : Prop :=
  ∀ r, cl r = c → ∀ e : Bool, (e = true ↔ ¬ (r ∈ sS ↔ o = true)) → pm r e i

def CoreOK {m : Nat} {I : Type} (pm : Fin m → Bool → I → Prop) (cl : Fin m → Fin m)
    (sS coreU S : Finset (Fin m)) (i : I) : Prop :=
  ∀ c ∈ coreU, ∀ o : Bool, (o = true ↔ ¬ (c ∈ S ↔ c ∈ sS)) → Pu pm cl sS c o i

def gN {m : Nat} {I : Type} (pm : Fin m → Bool → I → Prop) (cl : Fin m → Fin m)
    (sS : Finset (Fin m)) (K : Finset (Fin m) → Prop) (c : Fin m) (o : Bool) (i : I) : Prop :=
  (o = true → ¬ frozen K c) ∧ Pu pm cl sS c o i

theorem pm_iff {m : Nat} {I : Type} (pm : Fin m → Bool → I → Prop)
    (K : Finset (Fin m) → Prop) (sS : Finset (Fin m)) (hsS : K sS) (cl : Fin m → Fin m)
    (hcl1 : ∀ v, tied K v (cl v)) (S : Finset (Fin m)) (hS : K S) (i : I) :
    (∀ r e, (e = true ↔ r ∈ S) → pm r e i) ↔
      ∀ c o, (o = true ↔ ¬ (c ∈ S ↔ c ∈ sS)) → Pu pm cl sS c o i := by
  constructor
  · intro h c o ho r hr e he
    apply h r e
    have := hcl1 r S sS hS hsS
    rw [hr] at this
    tauto
  · intro h r e he
    obtain ⟨o, ho⟩ := bool_of_prop (¬ (cl r ∈ S ↔ cl r ∈ sS))
    apply h (cl r) o ho r rfl e
    have := hcl1 r S sS hS hsS
    tauto

theorem glue {m : Nat} {J : Type} (F : J → Finset (Fin m)) (hF3 : ∀ j, (F j).card ≤ 3)
    (sS : Finset (Fin m)) (hsS : KK F sS) (cl : Fin m → Fin m)
    (hcl1 : ∀ v, tied (KK F) v (cl v)) (hcl2 : ∀ v w, tied (KK F) v w → cl v = cl w)
    (coreU NCs : Finset (Fin m)) (hcore : ∀ j u, (F j).card = 3 → u ∈ F j → cl u ∈ coreU)
    (hcoreRep : ∀ c ∈ coreU, cl c = c) (hNC : ∀ c, c ∈ NCs ↔ cl c = c ∧ c ∉ coreU)
    (S1 : Finset (Fin m)) (hS1 : KK F S1) (ψ : Fin m → Bool)
    (hψ : ∀ c ∈ NCs, ψ c = true → ¬ frozen (KK F) c) :
    ∃ S, KK F S ∧ (∀ c ∈ coreU, (c ∈ S ↔ c ∈ S1)) ∧
      ∀ c ∈ NCs, (¬ (c ∈ S ↔ c ∈ sS) ↔ ψ c = true) := by
  obtain ⟨S, hS⟩ := exists_finset (fun v : Fin m =>
    ¬ (v ∈ S1 ↔ (cl v ∈ NCs ∧ ¬ (ψ (cl v) = true ↔ ¬ (cl v ∈ S1 ↔ cl v ∈ sS)))))
  have hK : KK F S := by
    refine flip_mem F hF3 (KK F) (fun _ h => h) S1 hS1
      (fun v => cl v ∈ NCs ∧ ¬ (ψ (cl v) = true ↔ ¬ (cl v ∈ S1 ↔ cl v ∈ sS))) ?_ ?_ ?_ S hS
    · intro v w h; rw [hcl2 v w h]
    · intro v hf hδ
      have hfc : frozen (KK F) (cl v) := frozen_tied (hcl1 v) hf
      have h1 := hψ (cl v) hδ.1
      have h2 := hfc S1 sS hS1 hsS
      tauto
    · intro j hj; right
      intro v hv hδ
      exact ((hNC (cl v)).1 hδ.1).2 (hcore j v hj hv)
  refine ⟨S, hK, ?_, ?_⟩
  · intro c hc
    rw [hS]
    have h1 : cl c ∉ NCs := by rw [hcoreRep c hc, hNC]; exact fun h => h.2 hc
    tauto
  · intro c hc
    have hrep := ((hNC c).1 hc).1
    rw [hS, hrep]
    tauto

theorem top_iff {m : Nat} {J I : Type} (F : J → Finset (Fin m)) (hF3 : ∀ j, (F j).card ≤ 3)
    (sS : Finset (Fin m)) (hsS : KK F sS) (cl : Fin m → Fin m)
    (hcl1 : ∀ v, tied (KK F) v (cl v)) (hcl2 : ∀ v w, tied (KK F) v w → cl v = cl w)
    (coreU NCs : Finset (Fin m)) (hcore : ∀ j u, (F j).card = 3 → u ∈ F j → cl u ∈ coreU)
    (hcoreRep : ∀ c ∈ coreU, cl c = c) (hNC : ∀ c, c ∈ NCs ↔ cl c = c ∧ c ∉ coreU)
    (pm : Fin m → Bool → I → Prop) (g0 : Prop) (i : I)
    (Qc : Finset (Fin m) → Prop)
    (hQc : ∀ S S', (∀ c ∈ coreU, (c ∈ S ↔ c ∈ S')) → Qc S' → Qc S)
    (N0 : Fin m → Bool → Prop) :
    (∃ S, KK F S ∧ g0 ∧ (∀ r e, (e = true ↔ r ∈ S) → pm r e i) ∧ Qc S ∧
        ∀ c ∈ NCs, ∀ o : Bool, (o = true ↔ ¬ (c ∈ S ↔ c ∈ sS)) → N0 c o) ↔
    (g0 ∧ (∃ S, KK F S ∧ CoreOK pm cl sS coreU S i ∧ Qc S) ∧
        ∀ c ∈ NCs, ∃ o, N0 c o ∧ gN pm cl sS (KK F) c o i) := by
  constructor
  · rintro ⟨S, hS, hg, hpm, hq, hn⟩
    have hpu := (pm_iff pm (KK F) sS hsS cl hcl1 S hS i).1 hpm
    refine ⟨hg, ⟨S, hS, fun c _ o ho => hpu c o ho, hq⟩, ?_⟩
    intro c hc
    obtain ⟨o, ho⟩ := bool_of_prop (¬ (c ∈ S ↔ c ∈ sS))
    refine ⟨o, hn c hc o ho, ?_, hpu c o ho⟩
    intro hot hf
    exact (ho.1 hot) (hf S sS hS hsS)
  · rintro ⟨hg, ⟨S1, hS1, hco, hq⟩, hn⟩
    classical
    choose! ψ hψ using hn
    obtain ⟨S, hS, hSc, hSn⟩ := glue F hF3 sS hsS cl hcl1 hcl2 coreU NCs hcore hcoreRep hNC
      S1 hS1 ψ (fun c hc => (hψ c hc).2.1)
    refine ⟨S, hS, hg, ?_, hQc S S1 hSc hq, ?_⟩
    · rw [pm_iff pm (KK F) sS hsS cl hcl1 S hS i]
      intro c o ho
      by_cases hc : c ∈ coreU
      · apply hco c hc o
        have := hSc c hc
        tauto
      · by_cases hrep : cl c = c
        · have hcn : c ∈ NCs := (hNC c).2 ⟨hrep, hc⟩
          have h1 := hSn c hcn
          have : o = ψ c := bool_ext (by tauto)
          rw [this]; exact (hψ c hcn).2.2
        · intro r hr
          exfalso; apply hrep
          rw [← hr]; exact (hcl2 _ _ (hcl1 r)).symm
    · intro c hc o ho
      have h1 := hSn c hc
      have : o = ψ c := bool_ext (by tauto)
      rw [this]; exact (hψ c hc).1

def KB {m : Nat} {J : Type} (F : J → Finset (Fin m)) (cl : Fin m → Fin m)
    (coreU D β S : Finset (Fin m)) : Prop :=
  KK F S ∧ ∀ r ∈ D, cl r ∈ coreU → (r ∈ S ↔ r ∈ β)

def fB {m : Nat} {I : Type} (pm : Fin m → Bool → I → Prop) (cl : Fin m → Fin m)
    (sS coreU : Finset (Fin m)) (G : Finset (Fin m) → Prop) (s0 : Finset (Fin m))
    (clb : Fin m → Fin m) (k : Fin m) (o : Bool) (i : I) : Prop :=
  (o = true → ¬ frozen G k) ∧ ∀ c ∈ coreU, clb c = k → ∀ o' : Bool,
    (o' = true ↔ ¬ (¬ (c ∈ s0 ↔ c ∈ sS) ↔ o = true)) → Pu pm cl sS c o' i

theorem branch_split {m : Nat} {J : Type} (F : J → Finset (Fin m)) (cl : Fin m → Fin m)
    (coreU D : Finset (Fin m)) (X : Finset (Fin m) → Prop) :
    (∃ S, KK F S ∧ X S) ↔ ∃ β ∈ D.powerset, ∃ S, KB F cl coreU D β S ∧ X S := by
  constructor
  · rintro ⟨S, hS, hX⟩
    classical
    refine ⟨D.filter (fun r => r ∈ S), Finset.mem_powerset.2 (Finset.filter_subset _ _), S,
      ⟨hS, fun r hr _ => by simp [hr]⟩, hX⟩
  · rintro ⟨β, -, S, hS, hX⟩; exact ⟨S, hS.1, hX⟩

theorem branch_iff {m : Nat} {J I : Type} (F : J → Finset (Fin m)) (hF3 : ∀ j, (F j).card ≤ 3)
    (sS : Finset (Fin m)) (cl : Fin m → Fin m)
    (hcl2 : ∀ v w, tied (KK F) v w → cl v = cl w) (coreU D β : Finset (Fin m))
    (hcore : ∀ j u, (F j).card = 3 → u ∈ F j → cl u ∈ coreU)
    (hD : ∀ j, (F j).card = 3 → ∃ r ∈ D, ∃ u ∈ F j, Relation.ReflTransGen (adjF F) r u)
    (s0 : Finset (Fin m)) (hs0 : KB F cl coreU D β s0) (clb : Fin m → Fin m)
    (hb1 : ∀ v, tied (KB F cl coreU D β) v (clb v))
    (hb2 : ∀ v w, tied (KB F cl coreU D β) v w → clb v = clb w)
    (KS : Finset (Fin m)) (hKS : ∀ k, k ∈ KS ↔ ∃ c ∈ coreU, clb c = k)
    (pm : Fin m → Bool → I → Prop) (i : I) (N0 : Fin m → Bool → Prop) :
    (∃ S, KB F cl coreU D β S ∧ CoreOK pm cl sS coreU S i ∧
        ∀ k ∈ KS, ∀ o : Bool, (o = true ↔ ¬ (k ∈ S ↔ k ∈ s0)) → N0 k o) ↔
    ∀ k ∈ KS, ∃ o, N0 k o ∧ fB pm cl sS coreU (KB F cl coreU D β) s0 clb k o i := by
  have hGK : ∀ S, KB F cl coreU D β S → KK F S := fun S h => h.1
  constructor
  · rintro ⟨S, hS, hco, hn⟩ k hk
    obtain ⟨o, ho⟩ := bool_of_prop (¬ (k ∈ S ↔ k ∈ s0))
    refine ⟨o, hn k hk o ho, ?_, ?_⟩
    · intro hot hf; exact (ho.1 hot) (hf S s0 hS hs0)
    · intro c hc hck o' ho'
      apply hco c hc o'
      have ht := hb1 c S s0 hS hs0
      rw [hck] at ht
      tauto
  · intro hn
    classical
    choose! ψ hψ using hn
    obtain ⟨S, hS⟩ := exists_finset (fun v : Fin m =>
      ¬ (v ∈ s0 ↔ (clb v ∈ KS ∧ ψ (clb v) = true)))
    have hfrD : ∀ r ∈ D, cl r ∈ coreU → frozen (KB F cl coreU D β) r := by
      intro r hr hrc S1 S2 h1 h2
      exact (h1.2 r hr hrc).trans (h2.2 r hr hrc).symm
    have hfz : ∀ v, frozen (KB F cl coreU D β) v → ¬ (clb v ∈ KS ∧ ψ (clb v) = true) := by
      intro v hf hδ
      exact (hψ _ hδ.1).2.1 hδ.2 (frozen_tied (hb1 v) hf)
    have hK : KK F S := by
      refine flip_mem F hF3 (KB F cl coreU D β) hGK s0 hs0
        (fun v => clb v ∈ KS ∧ ψ (clb v) = true) ?_ hfz ?_ S hS
      · intro v w h; rw [hb2 v w h]
      · intro j hj; left
        obtain ⟨r, hr, u, hu, hru⟩ := hD j hj
        have ht : tied (KK F) r u := rtg_tied (fun _ h => h) hru
        have hrc : cl r ∈ coreU := by rw [hcl2 r u ht]; exact hcore j u hj hu
        exact ⟨u, hu, frozen_tied (tied_mono hGK ht) (hfrD r hr hrc)⟩
    have hSG : KB F cl coreU D β S := by
      refine ⟨hK, fun r hr hrc => ?_⟩
      have h1 := hfz r (hfrD r hr hrc)
      have h2 := hs0.2 r hr hrc
      rw [hS]; tauto
    refine ⟨S, hSG, ?_, ?_⟩
    · intro c hc o' ho'
      have hk : clb c ∈ KS := (hKS _).2 ⟨c, hc, rfl⟩
      apply (hψ _ hk).2.2 c hc rfl o'
      rw [hS] at ho'
      tauto
    · intro k hk o ho
      obtain ⟨c, hc, hck⟩ := (hKS k).1 hk
      have hkk : clb k = k := by rw [← hck]; exact (hb2 _ _ (hb1 c)).symm
      rw [hS, hkk] at ho
      have : o = ψ k := bool_ext (by tauto)
      rw [this]; exact (hψ k hk).1

theorem branch_feas {m : Nat} {J I : Type} (F : J → Finset (Fin m)) (hF3 : ∀ j, (F j).card ≤ 3)
    (sS : Finset (Fin m)) (cl : Fin m → Fin m)
    (hcl2 : ∀ v w, tied (KK F) v w → cl v = cl w) (coreU D β : Finset (Fin m))
    (hcore : ∀ j u, (F j).card = 3 → u ∈ F j → cl u ∈ coreU)
    (hD : ∀ j, (F j).card = 3 → ∃ r ∈ D, ∃ u ∈ F j, Relation.ReflTransGen (adjF F) r u)
    (s0 : Finset (Fin m)) (hs0 : KB F cl coreU D β s0) (clb : Fin m → Fin m)
    (hb1 : ∀ v, tied (KB F cl coreU D β) v (clb v))
    (hb2 : ∀ v w, tied (KB F cl coreU D β) v w → clb v = clb w)
    (KS : Finset (Fin m)) (hKS : ∀ k, k ∈ KS ↔ ∃ c ∈ coreU, clb c = k)
    (pm : Fin m → Bool → I → Prop) (i : I) :
    (∃ S, KB F cl coreU D β S ∧ CoreOK pm cl sS coreU S i) ↔
    ∀ k ∈ KS, fB pm cl sS coreU (KB F cl coreU D β) s0 clb k false i ∨
      fB pm cl sS coreU (KB F cl coreU D β) s0 clb k true i := by
  have h := branch_iff F hF3 sS cl hcl2 coreU D β hcore hD s0 hs0 clb hb1 hb2 KS hKS pm i
    (fun _ _ => True)
  constructor
  · rintro ⟨S, hS, hco⟩ k hk
    obtain ⟨o, -, ho⟩ := h.1 ⟨S, hS, hco, fun _ _ _ _ => trivial⟩ k hk
    cases o
    · exact Or.inl ho
    · exact Or.inr ho
  · intro hh
    obtain ⟨S, hS, hco, -⟩ := h.2 (fun k hk => by
      rcases hh k hk with h1 | h1
      · exact ⟨false, trivial, h1⟩
      · exact ⟨true, trivial, h1⟩)
    exact ⟨S, hS, hco⟩

theorem taut1 {A B C K1 K2 O0 O1 O : Prop} (ht : (A ↔ B) ↔ (K1 ↔ K2))
    (ho1 : O1 ↔ ¬ (O0 ↔ ¬ (B ↔ C))) (hoo : O0 ↔ ¬ (A ↔ C)) (ho : O ↔ ¬ (K1 ↔ K2)) :
    O ↔ O1 := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hK1 : K1 <;>
    by_cases hK2 : K2 <;> simp_all

theorem taut2 {A B C K1 K2 O0 O1 : Prop} (ht : (A ↔ B) ↔ (K1 ↔ K2))
    (ho1 : O1 ↔ ¬ (O0 ↔ ¬ (B ↔ C))) (ho : O1 ↔ ¬ (K1 ↔ K2)) : O0 ↔ ¬ (A ↔ C) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hK1 : K1 <;>
    by_cases hK2 : K2 <;> by_cases hO : O0 <;> simp_all

theorem branch_supp {m : Nat} {J I : Type} (F : J → Finset (Fin m)) (hF3 : ∀ j, (F j).card ≤ 3)
    (sS : Finset (Fin m)) (cl : Fin m → Fin m)
    (hcl2 : ∀ v w, tied (KK F) v w → cl v = cl w) (coreU D β : Finset (Fin m))
    (hcore : ∀ j u, (F j).card = 3 → u ∈ F j → cl u ∈ coreU)
    (hD : ∀ j, (F j).card = 3 → ∃ r ∈ D, ∃ u ∈ F j, Relation.ReflTransGen (adjF F) r u)
    (s0 : Finset (Fin m)) (hs0 : KB F cl coreU D β s0) (clb : Fin m → Fin m)
    (hb1 : ∀ v, tied (KB F cl coreU D β) v (clb v))
    (hb2 : ∀ v w, tied (KB F cl coreU D β) v w → clb v = clb w)
    (KS : Finset (Fin m)) (hKS : ∀ k, k ∈ KS ↔ ∃ c ∈ coreU, clb c = k)
    (pm : Fin m → Bool → I → Prop) (i : I) (c0 : Fin m) (hc0 : c0 ∈ coreU) (o0 o1 : Bool)
    (ho1 : o1 = true ↔ ¬ (o0 = true ↔ ¬ (c0 ∈ s0 ↔ c0 ∈ sS))) :
    (∃ S, KB F cl coreU D β S ∧ CoreOK pm cl sS coreU S i ∧
        (o0 = true ↔ ¬ (c0 ∈ S ↔ c0 ∈ sS))) ↔
    (True ∧ fB pm cl sS coreU (KB F cl coreU D β) s0 clb (clb c0) o1 i ∧
      ∀ k ∈ KS, k ≠ clb c0 → fB pm cl sS coreU (KB F cl coreU D β) s0 clb k false i ∨
        fB pm cl sS coreU (KB F cl coreU D β) s0 clb k true i) := by
  have h := branch_iff F hF3 sS cl hcl2 coreU D β hcore hD s0 hs0 clb hb1 hb2 KS hKS pm i
    (fun k o => k = clb c0 → o = o1)
  have hk0 : clb c0 ∈ KS := (hKS _).2 ⟨c0, hc0, rfl⟩
  constructor
  · rintro ⟨S, hS, hco, hoo⟩
    have ht := hb1 c0 S s0 hS hs0
    have hall := h.1 ⟨S, hS, hco, fun k _ o ho hkk => by
      rw [hkk] at ho
      exact bool_ext (taut1 ht ho1 hoo ho)⟩
    refine ⟨trivial, ?_, ?_⟩
    · obtain ⟨o, hN, hf⟩ := hall _ hk0
      rw [hN rfl] at hf; exact hf
    · intro k hk _
      obtain ⟨o, -, hf⟩ := hall k hk
      cases o
      · exact Or.inl hf
      · exact Or.inr hf
  · rintro ⟨-, hf0, hrest⟩
    obtain ⟨S, hS, hco, hN⟩ := h.2 (fun k hk => by
      by_cases hkk : k = clb c0
      · exact ⟨o1, fun _ => rfl, by rw [hkk]; exact hf0⟩
      · rcases hrest k hk hkk with h1 | h1
        · exact ⟨false, fun h => absurd h hkk, h1⟩
        · exact ⟨true, fun h => absurd h hkk, h1⟩)
    refine ⟨S, hS, hco, ?_⟩
    obtain ⟨o, ho⟩ := bool_of_prop (¬ (clb c0 ∈ S ↔ clb c0 ∈ s0))
    have hoo : o = o1 := hN _ hk0 o ho rfl
    have ht := hb1 c0 S s0 hS hs0
    rw [hoo] at ho
    exact taut2 ht ho1 ho

theorem sem_out {m : Nat} {J I : Type} (F : J → Finset (Fin m)) (hF3 : ∀ j, (F j).card ≤ 3)
    (sS : Finset (Fin m)) (hsS : KK F sS) (cl : Fin m → Fin m)
    (hcl1 : ∀ v, tied (KK F) v (cl v)) (hcl2 : ∀ v w, tied (KK F) v w → cl v = cl w)
    (coreU NCs : Finset (Fin m)) (hcore : ∀ j u, (F j).card = 3 → u ∈ F j → cl u ∈ coreU)
    (hcoreRep : ∀ c ∈ coreU, cl c = c) (hNC : ∀ c, c ∈ NCs ↔ cl c = c ∧ c ∉ coreU)
    (pm : Fin m → Bool → I → Prop) (g0 : Prop) (i : I) :
    (∃ S, KK F S ∧ g0 ∧ ∀ r e, (e = true ↔ r ∈ S) → pm r e i) ↔
    ((g0 ∧ ∀ c ∈ NCs, gN pm cl sS (KK F) c false i ∨ gN pm cl sS (KK F) c true i) ∧
      ∃ S, KK F S ∧ CoreOK pm cl sS coreU S i) := by
  have h := top_iff F hF3 sS hsS cl hcl1 hcl2 coreU NCs hcore hcoreRep hNC pm g0 i
    (fun _ => True) (fun _ _ _ _ => trivial) (fun _ _ => True)
  constructor
  · rintro ⟨S, hS, hg, hpm⟩
    obtain ⟨hg', ⟨S1, hS1, hco, -⟩, hn⟩ := h.1 ⟨S, hS, hg, hpm, trivial, fun _ _ _ _ => trivial⟩
    refine ⟨⟨hg', fun c hc => ?_⟩, S1, hS1, hco⟩
    obtain ⟨o, -, ho⟩ := hn c hc
    cases o
    · exact Or.inl ho
    · exact Or.inr ho
  · rintro ⟨⟨hg, hn⟩, S1, hS1, hco⟩
    obtain ⟨S, hS, hg', hpm, -, -⟩ := h.2 ⟨hg, ⟨S1, hS1, hco, trivial⟩, fun c hc => by
      rcases hn c hc with h1 | h1
      · exact ⟨false, trivial, h1⟩
      · exact ⟨true, trivial, h1⟩⟩
    exact ⟨S, hS, hg', hpm⟩

theorem sem_tap_core {m : Nat} {J I : Type} (F : J → Finset (Fin m)) (hF3 : ∀ j, (F j).card ≤ 3)
    (sS : Finset (Fin m)) (hsS : KK F sS) (cl : Fin m → Fin m)
    (hcl1 : ∀ v, tied (KK F) v (cl v)) (hcl2 : ∀ v w, tied (KK F) v w → cl v = cl w)
    (coreU NCs : Finset (Fin m)) (hcore : ∀ j u, (F j).card = 3 → u ∈ F j → cl u ∈ coreU)
    (hcoreRep : ∀ c ∈ coreU, cl c = c) (hNC : ∀ c, c ∈ NCs ↔ cl c = c ∧ c ∉ coreU)
    (pm : Fin m → Bool → I → Prop) (g0 : Prop) (i : I)
    (r : Fin m) (e o0 : Bool) (ho0 : o0 = true ↔ ¬ (e = true ↔ r ∈ sS)) (hc : cl r ∈ coreU) :
    (∃ S, KK F S ∧ g0 ∧ (∀ r' e', (e' = true ↔ r' ∈ S) → pm r' e' i) ∧ (e = true ↔ r ∈ S)) ↔
    ((∃ S, KK F S ∧ CoreOK pm cl sS coreU S i ∧ (o0 = true ↔ ¬ (cl r ∈ S ↔ cl r ∈ sS))) ∧
      (g0 ∧ ∀ c ∈ NCs, gN pm cl sS (KK F) c false i ∨ gN pm cl sS (KK F) c true i)) := by
  have hconv : ∀ S, KK F S →
      ((e = true ↔ r ∈ S) ↔ (o0 = true ↔ ¬ (cl r ∈ S ↔ cl r ∈ sS))) := by
    intro S hS
    have := hcl1 r S sS hS hsS
    tauto
  have hQ : ∀ S S' : Finset (Fin m), (∀ c ∈ coreU, (c ∈ S ↔ c ∈ S')) →
      (o0 = true ↔ ¬ (cl r ∈ S' ↔ cl r ∈ sS)) → (o0 = true ↔ ¬ (cl r ∈ S ↔ cl r ∈ sS)) := by
    intro S S' hSS hq
    have := hSS _ hc
    tauto
  have h := top_iff F hF3 sS hsS cl hcl1 hcl2 coreU NCs hcore hcoreRep hNC pm g0 i
    (fun S => (o0 = true ↔ ¬ (cl r ∈ S ↔ cl r ∈ sS))) hQ (fun _ _ => True)
  constructor
  · rintro ⟨S, hS, hg, hpm, he⟩
    obtain ⟨hg', ⟨S1, hS1, hco, hq⟩, hn⟩ :=
      h.1 ⟨S, hS, hg, hpm, (hconv S hS).1 he, fun _ _ _ _ => trivial⟩
    refine ⟨⟨S1, hS1, hco, hq⟩, hg', fun c hc' => ?_⟩
    obtain ⟨o, -, ho⟩ := hn c hc'
    cases o
    · exact Or.inl ho
    · exact Or.inr ho
  · rintro ⟨⟨S1, hS1, hco, hq⟩, hg, hn⟩
    obtain ⟨S, hS, hg', hpm, hq', -⟩ := h.2 ⟨hg, ⟨S1, hS1, hco, hq⟩, fun c hc' => by
      rcases hn c hc' with h1 | h1
      · exact ⟨false, trivial, h1⟩
      · exact ⟨true, trivial, h1⟩⟩
    exact ⟨S, hS, hg', hpm, (hconv S hS).2 hq'⟩

theorem sem_tap_nc {m : Nat} {J I : Type} (F : J → Finset (Fin m)) (hF3 : ∀ j, (F j).card ≤ 3)
    (sS : Finset (Fin m)) (hsS : KK F sS) (cl : Fin m → Fin m)
    (hcl1 : ∀ v, tied (KK F) v (cl v)) (hcl2 : ∀ v w, tied (KK F) v w → cl v = cl w)
    (coreU NCs : Finset (Fin m)) (hcore : ∀ j u, (F j).card = 3 → u ∈ F j → cl u ∈ coreU)
    (hcoreRep : ∀ c ∈ coreU, cl c = c) (hNC : ∀ c, c ∈ NCs ↔ cl c = c ∧ c ∉ coreU)
    (pm : Fin m → Bool → I → Prop) (g0 : Prop) (i : I)
    (r : Fin m) (e o0 : Bool) (ho0 : o0 = true ↔ ¬ (e = true ↔ r ∈ sS)) (hc : cl r ∉ coreU) :
    (∃ S, KK F S ∧ g0 ∧ (∀ r' e', (e' = true ↔ r' ∈ S) → pm r' e' i) ∧ (e = true ↔ r ∈ S)) ↔
    ((g0 ∧ gN pm cl sS (KK F) (cl r) o0 i ∧ ∀ c' ∈ NCs, c' ≠ cl r →
        gN pm cl sS (KK F) c' false i ∨ gN pm cl sS (KK F) c' true i) ∧
      ∃ S, KK F S ∧ CoreOK pm cl sS coreU S i) := by
  have hn0 : cl r ∈ NCs := (hNC _).2 ⟨(hcl2 _ _ (hcl1 r)).symm, hc⟩
  have hconv : ∀ S, KK F S →
      ((e = true ↔ r ∈ S) ↔ (o0 = true ↔ ¬ (cl r ∈ S ↔ cl r ∈ sS))) := by
    intro S hS
    have := hcl1 r S sS hS hsS
    tauto
  have h := top_iff F hF3 sS hsS cl hcl1 hcl2 coreU NCs hcore hcoreRep hNC pm g0 i
    (fun _ => True) (fun _ _ _ _ => trivial) (fun c o => c = cl r → o = o0)
  constructor
  · rintro ⟨S, hS, hg, hpm, he⟩
    have he' := (hconv S hS).1 he
    obtain ⟨hg', ⟨S1, hS1, hco, -⟩, hn⟩ := h.1 ⟨S, hS, hg, hpm, trivial, fun c _ o ho hcc => by
      rw [hcc] at ho; exact bool_ext (ho.trans he'.symm)⟩
    refine ⟨⟨hg', ?_, ?_⟩, S1, hS1, hco⟩
    · obtain ⟨o, hN, ho⟩ := hn _ hn0
      rw [hN rfl] at ho; exact ho
    · intro c' hc' _
      obtain ⟨o, -, ho⟩ := hn c' hc'
      cases o
      · exact Or.inl ho
      · exact Or.inr ho
  · rintro ⟨⟨hg, hg1, hrest⟩, S1, hS1, hco⟩
    obtain ⟨S, hS, hg', hpm, -, hN⟩ := h.2 ⟨hg, ⟨S1, hS1, hco, trivial⟩, fun c' hc' => by
      by_cases hcc : c' = cl r
      · exact ⟨o0, fun _ => rfl, by rw [hcc]; exact hg1⟩
      · rcases hrest c' hc' hcc with h1 | h1
        · exact ⟨false, fun h => absurd h hcc, h1⟩
        · exact ⟨true, fun h => absurd h hcc, h1⟩⟩
    refine ⟨S, hS, hg', hpm, (hconv S hS).2 ?_⟩
    obtain ⟨o, ho⟩ := bool_of_prop (¬ (cl r ∈ S ↔ cl r ∈ sS))
    have : o = o0 := hN _ hn0 o ho rfl
    rw [this] at ho; exact ho

theorem unit_wires {b : Nat} {I : Type} {inp : I → List Bool} (hl : ∀ i, (inp i).length = b)
    {m : Nat} (pm : Fin m → Bool → I → Prop) (cl : Fin m → Fin m) (sS : Finset (Fin m))
    (B0 : Bld b) (wT : Nat) (wp : Fin m → Bool → Nat)
    (hwT : Rep inp B0 wT (fun _ => True)) (hwp : ∀ r e, Rep inp B0 (wp r e) (pm r e))
    (o : Bool) :
    ∃ (B : Bld b) (wu : Fin m → Nat), Extends B0 B ∧ B.gates.length ≤ B0.gates.length + m ∧
      ∀ c, Rep inp B (wu c) (Pu pm cl sS c o) := by
  classical
  have hex : ∀ r : Fin m, ∃ e : Bool, (e = true ↔ ¬ (r ∈ sS ↔ o = true)) :=
    fun r => bool_of_prop _
  choose eo heo using hex
  obtain ⟨B, ws, e, s, r⟩ := bld_family hl (Finset.univ : Finset (Fin m))
    (fun _ (_ : Unit) => True)
    (fun c => (Finset.univ.filter (fun r => cl r = c)).card) (fun c _ => Pu pm cl sS c o) B0
    (fun B hB c _ => by
      obtain ⟨B', w, e', s', r'⟩ := bld_all hl (Finset.univ.filter (fun r => cl r = c))
        (fun r => wp r (eo r)) (fun r => pm r (eo r)) B (hwT.ext hB hl)
        (fun r _ => (hwp r (eo r)).ext hB hl)
      refine ⟨B', fun _ => w, e', s', fun _ _ => r'.congr (fun i => ?_)⟩
      constructor
      · intro h r hr e he
        have : e = eo r := bool_ext (he.trans (heo r).symm)
        rw [this]; exact h r (by simp [hr])
      · intro h r hr
        exact h r (by simpa using hr) (eo r) (heo r))
  refine ⟨B, fun c => ws c (), e, ?_, fun c => r c (Finset.mem_univ c) () trivial⟩
  have hsum : ∑ c : Fin m, (Finset.univ.filter (fun r => cl r = c)).card = m := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin m)))
      (t := Finset.univ) (f := cl) (fun _ _ => Finset.mem_univ _)
    simpa using this.symm
  omega

theorem class_wires {b : Nat} {I : Type} {inp : I → List Bool} (hl : ∀ i, (inp i).length = b)
    {m : Nat} (pm : Fin m → Bool → I → Prop) (cl : Fin m → Fin m) (sS coreU : Finset (Fin m))
    (G : Finset (Fin m) → Prop) (s0 : Finset (Fin m)) (clb : Fin m → Fin m)
    (KS : Finset (Fin m)) (hKS : ∀ c ∈ coreU, clb c ∈ KS)
    (B0 : Bld b) (wT wF : Nat) (wu : Fin m → Bool → Nat)
    (hwT : Rep inp B0 wT (fun _ => True)) (hwF : Rep inp B0 wF (fun _ => False))
    (hwu : ∀ c o, Rep inp B0 (wu c o) (Pu pm cl sS c o)) (o : Bool) :
    ∃ (B : Bld b) (wq : Fin m → Nat), Extends B0 B ∧
      B.gates.length ≤ B0.gates.length + coreU.card ∧
      ∀ k ∈ KS, Rep inp B (wq k) (fB pm cl sS coreU G s0 clb k o) := by
  classical
  have hex : ∀ c : Fin m, ∃ o' : Bool, (o' = true ↔ ¬ (¬ (c ∈ s0 ↔ c ∈ sS) ↔ o = true)) :=
    fun c => bool_of_prop _
  choose oo hoo using hex
  obtain ⟨B, ws, e, s, r⟩ := bld_family hl KS (fun _ (_ : Unit) => True)
    (fun k => (coreU.filter (fun c => clb c = k)).card)
    (fun k _ => fB pm cl sS coreU G s0 clb k o) B0
    (fun B hB k _ => by
      by_cases hfr : o = true ∧ frozen G k
      · exact ⟨B, fun _ => wF, Extends.refl B, by omega, fun _ _ =>
          (hwF.ext hB hl).congr (fun i => ⟨False.elim, fun h => h.1 hfr.1 hfr.2⟩)⟩
      · obtain ⟨B', w, e', s', r'⟩ := bld_all hl (coreU.filter (fun c => clb c = k))
          (fun c => wu c (oo c)) (fun c => Pu pm cl sS c (oo c)) B (hwT.ext hB hl)
          (fun c _ => (hwu c (oo c)).ext hB hl)
        refine ⟨B', fun _ => w, e', s', fun _ _ => r'.congr (fun i => ?_)⟩
        constructor
        · intro h
          refine ⟨fun ho hf => hfr ⟨ho, hf⟩, fun c hc hck o' ho' => ?_⟩
          have : o' = oo c := bool_ext (ho'.trans (hoo c).symm)
          rw [this]; exact h c (by simp [hc, hck])
        · intro h c hc
          have hc' := Finset.mem_filter.1 hc
          exact h.2 c hc'.1 hc'.2 (oo c) (hoo c))
  refine ⟨B, fun k => ws k (), e, ?_, fun k hk => r k hk () trivial⟩
  have hsum : ∑ k ∈ KS, (coreU.filter (fun c => clb c = k)).card = coreU.card :=
    (Finset.card_eq_sum_card_fiberwise hKS).symm
  omega

def PsB {m : Nat} {J I : Type} (F : J → Finset (Fin m)) (pm : Fin m → Bool → I → Prop)
    (cl : Fin m → Fin m) (sS coreU D β : Finset (Fin m)) (q : Option (Fin m × Bool))
    (i : I) : Prop :=
  ∃ S, KB F cl coreU D β S ∧ CoreOK pm cl sS coreU S i ∧
    ∀ c0 o0, q = some (c0, o0) → (o0 = true ↔ ¬ (c0 ∈ S ↔ c0 ∈ sS))

theorem branch_step {b : Nat} {I : Type} {inp : I → List Bool} (hl : ∀ i, (inp i).length = b)
    {m : Nat} {J : Type} (F : J → Finset (Fin m)) (hF3 : ∀ j, (F j).card ≤ 3)
    (sS : Finset (Fin m)) (cl : Fin m → Fin m)
    (hcl2 : ∀ v w, tied (KK F) v w → cl v = cl w) (coreU D β : Finset (Fin m))
    (hcore : ∀ j u, (F j).card = 3 → u ∈ F j → cl u ∈ coreU)
    (hD : ∀ j, (F j).card = 3 → ∃ r ∈ D, ∃ u ∈ F j, Relation.ReflTransGen (adjF F) r u)
    (pm : Fin m → Bool → I → Prop)
    (B0 : Bld b) (wT wF : Nat) (wu : Fin m → Bool → Nat)
    (hwT : Rep inp B0 wT (fun _ => True)) (hwF : Rep inp B0 wF (fun _ => False))
    (hwu : ∀ c o, Rep inp B0 (wu c o) (Pu pm cl sS c o)) :
    ∃ (B : Bld b) (w : Option (Fin m × Bool) → Nat), Extends B0 B ∧
      B.gates.length ≤ B0.gates.length + 8 * coreU.card ∧
      ∀ q, (∀ c0 o0, q = some (c0, o0) → c0 ∈ coreU) →
        Rep inp B (w q) (PsB F pm cl sS coreU D β q) := by
  classical
  by_cases hne : ∃ s0, KB F cl coreU D β s0
  swap
  · exact ⟨B0, fun _ => wF, Extends.refl B0, by omega, fun q _ =>
      hwF.congr (fun i => ⟨False.elim, fun ⟨S, hS, _⟩ => hne ⟨S, hS⟩⟩)⟩
  obtain ⟨s0, hs0⟩ := hne
  obtain ⟨clb, hb1, hb2⟩ := exists_rep (tied (KB F cl coreU D β)) (tied_equiv _)
  obtain ⟨KS, hKS⟩ := exists_finset (fun k : Fin m => ∃ c ∈ coreU, clb c = k)
  have hKS' : ∀ c ∈ coreU, clb c ∈ KS := fun c hc => (hKS _).2 ⟨c, hc, rfl⟩
  have hKScard : KS.card ≤ coreU.card := by
    have : KS ⊆ coreU.image clb := by
      intro k hk
      obtain ⟨c, hc, hck⟩ := (hKS k).1 hk
      exact Finset.mem_image.2 ⟨c, hc, hck⟩
    exact (Finset.card_le_card this).trans Finset.card_image_le
  obtain ⟨B1, wq0, e1, s1, r1⟩ := class_wires hl pm cl sS coreU (KB F cl coreU D β) s0 clb KS
    hKS' B0 wT wF wu hwT hwF hwu false
  obtain ⟨B2, wq1, e2, s2, r2⟩ := class_wires hl pm cl sS coreU (KB F cl coreU D β) s0 clb KS
    hKS' B1 wT wF wu (hwT.ext e1 hl) (hwF.ext e1 hl) (fun c o => (hwu c o).ext e1 hl) true
  obtain ⟨B3, suf, SK, e3, s3, r3, rS⟩ := bld_prod hl KS
    (fun k o => if o = true then wq1 k else wq0 k)
    (fun k o => fB pm cl sS coreU (KB F cl coreU D β) s0 clb k o) B2 wT
    ((hwT.ext e1 hl).ext e2 hl) wT (fun _ => True) ((hwT.ext e1 hl).ext e2 hl)
    (fun k hk o => by
      cases o
      · exact (r1 k hk).ext e2 hl
      · exact r2 k hk)
  have hex : ∀ (c0 : Fin m) (o0 : Bool), ∃ o1 : Bool,
      (o1 = true ↔ ¬ (o0 = true ↔ ¬ (c0 ∈ s0 ↔ c0 ∈ sS))) := fun _ _ => bool_of_prop _
  choose o1 ho1 using hex
  refine ⟨B3, fun q => match q with
      | none => suf
      | some (c0, o0) => SK (clb c0) (o1 c0 o0), (e1.trans e2).trans e3, by omega, ?_⟩
  intro q hq
  rcases q with _ | ⟨c0, o0⟩
  · refine r3.congr (fun i => ?_)
    rw [← branch_feas F hF3 sS cl hcl2 coreU D β hcore hD s0 hs0 clb hb1 hb2 KS hKS pm i]
    constructor
    · rintro ⟨S, hS, hco⟩; exact ⟨S, hS, hco, fun _ _ h => by cases h⟩
    · rintro ⟨S, hS, hco, -⟩; exact ⟨S, hS, hco⟩
  · have hc0 := hq c0 o0 rfl
    refine (rS (clb c0) (hKS' c0 hc0) (o1 c0 o0)).congr (fun i => ?_)
    rw [← branch_supp F hF3 sS cl hcl2 coreU D β hcore hD s0 hs0 clb hb1 hb2 KS hKS pm i
      c0 hc0 o0 (o1 c0 o0) (ho1 c0 o0)]
    constructor
    · rintro ⟨S, hS, hco, h⟩; exact ⟨S, hS, hco, fun c o hh => by cases hh; exact h⟩
    · rintro ⟨S, hS, hco, h⟩; exact ⟨S, hS, hco, h c0 o0 rfl⟩

theorem abstract_main {b : Nat} {I : Type} {inp : I → List Bool} (hl : ∀ i, (inp i).length = b)
    {m : Nat} {J : Type} (F : J → Finset (Fin m)) (hF3 : ∀ j, (F j).card ≤ 3)
    (D : Finset (Fin m))
    (hD : ∀ j, (F j).card = 3 → ∃ r ∈ D, ∃ u ∈ F j, Relation.ReflTransGen (adjF F) r u)
    (T : Finset J) (hT3 : ∀ j, (F j).card = 3 → j ∈ T)
    (pm : Fin m → Bool → I → Prop) (g0 : I → Prop)
    (B0 : Bld b) (wT wF w0 : Nat) (wp : Fin m → Bool → Nat)
    (hwT : Rep inp B0 wT (fun _ => True)) (hwF : Rep inp B0 wF (fun _ => False))
    (hw0 : Rep inp B0 w0 g0) (hwp : ∀ r e, Rep inp B0 (wp r e) (pm r e)) :
    ∃ (B : Bld b) (out : Nat) (tap : Fin m → Bool → Nat), Extends B0 B ∧
      B.gates.length ≤ B0.gates.length + 10 * m + 2 + 6 * T.card +
        (30 * T.card + 1) * 2 ^ D.card ∧
      Rep inp B out (fun i => ∃ S, KK F S ∧ g0 i ∧ ∀ r e, (e = true ↔ r ∈ S) → pm r e i) ∧
      ∀ r e, Rep inp B (tap r e) (fun i => ∃ S, KK F S ∧ g0 i ∧
        (∀ r' e', (e' = true ↔ r' ∈ S) → pm r' e' i) ∧ (e = true ↔ r ∈ S)) := by
  classical
  by_cases hne : ∃ sS, KK F sS
  swap
  · exact ⟨B0, wF, fun _ _ => wF, Extends.refl B0, by omega,
      hwF.congr (fun i => ⟨False.elim, fun ⟨S, hS, _⟩ => hne ⟨S, hS⟩⟩),
      fun r e => hwF.congr (fun i => ⟨False.elim, fun ⟨S, hS, _⟩ => hne ⟨S, hS⟩⟩)⟩
  obtain ⟨sS, hsS⟩ := hne
  obtain ⟨cl, hcl1, hcl2⟩ := exists_rep (tied (KK F)) (tied_equiv _)
  obtain ⟨coreU, hcoreU⟩ := exists_finset
    (fun c : Fin m => ∃ j u, (F j).card = 3 ∧ u ∈ F j ∧ cl u = c)
  have hcore : ∀ j u, (F j).card = 3 → u ∈ F j → cl u ∈ coreU :=
    fun j u hj hu => (hcoreU _).2 ⟨j, u, hj, hu, rfl⟩
  have hcoreRep : ∀ c ∈ coreU, cl c = c := by
    intro c hc
    obtain ⟨j, u, _, _, rfl⟩ := (hcoreU c).1 hc
    exact (hcl2 _ _ (hcl1 u)).symm
  obtain ⟨NCs, hNC⟩ := exists_finset (fun c : Fin m => cl c = c ∧ c ∉ coreU)
  have hcard : coreU.card ≤ 3 * T.card := by
    have hsub : coreU ⊆ (T.biUnion F).image cl := by
      intro c hc
      obtain ⟨j, u, hj, hu, rfl⟩ := (hcoreU c).1 hc
      exact Finset.mem_image.2 ⟨u, Finset.mem_biUnion.2 ⟨j, hT3 j hj, hu⟩, rfl⟩
    calc coreU.card ≤ ((T.biUnion F).image cl).card := Finset.card_le_card hsub
      _ ≤ (T.biUnion F).card := Finset.card_image_le
      _ ≤ ∑ j ∈ T, (F j).card := Finset.card_biUnion_le
      _ ≤ ∑ j ∈ T, 3 := Finset.sum_le_sum (fun j _ => hF3 j)
      _ = 3 * T.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hNCcard : NCs.card ≤ m := by simpa using Finset.card_le_univ NCs
  obtain ⟨B1, wuF, e1, s1, r1⟩ := unit_wires hl pm cl sS B0 wT wp hwT hwp false
  obtain ⟨B2, wuT, e2, s2, r2⟩ := unit_wires hl pm cl sS B1 wT wp (hwT.ext e1 hl)
    (fun r e => (hwp r e).ext e1 hl) true
  have e02 := e1.trans e2
  have hwu : ∀ (c : Fin m) (o : Bool),
      Rep inp B2 (if o = true then wuT c else wuF c) (Pu pm cl sS c o) := by
    intro c o
    cases o
    · exact (r1 c).ext e2 hl
    · exact r2 c
  obtain ⟨B3, sufN, SN, e3, s3, r3, rSN⟩ := bld_prod hl NCs
    (fun c o => if o = true then (if frozen (KK F) c then wF else wuT c) else wuF c)
    (fun c o => gN pm cl sS (KK F) c o) B2 wT (hwT.ext e02 hl) w0 g0 (hw0.ext e02 hl)
    (fun c _ o => by
      cases o
      · exact ((r1 c).ext e2 hl).congr
          (fun i => ⟨fun h => ⟨fun h' => Bool.noConfusion h', h⟩, fun h => h.2⟩)
      · by_cases hf : frozen (KK F) c
        · show Rep inp B2 (if frozen (KK F) c then wF else wuT c) _
          rw [if_pos hf]
          exact (hwF.ext e02 hl).congr (fun i => ⟨False.elim, fun h => h.1 rfl hf⟩)
        · show Rep inp B2 (if frozen (KK F) c then wF else wuT c) _
          rw [if_neg hf]
          exact (r2 c).congr (fun i => ⟨fun h => ⟨fun _ => hf, h⟩, fun h => h.2⟩))
  have e03 := e02.trans e3
  obtain ⟨B4, wW, e4, s4, r4⟩ := bld_and hl B3 (hw0.ext e03 hl) r3
  have e04 := e03.trans e4
  obtain ⟨B5, WB, e5, s5, r5⟩ := bld_family hl D.powerset
    (fun (_ : Finset (Fin m)) (q : Option (Fin m × Bool)) =>
      ∀ c0 o0, q = some (c0, o0) → c0 ∈ coreU)
    (fun _ => 8 * coreU.card) (fun β q => PsB F pm cl sS coreU D β q) B4
    (fun B hB β _ => branch_step hl F hF3 sS cl hcl2 coreU D β hcore hD pm B wT wF
        (fun c o => if o = true then wuT c else wuF c)
        ((hwT.ext e04 hl).ext hB hl) ((hwF.ext e04 hl).ext hB hl)
        (fun c o => (((hwu c o).ext e3 hl).ext e4 hl).ext hB hl))
  have e05 := e04.trans e5
  obtain ⟨B6, wCF, e6, s6, r6⟩ := bld_any hl D.powerset (fun β => WB β none)
    (fun β => PsB F pm cl sS coreU D β none) B5 (hwF.ext e05 hl)
    (fun β hβ => r5 β hβ none (fun _ _ h => by cases h))
  have e06 := e05.trans e6
  have r6' : Rep inp B6 wCF (fun i => ∃ S, KK F S ∧ CoreOK pm cl sS coreU S i) :=
    r6.congr (fun i => by
      rw [branch_split F cl coreU D (fun S => CoreOK pm cl sS coreU S i)]
      constructor
      · rintro ⟨β, hβ, S, hS, hco, -⟩; exact ⟨β, hβ, S, hS, hco⟩
      · rintro ⟨β, hβ, S, hS, hco⟩; exact ⟨β, hβ, S, hS, hco, fun _ _ h => by cases h⟩)
  obtain ⟨B7, wCS, e7, s7, r7⟩ := bld_family hl (coreU ×ˢ (Finset.univ : Finset Bool))
    (fun _ (_ : Unit) => True) (fun _ => D.powerset.card)
    (fun k _ i => ∃ S, KK F S ∧ CoreOK pm cl sS coreU S i ∧
      (k.2 = true ↔ ¬ (k.1 ∈ S ↔ k.1 ∈ sS))) B6
    (fun B hB k hk => by
      have hk1 : k.1 ∈ coreU := (Finset.mem_product.1 hk).1
      obtain ⟨B', w, e', s', r'⟩ := bld_any hl D.powerset (fun β => WB β (some k))
        (fun β => PsB F pm cl sS coreU D β (some k)) B ((hwF.ext e06 hl).ext hB hl)
        (fun β hβ => ((r5 β hβ (some k) (fun c0 o0 h => by cases h; exact hk1)).ext e6 hl).ext
          hB hl)
      refine ⟨B', fun _ => w, e', s', fun _ _ => r'.congr (fun i => ?_)⟩
      rw [branch_split F cl coreU D (fun S => CoreOK pm cl sS coreU S i ∧
        (k.2 = true ↔ ¬ (k.1 ∈ S ↔ k.1 ∈ sS)))]
      constructor
      · rintro ⟨β, hβ, S, hS, hco, h⟩; exact ⟨β, hβ, S, hS, hco, h k.1 k.2 rfl⟩
      · rintro ⟨β, hβ, S, hS, hco, h⟩
        exact ⟨β, hβ, S, hS, hco, fun c0 o0 hh => by cases hh; exact h⟩)
  have e07 := e06.trans e7
  have r4' := ((r4.ext e5 hl).ext e6 hl).ext e7 hl
  obtain ⟨B8, wOut, e8, s8, r8⟩ := bld_and hl B7 r4' (r6'.ext e7 hl)
  have e08 := e07.trans e8
  obtain ⟨B9, wCT, e9, s9, r9⟩ := bld_family hl (coreU ×ˢ (Finset.univ : Finset Bool))
    (fun _ (_ : Unit) => True) (fun _ => 1)
    (fun k _ i => (∃ S, KK F S ∧ CoreOK pm cl sS coreU S i ∧
        (k.2 = true ↔ ¬ (k.1 ∈ S ↔ k.1 ∈ sS))) ∧
      (g0 i ∧ ∀ c ∈ NCs, gN pm cl sS (KK F) c false i ∨ gN pm cl sS (KK F) c true i)) B8
    (fun B hB k hk => by
      obtain ⟨B', w, e', s', r'⟩ := bld_and hl B (((r7 k hk () trivial).ext e8 hl).ext hB hl)
        ((r4'.ext e8 hl).ext hB hl)
      exact ⟨B', fun _ => w, e', by omega, fun _ _ => r'⟩)
  have e09 := e08.trans e9
  obtain ⟨B10, wNT, e10, s10, r10⟩ := bld_family hl (NCs ×ˢ (Finset.univ : Finset Bool))
    (fun _ (_ : Unit) => True) (fun _ => 1)
    (fun k _ i => (g0 i ∧ gN pm cl sS (KK F) k.1 k.2 i ∧ ∀ c' ∈ NCs, c' ≠ k.1 →
        gN pm cl sS (KK F) c' false i ∨ gN pm cl sS (KK F) c' true i) ∧
      ∃ S, KK F S ∧ CoreOK pm cl sS coreU S i) B9
    (fun B hB k hk => by
      have hk1 : k.1 ∈ NCs := (Finset.mem_product.1 hk).1
      obtain ⟨B', w, e', s', r'⟩ := bld_and hl B
        ((rSN k.1 hk1 k.2).ext (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans hB))))))
          hl)
        ((((r6'.ext e7 hl).ext e8 hl).ext e9 hl).ext hB hl)
      exact ⟨B', fun _ => w, e', by omega, fun _ _ => r'⟩)
  have hex : ∀ (r : Fin m) (e : Bool), ∃ o0 : Bool, (o0 = true ↔ ¬ (e = true ↔ r ∈ sS)) :=
    fun _ _ => bool_of_prop _
  choose oz hoz using hex
  refine ⟨B10, wOut, fun r e => if cl r ∈ coreU then wCT (cl r, oz r e) ()
    else wNT (cl r, oz r e) (), e09.trans e10, ?_, ?_, ?_⟩
  · simp only [Finset.sum_const, smul_eq_mul, Finset.card_powerset, Finset.card_product,
      Finset.card_univ, Fintype.card_bool, mul_one] at s5 s6 s7 s9 s10
    have a1 : 2 ^ D.card * (8 * coreU.card) ≤ 24 * (T.card * 2 ^ D.card) := by
      nlinarith [Nat.mul_le_mul_left (2 ^ D.card) hcard]
    have a2 : coreU.card * 2 * 2 ^ D.card ≤ 6 * (T.card * 2 ^ D.card) := by
      nlinarith [Nat.mul_le_mul_left (2 ^ D.card) hcard]
    have a3 : (30 * T.card + 1) * 2 ^ D.card = 30 * (T.card * 2 ^ D.card) + 2 ^ D.card := by
      ring
    rw [a3]
    generalize 2 ^ D.card * (8 * coreU.card) = P1 at *
    generalize coreU.card * 2 * 2 ^ D.card = P2 at *
    generalize T.card * 2 ^ D.card = X at *
    generalize 2 ^ D.card = N at *
    omega
  · exact ((r8.ext e9 hl).ext e10 hl).congr (fun i =>
      (sem_out F hF3 sS hsS cl hcl1 hcl2 coreU NCs hcore hcoreRep hNC pm (g0 i) i).symm)
  · intro r e
    beta_reduce
    by_cases hc : cl r ∈ coreU
    · rw [if_pos hc]
      exact ((r9 (cl r, oz r e) (Finset.mem_product.2 ⟨hc, Finset.mem_univ _⟩) () trivial).ext
        e10 hl).congr (fun i =>
          (sem_tap_core F hF3 sS hsS cl hcl1 hcl2 coreU NCs hcore hcoreRep hNC pm (g0 i) i
            r e (oz r e) (hoz r e) hc).symm)
    · rw [if_neg hc]
      have hn : cl r ∈ NCs := (hNC _).2 ⟨(hcl2 _ _ (hcl1 r)).symm, hc⟩
      exact (r10 (cl r, oz r e) (Finset.mem_product.2 ⟨hn, Finset.mem_univ _⟩) () trivial).congr
        (fun i =>
          (sem_tap_nc F hF3 sS hsS cl hcl1 hcl2 coreU NCs hcore hcoreRep hNC pm (g0 i) i
            r e (oz r e) (hoz r e) hc).symm)

theorem flat_len {k L : Nat} (g : Fin k → List Bool) (hg : ∀ r, (g r).length = L) :
    (List.ofFn g).flatten.length = k * L := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, ih _ (fun r => hg _), hg]
    ring

theorem flat_getD {k L : Nat} (g : Fin k → List Bool) (hg : ∀ r, (g r).length = L)
    (r : Fin k) (t : Nat) (ht : t < L) :
    (List.ofFn g).flatten.getD (L * r.val + t) false = (g r).getD t false := by
  induction k with
  | zero => exact r.elim0
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
    · simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add]
      rw [List.getD_append _ _ _ _ (by rw [hg]; exact ht)]
    · have h1 : L * (r'.succ).val + t = L + (L * r'.val + t) := by
        rw [Fin.val_succ, Nat.mul_succ]; omega
      rw [h1, List.getD_append_right _ _ _ _ (by rw [hg]; omega)]
      have h2 : L + (L * r'.val + t) - (g 0).length = L * r'.val + t := by rw [hg]; omega
      rw [h2]
      exact ih (fun i => g i.succ) (fun r => hg _) r'

def mybits {m n : Nat} (a : Fin m → Bool → Bool) (x : Fin 3 → Fin n → Bool → Bool) : List Bool :=
  (List.ofFn (fun r => [a r false, a r true])).flatten ++
    (List.ofFn (fun i => (List.ofFn (fun j => [x i j false, x i j true])).flatten)).flatten ++
    [false, true]

theorem mybits_l1 {m : Nat} (a : Fin m → Bool → Bool) :
    (List.ofFn (fun r => [a r false, a r true])).flatten.length = m * 2 :=
  flat_len _ (fun _ => rfl)

theorem mybits_l2 {n : Nat} (x : Fin 3 → Fin n → Bool → Bool) :
    (List.ofFn (fun i => (List.ofFn (fun j => [x i j false, x i j true])).flatten)).flatten.length
      = 3 * (n * 2) :=
  flat_len _ (fun _ => flat_len _ (fun _ => rfl))

theorem mybits_len {m n : Nat} (a : Fin m → Bool → Bool) (x : Fin 3 → Fin n → Bool → Bool) :
    (mybits a x).length = 2 * (m + 3 * n) + 2 := by
  unfold mybits
  rw [List.length_append, List.length_append, mybits_l1, mybits_l2]
  simp only [List.length_cons, List.length_nil]
  omega

theorem mybits_a {m n : Nat} (a : Fin m → Bool → Bool) (x : Fin 3 → Fin n → Bool → Bool)
    (r : Fin m) (e : Bool) :
    (mybits a x).getD (2 * r.val + (if e = true then 1 else 0)) false = a r e := by
  unfold mybits
  have hlt : 2 * r.val + (if e = true then 1 else 0) < m * 2 := by
    have := r.2
    split_ifs <;> omega
  rw [List.getD_append _ _ _ _ (by rw [List.length_append, mybits_l1]; omega),
    List.getD_append _ _ _ _ (by rw [mybits_l1]; exact hlt)]
  rw [flat_getD (fun r => [a r false, a r true]) (fun _ => rfl) r _ (by split_ifs <;> omega)]
  cases e <;> rfl

theorem mybits_x {m n : Nat} (a : Fin m → Bool → Bool) (x : Fin 3 → Fin n → Bool → Bool)
    (i : Fin 3) (j : Fin n) (e : Bool) :
    (mybits a x).getD (m * 2 + ((n * 2) * i.val + (2 * j.val + (if e = true then 1 else 0))))
      false = x i j e := by
  unfold mybits
  have hj := j.2
  have hi := i.2
  have hlt : 2 * j.val + (if e = true then 1 else 0) < n * 2 := by
    split_ifs <;> omega
  have hlt2 : (n * 2) * i.val + (2 * j.val + (if e = true then 1 else 0)) < 3 * (n * 2) := by
    have : (n * 2) * i.val ≤ (n * 2) * 2 := Nat.mul_le_mul_left _ (by omega)
    omega
  rw [List.getD_append _ _ _ _ (by rw [List.length_append, mybits_l1, mybits_l2]; omega),
    List.getD_append_right _ _ _ _ (by rw [mybits_l1]; omega)]
  rw [mybits_l1, Nat.add_sub_cancel_left]
  rw [flat_getD (fun i => (List.ofFn (fun j => [x i j false, x i j true])).flatten)
    (fun _ => flat_len _ (fun _ => rfl)) i _ hlt]
  rw [flat_getD (fun j => [x i j false, x i j true]) (fun _ => rfl) j _ (by split_ifs <;> omega)]
  cases e <;> rfl

theorem mybits_F {m n : Nat} (a : Fin m → Bool → Bool) (x : Fin 3 → Fin n → Bool → Bool) :
    (mybits a x).getD (2 * (m + 3 * n)) false = false := by
  unfold mybits
  rw [List.getD_append_right _ _ _ _ (by rw [List.length_append, mybits_l1, mybits_l2]; omega)]
  rw [List.length_append, mybits_l1, mybits_l2]
  have : 2 * (m + 3 * n) - (m * 2 + 3 * (n * 2)) = 0 := by omega
  rw [this]; rfl

theorem mybits_T {m n : Nat} (a : Fin m → Bool → Bool) (x : Fin 3 → Fin n → Bool → Bool) :
    (mybits a x).getD (2 * (m + 3 * n) + 1) false = true := by
  unfold mybits
  rw [List.getD_append_right _ _ _ _ (by rw [List.length_append, mybits_l1, mybits_l2]; omega)]
  rw [List.length_append, mybits_l1, mybits_l2]
  have : 2 * (m + 3 * n) + 1 - (m * 2 + 3 * (n * 2)) = 1 := by omega
  rw [this]; rfl

theorem Bld.val_input {b : Nat} (B : Bld b) (x : List Bool) (hx : x.length = b) {w : Nat}
    (hw : w < b) : B.val x w = x.getD w false :=
  foldl_step_prefix B.gates x (by omega)

theorem rep_input {b : Nat} {I : Type} {inp : I → List Bool} (hl : ∀ i, (inp i).length = b)
    (B : Bld b) {w : Nat} (hw : w < b) {P : I → Prop}
    (h : ∀ i, ((inp i).getD w false = true ↔ P i)) : Rep inp B w P :=
  ⟨by omega, fun i => by rw [B.val_input _ (hl i) hw]; exact h i⟩

def Bld.empty (b : Nat) : Bld b :=
  ⟨[], fun _ h => by simp at h, fun _ h => by simp at h⟩

theorem ex1_iff {m : Nat} {d : DecidableEq (Fin m)} (F S : Finset (Fin m)) :
    (S ∩ F).card = 1 ↔ Ex1 F S := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨v, hv⟩
    have hvm : v ∈ S ∩ F := by rw [hv]; exact Finset.mem_singleton_self v
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hvm
    refine ⟨v, h2, h1, fun w hw hwS => ?_⟩
    have : w ∈ S ∩ F := Finset.mem_inter.2 ⟨hwS, hw⟩
    rw [hv] at this
    exact Finset.mem_singleton.1 this
  · rintro ⟨v, hvF, hvS, hu⟩
    refine ⟨v, ?_⟩
    ext w
    rw [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact hu w h2 h1
    · rintro rfl; exact ⟨hvS, hvF⟩

theorem dec_iff {p : Prop} {d : Decidable p} (e : Bool) : @decide p d = e ↔ (e = true ↔ p) := by
  cases e <;> simp

theorem beq_iff {s e : Bool} {P : Prop} (h : s = true ↔ P) : s = e ↔ (e = true ↔ P) := by
  cases s <;> cases e <;> simp_all

theorem input_wires {m n : Nat} (E : Fin m → Fin 3 → Nat) (hEn : True) :
    ∃ (B : Bld (2 * (m + 3 * n) + 2)) (w0 : Nat) (wp : Fin m → Bool → Nat),
      B.gates.length ≤ 3 * n + 8 * m ∧
      Rep (fun i : (Fin m → Bool → Bool) × (Fin 3 → Fin n → Bool → Bool) => mybits i.1 i.2) B
        (2 * (m + 3 * n) + 1) (fun _ => True) ∧
      Rep (fun i : (Fin m → Bool → Bool) × (Fin 3 → Fin n → Bool → Bool) => mybits i.1 i.2) B
        (2 * (m + 3 * n)) (fun _ => False) ∧
      Rep (fun i : (Fin m → Bool → Bool) × (Fin 3 → Fin n → Bool → Bool) => mybits i.1 i.2) B w0
        (fun i => ∀ (k : Fin 3) (j : Fin n), (∀ r, E r k ≠ j.val) → i.2 k j false = true) ∧
      ∀ r e, Rep (fun i : (Fin m → Bool → Bool) × (Fin 3 → Fin n → Bool → Bool) =>
          mybits i.1 i.2) B (wp r e)
        (fun i => i.1 r e = true ∧ ∀ (k : Fin 3) (h : E r k < n), i.2 k ⟨E r k, h⟩ e = true) := by
  classical
  have hl : ∀ i : (Fin m → Bool → Bool) × (Fin 3 → Fin n → Bool → Bool),
      (mybits i.1 i.2).length = 2 * (m + 3 * n) + 2 := fun i => mybits_len i.1 i.2
  have hwT : ∀ B : Bld (2 * (m + 3 * n) + 2),
      Rep (fun i : (Fin m → Bool → Bool) × (Fin 3 → Fin n → Bool → Bool) => mybits i.1 i.2) B
        (2 * (m + 3 * n) + 1) (fun _ => True) := fun B =>
    rep_input hl B (by omega) (fun i => by rw [mybits_T]; simp)
  have hwF : ∀ B : Bld (2 * (m + 3 * n) + 2),
      Rep (fun i : (Fin m → Bool → Bool) × (Fin 3 → Fin n → Bool → Bool) => mybits i.1 i.2) B
        (2 * (m + 3 * n)) (fun _ => False) := fun B =>
    rep_input hl B (by omega) (fun i => by rw [mybits_F]; simp)
  have hwa : ∀ (B : Bld (2 * (m + 3 * n) + 2)) (r : Fin m) (e : Bool),
      Rep (fun i : (Fin m → Bool → Bool) × (Fin 3 → Fin n → Bool → Bool) => mybits i.1 i.2) B
        (2 * r.val + (if e = true then 1 else 0)) (fun i => i.1 r e = true) := fun B r e =>
    rep_input hl B (by have := r.2; split_ifs <;> omega) (fun i => by rw [mybits_a])
  have hwx : ∀ (B : Bld (2 * (m + 3 * n) + 2)) (k : Fin 3) (j : Fin n) (e : Bool),
      Rep (fun i : (Fin m → Bool → Bool) × (Fin 3 → Fin n → Bool → Bool) => mybits i.1 i.2) B
        (m * 2 + ((n * 2) * k.val + (2 * j.val + (if e = true then 1 else 0))))
        (fun i => i.2 k j e = true) := fun B k j e =>
    rep_input hl B (by
      have := j.2
      have := k.2
      have : (n * 2) * k.val ≤ (n * 2) * 2 := Nat.mul_le_mul_left _ (by omega)
      split_ifs <;> omega) (fun i => by rw [mybits_x])
  obtain ⟨B1, w0, e1, s1, r1⟩ := bld_all hl (Finset.univ : Finset (Fin 3 × Fin n))
    (fun p => if (∀ r, E r p.1 ≠ p.2.val) then
      m * 2 + ((n * 2) * p.1.val + (2 * p.2.val + (if false = true then 1 else 0)))
      else 2 * (m + 3 * n) + 1)
    (fun p i => (∀ r, E r p.1 ≠ p.2.val) → i.2 p.1 p.2 false = true) (Bld.empty _)
    (hwT _) (fun p _ => by
      by_cases h : ∀ r, E r p.1 ≠ p.2.val
      · rw [if_pos h]
        exact (hwx _ p.1 p.2 false).congr (fun i => ⟨fun h' _ => h', fun h' => h' h⟩)
      · rw [if_neg h]
        exact (hwT _).congr (fun i => ⟨fun _ h' => absurd h' h, fun _ => trivial⟩))
  obtain ⟨B2, wp, e2, s2, r2⟩ := bld_family hl (Finset.univ : Finset (Fin m × Bool))
    (fun _ (_ : Unit) => True) (fun _ => 4)
    (fun p _ i => i.1 p.1 p.2 = true ∧
      ∀ (k : Fin 3) (h : E p.1 k < n), i.2 k ⟨E p.1 k, h⟩ p.2 = true) B1
    (fun B hB p _ => by
      obtain ⟨B', w, e', s', r'⟩ := bld_all hl (Finset.univ : Finset (Option (Fin 3)))
        (fun o => match o with
          | none => 2 * p.1.val + (if p.2 = true then 1 else 0)
          | some k => if h : E p.1 k < n then
              m * 2 + ((n * 2) * k.val + (2 * E p.1 k + (if p.2 = true then 1 else 0)))
              else 2 * (m + 3 * n) + 1)
        (fun o i => match o with
          | none => i.1 p.1 p.2 = true
          | some k => ∀ h : E p.1 k < n, i.2 k ⟨E p.1 k, h⟩ p.2 = true) B (hwT _)
        (fun o _ => by
          rcases o with _ | k
          · exact hwa _ p.1 p.2
          · by_cases h : E p.1 k < n
            · show Rep _ B (if h : E p.1 k < n then _ else _) _
              rw [dif_pos h]
              exact (hwx _ k ⟨E p.1 k, h⟩ p.2).congr (fun i => ⟨fun h' _ => h', fun h' => h' h⟩)
            · show Rep _ B (if h : E p.1 k < n then _ else _) _
              rw [dif_neg h]
              exact (hwT _).congr (fun i => ⟨fun _ h' => absurd h' h, fun _ => trivial⟩))
      have hc4 : (Finset.univ : Finset (Option (Fin 3))).card = 4 := rfl
      refine ⟨B', fun _ => w, e', by omega, fun _ _ => r'.congr (fun i => ?_)⟩
      constructor
      · intro h
        exact ⟨h none (Finset.mem_univ _), fun k => h (some k) (Finset.mem_univ _)⟩
      · rintro ⟨h1, h2⟩ o _
        rcases o with _ | k
        · exact h1
        · exact h2 k)
  refine ⟨B2, w0, fun r e => wp (r, e) (), ?_, hwT _, hwF _, ?_, ?_⟩
  · have hc1 : (Finset.univ : Finset (Fin 3 × Fin n)).card = 3 * n := by
      simp [Finset.card_univ]
    have hc2 : ∑ _k ∈ (Finset.univ : Finset (Fin m × Bool)), 4 = 8 * m := by
      simp [Finset.card_univ]; ring
    have hc0 : (Bld.empty (2 * (m + 3 * n) + 2)).gates.length = 0 := rfl
    omega
  · exact (r1.ext e2 hl).congr (fun i =>
      ⟨fun h k j => h (k, j) (Finset.mem_univ _), fun h p _ => h p.1 p.2⟩)
  · intro r e
    exact r2 (r, e) (Finset.mem_univ _) () trivial

theorem final : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n q m : Nat) (E : Fin m → Fin 3 → Fin (n+q)), Function.Injective E →
  let V := Fin 3 → Fin n → Bool → Bool
  let A := Fin m → Bool → Bool
  let fiber := fun (i : Fin 3) (j : Nat) => Finset.univ.filter (fun r : Fin m => (E r i).val = j)
  let cubic := Finset.univ.filter (fun p : Fin 3 × Fin q => (fiber p.1 (n+p.2.val)).card = 3)
  (∀ i j, (fiber i j).card ≤ if j < n then 1 else 3) →
  let adj := fun (u w : Fin m) => u ≠ w ∧ ∃ (i : Fin 3) (j : Fin q),
    (fiber i (n+j.val)).card = 2 ∧ u ∈ fiber i (n+j.val) ∧ w ∈ fiber i (n+j.val)
  ∀ D : Finset (Fin m),
    (∀ p ∈ cubic, ∃ r ∈ D, ∃ u ∈ fiber p.1 (n+p.2.val), Relation.ReflTransGen adj r u) →
    let seen := fun (S : Finset (Fin m)) (i : Fin 3) (j : Fin n) =>
      decide ((S ∩ fiber i j.val).Nonempty)
    let ok := fun (a : A) (x : V) (S : Finset (Fin m)) =>
      (∀ i (j : Fin q), (S ∩ fiber i (n+j.val)).card = 1) ∧
      (∀ r, a r (decide (r ∈ S)) = true) ∧ (∀ i j, x i j (seen S i j) = true)
    let bits := fun (a : A) (x : V) =>
      (List.ofFn (fun r => [a r false, a r true])).flatten ++
      (List.ofFn (fun i => (List.ofFn (fun j => [x i j false, x i j true])).flatten)).flatten ++ [false,true]
    let b := 2*(m+3*n)+2
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack b C ∧
      C.output < b+C.size ∧ C.size ≤ 128*(m+3*n+1+(cubic.card+1)*2^D.card) ∧
      ∃ (tap : Fin m → Bool → Fin (b+C.size)) (port : Fin 3 → Fin n → Bool → Fin (b+C.size)),
        ∀ a x, (C.eval (bits a x) = true ↔ ∃ S, ok a x S) ∧
        (∀ r e, (C.wires (bits a x)).getD (tap r e).val false = true ↔
          ∃ S, ok a x S ∧ decide (r ∈ S) = e) ∧
        ∀ i j e, (C.wires (bits a x)).getD (port i j e).val false = true ↔
          ∃ S, ok a x S ∧ seen S i j = e) := by
  intro n q m E hE V A fiber cubic hfib adj D hD seen ok bits b
  have fib_mem : ∀ (i : Fin 3) (j : Nat) (r : Fin m), r ∈ fiber i j ↔ (E r i).val = j := by
    intro i j r
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
  have cub_mem : ∀ p : Fin 3 × Fin q, p ∈ cubic ↔ (fiber p.1 (n + p.2.val)).card = 3 := by
    intro p
    simp only [cubic, Finset.mem_filter, Finset.mem_univ, true_and]
  have hF3 : ∀ p : Fin 3 × Fin q, (fiber p.1 (n + p.2.val)).card ≤ 3 := by
    intro p
    have h := hfib p.1 (n + p.2.val)
    rw [if_neg (by omega)] at h
    exact h
  have hport1 : ∀ (i : Fin 3) (j : Fin n), (fiber i j.val).card ≤ 1 := by
    intro i j
    have h := hfib i j.val
    rw [if_pos j.2] at h
    exact h
  have hDF : ∀ p : Fin 3 × Fin q, (fiber p.1 (n + p.2.val)).card = 3 →
      ∃ r ∈ D, ∃ u ∈ fiber p.1 (n + p.2.val),
        Relation.ReflTransGen (adjF (fun p : Fin 3 × Fin q => fiber p.1 (n + p.2.val))) r u := by
    intro p hp
    obtain ⟨r, hr, u, hu, hru⟩ := hD p ((cub_mem p).2 hp)
    refine ⟨r, hr, u, hu, ?_⟩
    clear hu
    induction hru with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      refine Relation.ReflTransGen.tail ih ⟨hbc.1, ?_⟩
      obtain ⟨i, j, h1, h2, h3⟩ := hbc.2
      exact ⟨(i, j), h1, h2, h3⟩
  obtain ⟨B0, w0, wp, s0, hwT, hwF, hw0, hwp⟩ :=
    input_wires (m := m) (n := n) (fun r k => (E r k).val) trivial
  have hl : ∀ i : (Fin m → Bool → Bool) × (Fin 3 → Fin n → Bool → Bool),
      (mybits i.1 i.2).length = 2 * (m + 3 * n) + 2 := fun i => mybits_len i.1 i.2
  obtain ⟨B, out, tapw, eB, sB, hout, htap⟩ := abstract_main hl
    (fun p : Fin 3 × Fin q => fiber p.1 (n + p.2.val)) hF3 D hDF cubic
    (fun p hp => (cub_mem p).2 hp) _ _ B0 _ _ w0 wp hwT hwF hw0 hwp
  have seen_spec : ∀ (S : Finset (Fin m)) (i : Fin 3) (j : Fin n),
      (seen S i j = true ↔ ∃ r', r' ∈ S ∧ r' ∈ fiber i j.val) := by
    intro S i j
    simp only [seen, decide_eq_true_eq, Finset.Nonempty, Finset.mem_inter]
  have seen1 : ∀ (S : Finset (Fin m)) (i : Fin 3) (j : Fin n) (r0 : Fin m),
      (E r0 i).val = j.val → (seen S i j = true ↔ r0 ∈ S) := by
    intro S i j r0 h0
    rw [seen_spec]
    constructor
    · rintro ⟨r', h1, h2⟩
      have := Finset.card_le_one.1 (hport1 i j) r' h2 r0 ((fib_mem i j.val r0).2 h0)
      rw [← this]; exact h1
    · intro h; exact ⟨r0, h, (fib_mem i j.val r0).2 h0⟩
  have seen0 : ∀ (S : Finset (Fin m)) (i : Fin 3) (j : Fin n),
      (∀ r, (E r i).val ≠ j.val) → seen S i j = false := by
    intro S i j hno
    cases hs : seen S i j
    · rfl
    · exfalso
      obtain ⟨r', -, hr'⟩ := (seen_spec S i j).1 hs
      exact hno r' ((fib_mem i j.val r').1 hr')
  have okiff : ∀ (a : Fin m → Bool → Bool) (x : Fin 3 → Fin n → Bool → Bool)
      (S : Finset (Fin m)), ok a x S ↔
      (KK (fun p : Fin 3 × Fin q => fiber p.1 (n + p.2.val)) S ∧
        (∀ (k : Fin 3) (j : Fin n), (∀ r, (E r k).val ≠ j.val) → x k j false = true) ∧
        ∀ r e, (e = true ↔ r ∈ S) → (a r e = true ∧
          ∀ (k : Fin 3) (h : (E r k).val < n), x k ⟨(E r k).val, h⟩ e = true)) := by
    intro a x S
    constructor
    · intro hok
      obtain ⟨h1, ha, hx⟩ := hok
      refine ⟨fun p => (ex1_iff _ S).1 (h1 p.1 p.2), ?_, ?_⟩
      · intro k j hno
        have h := hx k j
        rw [seen0 S k j hno] at h
        exact h
      · intro r e he
        refine ⟨?_, ?_⟩
        · have h := ha r
          rw [(dec_iff e).2 he] at h
          exact h
        · intro k hk
          have h := hx k ⟨(E r k).val, hk⟩
          rw [(beq_iff (seen1 S k ⟨(E r k).val, hk⟩ r rfl)).2 he] at h
          exact h
    · rintro ⟨h1, hg, hp⟩
      refine ⟨fun i j => (ex1_iff _ S).2 (h1 (i, j)), ?_, ?_⟩
      · intro r
        exact (hp r _ ((dec_iff _).1 rfl)).1
      · intro i j
        by_cases h : ∃ r, (E r i).val = j.val
        · obtain ⟨r0, hr0⟩ := h
          have h2 := (hp r0 (seen S i j) (seen1 S i j r0 hr0)).2 i (by rw [hr0]; exact j.2)
          have hj : (⟨(E r0 i).val, by rw [hr0]; exact j.2⟩ : Fin n) = j := Fin.ext hr0
          rw [hj] at h2
          exact h2
        · have hno : ∀ r, (E r i).val ≠ j.val := fun r hr => h ⟨r, hr⟩
          rw [seen0 S i j hno]
          exact hg i j hno
  have hevalspec : ∀ (a : Fin m → Bool → Bool) (x : Fin 3 → Fin n → Bool → Bool),
      (B.val (mybits a x) out = true ↔ ∃ S, ok a x S) := by
    intro a x
    exact (hout.2 (a, x)).trans (exists_congr (fun S => (okiff a x S).symm))
  have htapspec : ∀ (r : Fin m) (e : Bool) (a : Fin m → Bool → Bool)
      (x : Fin 3 → Fin n → Bool → Bool),
      (B.val (mybits a x) (tapw r e) = true ↔ ∃ S, ok a x S ∧ (e = true ↔ r ∈ S)) := by
    intro r e a x
    refine ((htap r e).2 (a, x)).trans (exists_congr (fun S => ?_))
    rw [okiff a x S]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
  have hportex : ∀ (i : Fin 3) (j : Fin n) (e : Bool), ∃ w : Nat,
      w < 2 * (m + 3 * n) + 2 + B.gates.length ∧
      ∀ (a : Fin m → Bool → Bool) (x : Fin 3 → Fin n → Bool → Bool),
        (B.val (mybits a x) w = true ↔ ∃ S, ok a x S ∧ seen S i j = e) := by
    intro i j e
    by_cases h : ∃ r, (E r i).val = j.val
    · obtain ⟨r0, hr0⟩ := h
      refine ⟨tapw r0 e, (htap r0 e).1, fun a x => ?_⟩
      refine (htapspec r0 e a x).trans (exists_congr (fun S => ?_))
      rw [beq_iff (seen1 S i j r0 hr0)]
    · have hno : ∀ r, (E r i).val ≠ j.val := fun r hr => h ⟨r, hr⟩
      cases e
      · refine ⟨out, hout.1, fun a x => ?_⟩
        refine (hevalspec a x).trans ?_
        constructor
        · rintro ⟨S, hS⟩; exact ⟨S, hS, seen0 S i j hno⟩
        · rintro ⟨S, hS, -⟩; exact ⟨S, hS⟩
      · refine ⟨2 * (m + 3 * n), (hwF.ext eB hl).1, fun a x => ?_⟩
        refine ((hwF.ext eB hl).2 (a, x)).trans ?_
        constructor
        · exact False.elim
        · rintro ⟨S, -, hs⟩
          rw [seen0 S i j hno] at hs
          cases hs
  choose portw hportlt hportspec using hportex
  have hmono : Monotone2 ⟨B.gates, out⟩ := by
    intro g hg
    have := B.hMono g hg
    refine ⟨?_, this.2⟩
    rcases this.1 with h | h <;> simp [h]
  have hsize : B.gates.length ≤ 128 * (m + 3 * n + 1 + (cubic.card + 1) * 2 ^ D.card) := by
    have hN : 1 ≤ 2 ^ D.card := Nat.one_le_two_pow
    have a1 : cubic.card ≤ cubic.card * 2 ^ D.card := Nat.le_mul_of_pos_right _ (by omega)
    have a2 : (30 * cubic.card + 1) * 2 ^ D.card =
        30 * (cubic.card * 2 ^ D.card) + 2 ^ D.card := by ring
    have a3 : (cubic.card + 1) * 2 ^ D.card = cubic.card * 2 ^ D.card + 2 ^ D.card := by ring
    rw [a2] at sB
    rw [a3]
    generalize cubic.card * 2 ^ D.card = X at *
    generalize 2 ^ D.card = N at *
    omega
  exact ⟨⟨B.gates, out⟩, hmono, B.hRB, hout.1, hsize,
    fun r e => ⟨tapw r e, (htap r e).1⟩, fun i j e => ⟨portw i j e, hportlt i j e⟩,
    fun a x => ⟨hevalspec a x,
      fun r e => (htapspec r e a x).trans
        (exists_congr (fun S => and_congr Iff.rfl (dec_iff e).symm)),
      fun i j e => hportspec i j e a x⟩⟩

end PEqualNP.Outside.L_lib_2545

theorem PEqualNP.Outside.L_lib_2545 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n q m : Nat) (E : Fin m → Fin 3 → Fin (n+q)), Function.Injective E →
  let V := Fin 3 → Fin n → Bool → Bool
  let A := Fin m → Bool → Bool
  let fiber := fun (i : Fin 3) (j : Nat) => Finset.univ.filter (fun r : Fin m => (E r i).val = j)
  let cubic := Finset.univ.filter (fun p : Fin 3 × Fin q => (fiber p.1 (n+p.2.val)).card = 3)
  (∀ i j, (fiber i j).card ≤ if j < n then 1 else 3) →
  let adj := fun (u w : Fin m) => u ≠ w ∧ ∃ (i : Fin 3) (j : Fin q),
    (fiber i (n+j.val)).card = 2 ∧ u ∈ fiber i (n+j.val) ∧ w ∈ fiber i (n+j.val)
  ∀ D : Finset (Fin m),
    (∀ p ∈ cubic, ∃ r ∈ D, ∃ u ∈ fiber p.1 (n+p.2.val), Relation.ReflTransGen adj r u) →
    let seen := fun (S : Finset (Fin m)) (i : Fin 3) (j : Fin n) =>
      decide ((S ∩ fiber i j.val).Nonempty)
    let ok := fun (a : A) (x : V) (S : Finset (Fin m)) =>
      (∀ i (j : Fin q), (S ∩ fiber i (n+j.val)).card = 1) ∧
      (∀ r, a r (decide (r ∈ S)) = true) ∧ (∀ i j, x i j (seen S i j) = true)
    let bits := fun (a : A) (x : V) =>
      (List.ofFn (fun r => [a r false, a r true])).flatten ++
      (List.ofFn (fun i => (List.ofFn (fun j => [x i j false, x i j true])).flatten)).flatten ++ [false,true]
    let b := 2*(m+3*n)+2
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack b C ∧
      C.output < b+C.size ∧ C.size ≤ 128*(m+3*n+1+(cubic.card+1)*2^D.card) ∧
      ∃ (tap : Fin m → Bool → Fin (b+C.size)) (port : Fin 3 → Fin n → Bool → Fin (b+C.size)),
        ∀ a x, (C.eval (bits a x) = true ↔ ∃ S, ok a x S) ∧
        (∀ r e, (C.wires (bits a x)).getD (tap r e).val false = true ↔
          ∃ S, ok a x S ∧ decide (r ∈ S) = e) ∧
        ∀ i j e, (C.wires (bits a x)).getD (port i j e).val false = true ↔
          ∃ S, ok a x S ∧ seen S i j = e) := by
  exact PEqualNP.Outside.L_lib_2545.final
