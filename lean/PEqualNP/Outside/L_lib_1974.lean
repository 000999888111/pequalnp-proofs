import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1974

open Classical
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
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
    (C.wires x).length = x.length + C.size :=
  foldl_step_len C.gates x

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

private def rawVec (t a : Nat) : List Bool :=
  List.ofFn (fun j : Fin t => a.testBit j.val) ++ [false, true]

private def val (t : Nat) (C : Circuit) (w a : Nat) : Bool :=
  (C.wires (rawVec t a)).getD w false

private lemma rawVec_len (t a : Nat) : (rawVec t a).length = t + 2 := by
  simp [rawVec]

private lemma val_lt_t {t : Nat} {C : Circuit} {w : Nat} (hw : w < t) (a : Nat) :
    val t C w a = a.testBit w := by
  unfold val
  rw [wires_getD_input C (rawVec t a) (by rw [rawVec_len]; omega)]
  unfold rawVec
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp [hw])]
  simp

private lemma val_t (t : Nat) (C : Circuit) (a : Nat) : val t C t a = false := by
  unfold val
  rw [wires_getD_input C (rawVec t a) (by rw [rawVec_len]; omega)]
  unfold rawVec
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
  simp

private lemma val_t_succ (t : Nat) (C : Circuit) (a : Nat) : val t C (t + 1) a = true := by
  unfold val
  rw [wires_getD_input C (rawVec t a) (by rw [rawVec_len]; omega)]
  unfold rawVec
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
  simp

private lemma val_gate {t : Nat} {C : Circuit} (hRB : ReadsBack (t + 2) C)
    {j : Nat} (hj : j < C.size) (a : Nat) :
    val t C (t + 2 + j) a = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => val t C i a) := by
  unfold val
  have hlen : (rawVec t a).length = t + 2 := rawVec_len t a
  have hback : ∀ u ∈ (gateAt C j).inputs, u < (rawVec t a).length + j := by
    intro u hu; rw [hlen]; exact hRB j hj u hu
  have h := wires_getD_gate C (rawVec t a) hj hback
  rw [hlen] at h
  exact h

private structure Bld (t : Nat) where
  gates : List Gate
  hFan : FanInTwo ⟨gates, 0⟩
  hRB : ReadsBack (t + 2) ⟨gates, 0⟩

private def Bld.toCircuit {t : Nat} (B : Bld t) : Circuit := ⟨B.gates, 0⟩

private lemma Bld.legal {t : Nat} (B : Bld t) :
    FanInTwo B.toCircuit ∧ ReadsBack (t + 2) B.toCircuit := ⟨B.hFan, B.hRB⟩

private def Bld.empty (t : Nat) : Bld t :=
  ⟨[], fun _ h => by simp at h, fun _ h => by simp at h⟩

private def Bld.add {t : Nat} (B : Bld t) (g : Gate)
    (hg : (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (hback : ∀ i ∈ g.inputs, i < t + 2 + B.gates.length) : Bld t :=
  ⟨B.gates ++ [g],
    by
      intro g' hg'
      simp only [List.mem_append, List.mem_singleton] at hg'
      rcases hg' with h1 | rfl
      · exact B.hFan g' h1
      · refine ⟨?_, hg.2⟩
        rcases hg.1 with h | h | h <;> simp [h],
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

private def Extends {t : Nat} (B₁ B₂ : Bld t) : Prop :=
  ∃ ext : List Gate, B₂.gates = B₁.gates ++ ext

private lemma Extends.refl {t : Nat} (B : Bld t) : Extends B B := ⟨[], by simp⟩

private lemma Extends.trans {t : Nat} {A B C : Bld t} (h1 : Extends A B) (h2 : Extends B C) :
    Extends A C := by
  rcases h1 with ⟨e1, he1⟩
  rcases h2 with ⟨e2, he2⟩
  exact ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩

private lemma Extends.size_le {t : Nat} {A B : Bld t} (h : Extends A B) :
    A.gates.length ≤ B.gates.length := by
  rcases h with ⟨e, he⟩; simp [he]

private lemma Extends.val_eq {t : Nat} {A B : Bld t} (h : Extends A B)
    {w : Nat} (hw : w < t + 2 + A.gates.length) (a : Nat) :
    val t B.toCircuit w a = val t A.toCircuit w a := by
  rcases h with ⟨e, he⟩
  unfold val Bld.toCircuit
  have h1 : ({ gates := B.gates, output := 0 } : Circuit).wires (rawVec t a) =
      e.foldl stepWires (({ gates := A.gates, output := 0 } : Circuit).wires (rawVec t a)) := by
    simp [wires_eq_foldl, he, List.foldl_append]
  rw [h1]
  apply foldl_step_prefix
  rw [wires_len, rawVec_len]; exact hw

private lemma Bld.add_extends {t : Nat} (B : Bld t) (g : Gate) (hg) (hback) :
    Extends B (B.add g hg hback) := ⟨[g], rfl⟩

private lemma Bld.add_size {t : Nat} (B : Bld t) (g : Gate) (hg) (hback) :
    (B.add g hg hback).gates.length = B.gates.length + 1 := by
  simp [Bld.add]

private lemma Bld.add_val_new {t : Nat} (B : Bld t) (g : Gate) (hg) (hback) (a : Nat) :
    val t (B.add g hg hback).toCircuit (t + 2 + B.gates.length) a =
      g.op.eval (g.inputs.map fun i => val t B.toCircuit i a) := by
  set B' := B.add g hg hback
  have hj : B.gates.length < B'.toCircuit.size := by simp [B', Bld.toCircuit, Circuit.size, Bld.add]
  change val t { gates := B'.gates, output := 0 } (t + 2 + B.gates.length) a = _
  rw [val_gate B'.hRB hj a]
  have hget : gateAt { gates := B'.gates, output := 0 } B.gates.length = g := by
    unfold gateAt; dsimp only [B', Bld.add]
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  rw [hget]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact (B.add_extends g hg hback).val_eq (hback i hi) a

private lemma bld_add_not {t : Nat} (B : Bld t) {u : Nat} (hu : u < t + 2 + B.gates.length) :
    ∃ B' : Bld t, Extends B B' ∧ B'.gates.length = B.gates.length + 1 ∧
      ∀ a, val t B'.toCircuit (t + 2 + B.gates.length) a = !(val t B.toCircuit u a) := by
  let g : Gate := ⟨.not, [u]⟩
  have hg : (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    ⟨Or.inr (Or.inr rfl), by simp [g]⟩
  have hb : ∀ i ∈ g.inputs, i < t + 2 + B.gates.length := by
    intro i hi; simp [g] at hi; subst hi; exact hu
  refine ⟨B.add g hg hb, B.add_extends g hg hb, B.add_size g hg hb, fun a => ?_⟩
  rw [B.add_val_new g hg hb a]; simp [g, GateOp.eval]

private lemma bld_add_and {t : Nat} (B : Bld t) {u v : Nat}
    (hu : u < t + 2 + B.gates.length) (hv : v < t + 2 + B.gates.length) :
    ∃ B' : Bld t, Extends B B' ∧ B'.gates.length = B.gates.length + 1 ∧
      ∀ a, val t B'.toCircuit (t + 2 + B.gates.length) a =
        (val t B.toCircuit u a && val t B.toCircuit v a) := by
  let g : Gate := ⟨.and, [u, v]⟩
  have hg : (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := ⟨Or.inl rfl, by simp [g]⟩
  have hb : ∀ i ∈ g.inputs, i < t + 2 + B.gates.length := by
    intro i hi; simp [g] at hi; rcases hi with rfl | rfl <;> assumption
  refine ⟨B.add g hg hb, B.add_extends g hg hb, B.add_size g hg hb, fun a => ?_⟩
  rw [B.add_val_new g hg hb a]; simp [g, GateOp.eval]

private lemma bld_add_or {t : Nat} (B : Bld t) {u v : Nat}
    (hu : u < t + 2 + B.gates.length) (hv : v < t + 2 + B.gates.length) :
    ∃ B' : Bld t, Extends B B' ∧ B'.gates.length = B.gates.length + 1 ∧
      ∀ a, val t B'.toCircuit (t + 2 + B.gates.length) a =
        (val t B.toCircuit u a || val t B.toCircuit v a) := by
  let g : Gate := ⟨.or, [u, v]⟩
  have hg : (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    ⟨Or.inr (Or.inl rfl), by simp [g]⟩
  have hb : ∀ i ∈ g.inputs, i < t + 2 + B.gates.length := by
    intro i hi; simp [g] at hi; rcases hi with rfl | rfl <;> assumption
  refine ⟨B.add g hg hb, B.add_extends g hg hb, B.add_size g hg hb, fun a => ?_⟩
  rw [B.add_val_new g hg hb a]; simp [g, GateOp.eval]

private lemma bld_add_xor {t : Nat} (B : Bld t) {u v : Nat}
    (hu : u < t + 2 + B.gates.length) (hv : v < t + 2 + B.gates.length) :
    ∃ (B' : Bld t) (w : Nat), Extends B B' ∧ B'.gates.length ≤ B.gates.length + 4 ∧
      w < t + 2 + B'.gates.length ∧
      ∀ a, val t B'.toCircuit w a = Bool.xor (val t B.toCircuit u a) (val t B.toCircuit v a) := by
  rcases bld_add_or B hu hv with ⟨B1, he1, hs1, hv1⟩
  rcases bld_add_and B1 (u := u) (v := v) (by omega) (by omega) with ⟨B2, he2, hs2, hv2⟩
  rcases bld_add_not B2 (u := t + 2 + B1.gates.length) (by omega) with ⟨B3, he3, hs3, hv3⟩
  rcases bld_add_and B3 (u := t + 2 + B.gates.length) (v := t + 2 + B2.gates.length)
    (by omega) (by omega) with ⟨B4, he4, hs4, hv4⟩
  refine ⟨B4, t + 2 + B3.gates.length, he1.trans (he2.trans (he3.trans he4)), by omega, by omega, fun a => ?_⟩
  rw [hv4 a, (he2.trans he3).val_eq (by omega) a, hv1 a, hv3 a, hv2 a,
    he1.val_eq hu a, he1.val_eq hv a]
  cases val t B.toCircuit u a <;> cases val t B.toCircuit v a <;> rfl

private lemma bld_add_mux {t : Nat} (B : Bld t) {sel hi lo : Nat}
    (hsel : sel < t + 2 + B.gates.length) (hhi : hi < t + 2 + B.gates.length)
    (hlo : lo < t + 2 + B.gates.length) :
    ∃ (B' : Bld t) (w : Nat), Extends B B' ∧ B'.gates.length ≤ B.gates.length + 4 ∧
      w < t + 2 + B'.gates.length ∧
      ∀ a, val t B'.toCircuit w a =
        if val t B.toCircuit sel a then val t B.toCircuit hi a else val t B.toCircuit lo a := by
  rcases bld_add_not B hsel with ⟨B1, he1, hs1, hv1⟩
  rcases bld_add_and B1 (by omega : sel < t + 2 + B1.gates.length) (by omega : hi < t + 2 + B1.gates.length) with
    ⟨B2, he2, hs2, hv2⟩
  rcases bld_add_and B2 (u := t + 2 + B.gates.length) (v := lo) (by omega) (by omega) with
    ⟨B3, he3, hs3, hv3⟩
  rcases bld_add_or B3 (u := t + 2 + B1.gates.length) (v := t + 2 + B2.gates.length)
    (by omega) (by omega) with ⟨B4, he4, hs4, hv4⟩
  refine ⟨B4, t + 2 + B3.gates.length, he1.trans (he2.trans (he3.trans he4)), by omega, by omega, fun a => ?_⟩
  rw [hv4 a, he3.val_eq (by omega) a, hv2 a, hv3 a, he2.val_eq (by omega) a, hv1 a,
    he1.val_eq hsel a, he1.val_eq hhi a, (he1.trans he2).val_eq hlo a]
  cases val t B.toCircuit sel a <;> cases val t B.toCircuit hi a <;> cases val t B.toCircuit lo a <;> rfl

private lemma testBit_block_add (b r q : Nat) (hr : r < 2 ^ b) :
    (q * 2 ^ b + r) % 2 ^ b = r ∧
    (q * 2 ^ b + r) / 2 ^ b = q ∧
    (∀ j < b, (q * 2 ^ b + r).testBit j = r.testBit j) ∧
    (∀ j, (q * 2 ^ b + r).testBit (b + j) = q.testBit j) := by
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  have hmod : (q * 2 ^ b + r) % 2 ^ b = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have hdiv : (q * 2 ^ b + r) / 2 ^ b = q := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hr, Nat.zero_add]
  refine ⟨hmod, hdiv, ?_, ?_⟩
  · intro j hj
    have h1 := Nat.testBit_mod_two_pow (q * 2 ^ b + r) b j
    rw [hmod] at h1
    simp only [hj, decide_true, Bool.true_and] at h1
    exact h1.symm
  · intro j
    rw [Nat.add_comm b j, Nat.testBit_add, hdiv]

private lemma nat_eq_of_testBit_lt {m x y : Nat} (hx : x < 2 ^ m) (hy : y < 2 ^ m)
    (h : ∀ j < m, x.testBit j = y.testBit j) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hjm : j < m
  · exact h j hjm
  · have hge : m ≤ j := by omega
    have h1 : x < 2 ^ j := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hge)
    have h2 : y < 2 ^ j := lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) hge)
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

private lemma build_negs (t : Nat) :
    ∀ m ≤ t, ∃ (B : Bld t) (negW : Nat → Nat),
      B.gates.length ≤ m ∧
      ∀ j < m, negW j < t + 2 + B.gates.length ∧
        ∀ a, val t B.toCircuit (negW j) a = !(a.testBit j) := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨Bld.empty t, fun _ => t, le_rfl, fun _ h => by omega⟩
  | succ m ih =>
    intro hm
    rcases ih (by omega) with ⟨B, negW, hsz, hok⟩
    rcases bld_add_not B (u := m) (by omega) with ⟨B', hext, hsz', hval'⟩
    refine ⟨B', fun j => if j = m then t + 2 + B.gates.length else negW j, by omega, fun j hj => ?_⟩
    by_cases hjm : j = m
    · rw [hjm]
      refine ⟨by simp; omega, fun a => ?_⟩
      simp only [↓reduceIte]
      rw [hval' a, val_lt_t (by omega : m < t)]
    · have hjlt : j < m := by omega
      rcases hok j hjlt with ⟨hwlt, hwval⟩
      have hlen_le := hext.size_le
      refine ⟨by simp [hjm]; omega, fun a => ?_⟩
      simp only [hjm, ↓reduceIte]
      rw [hext.val_eq hwlt a, hwval a]

private lemma build_minterms {t : Nat} (B₀ : Bld t) (negW : Nat → Nat)
    (hneg : ∀ j < t, negW j < t + 2 + B₀.gates.length ∧ ∀ a, val t B₀.toCircuit (negW j) a = !(a.testBit j))
    (off : Nat) :
    ∀ m, off + m ≤ t →
      ∃ (B : Bld t) (mw : Nat → Nat),
        Extends B₀ B ∧
        B.gates.length ≤ B₀.gates.length + 2 * 2 ^ m ∧
        ∀ u < 2 ^ m, mw u < t + 2 + B.gates.length ∧
          ∀ a, val t B.toCircuit (mw u) a = decide (∀ j < m, a.testBit (off + j) = u.testBit j) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨B₀, fun _ => t + 1, Extends.refl B₀, by simp, fun u _ => ⟨by dsimp; omega, fun a => ?_⟩⟩
    rw [val_t_succ]; simp
  | succ m ih =>
    intro hm
    rcases ih (by omega) with ⟨B₁, mw₁, hext₁, hsz₁, hok₁⟩
    have hstep : ∀ cnt ≤ 2 ^ m,
        ∃ (B : Bld t) (mw : Nat → Nat),
          Extends B₁ B ∧
          B.gates.length ≤ B₁.gates.length + 2 * cnt ∧
          ∀ u < cnt,
            (mw u < t + 2 + B.gates.length ∧
              ∀ a, val t B.toCircuit (mw u) a = decide (∀ j < m + 1, a.testBit (off + j) = u.testBit j)) ∧
            (mw (u + 2 ^ m) < t + 2 + B.gates.length ∧
              ∀ a, val t B.toCircuit (mw (u + 2 ^ m)) a =
                decide (∀ j < m + 1, a.testBit (off + j) = (u + 2 ^ m).testBit j)) := by
      intro cnt
      induction cnt with
      | zero =>
        intro _
        exact ⟨B₁, fun _ => t, Extends.refl B₁, by omega, fun _ h => by omega⟩
      | succ c ihc =>
        intro hc
        rcases ihc (by omega) with ⟨Bc, mwc, hextc, hszc, hokc⟩
        have hc_lt : c < 2 ^ m := by omega
        rcases hok₁ c hc_lt with ⟨hcw, hcval⟩
        have hlen1c := hextc.size_le
        have hlen01 := hext₁.size_le
        rcases hneg (off + m) (by omega) with ⟨hnw, hnval⟩
        rcases bld_add_and Bc (u := mw₁ c) (v := negW (off + m)) (by omega) (by omega) with
          ⟨Bc1, hext1, hsz1, hval1⟩
        have hlen_c1 := hext1.size_le
        rcases bld_add_and Bc1 (u := mw₁ c) (v := off + m) (by omega) (by omega) with
          ⟨Bc2, hext2, hsz2, hval2⟩
        have hlen_12 := hext2.size_le
        let w0 := t + 2 + Bc.gates.length
        let w1 := t + 2 + Bc1.gates.length
        let mw' : Nat → Nat := fun x => if x = c then w0 else if x = c + 2 ^ m then w1 else mwc x
        refine ⟨Bc2, mw', hextc.trans (hext1.trans hext2), by omega, fun u hu => ?_⟩
        by_cases huc : u = c
        · rw [huc]
          have hne_c : c ≠ c + 2 ^ m := by have := Nat.two_pow_pos m; omega
          have h0bit : c.testBit m = false := Nat.testBit_lt_two_pow hc_lt
          have h1bit : (c + 2 ^ m).testBit m = true := by
            have := (testBit_block_add m c 1 hc_lt).2.2.2 0
            simpa [Nat.add_comm] using this
          have hlow1 : ∀ j < m, (c + 2 ^ m).testBit j = c.testBit j := by
            intro j hj
            have := (testBit_block_add m c 1 hc_lt).2.2.1 j hj
            simpa [Nat.add_comm] using this
          constructor
          · refine ⟨by simp [mw', w0]; omega, fun a => ?_⟩
            simp only [mw', ↓reduceIte, w0]
            rw [hext2.val_eq (by omega) a, hval1 a,
              hextc.val_eq hcw a, hcval a,
              (hext₁.trans hextc).val_eq hnw a, hnval a]
            rw [Bool.eq_iff_iff]
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
            constructor
            · rintro ⟨h1, h2⟩ j hj
              by_cases hjm : j < m
              · exact h1 j hjm
              · have hjeq : j = m := by omega
                rw [hjeq, h2, h0bit]
            · intro h
              refine ⟨fun j hj => h j (by omega), ?_⟩
              have := h m (by omega); rw [h0bit] at this; exact this
          · refine ⟨by simp [mw', w1]; omega, fun a => ?_⟩
            simp only [mw', Ne.symm hne_c, ↓reduceIte, w1]
            rw [hval2 a, (hextc.trans hext1).val_eq hcw a, hcval a, val_lt_t (by omega : off + m < t)]
            rw [Bool.eq_iff_iff]
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            constructor
            · rintro ⟨h1, h2⟩ j hj
              by_cases hjm : j < m
              · rw [hlow1 j hjm]; exact h1 j hjm
              · have hjeq : j = m := by omega
                rw [hjeq, h2, h1bit]
            · intro h
              refine ⟨fun j hj => by rw [← hlow1 j hj]; exact h j (by omega), ?_⟩
              have := h m (by omega); rw [h1bit] at this; exact this
        · have hult : u < c := by omega
          rcases hokc u hult with ⟨⟨h1lt, h1v⟩, ⟨h2lt, h2v⟩⟩
          have hne1 : u ≠ c + 2 ^ m := by omega
          have hne2 : u + 2 ^ m ≠ c := by omega
          have hne3 : u + 2 ^ m ≠ c + 2 ^ m := by omega
          constructor
          · refine ⟨by simp only [mw', huc, hne1, ↓reduceIte]; omega, fun a => ?_⟩
            simp only [mw', huc, hne1, ↓reduceIte]
            rw [(hext1.trans hext2).val_eq h1lt a, h1v a]
          · refine ⟨by simp only [mw', hne2, hne3, ↓reduceIte]; omega, fun a => ?_⟩
            simp only [mw', hne2, hne3, ↓reduceIte]
            rw [(hext1.trans hext2).val_eq h2lt a, h2v a]
    rcases hstep (2 ^ m) le_rfl with ⟨B₂, mw₂, hext₂, hsz₂, hok₂⟩
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    refine ⟨B₂, mw₂, hext₁.trans hext₂, by omega, fun u hu => ?_⟩
    by_cases hlt : u < 2 ^ m
    · exact (hok₂ u hlt).1
    · have hu' : u - 2 ^ m < 2 ^ m := by omega
      have heq : u - 2 ^ m + 2 ^ m = u := by omega
      have h := (hok₂ (u - 2 ^ m) hu').2
      rwa [heq] at h

private lemma build_block_subsets {t R : Nat} (B₀ : Bld t) (rowW : Nat → Nat) (rowPred : Nat → Nat → Prop)
    (hrow : ∀ r < R, rowW r < t + 2 + B₀.gates.length ∧
      ∀ a, val t B₀.toCircuit (rowW r) a = decide (rowPred r a))
    (start : Nat) :
    ∀ k, ∃ (B : Bld t) (sw : Nat → Nat),
      Extends B₀ B ∧
      B.gates.length ≤ B₀.gates.length + 2 ^ k ∧
      ∀ mask < 2 ^ k, sw mask < t + 2 + B.gates.length ∧
        ∀ a, val t B.toCircuit (sw mask) a =
          decide (∃ j < k, mask.testBit j = true ∧ start + j < R ∧ rowPred (start + j) a) := by
  intro k
  induction k with
  | zero =>
    refine ⟨B₀, fun _ => t, Extends.refl B₀, by simp, fun mask _ => ⟨by dsimp; omega, fun a => ?_⟩⟩
    rw [val_t]; simp
  | succ k ih =>
    rcases ih with ⟨B₁, sw₁, hext₁, hsz₁, hok₁⟩
    by_cases hvalid : start + k < R
    · have hstep : ∀ cnt ≤ 2 ^ k,
          ∃ (B : Bld t) (sw : Nat → Nat),
            Extends B₁ B ∧
            B.gates.length ≤ B₁.gates.length + cnt ∧
            ∀ mask < cnt,
              sw (mask + 2 ^ k) < t + 2 + B.gates.length ∧
              ∀ a, val t B.toCircuit (sw (mask + 2 ^ k)) a =
                decide (∃ j < k + 1, (mask + 2 ^ k).testBit j = true ∧ start + j < R ∧
                  rowPred (start + j) a) := by
        intro cnt
        induction cnt with
        | zero =>
          intro _
          exact ⟨B₁, fun _ => t, Extends.refl B₁, by omega, fun _ h => by omega⟩
        | succ c ihc =>
          intro hc
          rcases ihc (by omega) with ⟨Bc, swc, hextc, hszc, hokc⟩
          have hc_lt : c < 2 ^ k := by omega
          rcases hok₁ c hc_lt with ⟨hsw_lt, hsw_val⟩
          rcases hrow (start + k) hvalid with ⟨hrow_lt, hrow_val⟩
          have hlen1c := hextc.size_le
          have hlen01 := hext₁.size_le
          rcases bld_add_or Bc (u := sw₁ c) (v := rowW (start + k)) (by omega) (by omega) with
            ⟨Bc', hext', hsz', hval'⟩
          let wnew := t + 2 + Bc.gates.length
          refine ⟨Bc', fun x => if x = c + 2 ^ k then wnew else swc x,
            hextc.trans hext', by omega, fun mask hmask => ?_⟩
          by_cases hmc : mask = c
          · rw [hmc]
            have hbitk : (c + 2 ^ k).testBit k = true := by
              have := (testBit_block_add k c 1 hc_lt).2.2.2 0
              simpa [Nat.add_comm] using this
            have hlow : ∀ j < k, (c + 2 ^ k).testBit j = c.testBit j := by
              intro j hj
              have := (testBit_block_add k c 1 hc_lt).2.2.1 j hj
              simpa [Nat.add_comm] using this
            refine ⟨by simp [wnew]; omega, fun a => ?_⟩
            simp only [↓reduceIte, wnew]
            rw [hval' a, hextc.val_eq hsw_lt a, hsw_val a,
              (hext₁.trans hextc).val_eq hrow_lt a, hrow_val a]
            rw [Bool.eq_iff_iff]
            simp only [Bool.or_eq_true, decide_eq_true_eq]
            constructor
            · rintro (⟨j, hjk, hmj, hsj, hpj⟩ | hpk)
              · exact ⟨j, by omega, by rw [hlow j hjk]; exact hmj, hsj, hpj⟩
              · exact ⟨k, by omega, hbitk, hvalid, hpk⟩
            · rintro ⟨j, hjk, hmj, hsj, hpj⟩
              by_cases hlt : j < k
              · exact Or.inl ⟨j, hlt, by rw [← hlow j hlt]; exact hmj, hsj, hpj⟩
              · have hjeq : j = k := by omega
                rw [hjeq] at hpj; exact Or.inr hpj
          · have hmlt : mask < c := by omega
            rcases hokc mask hmlt with ⟨hlt1, hv1⟩
            have hne : mask + 2 ^ k ≠ c + 2 ^ k := by omega
            have hlen_c' := hext'.size_le
            refine ⟨by simp only [hne, ↓reduceIte]; omega, fun a => ?_⟩
            simp only [hne, ↓reduceIte]
            rw [hext'.val_eq hlt1 a, hv1 a]
      rcases hstep (2 ^ k) le_rfl with ⟨B₂, sw₂, hext₂, hsz₂, hok₂⟩
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      have hlen12 := hext₂.size_le
      refine ⟨B₂, fun mask => if mask < 2 ^ k then sw₁ mask else sw₂ mask,
        hext₁.trans hext₂, by omega, fun mask hmask => ?_⟩
      by_cases hlt : mask < 2 ^ k
      · rcases hok₁ mask hlt with ⟨h1lt, h1v⟩
        have hbitk : mask.testBit k = false := Nat.testBit_lt_two_pow hlt
        refine ⟨by simp [hlt]; omega, fun a => ?_⟩
        simp only [hlt, ↓reduceIte]
        rw [hext₂.val_eq h1lt a, h1v a]
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨j, hjk, h1, h2, h3⟩; exact ⟨j, by omega, h1, h2, h3⟩
        · rintro ⟨j, hjk, h1, h2, h3⟩
          by_cases hltj : j < k
          · exact ⟨j, hltj, h1, h2, h3⟩
          · have hjeq : j = k := by omega
            rw [hjeq, hbitk] at h1; cases h1
      · have hm' : mask - 2 ^ k < 2 ^ k := by omega
        have heq : mask - 2 ^ k + 2 ^ k = mask := by omega
        rcases hok₂ (mask - 2 ^ k) hm' with ⟨h2lt, h2v⟩
        rw [heq] at h2lt h2v
        refine ⟨by simp [hlt]; exact h2lt, fun a => ?_⟩
        simp only [hlt, ↓reduceIte]
        exact h2v a
    · have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      refine ⟨B₁, fun mask => sw₁ (mask % 2 ^ k), hext₁,
        le_trans hsz₁ (Nat.add_le_add_left (by rw [hpow]; exact Nat.le_add_right _ _) _),
        fun mask _ => ?_⟩
      have hm' : mask % 2 ^ k < 2 ^ k := Nat.mod_lt mask (Nat.two_pow_pos k)
      rcases hok₁ (mask % 2 ^ k) hm' with ⟨h1lt, h1v⟩
      refine ⟨h1lt, fun a => ?_⟩
      rw [h1v a, Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨j, hjk, h1, h2, h3⟩
        have htb := Nat.testBit_mod_two_pow mask k j
        simp only [hjk, decide_true, Bool.true_and] at htb
        exact ⟨j, by omega, htb ▸ h1, h2, h3⟩
      · rintro ⟨j, hjk, h1, h2, h3⟩
        by_cases hltj : j < k
        · have htb := Nat.testBit_mod_two_pow mask k j
          simp only [hltj, decide_true, Bool.true_and] at htb
          exact ⟨j, hltj, htb.symm ▸ h1, h2, h3⟩
        · have hjeq : j = k := by omega
          rw [hjeq] at h2; exact absurd h2 hvalid

private lemma build_all_blocks {t R s : Nat} (B₀ : Bld t) (rowW : Nat → Nat) (rowPred : Nat → Nat → Prop)
    (hrow : ∀ r < R, rowW r < t + 2 + B₀.gates.length ∧
      ∀ a, val t B₀.toCircuit (rowW r) a = decide (rowPred r a)) :
    ∀ nblk, ∃ (B : Bld t) (sw : Nat → Nat → Nat),
      Extends B₀ B ∧
      B.gates.length ≤ B₀.gates.length + nblk * 2 ^ s ∧
      ∀ blk < nblk, ∀ mask < 2 ^ s,
        sw blk mask < t + 2 + B.gates.length ∧
        ∀ a, val t B.toCircuit (sw blk mask) a =
          decide (∃ j < s, mask.testBit j = true ∧ blk * s + j < R ∧ rowPred (blk * s + j) a) := by
  intro nblk
  induction nblk with
  | zero =>
    exact ⟨B₀, fun _ _ => t, Extends.refl B₀, by simp, fun _ h => by omega⟩
  | succ nb ih =>
    rcases ih with ⟨B₁, sw₁, hext₁, hsz₁, hok₁⟩
    have hlen01 := hext₁.size_le
    have hrow₁ : ∀ r < R, rowW r < t + 2 + B₁.gates.length ∧
        ∀ a, val t B₁.toCircuit (rowW r) a = decide (rowPred r a) := by
      intro r hr
      rcases hrow r hr with ⟨hlt, hv⟩
      exact ⟨by omega, fun a => by rw [hext₁.val_eq hlt a, hv a]⟩
    rcases build_block_subsets B₁ rowW rowPred hrow₁ (nb * s) s with
      ⟨B₂, sw₂, hext₂, hsz₂, hok₂⟩
    have hlen12 := hext₂.size_le
    refine ⟨B₂, fun blk => if blk = nb then sw₂ else sw₁ blk,
      hext₁.trans hext₂, by rw [Nat.succ_mul]; omega, fun blk hblk mask hmask => ?_⟩
    by_cases hbn : blk = nb
    · rw [hbn]
      simp only [↓reduceIte]
      exact hok₂ mask hmask
    · have hblt : blk < nb := by omega
      rcases hok₁ blk hblt mask hmask with ⟨hlt1, hv1⟩
      refine ⟨by simp [hbn]; omega, fun a => ?_⟩
      simp only [hbn, ↓reduceIte]
      rw [hext₂.val_eq hlt1 a, hv1 a]

private lemma build_or_fold {t : Nat} (B₀ : Bld t) (ws : Nat → Nat) :
    ∀ n, (∀ i < n, ws i < t + 2 + B₀.gates.length) →
      ∃ (B : Bld t) (outW : Nat),
        Extends B₀ B ∧
        B.gates.length ≤ B₀.gates.length + n ∧
        outW < t + 2 + B.gates.length ∧
        ∀ a, val t B.toCircuit outW a = decide (∃ i < n, val t B₀.toCircuit (ws i) a = true) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨B₀, t, Extends.refl B₀, by simp, by omega, fun a => ?_⟩
    rw [val_t]; simp
  | succ n ih =>
    intro hws
    rcases ih (fun i hi => hws i (by omega)) with ⟨B₁, w₁, hext₁, hsz₁, hw₁_lt, hw₁_val⟩
    have hlen := hext₁.size_le
    have hwn := hws n (by omega)
    rcases bld_add_or B₁ (u := w₁) (v := ws n) hw₁_lt (by omega) with ⟨B₂, hext₂, hsz₂, hval₂⟩
    refine ⟨B₂, t + 2 + B₁.gates.length, hext₁.trans hext₂, by omega, by omega, fun a => ?_⟩
    rw [hval₂ a, hw₁_val a, hext₁.val_eq hwn a, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨i, hi, hv⟩ | hn)
      · exact ⟨i, by omega, hv⟩
      · exact ⟨n, by omega, hn⟩
    · rintro ⟨i, hi, hv⟩
      by_cases hlt : i < n
      · exact Or.inl ⟨i, hlt, hv⟩
      · have heq : i = n := by omega
        rw [heq] at hv; exact Or.inr hv

private def maskOfPred : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | s + 1, P => maskOfPred s P + (if P s then 2 ^ s else 0)

private lemma maskOfPred_props (s : Nat) (P : Nat → Bool) :
    maskOfPred s P < 2 ^ s ∧ ∀ j < s, (maskOfPred s P).testBit j = P j := by
  induction s with
  | zero => simp [maskOfPred]
  | succ s ih =>
    rcases ih with ⟨hlt, hbits⟩
    have hpow : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [Nat.pow_succ]; omega
    cases hPs : P s with
    | false =>
      have heq : maskOfPred (s + 1) P = maskOfPred s P := by simp [maskOfPred, hPs]
      rw [heq]
      refine ⟨by omega, fun j hj => ?_⟩
      by_cases hjs : j < s
      · exact hbits j hjs
      · have hjeq : j = s := by omega
        rw [hjeq, hPs, Nat.testBit_lt_two_pow hlt]
    | true =>
      have heq : maskOfPred (s + 1) P = 1 * 2 ^ s + maskOfPred s P := by
        simp [maskOfPred, hPs, Nat.add_comm]
      rw [heq]
      refine ⟨by omega, fun j hj => ?_⟩
      by_cases hjs : j < s
      · rw [(testBit_block_add s (maskOfPred s P) 1 hlt).2.2.1 j hjs, hbits j hjs]
      · have hjeq : j = s := by omega
        rw [hjeq, hPs]
        have := (testBit_block_add s (maskOfPred s P) 1 hlt).2.2.2 0
        simpa using this

private lemma lupanov_window {t off m N p q s : Nat} (B₀ : Bld t) (negW : Nat → Nat)
    (hneg : ∀ j < t, negW j < t + 2 + B₀.gates.length ∧ ∀ a, val t B₀.toCircuit (negW j) a = !(a.testBit j))
    (hm_le : off + m ≤ t) (hpq : p + q = m) (hN : N ≤ 2 ^ m) (hs_pos : 0 < s)
    (f : Nat → Bool) (hf_zero : ∀ x, N ≤ x → f x = false) :
    let R := (N + 2 ^ q - 1) / 2 ^ q
    let nstrip := (R + s - 1) / s
    ∃ (B : Bld t) (outW : Nat),
      Extends B₀ B ∧
      B.gates.length ≤ B₀.gates.length + 2 * 2 ^ p + 2 * 2 ^ q + nstrip * 2 ^ s + 2 ^ q * (nstrip + 2) ∧
      outW < t + 2 + B.gates.length ∧
      ∀ a, val t B.toCircuit outW a = f ((a / 2 ^ off) % 2 ^ m) := by
  intro R nstrip
  have h2q_pos : 0 < 2 ^ q := Nat.two_pow_pos q
  have hR_le_2p : R ≤ 2 ^ p := by
    dsimp only [R]
    have h1 : 2 ^ q * 2 ^ p = 2 ^ m := by rw [← Nat.pow_add, Nat.add_comm, hpq]
    have hlt : N + 2 ^ q - 1 < (2 ^ p + 1) * 2 ^ q := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ p) (2 ^ q)]; omega
    have hdiv : (N + 2 ^ q - 1) / 2 ^ q < 2 ^ p + 1 :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
    omega
  have hcover_R : N ≤ R * 2 ^ q := by
    dsimp only [R]
    have h1 : N + 2 ^ q - 1 < ((N + 2 ^ q - 1) / 2 ^ q + 1) * 2 ^ q := by
      have := Nat.lt_div_mul_add (a := N + 2 ^ q - 1) h2q_pos
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hcover_strip : R ≤ nstrip * s := by
    dsimp only [nstrip]
    have h1 : R + s - 1 < ((R + s - 1) / s + 1) * s := by
      have := Nat.lt_div_mul_add (a := R + s - 1) hs_pos
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  rcases build_minterms B₀ negW hneg (off + q) p (by omega) with ⟨B₁, rowW, hext₁, hsz₁, hrow₁⟩
  have hneg₁ : ∀ j < t, negW j < t + 2 + B₁.gates.length ∧ ∀ a, val t B₁.toCircuit (negW j) a = !(a.testBit j) := by
    intro j hj; rcases hneg j hj with ⟨hl, hv⟩; have := hext₁.size_le
    exact ⟨by omega, fun a => by rw [hext₁.val_eq hl a, hv a]⟩
  rcases build_minterms B₁ negW hneg₁ off q (by omega) with ⟨B₂, colW, hext₂, hsz₂, hcol₂⟩
  let rowPred (r a : Nat) : Prop := ∀ j < p, a.testBit (off + q + j) = r.testBit j
  have hrow₂ : ∀ r < R, rowW r < t + 2 + B₂.gates.length ∧
      ∀ a, val t B₂.toCircuit (rowW r) a = @decide (rowPred r a) (Classical.propDecidable _) := by
    intro r hr; rcases hrow₁ r (lt_of_lt_of_le hr hR_le_2p) with ⟨hl, hv⟩; have := hext₂.size_le
    refine ⟨by omega, fun a => ?_⟩
    rw [hext₂.val_eq hl a, hv a, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, rowPred]
  rcases build_all_blocks (s := s) B₂ rowW rowPred hrow₂ nstrip with ⟨B₃, sw, hext₃, hsz₃, hsw₃⟩
  have hcol₃ : ∀ c < 2 ^ q, colW c < t + 2 + B₃.gates.length ∧
      ∀ a, val t B₃.toCircuit (colW c) a = decide (∀ j < q, a.testBit (off + j) = c.testBit j) := by
    intro c hc; rcases hcol₂ c hc with ⟨hl, hv⟩; have := hext₃.size_le
    exact ⟨by omega, fun a => by rw [hext₃.val_eq hl a, hv a]⟩
  let colPred (c blk j : Nat) : Bool :=
    if blk * s + j < R then f ((blk * s + j) * 2 ^ q + c) else false
  let colMask (c blk : Nat) : Nat := maskOfPred s (colPred c blk)
  have hcols : ∀ nc ≤ 2 ^ q,
      ∃ (B : Bld t) (cwOut : Nat → Nat),
        Extends B₃ B ∧
        B.gates.length ≤ B₃.gates.length + nc * (nstrip + 1) ∧
        ∀ c < nc, cwOut c < t + 2 + B.gates.length ∧
          ∀ a, val t B.toCircuit (cwOut c) a =
            decide (((a / 2 ^ off) % 2 ^ m) % 2 ^ q = c ∧ f ((a / 2 ^ off) % 2 ^ m) = true) := by
    intro nc
    induction nc with
    | zero =>
      intro _
      exact ⟨B₃, fun _ => t, Extends.refl B₃, by omega, fun _ h => by omega⟩
    | succ c ih =>
      intro hc
      rcases ih (by omega) with ⟨Bc, cwOut, hextc, hszc, hokc⟩
      have hlen3c := hextc.size_le
      have hsw_lt : ∀ blk < nstrip, sw blk (colMask c blk) < t + 2 + Bc.gates.length := by
        intro blk hblk
        have hm : colMask c blk < 2 ^ s := (maskOfPred_props s (colPred c blk)).1
        have h1 := (hsw₃ blk hblk (colMask c blk) hm).1
        omega
      rcases build_or_fold Bc (fun blk => sw blk (colMask c blk)) nstrip hsw_lt with
        ⟨Bc1, colOr, hextc1, hszc1, hcor_lt, hcor_val⟩
      have hlen_c1 := hextc1.size_le
      rcases hcol₃ c (by omega) with ⟨hcol_lt, hcol_val⟩
      rcases bld_add_and Bc1 (u := colW c) (v := colOr) (by omega) hcor_lt with
        ⟨Bc2, hext12, hszc2, hand_val⟩
      let wnew := t + 2 + Bc1.gates.length
      refine ⟨Bc2, fun c' => if c' = c then wnew else cwOut c',
        hextc.trans (hextc1.trans hext12), by rw [Nat.succ_mul]; omega, fun c' hc' => ?_⟩
      by_cases hcc : c' = c
      · rw [hcc]
        refine ⟨by simp [wnew]; omega, fun a => ?_⟩
        simp only [↓reduceIte, wnew]
        rw [hand_val a, (hextc.trans hextc1).val_eq hcol_lt a, hcol_val a, hcor_val a, Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        set x := (a / 2 ^ off) % 2 ^ m
        set r0 := x / 2 ^ q
        set c0 := x % 2 ^ q
        have hx_lt : x < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
        have hc0_lt : c0 < 2 ^ q := Nat.mod_lt x h2q_pos
        have hr0_lt : r0 < 2 ^ p := by
          have hx' : x < 2 ^ p * 2 ^ q := by rw [← Nat.pow_add, hpq]; exact hx_lt
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx')
        have hx_decomp : r0 * 2 ^ q + c0 = x := by
          have := Nat.div_add_mod x (2 ^ q); rw [Nat.mul_comm] at this; exact this
        have hx_bit : ∀ i < m, x.testBit i = a.testBit (off + i) := by
          intro i hi
          have h1 := Nat.testBit_mod_two_pow (a / 2 ^ off) m i
          simp only [hi, decide_true, Bool.true_and] at h1
          rw [show x = (a / 2 ^ off) % 2 ^ m from rfl, h1]
          rw [Nat.add_comm off i, Nat.testBit_add]
        have hcol_iff : (∀ j < q, a.testBit (off + j) = c.testBit j) ↔ c0 = c := by
          constructor
          · intro hall
            apply nat_eq_of_testBit_lt hc0_lt (by omega : c < 2 ^ q)
            intro j hj
            have h1 := (testBit_block_add q c0 r0 hc0_lt).2.2.1 j hj
            rw [hx_decomp, hx_bit j (by omega)] at h1
            rw [← h1, hall j hj]
          · rintro rfl j hj
            have h1 := (testBit_block_add q c0 r0 hc0_lt).2.2.1 j hj
            rw [hx_decomp, hx_bit j (by omega)] at h1
            exact h1
        have hrow_iff : ∀ r < 2 ^ p, rowPred r a ↔ r0 = r := by
          intro r hr
          constructor
          · intro hall
            apply nat_eq_of_testBit_lt hr0_lt hr
            intro j hj
            have h1 := (testBit_block_add q c0 r0 hc0_lt).2.2.2 j
            rw [hx_decomp, hx_bit (q + j) (by omega), ← Nat.add_assoc] at h1
            rw [← h1, hall j hj]
          · rintro rfl j hj
            have h1 := (testBit_block_add q c0 r0 hc0_lt).2.2.2 j
            rw [hx_decomp, hx_bit (q + j) (by omega), ← Nat.add_assoc] at h1
            exact h1
        constructor
        · rintro ⟨hcol_ok, blk, hblk, hsw_ok⟩
          have hceq : c0 = c := hcol_iff.mp hcol_ok
          refine ⟨hceq, ?_⟩
          have hm_lt : colMask c blk < 2 ^ s := (maskOfPred_props s (colPred c blk)).1
          rw [hextc.val_eq (hsw₃ blk hblk (colMask c blk) hm_lt).1 a] at hsw_ok
          simp only [(hsw₃ blk hblk (colMask c blk) hm_lt).2 a, decide_eq_true_eq] at hsw_ok
          rcases hsw_ok with ⟨j, hjs, hmask_bit, hvalid, hrow_ok⟩
          have hreq : r0 = blk * s + j :=
            (hrow_iff (blk * s + j) (lt_of_lt_of_le hvalid hR_le_2p)).mp hrow_ok
          have hmb := (maskOfPred_props s (colPred c blk)).2 j hjs
          dsimp only [colMask] at hmask_bit
          rw [hmb] at hmask_bit
          dsimp only [colPred] at hmask_bit
          simp only [hvalid, ↓reduceIte] at hmask_bit
          rw [← hreq, ← hceq, hx_decomp] at hmask_bit
          exact hmask_bit
        · rintro ⟨hceq, hfx⟩
          refine ⟨hcol_iff.mpr hceq, ?_⟩
          have hx_lt_N : x < N := by
            by_contra hge
            have hfalse := hf_zero x (by omega)
            rw [hfx] at hfalse; cases hfalse
          have hr0_lt_R : r0 < R := by
            by_contra hge
            have hle : R ≤ r0 := by omega
            have hmul : R * 2 ^ q ≤ r0 * 2 ^ q := Nat.mul_le_mul_right _ hle
            omega
          set blk := r0 / s
          set j := r0 % s
          have hj_lt : j < s := Nat.mod_lt r0 hs_pos
          have hblk_lt : blk < nstrip := by
            have h1 : blk * s ≤ r0 := by rw [Nat.mul_comm]; exact Nat.mul_div_le r0 s
            by_contra hge
            have hle : nstrip ≤ blk := by omega
            have h2 : nstrip * s ≤ blk * s := Nat.mul_le_mul_right s hle
            omega
          have hbj : blk * s + j = r0 := by
            have := Nat.div_add_mod r0 s; rw [Nat.mul_comm] at this; exact this
          refine ⟨blk, hblk_lt, ?_⟩
          have hm_lt : colMask c blk < 2 ^ s := (maskOfPred_props s (colPred c blk)).1
          rw [hextc.val_eq (hsw₃ blk hblk_lt (colMask c blk) hm_lt).1 a]
          simp only [(hsw₃ blk hblk_lt (colMask c blk) hm_lt).2 a, decide_eq_true_eq]
          refine ⟨j, hj_lt, ?_, by omega,
            (hrow_iff (blk * s + j) (lt_of_lt_of_le (by omega) hR_le_2p)).mpr hbj.symm⟩
          have hmb := (maskOfPred_props s (colPred c blk)).2 j hj_lt
          dsimp only [colMask]
          rw [hmb]
          dsimp only [colPred]
          simp only [hbj, ← hceq, hx_decomp, hr0_lt_R, ↓reduceIte]
          exact hfx
      · have hclt : c' < c := by omega
        rcases hokc c' hclt with ⟨hlt1, hv1⟩
        have hlen_c12 := (hextc1.trans hext12).size_le
        refine ⟨by simp [hcc]; omega, fun a => ?_⟩
        simp only [hcc, ↓reduceIte]
        rw [(hextc1.trans hext12).val_eq hlt1 a, hv1 a]
  rcases hcols (2 ^ q) le_rfl with ⟨B₄, cwOut, hext₃₄, hsz₄, hok₄⟩
  rcases build_or_fold B₄ cwOut (2 ^ q) (fun c hc => (hok₄ c hc).1) with
    ⟨B₅, outW, hext₄₅, hsz₅, hout_lt, hout_val⟩
  have hsz_tot : B₅.gates.length ≤ B₀.gates.length + 2 * 2 ^ p + 2 * 2 ^ q + nstrip * 2 ^ s + 2 ^ q * (nstrip + 2) := by
    have hmul : 2 ^ q * (nstrip + 2) = 2 ^ q * (nstrip + 1) + 2 ^ q := by ring
    omega
  refine ⟨B₅, outW, hext₁.trans (hext₂.trans (hext₃.trans (hext₃₄.trans hext₄₅))), hsz_tot, hout_lt, fun a => ?_⟩
  rw [hout_val a, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨c, hc, hcv⟩
    rw [(hok₄ c hc).2 a, decide_eq_true_eq] at hcv
    exact hcv.2
  · intro hfx
    set c := ((a / 2 ^ off) % 2 ^ m) % 2 ^ q
    have hc_lt : c < 2 ^ q := Nat.mod_lt _ h2q_pos
    refine ⟨c, hc_lt, ?_⟩
    rw [(hok₄ c hc_lt).2 a, decide_eq_true_eq]
    exact ⟨rfl, hfx⟩

private lemma bld_add_eq_const {t : Nat} (B₀ : Bld t) (negW : Nat → Nat)
    (hneg : ∀ j < t, negW j < t + 2 + B₀.gates.length ∧ ∀ a, val t B₀.toCircuit (negW j) a = !(a.testBit j))
    (c : Nat) :
    ∀ m ≤ t, ∃ (B : Bld t) (w : Nat),
      Extends B₀ B ∧ B.gates.length ≤ B₀.gates.length + m ∧ w < t + 2 + B.gates.length ∧
      ∀ a, val t B.toCircuit w a = decide (∀ j < m, a.testBit j = c.testBit j) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨B₀, t + 1, Extends.refl B₀, by simp, by omega, fun a => by rw [val_t_succ]; simp⟩
  | succ m ih =>
    intro hm
    rcases ih (by omega) with ⟨B₁, w₁, he₁, hs₁, hw₁, hv₁⟩
    have hlen := he₁.size_le
    let litW : Nat := if c.testBit m then m else negW m
    have hlit_lt : litW < t + 2 + B₁.gates.length := by
      dsimp only [litW]; split_ifs
      · omega
      · have := (hneg m (by omega)).1; omega
    rcases bld_add_and B₁ hw₁ hlit_lt with ⟨B₂, he₂, hs₂, hv₂⟩
    refine ⟨B₂, t + 2 + B₁.gates.length, he₁.trans he₂, by omega, by omega, fun a => ?_⟩
    rw [hv₂ a, hv₁ a]
    have hlit_v : val t B₁.toCircuit litW a = decide (a.testBit m = c.testBit m) := by
      dsimp only [litW]
      cases hcm : c.testBit m with
      | true =>
        simp only [↓reduceIte]; rw [val_lt_t (by omega : m < t)]; cases a.testBit m <;> rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [he₁.val_eq (hneg m (by omega)).1 a, (hneg m (by omega)).2 a]
        cases a.testBit m <;> rfl
    rw [hlit_v, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      by_cases hjm : j < m
      · exact h1 j hjm
      · have hjm' : j = m := by omega
        rw [hjm']
        exact h2
    · intro h
      exact ⟨fun j hj => h j (by omega), h m (by omega)⟩

private lemma sq_le_two_pow : ∀ u : Nat, 4 ≤ u → u * u ≤ 2 ^ u := by
  intro u
  induction u with
  | zero => intro h; omega
  | succ u ih =>
    intro hu
    by_cases h4 : u < 4
    · have : u + 1 = 4 := by omega
      rw [this]; decide
    · have hih := ih (by omega)
      have hpow : 2 ^ (u + 1) = 2 * 2 ^ u := by rw [Nat.pow_succ]; ring
      have hlin : 2 * u + 1 ≤ u * u := by nlinarith
      nlinarith

private def Bld.ofLegal {t : Nat} (C : Circuit) (hL : FanInTwo C ∧ ReadsBack (t + 2) C) : Bld t :=
  ⟨C.gates, hL.1, hL.2⟩

private lemma build_negs_from {t : Nat} (B₀ : Bld t) :
    ∀ m ≤ t, ∃ (B : Bld t) (negW : Nat → Nat),
      Extends B₀ B ∧
      B.gates.length = B₀.gates.length + m ∧
      ∀ j < m, negW j < t + 2 + B.gates.length ∧
        ∀ a, val t B.toCircuit (negW j) a = !(a.testBit j) := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨B₀, fun _ => t, Extends.refl B₀, by omega, fun _ h => by omega⟩
  | succ m ih =>
    intro hm
    rcases ih (by omega) with ⟨B, negW, hext, hsz, hok⟩
    rcases bld_add_not B (u := m) (by omega) with ⟨B', hext', hsz', hval'⟩
    refine ⟨B', fun j => if j = m then t + 2 + B.gates.length else negW j,
      hext.trans hext', by omega, fun j hj => ?_⟩
    by_cases hjm : j = m
    · rw [hjm]
      refine ⟨by simp; omega, fun a => ?_⟩
      simp only [↓reduceIte]
      rw [hval' a, val_lt_t (by omega : m < t)]
    · have hjlt : j < m := by omega
      rcases hok j hjlt with ⟨hlt, hv⟩
      have hle := hext'.size_le
      refine ⟨by simp [hjm]; omega, fun a => ?_⟩
      simp only [hjm, ↓reduceIte]
      rw [hext'.val_eq hlt a, hv a]

private def opCode (op : GateOp) : Fin 3 :=
  match op with
  | .and => 0
  | .or => 1
  | .not => 2
  | _ => 0

private def codeOp (c : Fin 3) : GateOp :=
  match c.val with
  | 0 => .and
  | 1 => .or
  | _ => .not

private lemma codeOp_opCode (op : GateOp) (h : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    codeOp (opCode op) = op := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl <;> rfl

private def dfsChild (t : Nat) (C : Circuit) (j : Nat) (w : Nat) (hw : w < t + 2 + j)
    (hj : j < C.size) (done : List Nat)
    (rec : ∀ j' < j, j' < C.size → List Nat → List Nat × List (Fin 3 × Fin 3 × Fin 3) × List Nat) :
    Fin 3 × List Nat × List (Fin 3 × Fin 3 × Fin 3) × List Nat :=
  if hlt : w < t + 2 then
    (1, done, [], [w])
  else
    let j' := w - (t + 2)
    if hmem : j' ∈ done then
      (1, done, [], [t + 2 + done.idxOf j'])
    else
      let res := rec j' (by omega) (by omega) done
      (2, res.1, res.2.1, res.2.2)

private def dfsGate (t : Nat) (C : Circuit) (hRB : ReadsBack (t + 2) C) :
    (j : Nat) → j < C.size → List Nat → List Nat × List (Fin 3 × Fin 3 × Fin 3) × List Nat
  | j, hj, done =>
    let g := gateAt C j
    let oc := opCode g.op
    match h : g.inputs with
    | [] => (done ++ [j], [(oc, 0, 0)], [])
    | [u] =>
      have hu : u < t + 2 + j := hRB j hj u (by rw [h]; simp)
      let r1 := dfsChild t C j u hu hj done (fun j' _ hj' d => dfsGate t C hRB j' hj' d)
      (r1.2.1 ++ [j], (oc, r1.1, 0) :: r1.2.2.1, r1.2.2.2)
    | u :: v :: _ =>
      have hu : u < t + 2 + j := hRB j hj u (by rw [h]; simp)
      have hv : v < t + 2 + j := hRB j hj v (by rw [h]; simp)
      let r1 := dfsChild t C j u hu hj done (fun j' _ hj' d => dfsGate t C hRB j' hj' d)
      let r2 := dfsChild t C j v hv hj r1.2.1 (fun j' _ hj' d => dfsGate t C hRB j' hj' d)
      (r2.2.1 ++ [j], (oc, r1.1, r2.1) :: (r1.2.2.1 ++ r2.2.2.1), r1.2.2.2 ++ r2.2.2.2)
termination_by j _ _ => j

private def decSlot (t : Nat) (x : List Bool)
    (rec : List (Fin 3 × Fin 3 × Fin 3) → List Nat → List Bool →
      List (Fin 3 × Fin 3 × Fin 3) × List Nat × List Bool × Bool)
    (tag : Fin 3) (ops : List (Fin 3 × Fin 3 × Fin 3)) (refs : List Nat) (vals : List Bool) :
    List (Fin 3 × Fin 3 × Fin 3) × List Nat × List Bool × Option Bool :=
  match tag.val with
  | 0 => (ops, refs, vals, none)
  | 1 =>
    match refs with
    | [] => (ops, [], vals, some false)
    | r :: rs =>
      let b := if r < t + 2 then x.getD r false else vals.getD (r - (t + 2)) false
      (ops, rs, vals, some b)
  | _ =>
    let res := rec ops refs vals
    (res.1, res.2.1, res.2.2.1, some res.2.2.2)

private def decGate (t : Nat) (x : List Bool) :
    Nat → List (Fin 3 × Fin 3 × Fin 3) → List Nat → List Bool →
    List (Fin 3 × Fin 3 × Fin 3) × List Nat × List Bool × Bool
  | 0, ops, refs, vals => (ops, refs, vals, false)
  | fuel + 1, ops, refs, vals =>
    match ops with
    | [] => ([], refs, vals, false)
    | (oc, tag1, tag2) :: ops0 =>
      let r1 := decSlot t x (decGate t x fuel) tag1 ops0 refs vals
      let r2 := decSlot t x (decGate t x fuel) tag2 r1.1 r1.2.1 r1.2.2.1
      let ins :=
        match r1.2.2.2, r2.2.2.2 with
        | none, _ => []
        | some v1, none => [v1]
        | some v1, some v2 => [v1, v2]
      let out := (codeOp oc).eval ins
      (r2.1, r2.2.1, r2.2.2.1 ++ [out], out)

private lemma list_getD_map_idxOf {α β : Type*} [DecidableEq α] (l : List α) (f : α → β) (d : β)
    {a : α} (ha : a ∈ l) : (l.map f).getD (l.idxOf a) d = f a := by
  have hlt : l.idxOf a < l.length := List.idxOf_lt_length_iff.mpr ha
  rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map]
  congr 1
  exact List.getElem_idxOf hlt

private lemma dfsGate_spec {t : Nat} {C : Circuit} (hFan : FanInTwo C) (hRB : ReadsBack (t + 2) C) :
    ∀ (j : Nat) (hj : j < C.size) (done : List Nat),
      done.Nodup → (∀ d ∈ done, d < C.size) → j ∉ done →
      let res := dfsGate t C hRB j hj done
      (∃ newly, res.1 = done ++ newly ∧ newly.length = res.2.1.length ∧ 1 ≤ res.2.1.length ∧
        (∀ g ∈ newly, g ≤ j) ∧ res.1.Nodup ∧ (∀ g ∈ res.1, g < C.size)) ∧
      res.2.2.length ≤ res.2.1.length + 1 ∧
      (∀ r ∈ res.2.2, r < t + 2 + res.1.length) ∧
      (∀ (x : List Bool), x.length = t + 2 →
        ∀ (ops_rest : List (Fin 3 × Fin 3 × Fin 3)) (refs_rest : List Nat) (fuel : Nat),
          res.2.1.length ≤ fuel →
          decGate t x fuel (res.2.1 ++ ops_rest) (res.2.2 ++ refs_rest)
            (done.map (fun d => (C.wires x).getD (t + 2 + d) false)) =
          (ops_rest, refs_rest,
            res.1.map (fun d => (C.wires x).getD (t + 2 + d) false),
            (C.wires x).getD (t + 2 + j) false)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj done hnd hall hjnot
    have hchild : ∀ (w : Nat) (hw : w < t + 2 + j) (d0 : List Nat),
        d0.Nodup → (∀ d ∈ d0, d < C.size) →
        let rc := dfsChild t C j w hw hj d0 (fun j' _ hj' d => dfsGate t C hRB j' hj' d)
        (∃ newly, rc.2.1 = d0 ++ newly ∧ newly.length = rc.2.2.1.length ∧
          (∀ g ∈ newly, g < j) ∧ rc.2.1.Nodup ∧ (∀ g ∈ rc.2.1, g < C.size)) ∧
        rc.2.2.2.length ≤ rc.2.2.1.length + 1 ∧
        (∀ r ∈ rc.2.2.2, r < t + 2 + rc.2.1.length) ∧
        (∀ (x : List Bool), x.length = t + 2 →
          ∀ (ops_rest : List (Fin 3 × Fin 3 × Fin 3)) (refs_rest : List Nat) (fuel : Nat),
            rc.2.2.1.length ≤ fuel →
            decSlot t x (decGate t x fuel) rc.1 (rc.2.2.1 ++ ops_rest) (rc.2.2.2 ++ refs_rest)
              (d0.map (fun d => (C.wires x).getD (t + 2 + d) false)) =
            (ops_rest, refs_rest,
              rc.2.1.map (fun d => (C.wires x).getD (t + 2 + d) false),
              some ((C.wires x).getD w false))) := by
      intro w hw d0 hnd0 hall0
      dsimp only [dfsChild]
      by_cases hlt : w < t + 2
      · simp only [hlt, ↓reduceDIte]
        refine ⟨⟨[], by simp, rfl, fun _ h => by simp at h, hnd0, hall0⟩, by simp, ?_, ?_⟩
        · intro r hr; rw [List.mem_singleton] at hr; subst hr; omega
        · intro x hx ops_rest refs_rest fuel _
          simp only [decSlot, List.nil_append, List.cons_append, Fin.val_one, hlt, ↓reduceIte]
          rw [wires_getD_input C x (by omega)]
      · simp only [hlt, ↓reduceDIte]
        by_cases hmem : w - (t + 2) ∈ d0
        · simp only [hmem, ↓reduceDIte]
          set j' := w - (t + 2)
          have hidx : d0.idxOf j' < d0.length := List.idxOf_lt_length_iff.mpr hmem
          refine ⟨⟨[], by simp, rfl, fun _ h => by simp at h, hnd0, hall0⟩, by simp, ?_, ?_⟩
          · intro r hr; rw [List.mem_singleton] at hr; subst hr; omega
          · intro x hx ops_rest refs_rest fuel _
            have hnotlt : ¬ (t + 2 + d0.idxOf j' < t + 2) := by omega
            simp only [decSlot, List.nil_append, List.cons_append, Fin.val_one, hnotlt, ↓reduceIte]
            have hsub : t + 2 + d0.idxOf j' - (t + 2) = d0.idxOf j' := by omega
            rw [hsub, list_getD_map_idxOf d0 (fun d => (C.wires x).getD (t + 2 + d) false) false hmem]
            have hw_eq : t + 2 + j' = w := by omega
            rw [hw_eq]
        · simp only [hmem, ↓reduceDIte]
          set j' := w - (t + 2)
          have hrec := ih j' (by omega) (by omega) d0 hnd0 hall0 hmem
          rcases hrec with ⟨⟨newly, hdone, hlen, hpos, hle, hnd1, hall1⟩, hrefs, hrbnd, hdec⟩
          refine ⟨⟨newly, hdone, hlen, fun g hg => lt_of_le_of_lt (hle g hg) (by omega), hnd1, hall1⟩,
            hrefs, hrbnd, ?_⟩
          intro x hx ops_rest refs_rest fuel hfuel
          simp only [decSlot, show (2 : Fin 3).val = 2 from rfl]
          rw [hdec x hx ops_rest refs_rest fuel hfuel]
          have hw_eq : t + 2 + j' = w := by omega
          rw [hw_eq]
    have hg_mem : gateAt C j ∈ C.gates := by
      unfold gateAt; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    have hFan_g := hFan (gateAt C j) hg_mem
    have hop_eq : codeOp (opCode (gateAt C j).op) = (gateAt C j).op :=
      codeOp_opCode _ hFan_g.1
    have hlen_le2 : (gateAt C j).inputs.length ≤ 2 := hFan_g.2
    have hEval_j : ∀ (x : List Bool), x.length = t + 2 →
        (C.wires x).getD (t + 2 + j) false =
          (gateAt C j).op.eval ((gateAt C j).inputs.map (fun w => (C.wires x).getD w false)) := by
      intro x hx
      have hback : ∀ w ∈ (gateAt C j).inputs, w < x.length + j := by
        rw [hx]; exact hRB j hj
      have hgw := wires_getD_gate C x hj hback
      rw [hx] at hgw
      exact hgw
    unfold dfsGate
    dsimp only
    split
    · rename_i hgin
      have hnd' : (done ++ [j]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton j, fun a ha b hb => by simp at hb; subst hb; exact fun h => hjnot (h ▸ ha)⟩
      have hall' : ∀ g ∈ done ++ [j], g < C.size := by
        intro g hg; simp at hg; rcases hg with h1 | rfl; exact hall g h1; exact hj
      refine ⟨⟨[j], rfl, rfl, le_rfl, fun g hg => by simp at hg; omega, hnd', hall'⟩,
        by simp, fun _ h => by simp at h, ?_⟩
      intro x hx ops_rest refs_rest fuel hfuel
      cases fuel with
      | zero => simp at hfuel
      | succ fuel =>
        simp only [decGate, decSlot, Fin.val_zero, List.cons_append, List.nil_append]
        rw [hop_eq, List.map_append, List.map_singleton, hEval_j x hx, hgin]
        simp
    · rename_i u hgin
      have hu : u < t + 2 + j := hRB j hj u (by rw [hgin]; simp)
      rcases hchild u hu done hnd hall with
        ⟨⟨newly1, hdone1, hlen1, hlt1, hnd1, hall1⟩, hrefs1, hrbnd1, hdec1⟩
      have hjnot1 : j ∉ (dfsChild t C j u hu hj done (fun j' _ hj' d => dfsGate t C hRB j' hj' d)).2.1 := by
        rw [hdone1]; simp only [List.mem_append, not_or]
        exact ⟨hjnot, fun hm => Nat.lt_irrefl j (hlt1 j hm)⟩
      have hnd' : ((dfsChild t C j u hu hj done (fun j' _ hj' d => dfsGate t C hRB j' hj' d)).2.1 ++ [j]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd1, List.nodup_singleton j, fun a ha b hb => by simp at hb; subst hb; exact fun h => hjnot1 (h ▸ ha)⟩
      have hall' : ∀ g ∈ (dfsChild t C j u hu hj done (fun j' _ hj' d => dfsGate t C hRB j' hj' d)).2.1 ++ [j], g < C.size := by
        intro g hg; simp at hg; rcases hg with h1 | rfl; exact hall1 g h1; exact hj
      refine ⟨⟨newly1 ++ [j], by rw [hdone1, List.append_assoc], by simp [hlen1], by simp,
        fun g hg => by simp at hg; rcases hg with h1 | rfl; exact le_of_lt (hlt1 g h1); exact le_rfl,
        hnd', hall'⟩, by simp; omega, ?_, ?_⟩
      · intro r hr; have := hrbnd1 r hr; simp; omega
      · intro x hx ops_rest refs_rest fuel hfuel
        cases fuel with
        | zero => simp at hfuel
        | succ fuel =>
          dsimp only [decGate, List.cons_append]
          rw [hdec1 x hx ops_rest refs_rest fuel (by simp at hfuel; omega)]
          simp only [decSlot, Fin.val_zero]
          have hEval_u : (C.wires x).getD (t + 2 + j) false =
              (gateAt C j).op.eval [(C.wires x).getD u false] := by
            rw [hEval_j x hx, hgin]; rfl
          rw [hop_eq, List.map_append, List.map_singleton, hEval_u]
    · rename_i u v tl2 hgin
      have hnil : tl2 = [] := by
        rw [hgin] at hlen_le2
        cases tl2 with
        | nil => rfl
        | cons _ _ => simp at hlen_le2
      have hgin2 : (gateAt C j).inputs = [u, v] := by rw [hgin, hnil]
      have hu : u < t + 2 + j := hRB j hj u (by rw [hgin2]; simp)
      have hv : v < t + 2 + j := hRB j hj v (by rw [hgin2]; simp)
      rcases hchild u hu done hnd hall with
        ⟨⟨newly1, hdone1, hlen1, hlt1, hnd1, hall1⟩, hrefs1, hrbnd1, hdec1⟩
      set r1 := dfsChild t C j u hu hj done (fun j' _ hj' d => dfsGate t C hRB j' hj' d)
      rcases hchild v hv r1.2.1 hnd1 hall1 with
        ⟨⟨newly2, hdone2, hlen2, hlt2, hnd2, hall2⟩, hrefs2, hrbnd2, hdec2⟩
      set r2 := dfsChild t C j v hv hj r1.2.1 (fun j' _ hj' d => dfsGate t C hRB j' hj' d)
      have hjnot2 : j ∉ r2.2.1 := by
        rw [hdone2, hdone1]; simp only [List.mem_append, not_or]
        exact ⟨⟨hjnot, fun hm => Nat.lt_irrefl j (hlt1 j hm)⟩, fun hm => Nat.lt_irrefl j (hlt2 j hm)⟩
      have hnd' : (r2.2.1 ++ [j]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd2, List.nodup_singleton j, fun a ha b hb => by simp at hb; subst hb; exact fun h => hjnot2 (h ▸ ha)⟩
      have hall' : ∀ g ∈ r2.2.1 ++ [j], g < C.size := by
        intro g hg; simp at hg; rcases hg with h1 | rfl; exact hall2 g h1; exact hj
      refine ⟨⟨(newly1 ++ newly2) ++ [j], by dsimp only; rw [hdone2, hdone1]; simp [List.append_assoc],
        by dsimp only; simp [hlen1, hlen2]; omega, by simp,
        fun g hg => by
          simp at hg
          rcases hg with h1 | h2 | rfl
          · exact le_of_lt (hlt1 g h1)
          · exact le_of_lt (hlt2 g h2)
          · exact le_rfl,
        hnd', hall'⟩, by simp; omega, ?_, ?_⟩
      · intro r hr
        simp only [List.mem_append] at hr
        rcases hr with hr1 | hr2
        · have h1 := hrbnd1 r hr1
          have h2 : r1.2.1.length ≤ r2.2.1.length := by rw [hdone2]; simp
          simp; omega
        · have h2 := hrbnd2 r hr2; simp; omega
      · intro x hx ops_rest refs_rest fuel hfuel
        cases fuel with
        | zero => simp at hfuel
        | succ fuel =>
          dsimp only [decGate, List.cons_append]
          rw [List.append_assoc, List.append_assoc]
          rw [hdec1 x hx (r2.2.2.1 ++ ops_rest) (r2.2.2.2 ++ refs_rest) fuel (by simp at hfuel; omega)]
          rw [hdec2 x hx ops_rest refs_rest fuel (by simp at hfuel; omega)]
          have hEval_uv : (C.wires x).getD (t + 2 + j) false =
              (gateAt C j).op.eval [(C.wires x).getD u false, (C.wires x).getD v false] := by
            rw [hEval_j x hx, hgin2]; rfl
          rw [hop_eq, List.map_append, List.map_singleton, hEval_uv]

private lemma nodup_lt_length_le {N : Nat} (l : List Nat) (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < N) :
    l.length ≤ N := by
  have hsub : l.toFinset ⊆ Finset.range N := by
    intro x hx; rw [List.mem_toFinset] at hx; exact Finset.mem_range.mpr (hlt x hx)
  calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.range N).card := Finset.card_le_card hsub
    _ = N := Finset.card_range N

private lemma padList_props {U : Nat} (hU : 0 < U) (l : List Nat) (m : Nat)
    (hlen : l.length ≤ m) (hlt : ∀ x ∈ l, x < U) :
    ∃ (v : Fin m → Fin U) (rest : List Nat),
      List.ofFn (fun i : Fin m => (v i).val) = l ++ rest := by
  refine ⟨fun i => if h : i.val < l.length then ⟨l[i.val], hlt _ (List.getElem_mem h)⟩ else ⟨0, hU⟩,
    List.replicate (m - l.length) 0, ?_⟩
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_ofFn]
    by_cases hi : i < l.length
    · simp only [hi, ↓reduceDIte, List.getElem_append_left hi]
    · simp only [hi, ↓reduceDIte, List.getElem_append_right (by omega : l.length ≤ i),
        List.getElem_replicate]

private lemma card_computable_le {k t A : Nat} (hA_pos : 0 < A) :
    let raw := fun a : Fin k => List.ofFn (fun j : Fin t => a.val.testBit j.val) ++ [false, true]
    let legal := fun C : Circuit => FanInTwo C ∧ ReadsBack (t + 2) C
    let atWire := fun (C : Circuit) (i : Fin (t + 2 + C.size)) (a : Fin k) =>
      (C.wires (raw a)).getD i.val false
    (Finset.univ.filter (fun f : Fin k → Bool =>
      ∃ C : Circuit, legal C ∧ C.size ≤ A ∧ ∃ i, atWire C i = f)).card ≤
      (t + 2) + A * (27 ^ A * (t + 2 + A) ^ (A + 1)) := by
  intro raw legal atWire
  let U := t + 2 + A
  have hU_pos : 0 < U := by omega
  let inpSet : Finset (Fin k → Bool) :=
    (Finset.univ : Finset (Fin (t + 2))).image (fun w a => (raw a).getD w.val false)
  let decFun (r : Nat) (p : (Fin r → Fin 3 × Fin 3 × Fin 3) × (Fin (r + 1) → Fin U)) : Fin k → Bool :=
    fun a => (decGate t (raw a) r (List.ofFn p.1) (List.ofFn (fun i => (p.2 i).val)) []).2.2.2
  let gateSet (r : Nat) : Finset (Fin k → Bool) := Finset.univ.image (decFun r)
  let bigSet : Finset (Fin k → Bool) :=
    inpSet ∪ (Finset.Icc 1 A).biUnion gateSet
  have hsub : Finset.univ.filter (fun f : Fin k → Bool =>
      ∃ C : Circuit, legal C ∧ C.size ≤ A ∧ ∃ i, atWire C i = f) ⊆ bigSet := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    rcases hf with ⟨C, hL, hsz, i, rfl⟩
    by_cases hi : i.val < t + 2
    · apply Finset.mem_union_left
      simp only [inpSet, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨⟨i.val, hi⟩, ?_⟩
      funext a
      dsimp only [atWire]
      rw [wires_getD_input C (raw a) (by simp [raw]; omega)]
    · apply Finset.mem_union_right
      set j := i.val - (t + 2)
      have hj : j < C.size := by have := i.isLt; omega
      have hspec := dfsGate_spec hL.1 hL.2 j hj [] List.nodup_nil (fun _ h => by simp at h) (by simp)
      rcases hspec with ⟨⟨newly, hdone, hlen_eq, hpos, _, hnd, hall⟩, hrefs_le, hrbnd, hdec⟩
      set res := dfsGate t C hL.2 j hj []
      set r := res.2.1.length
      have hdone_len : res.1.length ≤ C.size := nodup_lt_length_le res.1 hnd hall
      have hr_le_A : r ≤ A := by
        have : res.1.length = r := by rw [hdone]; simp [hlen_eq, r]
        omega
      have hr_mem : r ∈ Finset.Icc 1 A := Finset.mem_Icc.mpr ⟨hpos, hr_le_A⟩
      rw [Finset.mem_biUnion]
      refine ⟨r, hr_mem, ?_⟩
      simp only [gateSet, Finset.mem_image, Finset.mem_univ, true_and]
      have hrbndU : ∀ x ∈ res.2.2, x < U := fun x hx => by have := hrbnd x hx; omega
      rcases padList_props hU_pos res.2.2 (r + 1) hrefs_le hrbndU with ⟨refVec, rest, href_eq⟩
      let opVec : Fin r → Fin 3 × Fin 3 × Fin 3 := fun idx => res.2.1[idx.val]'(idx.isLt)
      refine ⟨(opVec, refVec), ?_⟩
      funext a
      dsimp only [decFun, atWire]
      have hof : List.ofFn opVec = res.2.1 := by
        apply List.ext_getElem
        · simp [r]
        · intro idx h1 h2; simp [opVec]
      rw [hof, href_eq]
      have hraw_len : (raw a).length = t + 2 := by simp [raw]
      have hd := hdec (raw a) hraw_len [] rest r le_rfl
      simp only [List.append_nil, List.map_nil] at hd
      rw [hd]
      have hi_eq : t + 2 + j = i.val := by omega
      rw [hi_eq]
  have hcard_inp : inpSet.card ≤ t + 2 := by
    calc inpSet.card ≤ (Finset.univ : Finset (Fin (t + 2))).card := Finset.card_image_le
      _ = t + 2 := by simp
  have hcard_gate : ∀ r ∈ Finset.Icc 1 A, (gateSet r).card ≤ 27 ^ A * U ^ (A + 1) := by
    intro r hr
    have hrA : r ≤ A := (Finset.mem_Icc.mp hr).2
    have h1 : (gateSet r).card ≤ 27 ^ r * U ^ (r + 1) := by
      calc (gateSet r).card
          ≤ (Finset.univ : Finset ((Fin r → Fin 3 × Fin 3 × Fin 3) × (Fin (r + 1) → Fin U))).card :=
            Finset.card_image_le
        _ = 27 ^ r * U ^ (r + 1) := by
            simp [Fintype.card_prod, Fintype.card_pi, Finset.prod_const]
    have h2 : 27 ^ r ≤ 27 ^ A := Nat.pow_le_pow_right (by omega) hrA
    have h3 : U ^ (r + 1) ≤ U ^ (A + 1) := Nat.pow_le_pow_right hU_pos (by omega)
    exact le_trans h1 (Nat.mul_le_mul h2 h3)
  calc (Finset.univ.filter (fun f : Fin k → Bool =>
        ∃ C : Circuit, legal C ∧ C.size ≤ A ∧ ∃ i, atWire C i = f)).card
      ≤ bigSet.card := Finset.card_le_card hsub
    _ ≤ inpSet.card + ((Finset.Icc 1 A).biUnion gateSet).card := Finset.card_union_le _ _
    _ ≤ (t + 2) + ∑ r ∈ Finset.Icc 1 A, (gateSet r).card :=
        Nat.add_le_add hcard_inp Finset.card_biUnion_le
    _ ≤ (t + 2) + ∑ _r ∈ Finset.Icc 1 A, (27 ^ A * U ^ (A + 1)) :=
        Nat.add_le_add_left (Finset.sum_le_sum hcard_gate) _
    _ = (t + 2) + A * (27 ^ A * U ^ (A + 1)) := by
        simp [Finset.sum_const, Nat.card_Icc]

end PEqualNP.Outside.L_lib_1974

namespace PEqualNP.Outside.L_lib_1974

open Classical
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

lemma build_fun {t : Nat} : ∀ (n : Nat) (B₀ : Bld t) (ws : Fin n → Nat),
    (∀ i, ws i < t + 2 + B₀.gates.length) →
    ∀ G : (Fin n → Bool) → Bool,
    ∃ (B : Bld t) (w : Nat), Extends B₀ B ∧ B.gates.length + 4 ≤ B₀.gates.length + 4 * 2 ^ n ∧
      w < t + 2 + B.gates.length ∧
      ∀ a, val t B.toCircuit w a = G (fun i => val t B₀.toCircuit (ws i) a) := by
  intro n
  induction n with
  | zero =>
    intro B₀ ws _ G
    have hG : ∀ x : Fin 0 → Bool, G x = G Fin.elim0 := fun x => by
      congr 1; funext i; exact i.elim0
    cases hc : G Fin.elim0 with
    | false =>
      refine ⟨B₀, t, Extends.refl B₀, by simp, by omega, fun a => ?_⟩
      rw [val_t, hG, hc]
    | true =>
      refine ⟨B₀, t + 1, Extends.refl B₀, by simp, by omega, fun a => ?_⟩
      rw [val_t_succ, hG, hc]
  | succ n ih =>
    intro B₀ ws hws G
    rcases ih B₀ (fun i => ws i.castSucc) (fun i => hws _) (fun x => G (Fin.snoc x true)) with
      ⟨B1, w1, he1, hs1, hw1, hv1⟩
    have hle1 := he1.size_le
    rcases ih B1 (fun i => ws i.castSucc) (fun i => by have := hws i.castSucc; omega)
      (fun x => G (Fin.snoc x false)) with ⟨B2, w0, he2, hs2, hw0, hv0⟩
    have hle2 := he2.size_le
    rcases bld_add_mux B2 (sel := ws (Fin.last n)) (hi := w1) (lo := w0)
      (by have := hws (Fin.last n); omega) (by omega) hw0 with ⟨B3, w, he3, hs3, hw, hv3⟩
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; ring
    refine ⟨B3, w, he1.trans (he2.trans he3), by omega, hw, fun a => ?_⟩
    rw [hv3 a, hv0 a, he2.val_eq hw1 a, hv1 a,
      (he1.trans he2).val_eq (hws (Fin.last n)) a]
    have hq : (fun i => val t B₀.toCircuit (ws i) a) =
        Fin.snoc (α := fun _ => Bool) (fun i : Fin n => val t B₀.toCircuit (ws i.castSucc) a)
          (val t B₀.toCircuit (ws (Fin.last n)) a) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
      · simp
    have hq2 : (fun i : Fin n => val t B1.toCircuit (ws i.castSucc) a) =
        (fun i : Fin n => val t B₀.toCircuit (ws i.castSucc) a) := by
      funext i; exact he1.val_eq (hws _) a
    rw [hq, hq2]
    cases val t B₀.toCircuit (ws (Fin.last n)) a <;> simp

lemma build_funs {t n : Nat} (B₀ : Bld t) (ws : Fin n → Nat)
    (hws : ∀ i, ws i < t + 2 + B₀.gates.length) (G : Nat → (Fin n → Bool) → Bool) :
    ∀ r : Nat, ∃ (B : Bld t) (taps : Nat → Nat), Extends B₀ B ∧
      B.gates.length ≤ B₀.gates.length + r * (4 * 2 ^ n) ∧
      ∀ j < r, taps j < t + 2 + B.gates.length ∧
        ∀ a, val t B.toCircuit (taps j) a = G j (fun i => val t B₀.toCircuit (ws i) a) := by
  intro r
  induction r with
  | zero => exact ⟨B₀, fun _ => 0, Extends.refl B₀, by simp, fun j hj => by omega⟩
  | succ r ih =>
    rcases ih with ⟨B1, taps, he1, hs1, hok⟩
    have hle1 := he1.size_le
    rcases build_fun n B1 ws (fun i => by have := hws i; omega) (G r) with ⟨B2, w, he2, hs2, hw, hv⟩
    have hle2 := he2.size_le
    refine ⟨B2, fun j => if j = r then w else taps j, he1.trans he2, ?_, fun j hj => ?_⟩
    · rw [Nat.succ_mul]; omega
    · by_cases hjr : j = r
      · subst hjr
        refine ⟨by simp; omega, fun a => ?_⟩
        simp only [↓reduceIte]
        rw [hv a]
        congr 1; funext i; exact he1.val_eq (hws i) a
      · rcases hok j (by omega) with ⟨hlt, hval⟩
        refine ⟨by simp [hjr]; omega, fun a => ?_⟩
        simp only [hjr, ↓reduceIte]
        rw [he2.val_eq hlt a, hval a]

def lupCost (N p q s : Nat) : Nat :=
  2 * 2 ^ p + 2 * 2 ^ q + ((N + 2 ^ q - 1) / 2 ^ q + s - 1) / s * 2 ^ s +
    2 ^ q * (((N + 2 ^ q - 1) / 2 ^ q + s - 1) / s + 2)

lemma build_codes {t off m N p q s : Nat} (B₀ : Bld t) (negW : Nat → Nat)
    (hneg : ∀ j < t, negW j < t + 2 + B₀.gates.length ∧
      ∀ a, val t B₀.toCircuit (negW j) a = !(a.testBit j))
    (hm_le : off + m ≤ t) (hpq : p + q = m) (hN : N ≤ 2 ^ m) (hs_pos : 0 < s)
    (g : Nat → Nat → Bool) (hg_zero : ∀ e x, N ≤ x → g e x = false) :
    ∀ c : Nat, ∃ (B : Bld t) (cw : Nat → Nat), Extends B₀ B ∧
      B.gates.length ≤ B₀.gates.length + c * lupCost N p q s ∧
      ∀ e < c, cw e < t + 2 + B.gates.length ∧
        ∀ a, val t B.toCircuit (cw e) a = g e ((a / 2 ^ off) % 2 ^ m) := by
  intro c
  induction c with
  | zero => exact ⟨B₀, fun _ => 0, Extends.refl B₀, by simp, fun j hj => by omega⟩
  | succ c ih =>
    rcases ih with ⟨B1, cw, he1, hs1, hok⟩
    have hle1 := he1.size_le
    have hneg1 : ∀ j < t, negW j < t + 2 + B1.gates.length ∧
        ∀ a, val t B1.toCircuit (negW j) a = !(a.testBit j) := by
      intro j hj
      rcases hneg j hj with ⟨h1, h2⟩
      exact ⟨by omega, fun a => by rw [he1.val_eq h1 a, h2 a]⟩
    rcases lupanov_window (off := off) (m := m) (N := N) (p := p) (q := q) (s := s)
      B1 negW hneg1 hm_le hpq hN hs_pos (g c) (hg_zero c) with ⟨B2, w, he2, hs2, hw, hv⟩
    have hs2' : B2.gates.length ≤ B1.gates.length + lupCost N p q s := by
      have hs2c := hs2
      unfold lupCost; omega
    have hle2 := he2.size_le
    refine ⟨B2, fun j => if j = c then w else cw j, he1.trans he2, ?_, fun j hj => ?_⟩
    · rw [Nat.succ_mul]; omega
    · by_cases hjr : j = c
      · subst hjr
        refine ⟨by simp; omega, fun a => ?_⟩
        simp only [↓reduceIte]
        rw [hv a]
      · rcases hok j (by omega) with ⟨hlt, hval⟩
        refine ⟨by simp [hjr]; omega, fun a => ?_⟩
        simp only [hjr, ↓reduceIte]
        rw [he2.val_eq hlt a, hval a]

end PEqualNP.Outside.L_lib_1974

namespace PEqualNP.Outside.L_lib_1974

open Classical
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

lemma bits_inj (b : Nat) :
    Function.Injective (fun (i : Fin (2 ^ b)) (j : Fin b) => i.val.testBit j.val) := by
  intro x y h
  apply Fin.ext
  apply nat_eq_of_testBit_lt x.isLt y.isLt
  intro j hj
  exact congrFun h ⟨j, hj⟩

lemma table_circuit {q k t b c N p' q' s : Nat} (A : Finset (Fin q → Bool))
    (hk : k ≤ 2 ^ t) (hb : b ≤ t) (hc : A.card ^ (2 ^ b) ≤ 2 ^ c)
    (hpq : p' + q' = t - b) (hs : 0 < s) (hN : N ≤ 2 ^ (t - b))
    (s0 : Fin q → Bool) (hs0 : s0 ∈ A)
    (f : Fin k → Fin q → Bool) (hf : ∀ i, f i ∈ A)
    (hfN : ∀ i : Fin k, N * 2 ^ b ≤ i.val → f i = s0) :
    ∃ (B : Bld t) (taps : Nat → Nat),
      B.gates.length ≤ t + c * lupCost N p' q' s + q * (4 * 2 ^ (c + b)) ∧
      ∀ j : Fin q, taps j.val < t + 2 + B.gates.length ∧
        ∀ a : Fin k, val t B.toCircuit (taps j.val) a.val = f a j := by
  let Sym := {x : Fin q → Bool // x ∈ A}
  let Blk := Fin (2 ^ b) → Sym
  have hcard : Fintype.card Blk ≤ Fintype.card (Fin c → Bool) := by
    simp only [Blk, Sym, Fintype.card_pi, Fintype.card_coe, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_bool]
    exact hc
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le hcard
  let c0 : Blk := fun _ => ⟨s0, hs0⟩
  haveI : Nonempty Blk := ⟨c0⟩
  let dec : (Fin c → Bool) → Blk := Function.invFun enc
  have hdec : ∀ x, dec (enc x) = x := Function.leftInverse_invFun enc.injective
  let blk : Nat → Blk := fun n i =>
    if h : n * 2 ^ b + i.val < k then ⟨f ⟨_, h⟩, hf _⟩ else ⟨s0, hs0⟩
  have hblk : ∀ n, N ≤ n → blk n = c0 := by
    intro n hn; funext i
    simp only [blk, c0]
    split_ifs with h
    · apply Subtype.ext
      simp only
      apply hfN
      simp only
      have : N * 2 ^ b ≤ n * 2 ^ b := Nat.mul_le_mul_right _ hn
      omega
    · rfl
  let g : Nat → Nat → Bool := fun e n =>
    if h : e < c then xor (enc (blk n) ⟨e, h⟩) (enc c0 ⟨e, h⟩) else false
  have hg0 : ∀ e x, N ≤ x → g e x = false := by
    intro e x hx
    simp only [g]
    split_ifs
    · rw [hblk x hx]; simp
    · rfl
  rcases build_negs_from (Bld.empty t) t le_rfl with ⟨B1, negW, he1, hsz1, hneg1⟩
  rcases build_codes (off := b) (m := t - b) (N := N) (p := p') (q := q') (s := s) B1 negW hneg1
    (by omega) hpq hN hs g hg0 c with ⟨B2, cw, he2, hsz2, hcw⟩
  let low : (Fin b → Bool) → Fin (2 ^ b) :=
    Function.invFun (fun (i : Fin (2 ^ b)) (j : Fin b) => i.val.testBit j.val)
  have hlow : ∀ i : Fin (2 ^ b), low (fun j => i.val.testBit j.val) = i :=
    Function.leftInverse_invFun (bits_inj b)
  let ws : Fin (c + b) → Nat := Fin.addCases (fun e => cw e.val) (fun i => i.val)
  have hws : ∀ i, ws i < t + 2 + B2.gates.length := by
    intro i
    refine Fin.addCases (fun e => ?_) (fun i => ?_) i
    · simp only [ws, Fin.addCases_left]; exact (hcw e.val e.isLt).1
    · simp only [ws, Fin.addCases_right]; have := i.isLt; omega
  let G : Nat → (Fin (c + b) → Bool) → Bool := fun j x =>
    if h : j < q then
      ((dec (fun e : Fin c => xor (x (Fin.castAdd b e)) (enc c0 e)))
        (low (fun i : Fin b => x (Fin.natAdd c i)))).val ⟨j, h⟩
    else false
  rcases build_funs B2 ws hws G q with ⟨B3, taps, he3, hsz3, htaps⟩
  refine ⟨B3, taps, ?_, fun j => ⟨(htaps j.val j.isLt).1, fun a => ?_⟩⟩
  · have h0 : (Bld.empty t).gates.length = 0 := rfl
    omega
  · rw [(htaps j.val j.isLt).2 a.val]
    simp only [G, dif_pos j.isLt]
    have ha2 : a.val < 2 ^ t := lt_of_lt_of_le a.isLt hk
    have h2 : 2 ^ b * 2 ^ (t - b) = 2 ^ t := by rw [← Nat.pow_add]; congr 1; omega
    have hdiv : a.val / 2 ^ b < 2 ^ (t - b) := Nat.div_lt_of_lt_mul (by rw [h2]; exact ha2)
    have hcode : (fun e : Fin c =>
        xor (val t B2.toCircuit (ws (Fin.castAdd b e)) a.val) (enc c0 e)) =
        enc (blk (a.val / 2 ^ b)) := by
      funext e
      simp only [ws, Fin.addCases_left]
      rw [(hcw e.val e.isLt).2 a.val, Nat.mod_eq_of_lt hdiv]
      simp only [g, dif_pos e.isLt]
      cases enc (blk (a.val / 2 ^ b)) e <;> cases enc c0 e <;> rfl
    have hlowv : (fun i : Fin b => val t B2.toCircuit (ws (Fin.natAdd c i)) a.val) =
        (fun j : Fin b => (⟨a.val % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩ :
          Fin (2 ^ b)).val.testBit j.val) := by
      funext i
      simp only [ws, Fin.addCases_right]
      rw [val_lt_t (by have := i.isLt; omega)]
      rw [Nat.testBit_mod_two_pow]; simp [i.isLt]
    rw [hcode, hlowv, hdec, hlow]
    simp only [blk]
    have hsum : a.val / 2 ^ b * 2 ^ b + a.val % 2 ^ b = a.val := Nat.div_add_mod' _ _
    rw [dif_pos (by rw [hsum]; exact a.isLt)]
    simp only [hsum]

end PEqualNP.Outside.L_lib_1974

namespace PEqualNP.Outside.L_lib_1974

open Classical
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

def Fits (q k t : Nat) (f : Fin k → Fin q → Bool) (bd : Nat) : Prop :=
  ∃ C : Circuit, FanInTwo C ∧ ReadsBack (t + 2) C ∧ C.size ≤ bd ∧
    ∀ j : Fin q, ∃ w : Fin (t + 2 + C.size), ∀ i : Fin k,
      (C.wires (List.ofFn (fun j : Fin t => i.val.testBit j.val) ++ [false, true])).getD
        w.val false = f i j

lemma fits_of_bld {q k t bd : Nat} {f : Fin k → Fin q → Bool} (B : Bld t) (taps : Nat → Nat)
    (hsz : B.gates.length ≤ bd)
    (h : ∀ j : Fin q, taps j.val < t + 2 + B.gates.length ∧
      ∀ a : Fin k, val t B.toCircuit (taps j.val) a.val = f a j) : Fits q k t f bd :=
  ⟨B.toCircuit, B.legal.1, B.legal.2, hsz, fun j => ⟨⟨taps j.val, (h j).1⟩, fun i => (h j).2 i⟩⟩

lemma count_lower_core {q k t M bd : Nat} (A : Finset (Fin q → Bool))
    (s0 : Fin q → Bool) (hs0 : s0 ∈ A) (hM : M ≤ k)
    (inst : Fintype (Fin k → Fin q → Bool))
    (d1 : DecidablePred (fun f : Fin k → Fin q → Bool => ∀ i, f i ∈ A))
    (d2 : DecidablePred (fun f : Fin k → Fin q → Bool => Fits q k t f bd))
    (hfit : ∀ f : Fin k → Fin q → Bool, (∀ i, f i ∈ A) →
      (∀ i : Fin k, M ≤ i.val → f i = s0) → Fits q k t f bd) :
    A.card ^ M ≤ (((@Finset.univ _ inst).filter (fun f => ∀ i, f i ∈ A)).filter
      (fun f => Fits q k t f bd)).card := by
  let Sym := {x : Fin q → Bool // x ∈ A}
  let Φ : (Fin M → Sym) → (Fin k → Fin q → Bool) := fun g i =>
    if h : i.val < M then (g ⟨i.val, h⟩).val else s0
  have hcard : (Finset.univ : Finset (Fin M → Sym)).card = A.card ^ M := by
    simp only [Sym, Finset.card_univ, Fintype.card_pi, Fintype.card_coe, Finset.prod_const,
      Fintype.card_fin]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn Φ
  · intro g _
    have hrows : ∀ i, Φ g i ∈ A := by
      intro i
      simp only [Φ]
      split_ifs with h
      · exact (g ⟨i.val, h⟩).property
      · exact hs0
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    refine ⟨hrows, hfit _ hrows (fun i hi => ?_)⟩
    simp only [Φ]
    rw [dif_neg (by omega)]
  · intro g1 _ g2 _ h
    funext x
    have hx : x.val < k := lt_of_lt_of_le x.isLt hM
    have := congrFun h ⟨x.val, hx⟩
    simp only [Φ, dif_pos x.isLt] at this
    exact Subtype.ext this

lemma count_le_pow {q k : Nat} (A : Finset (Fin q → Bool))
    (s0 : Fin q → Bool) (hs0 : s0 ∈ A)
    (P : (Fin k → Fin q → Bool) → Prop)
    (inst : Fintype (Fin k → Fin q → Bool))
    (d1 : DecidablePred (fun f : Fin k → Fin q → Bool => ∀ i, f i ∈ A))
    (d2 : DecidablePred P) :
    (((@Finset.univ _ inst).filter (fun f => ∀ i, f i ∈ A)).filter P).card ≤ A.card ^ k := by
  let Sym := {x : Fin q → Bool // x ∈ A}
  let Ψ : (Fin k → Fin q → Bool) → (Fin k → Sym) := fun f =>
    if h : ∀ i, f i ∈ A then fun i => ⟨f i, h i⟩ else fun _ => ⟨s0, hs0⟩
  have hcard : (Finset.univ : Finset (Fin k → Sym)).card = A.card ^ k := by
    simp only [Sym, Finset.card_univ, Fintype.card_pi, Fintype.card_coe, Finset.prod_const,
      Fintype.card_fin]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn Ψ
  · intro g _
    simp
  · intro f1 h1 f2 h2 h
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_setOf_eq] at h1 h2
    simp only [Ψ, dif_pos h1.1, dif_pos h2.1] at h
    funext i
    have := congrFun h i
    exact Subtype.ext_iff.1 this

end PEqualNP.Outside.L_lib_1974

namespace PEqualNP.Outside.L_lib_1974

open Classical
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

def sig (t q w : Nat) : Nat := if w < t then w else w + q

def reGate (t q : Nat) (g : Gate) : Gate := ⟨g.op, g.inputs.map (sig t q)⟩

def reCirc (t q : Nat) (C : Circuit) : Circuit := ⟨C.gates.map (reGate t q), 0⟩

lemma reCirc_gateAt (t q : Nat) (C : Circuit) {j : Nat} (hj : j < C.gates.length) :
    gateAt (reCirc t q C) j = reGate t q (gateAt C j) := by
  unfold gateAt reCirc
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj]
  simp

lemma reCirc_legal {t q : Nat} {C : Circuit} (hF : FanInTwo C) (hRB : ReadsBack (t + 2) C) :
    FanInTwo (reCirc t q C) ∧ ReadsBack (t + q + 2) (reCirc t q C) := by
  constructor
  · intro g hg
    simp only [reCirc, List.mem_map] at hg
    rcases hg with ⟨g0, hg0, rfl⟩
    have := hF g0 hg0
    simpa [reGate] using this
  · intro j hj i hi
    have hj' : j < C.gates.length := by simpa [reCirc] using hj
    rw [reCirc_gateAt t q C hj'] at hi
    simp only [reGate, List.mem_map] at hi
    rcases hi with ⟨i0, hi0, rfl⟩
    have := hRB j hj' i0 hi0
    unfold sig
    split_ifs <;> omega

lemma reCirc_val {t q : Nat} {C : Circuit} (hRB : ReadsBack (t + 2) C)
    (hRB' : ReadsBack (t + q + 2) (reCirc t q C)) (x : Nat) :
    ∀ w, w < t + 2 + C.gates.length →
      val (t + q) (reCirc t q C) (sig t q w) x = val t C w (x % 2 ^ t) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases h1 : w < t
    · rw [show sig t q w = w from by simp [sig, h1], val_lt_t (by omega), val_lt_t h1,
        Nat.testBit_mod_two_pow]
      simp [h1]
    · by_cases h2 : w = t
      · subst h2
        rw [show sig w q w = w + q from by simp [sig], val_t, val_t]
      · by_cases h3 : w = t + 1
        · subst h3
          rw [show sig t q (t + 1) = t + q + 1 from by unfold sig; split_ifs <;> omega, val_t_succ, val_t_succ]
        · obtain ⟨j, rfl⟩ : ∃ j, w = t + 2 + j := ⟨w - (t + 2), by omega⟩
          have hj : j < C.gates.length := by omega
          have hj' : j < (reCirc t q C).size := by simpa [reCirc, Circuit.size] using hj
          rw [show sig t q (t + 2 + j) = t + q + 2 + j from by unfold sig; split_ifs <;> omega,
            val_gate hRB' hj' x, val_gate hRB (by simpa [Circuit.size] using hj) (x % 2 ^ t),
            reCirc_gateAt t q C hj]
          simp only [reGate, List.map_map]
          congr 1
          apply List.map_congr_left
          intro i hi
          have hlt := hRB j hj i hi
          simp only [Function.comp]
          exact ih i (by omega) (by omega)

lemma count_upper_core {q k t bd : Nat} (hk : k ≤ 2 ^ t)
    (inst : Fintype (Fin k → Fin q → Bool))
    (d2 : DecidablePred (fun f : Fin k → Fin q → Bool => Fits q k t f bd)) :
    ((@Finset.univ _ inst).filter (fun f => Fits q k t f bd)).card ≤
      (t + q + 2) + (bd + 4 * 2 ^ (q + q)) *
        (27 ^ (bd + 4 * 2 ^ (q + q)) *
          (t + q + 2 + (bd + 4 * 2 ^ (q + q))) ^ (bd + 4 * 2 ^ (q + q) + 1)) := by
  have hA_pos : 0 < bd + 4 * 2 ^ (q + q) := by positivity
  have hbound := card_computable_le (k := 2 ^ (t + q)) (t := t + q) hA_pos
  refine le_trans ?_ hbound
  have hx : ∀ (a : Fin k) (j : Fin q), 2 ^ j.val * 2 ^ t + a.val < 2 ^ (t + q) := by
    intro a j
    have ha : a.val < 2 ^ t := lt_of_lt_of_le a.isLt hk
    have hjq : 2 ^ j.val < 2 ^ q := Nat.pow_lt_pow_right (by omega) j.isLt
    have : (2 ^ j.val + 1) * 2 ^ t ≤ 2 ^ q * 2 ^ t := Nat.mul_le_mul_right _ hjq
    rw [Nat.pow_add, Nat.mul_comm (2 ^ t)]
    rw [Nat.add_mul] at this
    omega
  have key : ∀ f : Fin k → Fin q → Bool, Fits q k t f bd →
      ∃ F : Fin (2 ^ (t + q)) → Bool,
        (∃ C : Circuit, (FanInTwo C ∧ ReadsBack (t + q + 2) C) ∧
          C.size ≤ bd + 4 * 2 ^ (q + q) ∧ ∃ i : Fin (t + q + 2 + C.size),
            (fun a : Fin (2 ^ (t + q)) =>
              (C.wires (List.ofFn (fun j : Fin (t + q) => a.val.testBit j.val) ++
                [false, true])).getD i.val false) = F) ∧
        ∀ (a : Fin k) (j : Fin q), F ⟨2 ^ j.val * 2 ^ t + a.val, hx a j⟩ = f a j := by
    rintro f ⟨C, hF, hRB, hsz, htap⟩
    choose tap htapv using htap
    obtain ⟨hF', hRB'⟩ := reCirc_legal (q := q) hF hRB
    let B₀ : Bld (t + q) := Bld.ofLegal (reCirc t q C) ⟨hF', hRB'⟩
    have hlen0 : B₀.gates.length = C.gates.length := by simp [B₀, Bld.ofLegal, reCirc]
    let ws : Fin (q + q) → Nat :=
      Fin.addCases (fun j => t + j.val) (fun j => sig t q (tap j).val)
    have hws : ∀ i, ws i < t + q + 2 + B₀.gates.length := by
      intro i
      refine Fin.addCases (fun e => ?_) (fun e => ?_) i
      · simp only [ws, Fin.addCases_left]; have := e.isLt; omega
      · simp only [ws, Fin.addCases_right]
        have := (tap e).isLt
        simp only [Circuit.size] at this
        unfold sig; split_ifs <;> omega
    let G : (Fin (q + q) → Bool) → Bool := fun y =>
      decide (∃ j : Fin q, y (Fin.castAdd q j) = true ∧ y (Fin.natAdd q j) = true)
    rcases build_fun (q + q) B₀ ws hws G with ⟨B, w, he, hs, hw, hv⟩
    refine ⟨fun a => val (t + q) B.toCircuit w a.val, ⟨B.toCircuit, B.legal, ?_, ⟨w, hw⟩, rfl⟩, ?_⟩
    · have : B.toCircuit.size = B.gates.length := rfl
      simp only [Circuit.size] at hsz
      omega
    · intro a j
      have ha : a.val < 2 ^ t := lt_of_lt_of_le a.isLt hk
      obtain ⟨hmod, -, -, hhigh⟩ := testBit_block_add t a.val (2 ^ j.val) ha
      show val (t + q) B.toCircuit w (2 ^ j.val * 2 ^ t + a.val) = f a j
      rw [hv]
      have h1 : ∀ j' : Fin q, val (t + q) B₀.toCircuit (ws (Fin.castAdd q j'))
          (2 ^ j.val * 2 ^ t + a.val) = decide (j.val = j'.val) := by
        intro j'
        simp only [ws, Fin.addCases_left]
        rw [val_lt_t (by have := j'.isLt; omega), hhigh j'.val, Nat.testBit_two_pow]
      have h2 : ∀ j' : Fin q, val (t + q) B₀.toCircuit (ws (Fin.natAdd q j'))
          (2 ^ j.val * 2 ^ t + a.val) = f a j' := by
        intro j'
        simp only [ws, Fin.addCases_right]
        have := reCirc_val hRB hRB' (2 ^ j.val * 2 ^ t + a.val) (tap j').val
          (by have := (tap j').isLt; simpa [Circuit.size] using this)
        rw [hmod] at this
        show val (t + q) (reCirc t q C) _ _ = _
        rw [this]
        exact htapv j' a
      simp only [G, h1, h2]
      cases hfa : f a j with
      | false =>
        simp only [decide_eq_false_iff_not, not_exists, not_and, decide_eq_true_eq]
        intro j' hjj'
        have : j = j' := Fin.ext hjj'
        subst this
        simp [hfa]
      | true =>
        simp only [decide_eq_true_eq]
        exact ⟨j, rfl, hfa⟩
  let Φ : (Fin k → Fin q → Bool) → (Fin (2 ^ (t + q)) → Bool) := fun f =>
    if h : Fits q k t f bd then Classical.choose (key f h) else fun _ => false
  apply Finset.card_le_card_of_injOn Φ
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_setOf_eq] at hf
    simp only [Φ, dif_pos hf]
    have := (Classical.choose_spec (key f hf)).1
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact this
  · intro f1 h1 f2 h2 h
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_setOf_eq] at h1 h2
    simp only [Φ, dif_pos h1, dif_pos h2] at h
    funext a j
    rw [← (Classical.choose_spec (key f1 h1)).2 a j, ← (Classical.choose_spec (key f2 h2)).2 a j, h]

end PEqualNP.Outside.L_lib_1974

namespace PEqualNP.Outside.L_lib_1974

lemma lupCost_le {N p q s : Nat} (hs : 0 < s) (hps : p + s = q) (hN : N ≤ 2 ^ (p + q)) :
    lupCost N p q s ≤ N / s + 8 * 2 ^ q := by
  unfold lupCost
  have hPS : 2 ^ p * 2 ^ s = 2 ^ q := by rw [← Nat.pow_add, hps]
  rw [Nat.pow_add] at hN
  have hP : 0 < 2 ^ p := Nat.two_pow_pos p
  have hS : 0 < 2 ^ s := Nat.two_pow_pos s
  have hQ : 0 < 2 ^ q := Nat.two_pow_pos q
  generalize 2 ^ p = P at *
  generalize 2 ^ s = S at *
  generalize 2 ^ q = Q at *
  have hPQ : P ≤ Q := by nlinarith
  have hR1 : (N + Q - 1) / Q ≤ P := by
    have e : (P + 1) * Q = P * Q + Q := by ring
    have : (N + Q - 1) / Q < P + 1 := (Nat.div_lt_iff_lt_mul hQ).2 (by rw [e]; omega)
    omega
  have hRQ : (N + Q - 1) / Q * Q ≤ N + Q - 1 := Nat.div_mul_le_self _ _
  generalize (N + Q - 1) / Q = R at *
  have hns_s : (R + s - 1) / s * s ≤ R + s - 1 := Nat.div_mul_le_self _ _
  have hnsR : (R + s - 1) / s ≤ R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · rw [h, Nat.zero_add, Nat.div_eq_of_lt (by omega)]
    · apply Nat.div_le_of_le_mul
      obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      have e : (s' + 1) * (R' + 1) = s' * R' + s' + R' + 1 := by ring
      rw [e]; omega
  generalize (R + s - 1) / s = ns at *
  have hQns : Q * ns ≤ N / s + Q := by
    have h1 : Q * ns ≤ (N + Q * s) / s := by
      rw [Nat.le_div_iff_mul_le hs]
      have h2 : Q * (ns * s) ≤ Q * (R + s - 1) := Nat.mul_le_mul_left Q hns_s
      have h3 : Q * (R + s - 1) + Q = Q * R + Q * s := by
        have : R + s - 1 + 1 = R + s := by omega
        calc Q * (R + s - 1) + Q = Q * (R + s - 1 + 1) := by ring
          _ = Q * R + Q * s := by rw [this]; ring
      have e4 : Q * ns * s = Q * (ns * s) := by ring
      have e5 : R * Q = Q * R := by ring
      rw [e4]; rw [e5] at hRQ
      omega
    rwa [Nat.add_mul_div_right _ _ hs] at h1
  have hnsS : ns * S ≤ Q := by
    calc ns * S ≤ P * S := Nat.mul_le_mul_right S (le_trans hnsR hR1)
      _ = Q := hPS
  nlinarith

lemma log_small (C : Nat) : ∀ t, C * (2 * C + 5) + 1 ≤ t → C * (Nat.log2 t + 1) ≤ t := by
  intro t ht
  have ht0 : t ≠ 0 := by omega
  have hpow : 2 ^ Nat.log2 t ≤ t := Nat.log2_self_le ht0
  generalize Nat.log2 t = u at *
  by_cases hu : u ≤ 2 * C + 4
  · have : C * (u + 1) ≤ C * (2 * C + 5) := Nat.mul_le_mul_left C (by omega)
    omega
  · have h4 : 4 ≤ u := by omega
    have hsq := sq_le_two_pow u h4
    nlinarith

lemma Qp_bound {t b L : Nat} (hL : t < 2 ^ L) (h : b + 3 * L ≤ t) :
    2 ^ (t - b - 3 * L) * t ^ 3 ≤ 2 ^ t := by
  have h1 : t ^ 3 ≤ 2 ^ (3 * L) := by
    calc t ^ 3 ≤ (2 ^ L) ^ 3 := Nat.pow_le_pow_left (le_of_lt hL) 3
      _ = 2 ^ (3 * L) := by rw [← Nat.pow_mul, Nat.mul_comm]
  calc 2 ^ (t - b - 3 * L) * t ^ 3 ≤ 2 ^ (t - b - 3 * L) * 2 ^ (3 * L) := Nat.mul_le_mul_left _ h1
    _ = 2 ^ (t - b) := by rw [← Nat.pow_add]; congr 1; omega
    _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)

lemma G1 {t k d kd c D Qp : Nat} (ht : 1 ≤ t) (hQ1 : 1 ≤ Qp) (hQ : Qp * t ^ 3 ≤ 2 * k)
    (hk : k ≤ 2 * d * kd) (hT : 2 * d * (64 + 32 * D + 256 * c) ≤ t) :
    16 * t * (t + c * (8 * Qp) + D + 1) ≤ kd := by
  have h3 : t ^ 3 ≤ 2 * k := le_trans (Nat.le_mul_of_pos_left _ hQ1) hQ
  have h23 : t ^ 2 ≤ t ^ 3 := Nat.pow_le_pow_right ht (by omega)
  have h2 : t ^ 2 ≤ 2 * k := le_trans h23 h3
  have hQ2 : Qp * t ^ 2 ≤ 2 * k := le_trans (Nat.mul_le_mul_left Qp h23) hQ
  have key : 16 * t * (t + c * (8 * Qp) + D + 1) * t ≤ kd * t := by
    calc 16 * t * (t + c * (8 * Qp) + D + 1) * t
        = 16 * t ^ 3 + 128 * c * (Qp * t ^ 2) + 16 * (D + 1) * t ^ 2 := by ring
      _ ≤ 16 * (2 * k) + 128 * c * (2 * k) + 16 * (D + 1) * (2 * k) := by gcongr
      _ = (64 + 32 * D + 256 * c) * k := by ring
      _ ≤ (64 + 32 * D + 256 * c) * (2 * d * kd) := Nat.mul_le_mul_left _ hk
      _ = (2 * d * (64 + 32 * D + 256 * c)) * kd := by ring
      _ ≤ t * kd := Nat.mul_le_mul_right _ hT
      _ = kd * t := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right key (by omega)

lemma arith1 {t s δ H n1 c E1 kd N : Nat} (hs : s + δ = t) (hs_pos : 0 < s)
    (e1 : 4 * n1 ≤ kd) (e2 : 8 * (c + s * E1) ≤ kd) (e3 : 16 * (δ * (H + kd)) ≤ t * kd)
    (hcN : c * N ≤ H + n1 + c) :
    E1 + c * (N / s) ≤ (H + kd) / t := by
  have ht : 0 < t := by omega
  rw [Nat.le_div_iff_mul_le ht]
  have h1 : c * (N / s) ≤ (H + n1 + c) / s :=
    le_trans (Nat.mul_div_le_mul_div_assoc _ _ _) (Nat.div_le_div_right hcN)
  have h2 : (H + n1 + c) / s * s ≤ H + n1 + c := Nat.div_mul_le_self _ _
  generalize (H + n1 + c) / s = Xs at *
  refine le_trans (Nat.mul_le_mul_right t (Nat.add_le_add_left h1 E1)) ?_
  refine Nat.le_of_mul_le_mul_left (?_ : s * ((E1 + Xs) * t) ≤ s * (H + kd)) hs_pos
  subst hs
  have hA := Nat.mul_le_mul_right (s + δ) h2
  have e12 : 8 * (s * E1 + n1 + c) ≤ 3 * kd := by omega
  have hB := Nat.mul_le_mul_right (s + δ) e12
  nlinarith [Nat.zero_le (δ * kd), Nat.zero_le (s * kd)]

end PEqualNP.Outside.L_lib_1974

namespace PEqualNP.Outside.L_lib_1974

open Classical
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

lemma pow_facts {nA Bq c : Nat} (hlow : 2 ^ (c - 1) ≤ nA ^ Bq) (N : Nat) :
    2 ^ ((c - 1) * N) ≤ nA ^ (N * Bq) := by
  rw [Nat.pow_mul, Nat.mul_comm N Bq, Nat.pow_mul]
  exact Nat.pow_le_pow_left hlow N

lemma clog_facts (nA Bq : Nat) (h : 1 ≤ nA) :
    nA ^ Bq ≤ 2 ^ Nat.clog 2 (nA ^ Bq) ∧ 2 ^ (Nat.clog 2 (nA ^ Bq) - 1) ≤ nA ^ Bq := by
  refine ⟨Nat.le_pow_clog (by omega) _, ?_⟩
  by_cases h1 : 1 < nA ^ Bq
  · exact le_of_lt (Nat.pow_pred_clog_lt_self 2 h1)
  · rw [Nat.clog_of_right_le_one (by omega)]
    exact Nat.one_le_pow _ _ h

lemma pred_mul (c n : Nat) : c * n ≤ (c - 1) * n + n := by
  rcases Nat.eq_zero_or_pos c with h | h
  · rw [h]; simp
  · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    simp [Nat.add_mul]

lemma main (q : Nat) (A : Finset (Fin q → Bool)) (hA : A.Nonempty) (p a d : Nat)
    (_ha : 0 < a) (hd : 0 < d) :
    ∃ K : Nat, ∀ k t : Nat, K ≤ k → 2 ^ (t - 1) < k → k ≤ 2 ^ t →
      ∀ (inst : Fintype (Fin k → Fin q → Bool))
        (d1 : DecidablePred (fun f : Fin k → Fin q → Bool => ∀ i, f i ∈ A))
        (d2 : ∀ bd, DecidablePred (fun f : Fin k → Fin q → Bool => Fits q k t f bd)),
      (∀ f : Fin k → Fin q → Bool, (∀ i, f i ∈ A) →
        Fits q k t f ((Nat.log2 (A.card ^ k) + k / d) / t)) ∧
      min (p * k / a) (Nat.log2 (A.card ^ k)) ≤
        Nat.log2 ((@Finset.filter _ (fun f => Fits q k t f (p * k / (a * t))) (d2 _)
          (@Finset.filter _ (fun f => ∀ i, f i ∈ A) d1 (@Finset.univ _ inst))).card) + k / d ∧
      Nat.log2 ((@Finset.filter _ (fun f => Fits q k t f (p * k / (a * t))) (d2 _)
          (@Finset.filter _ (fun f => ∀ i, f i ∈ A) d1 (@Finset.univ _ inst))).card) ≤
        min (p * k / a) (Nat.log2 (A.card ^ k)) + k / d := by
  obtain ⟨s0, hs0⟩ := hA
  have hnA : 1 ≤ A.card := Finset.card_pos.2 ⟨s0, hs0⟩
  have hnAq : A.card ≤ 2 ^ q := by
    have := Finset.card_le_univ A
    simpa using this
  generalize hnAdef : A.card = nA at *
  obtain ⟨b, hb_def⟩ : ∃ b, b = 4 * d := ⟨_, rfl⟩
  have hBq : 4 * d ≤ 2 ^ b := by rw [hb_def]; exact le_of_lt Nat.lt_two_pow_self
  obtain ⟨hc_up, hc_low⟩ := clog_facts nA (2 ^ b) hnA
  generalize Nat.clog 2 (nA ^ 2 ^ b) = c at *
  obtain ⟨D, hD⟩ : ∃ D, D = q * (4 * 2 ^ (c + b)) := ⟨_, rfl⟩
  obtain ⟨D2, hD2⟩ : ∃ D2, D2 = 4 * 2 ^ (q + q) := ⟨_, rfl⟩
  obtain ⟨M1, hM1⟩ : ∃ M1, M1 = 16 * (2 * q * d + 1) + 8 * p * d + 1 := ⟨_, rfl⟩
  obtain ⟨X1, hX1⟩ : ∃ X, X = (12 * M1) * (2 * (12 * M1) + 5) + 1 := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X, X = 2 * (M1 * b) := ⟨_, rfl⟩
  obtain ⟨X3, hX3⟩ : ∃ X, X = 2 * d * (64 + 32 * D + 256 * c) := ⟨_, rfl⟩
  obtain ⟨X4, hX4⟩ : ∃ X, X = 20 * p * d := ⟨_, rfl⟩
  refine ⟨2 ^ (X1 + X2 + X3 + X4 + D2 + q + d + 10), fun k t hK hlo hhi inst d1 d2 => ?_⟩
  have htT : X1 + X2 + X3 + X4 + D2 + q + d + 10 ≤ t :=
    (Nat.pow_le_pow_iff_right (by omega)).1 (le_trans hK hhi)
  have ht1 : 1 ≤ t := by omega
  have hkd_lt : d < k := by
    have : X1 + X2 + X3 + X4 + D2 + q + d + 10 < 2 ^ (X1 + X2 + X3 + X4 + D2 + q + d + 10) :=
      Nat.lt_two_pow_self
    omega

  have hL : t < 2 ^ (Nat.log2 t + 1) := Nat.lt_log2_self
  have hlog : (12 * M1) * (Nat.log2 t + 1) ≤ t := log_small (12 * M1) t (by omega)
  generalize Nat.log2 t + 1 = L at *
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = b + 6 * L := ⟨_, rfl⟩
  have hMδ : M1 * δ ≤ t := by
    have e : M1 * δ = M1 * b + 6 * (M1 * L) := by rw [hδ]; ring
    have e' : 12 * M1 * L = 12 * (M1 * L) := by ring
    omega
  have hM17 : 17 ≤ M1 := by
    have : 0 ≤ 2 * q * d := Nat.zero_le _
    have : 0 ≤ 8 * p * d := Nat.zero_le _
    omega
  have Fa : δ + 1 ≤ t := by
    have : 17 * δ ≤ M1 * δ := Nat.mul_le_mul_right _ hM17
    omega
  have Fb : 16 * (2 * q * d + 1) * δ ≤ t :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hMδ
  have Fc : 8 * p * d * δ ≤ t :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hMδ
  obtain ⟨s, hs⟩ : ∃ s, s + δ = t := ⟨t - δ, by omega⟩
  have hs_pos : 0 < s := by omega
  have hps : 3 * L + s = t - b - 3 * L := by omega
  have hpq : 3 * L + (t - b - 3 * L) = t - b := by omega
  have hQp : 2 ^ (t - b - 3 * L) * t ^ 3 ≤ 2 ^ t := Qp_bound hL (by omega)
  have hQ1 : 1 ≤ 2 ^ (t - b - 3 * L) := Nat.one_le_two_pow
  generalize hQpdef : 2 ^ (t - b - 3 * L) = Qp at *
  have h2t : 2 ^ t ≤ 2 * k := by
    have : 2 ^ t = 2 * 2 ^ (t - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    omega
  have hkd1 : 1 ≤ k / d := (Nat.one_le_div_iff hd).2 (le_of_lt hkd_lt)
  have hk_kd : k ≤ 2 * d * (k / d) := by
    have h1 := Nat.lt_mul_div_succ k hd
    have h2 : d * (k / d + 1) = d * (k / d) + d := by ring
    have h3 : d * 1 ≤ d * (k / d) := Nat.mul_le_mul_left d hkd1
    have h4 : 2 * d * (k / d) = d * (k / d) + d * (k / d) := by ring
    omega
  have hkd_le : k / d ≤ k := Nat.div_le_self _ _
  have hB_pos : 0 < 2 ^ b := Nat.two_pow_pos b
  have hn1B : k / 2 ^ b * 2 ^ b ≤ k := Nat.div_mul_le_self _ _
  have e1 : 4 * (k / 2 ^ b) ≤ k / d := by
    rw [Nat.le_div_iff_mul_le hd]
    have h1 : k / 2 ^ b * (4 * d) ≤ k / 2 ^ b * 2 ^ b := Nat.mul_le_mul_left _ hBq
    have h2 : 4 * (k / 2 ^ b) * d = k / 2 ^ b * (4 * d) := by ring
    omega
  generalize k / d = kd at *
  have hG1 : 16 * t * (t + c * (8 * Qp) + D + 1) ≤ kd :=
    G1 ht1 hQ1 (le_trans hQp h2t) hk_kd (by omega)
  obtain ⟨E1, hE1⟩ : ∃ E1, E1 = t + c * (8 * Qp) + D := ⟨_, rfl⟩
  rw [← hE1] at hG1
  have hcE : c ≤ E1 := by
    have : c * 1 ≤ c * (8 * Qp) := Nat.mul_le_mul_left c (by omega)
    omega
  have htE : t ≤ E1 := by omega
  have hG1' : 16 * (t * E1) + 16 * t ≤ kd := by
    have : 16 * t * (E1 + 1) = 16 * (t * E1) + 16 * t := by ring
    omega
  have htt : t * t ≤ t * E1 := Nat.mul_le_mul_left t htE

  have hbt : b ≤ t := by omega
  have ht0 : 0 < t := by omega
  have h2bt : 2 ^ b * 2 ^ (t - b) = 2 ^ t := by rw [← Nat.pow_add]; congr 1; omega
  have hn1B' : k < 2 ^ b * (k / 2 ^ b + 1) := Nat.lt_mul_div_succ k hB_pos
  have hn1_le : k / 2 ^ b ≤ 2 ^ (t - b) :=
    Nat.div_le_of_le_mul (by rw [h2bt]; exact hhi)
  have hc_upA : A.card ^ 2 ^ b ≤ 2 ^ c := by rw [hnAdef]; exact hc_up
  have hpk_pos : nA ^ k ≠ 0 := (pow_pos hnA k).ne'
  have hH1 : (c - 1) * (k / 2 ^ b) ≤ Nat.log2 (nA ^ k) := by
    rw [Nat.le_log2 hpk_pos]
    exact le_trans (pow_facts hc_low _) (Nat.pow_le_pow_right hnA hn1B)
  have hH2 : Nat.log2 (nA ^ k) ≤ c * (k / 2 ^ b + 1) := by
    have : Nat.log2 (nA ^ k) < c * (k / 2 ^ b + 1) + 1 := by
      rw [Nat.log2_lt hpk_pos]
      calc nA ^ k ≤ nA ^ (2 ^ b * (k / 2 ^ b + 1)) := Nat.pow_le_pow_right hnA (le_of_lt hn1B')
        _ = (nA ^ 2 ^ b) ^ (k / 2 ^ b + 1) := Nat.pow_mul _ _ _
        _ ≤ (2 ^ c) ^ (k / 2 ^ b + 1) := Nat.pow_le_pow_left hc_up _
        _ = 2 ^ (c * (k / 2 ^ b + 1)) := (Nat.pow_mul _ _ _).symm
        _ < 2 ^ (c * (k / 2 ^ b + 1) + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hH3 : Nat.log2 (nA ^ k) ≤ q * k := by
    have : Nat.log2 (nA ^ k) < q * k + 1 := by
      rw [Nat.log2_lt hpk_pos]
      calc nA ^ k ≤ (2 ^ q) ^ k := Nat.pow_le_pow_left hnAq _
        _ = 2 ^ (q * k) := (Nat.pow_mul _ _ _).symm
        _ < 2 ^ (q * k + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  generalize hHdef : Nat.log2 (nA ^ k) = H at *
  generalize hn1def : k / 2 ^ b = n1 at *
  have e2 : 8 * (c + s * E1) ≤ kd := by
    have h1 : s * E1 ≤ t * E1 := Nat.mul_le_mul_right _ (by omega)
    have h2 : 1 * E1 ≤ t * E1 := Nat.mul_le_mul_right _ ht1
    omega
  have e3 : 16 * (δ * (H + kd)) ≤ t * kd := by
    have h1 : H + kd ≤ (2 * q * d + 1) * kd := by
      have h2 : q * k ≤ q * (2 * d * kd) := Nat.mul_le_mul_left q hk_kd
      have h3 : (2 * q * d + 1) * kd = q * (2 * d * kd) + kd := by ring
      omega
    calc 16 * (δ * (H + kd)) ≤ 16 * (δ * ((2 * q * d + 1) * kd)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
      _ = (16 * (2 * q * d + 1) * δ) * kd := by ring
      _ ≤ t * kd := Nat.mul_le_mul_right _ Fb

  have part1 : ∀ f : Fin k → Fin q → Bool, (∀ i, f i ∈ A) → Fits q k t f ((H + kd) / t) := by
    intro f hf
    obtain ⟨N1, hN1def⟩ : ∃ N1, N1 = (k + 2 ^ b - 1) / 2 ^ b := ⟨_, rfl⟩
    have hN1a : N1 ≤ n1 + 1 := by
      have : N1 < n1 + 2 := by
        rw [hN1def, Nat.div_lt_iff_lt_mul hB_pos]
        have e : (n1 + 2) * 2 ^ b = 2 ^ b * (n1 + 1) + 2 ^ b := by ring
        omega
      omega
    have hN1b : k ≤ N1 * 2 ^ b := by
      have h := Nat.lt_mul_div_succ (k + 2 ^ b - 1) hB_pos
      rw [← hN1def] at h
      have e : 2 ^ b * (N1 + 1) = N1 * 2 ^ b + 2 ^ b := by ring
      omega
    have hN1c : N1 ≤ 2 ^ (t - b) := by
      have : N1 < 2 ^ (t - b) + 1 := by
        rw [hN1def, Nat.div_lt_iff_lt_mul hB_pos]
        have e : (2 ^ (t - b) + 1) * 2 ^ b = 2 ^ b * 2 ^ (t - b) + 2 ^ b := by ring
        omega
      omega
    obtain ⟨Bd, taps, hsz, htap⟩ := table_circuit (N := N1) (p' := 3 * L)
      (q' := t - b - 3 * L) (s := s) A hhi hbt hc_upA hpq hs_pos hN1c s0 hs0 f hf
      (fun i hi => absurd i.isLt (by omega))
    have hlup : lupCost N1 (3 * L) (t - b - 3 * L) s ≤ N1 / s + 8 * Qp := by
      have := lupCost_le (N := N1) hs_pos hps (by rw [hpq]; exact hN1c)
      rwa [hQpdef] at this
    refine fits_of_bld Bd taps ?_ htap
    have hcN : c * N1 ≤ H + n1 + c := by
      have h1 : c * N1 ≤ c * (n1 + 1) := Nat.mul_le_mul_left c hN1a
      have h2 := pred_mul c n1
      have h3 : c * (n1 + 1) = c * n1 + c := by ring
      omega
    have hfin := arith1 (N := N1) hs hs_pos e1 e2 e3 hcN
    have h4 : c * lupCost N1 (3 * L) (t - b - 3 * L) s ≤ c * (N1 / s) + c * (8 * Qp) := by
      have := Nat.mul_le_mul_left c hlup
      rwa [Nat.mul_add] at this
    rw [← hD] at hsz
    omega

  obtain ⟨bud, hbud⟩ : ∃ bud, bud = p * k / (a * t) := ⟨_, rfl⟩
  have hbud' : bud = p * k / a / t := by rw [hbud, Nat.div_div_eq_div_mul]
  have hbud_t : bud * t ≤ p * k / a := by rw [hbud']; exact Nat.div_mul_le_self _ _
  have hbud_lt : p * k / a < (bud + 1) * t := by
    rw [← Nat.div_lt_iff_lt_mul ht0, ← hbud']; omega
  have hbudt_pk : bud * t ≤ p * k := le_trans hbud_t (Nat.div_le_self _ _)
  have e4 : 4 * (δ * bud) ≤ kd := by
    have key : 4 * (δ * bud) * t ≤ kd * t := by
      calc 4 * (δ * bud) * t = 4 * δ * (bud * t) := by ring
        _ ≤ 4 * δ * (p * k) := Nat.mul_le_mul_left _ hbudt_pk
        _ ≤ 4 * δ * (p * (2 * d * kd)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk_kd)
        _ = (8 * p * d * δ) * kd := by ring
        _ ≤ t * kd := Nat.mul_le_mul_right _ Fc
        _ = kd * t := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right key ht0
  have e5 : 10 * bud ≤ kd := by
    have key : 10 * bud * t ≤ kd * t := by
      calc 10 * bud * t = 10 * (bud * t) := by ring
        _ ≤ 10 * (p * k) := Nat.mul_le_mul_left _ hbudt_pk
        _ ≤ 10 * (p * (2 * d * kd)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk_kd)
        _ = (20 * p * d) * kd := by ring
        _ ≤ t * kd := Nat.mul_le_mul_right _ (by omega)
        _ = kd * t := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right key ht0
  rw [← hbud]
  obtain ⟨cnt, hcnt⟩ : ∃ cnt, cnt = (@Finset.filter _ (fun f => Fits q k t f bud) (d2 _)
      (@Finset.filter _ (fun f => ∀ i, f i ∈ A) d1 (@Finset.univ _ inst))).card := ⟨_, rfl⟩
  rw [← hcnt]
  have hlow : ∀ N, N ≤ n1 → E1 + c * (N / s) ≤ bud → 2 ^ ((c - 1) * N) ≤ cnt := by
    intro N hN hsize
    have hNB : N * 2 ^ b ≤ k := le_trans (Nat.mul_le_mul_right _ hN) hn1B
    have hfit : ∀ f : Fin k → Fin q → Bool, (∀ i, f i ∈ A) →
        (∀ i : Fin k, N * 2 ^ b ≤ i.val → f i = s0) → Fits q k t f bud := by
      intro f hf htail
      obtain ⟨Bd, taps, hsz, htap⟩ := table_circuit (N := N) (p' := 3 * L)
        (q' := t - b - 3 * L) (s := s) A hhi hbt hc_upA hpq hs_pos (le_trans hN hn1_le)
        s0 hs0 f hf htail
      have hlup : lupCost N (3 * L) (t - b - 3 * L) s ≤ N / s + 8 * Qp := by
        have := lupCost_le (N := N) hs_pos hps (by rw [hpq]; exact le_trans hN hn1_le)
        rwa [hQpdef] at this
      refine fits_of_bld Bd taps ?_ htap
      have h4 : c * lupCost N (3 * L) (t - b - 3 * L) s ≤ c * (N / s) + c * (8 * Qp) := by
        have := Nat.mul_le_mul_left c hlup
        rwa [Nat.mul_add] at this
      rw [← hD] at hsz
      omega
    have := count_lower_core A s0 hs0 hNB inst d1 (d2 bud) hfit
    rw [← hcnt, hnAdef] at this
    exact le_trans (pow_facts hc_low N) this
  have part2 : min (p * k / a) H ≤ Nat.log2 cnt + kd := by
    by_cases hc0 : c = 0
    · have hH0 : H = 0 := by rw [hc0] at hH2; simpa using hH2
      omega
    by_cases hbE : bud < E1
    · have h1 : (bud + 1) * t ≤ E1 * t := Nat.mul_le_mul_right t hbE
      have h2 : E1 * t = t * E1 := Nat.mul_comm _ _
      omega
    · obtain ⟨Y, hY⟩ : ∃ Y, bud = E1 + Y := ⟨bud - E1, by omega⟩
      have hcpos : 0 < c := by omega
      obtain ⟨N, hNdef⟩ : ∃ N, N = min n1 (s * Y / c) := ⟨_, rfl⟩
      have hN1 : N ≤ n1 := by omega
      have hN2 : N ≤ s * Y / c := by omega
      have hcN : c * N ≤ s * Y := le_trans (Nat.mul_le_mul_left c hN2) (Nat.mul_div_le _ _)
      have hsz : E1 + c * (N / s) ≤ bud := by
        have h1 : c * (N / s) ≤ c * N / s := Nat.mul_div_le_mul_div_assoc _ _ _
        have h2 : c * N / s ≤ Y := Nat.div_le_of_le_mul hcN
        omega
      have hcnt2 := hlow N hN1 hsz
      have hcnt_ne : cnt ≠ 0 := by
        have : 0 < 2 ^ ((c - 1) * N) := Nat.two_pow_pos _
        omega
      have hLc : (c - 1) * N ≤ Nat.log2 cnt := (Nat.le_log2 hcnt_ne).2 hcnt2
      have hpm := pred_mul c N
      rcases le_total n1 (s * Y / c) with hcase | hcase
      · have hNn : N = n1 := by omega
        rw [hNn] at hLc hpm
        have h3 : c * (n1 + 1) = c * n1 + c := by ring
        omega
      · have hNn : N = s * Y / c := by omega
        have h3 : s * Y < c * (N + 1) := by rw [hNn]; exact Nat.lt_mul_div_succ _ hcpos
        have h4 : c * (N + 1) = c * N + c := by ring
        have h5 : (bud + 1) * t = s * Y + s * E1 + δ * bud + t := by rw [hY, ← hs]; ring
        omega
  have part3 : Nat.log2 cnt ≤ min (p * k / a) H + kd := by
    by_cases hcnt0 : cnt = 0
    · rw [hcnt0, Nat.log2_zero]; omega
    have hpow : 2 ^ Nat.log2 cnt ≤ cnt := Nat.log2_self_le hcnt0
    have hA1 : cnt ≤ nA ^ k := by
      have := count_le_pow A s0 hs0 (fun f => Fits q k t f bud) inst d1 (d2 bud)
      rw [← hcnt, hnAdef] at this; exact this
    have hLH : Nat.log2 cnt ≤ H := by
      rw [← hHdef, Nat.le_log2 hpk_pos]; exact le_trans hpow hA1
    have hA2 : cnt ≤ (t + q + 2) + (bud + D2) *
        (27 ^ (bud + D2) * (t + q + 2 + (bud + D2)) ^ (bud + D2 + 1)) := by
      have h1 := count_upper_core (q := q) (bd := bud) hhi inst (d2 bud)
      rw [← hD2] at h1
      refine le_trans ?_ h1
      rw [hcnt]
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.2
    obtain ⟨A', hA'⟩ : ∃ A', A' = bud + D2 := ⟨_, rfl⟩
    rw [← hA'] at hA2
    have hU : t + q + 2 + A' ≤ 2 ^ t := by omega
    have h27 : 27 ^ A' ≤ 2 ^ (5 * A') := by
      calc 27 ^ A' ≤ (2 ^ 5) ^ A' := Nat.pow_le_pow_left (by norm_num) _
        _ = 2 ^ (5 * A') := (Nat.pow_mul _ _ _).symm
    have hUp : (t + q + 2 + A') ^ (A' + 1) ≤ 2 ^ (t * (A' + 1)) := by
      calc (t + q + 2 + A') ^ (A' + 1) ≤ (2 ^ t) ^ (A' + 1) := Nat.pow_le_pow_left hU _
        _ = 2 ^ (t * (A' + 1)) := (Nat.pow_mul _ _ _).symm
    have hA'le : A' ≤ 2 ^ t := by omega
    have htq : t + q + 2 ≤ 2 ^ t := by omega
    have hbig : cnt ≤ 2 ^ (t + 5 * A' + t * (A' + 1) + 1) := by
      calc cnt ≤ (t + q + 2) + A' * (27 ^ A' * (t + q + 2 + A') ^ (A' + 1)) := hA2
        _ ≤ 2 ^ t + 2 ^ t * (2 ^ (5 * A') * 2 ^ (t * (A' + 1))) := by gcongr
        _ = 2 ^ t + 2 ^ (t + 5 * A' + t * (A' + 1)) := by
            rw [← Nat.pow_add, ← Nat.pow_add, Nat.add_assoc]
        _ ≤ 2 ^ (t + 5 * A' + t * (A' + 1)) + 2 ^ (t + 5 * A' + t * (A' + 1)) :=
            Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) (by omega)) _
        _ = 2 ^ (t + 5 * A' + t * (A' + 1) + 1) := by rw [Nat.pow_succ]; ring
    have hLe : Nat.log2 cnt ≤ t + 5 * A' + t * (A' + 1) + 1 :=
      (Nat.pow_le_pow_iff_right (by omega)).1 (le_trans hpow hbig)
    have h6 : t * (A' + 1) = bud * t + t * D2 + t := by rw [hA']; ring
    have h7 : t * D2 ≤ t * t := Nat.mul_le_mul_left t (by omega)
    omega
  exact ⟨part1, part2, part3⟩

end PEqualNP.Outside.L_lib_1974

theorem PEqualNP.Outside.L_lib_1974 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (q : Nat) (A : Finset (Fin q → Bool)), 0 < q → A.Nonempty →
  ∀ p a d : Nat, 0 < a → 0 < d → ∃ K : Nat, ∀ k t : Nat,
  K ≤ k → 2^(t-1) < k → k ≤ 2^t →
  let input := fun i : Fin k => List.ofFn (fun j : Fin t => i.val.testBit j.val) ++ [false,true]
  let tables := (Finset.univ : Finset (Fin k → Fin q → Bool)).filter (fun f => ∀ i, f i ∈ A)
  let fits := fun (f : Fin k → Fin q → Bool) (b : Nat) =>
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C ∧ C.size ≤ b ∧
      ∀ j : Fin q, ∃ w : Fin (t+2+C.size), ∀ i, (C.wires (input i)).getD w.val false = f i j
  let H := Nat.log2 (A.card^k)
  let m := min (p*k/a) H
  let L := Nat.log2 ((tables.filter (fun f => fits f (p*k/(a*t)))).card)
  (∀ f ∈ tables, fits f ((H+k/d)/t)) ∧ m ≤ L+k/d ∧ L ≤ m+k/d) := by
  intro q A hq hA p a d ha hd
  obtain ⟨K, hK⟩ := PEqualNP.Outside.L_lib_1974.main q A hA p a d ha hd
  refine ⟨K, fun k t h1 h2 h3 => ?_⟩
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro input tables fits H m L
  obtain ⟨k1, k2, k3⟩ := hK k t h1 h2 h3 inferInstance (fun f => Classical.propDecidable _)
    (fun bd f => Classical.propDecidable _)
  exact ⟨fun f hf => k1 f (Finset.mem_filter.1 hf).2, k2, k3⟩
