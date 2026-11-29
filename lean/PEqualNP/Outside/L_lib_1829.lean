import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1829_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open Classical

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


private lemma card_accepts_le {k t A : Nat} :
    let names := Fin 2 → Fin k → Bool
    let raw := fun r : Fin k => List.ofFn (fun i : Fin t => r.val.testBit i.val) ++ [false, true]
    let accepts := fun y : names => ∃ C : Circuit,
      FanInTwo C ∧ ReadsBack (t + 2) C ∧ C.size ≤ A ∧
      ∃ out : Fin 2 → Fin (t + 2 + C.size), ∀ i r,
        (C.wires (raw r)).getD (out i).val false = y i r
    ((Finset.univ : Finset names).filter accepts).card ≤
      9 * 27 ^ A * (t + 2 + A) ^ (A + 2) := by
  intro names raw accepts
  let U := t + 2 + A
  have hU_pos : 0 < U := by omega
  let Code := Fin 3 × Fin 3 × (Fin A → Fin 3 × Fin 3 × Fin 3) × (Fin (A + 2) → Fin U)
  let decCode (c : Code) : names := fun i r =>
    let x := raw r
    let ops := List.ofFn c.2.2.1
    let refs := List.ofFn (fun idx => (c.2.2.2 idx).val)
    let s1 := decSlot t x (decGate t x A) c.1 ops refs []
    let s2 := decSlot t x (decGate t x A) c.2.1 s1.1 s1.2.1 s1.2.2.1
    if i = 0 then s1.2.2.2.getD false else s2.2.2.2.getD false
  have hsub : (Finset.univ : Finset names).filter accepts ⊆ Finset.univ.image decCode := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨C, hFan, hRB, hsz, out, hout⟩
    have encWire : ∀ (w : Nat) (hw : w < t + 2 + C.size) (done : List Nat),
        done.Nodup → (∀ d ∈ done, d < C.size) →
        ∃ (tag : Fin 3) (done' : List Nat) (ops : List (Fin 3 × Fin 3 × Fin 3)) (refs : List Nat),
          (∃ newly, done' = done ++ newly ∧ newly.length = ops.length ∧ done'.Nodup ∧
            ∀ g ∈ done', g < C.size) ∧
          refs.length ≤ ops.length + 1 ∧
          (∀ r ∈ refs, r < t + 2 + done'.length) ∧
          (∀ x, x.length = t + 2 → ∀ ops_rest refs_rest fuel, ops.length ≤ fuel →
            decSlot t x (decGate t x fuel) tag (ops ++ ops_rest) (refs ++ refs_rest)
              (done.map (fun d => (C.wires x).getD (t + 2 + d) false)) =
            (ops_rest, refs_rest,
              done'.map (fun d => (C.wires x).getD (t + 2 + d) false),
              some ((C.wires x).getD w false))) := by
      intro w hw done hnd hall
      by_cases hlt : w < t + 2
      · refine ⟨1, done, [], [w], ⟨[], by simp, rfl, hnd, hall⟩, by simp, ?_, ?_⟩
        · intro r hr; rw [List.mem_singleton] at hr; subst hr; omega
        · intro x hx ops_rest refs_rest fuel _
          simp only [decSlot, List.nil_append, List.cons_append, Fin.val_one, hlt, ↓reduceIte]
          rw [wires_getD_input C x (by omega)]
      · set j := w - (t + 2)
        have hj : j < C.size := by omega
        by_cases hmem : j ∈ done
        · have hidx : done.idxOf j < done.length := List.idxOf_lt_length_iff.mpr hmem
          refine ⟨1, done, [], [t + 2 + done.idxOf j], ⟨[], by simp, rfl, hnd, hall⟩, by simp, ?_, ?_⟩
          · intro r hr; rw [List.mem_singleton] at hr; subst hr; omega
          · intro x hx ops_rest refs_rest fuel _
            have hnotlt : ¬ (t + 2 + done.idxOf j < t + 2) := by omega
            simp only [decSlot, List.nil_append, List.cons_append, Fin.val_one, hnotlt, ↓reduceIte]
            have hsub' : t + 2 + done.idxOf j - (t + 2) = done.idxOf j := by omega
            rw [hsub', list_getD_map_idxOf done (fun d => (C.wires x).getD (t + 2 + d) false) false hmem]
            have hw_eq : t + 2 + j = w := by omega
            rw [hw_eq]
        · have hspec := dfsGate_spec hFan hRB j hj done hnd hall hmem
          rcases hspec with ⟨⟨newly, hdone, hlen, _, _, hnd', hall'⟩, hrefs, hrbnd, hdec⟩
          set res := dfsGate t C hRB j hj done
          refine ⟨2, res.1, res.2.1, res.2.2, ⟨newly, hdone, hlen, hnd', hall'⟩, hrefs, hrbnd, ?_⟩
          intro x hx ops_rest refs_rest fuel hfuel
          simp only [decSlot, show (2 : Fin 3).val = 2 from rfl]
          rw [hdec x hx ops_rest refs_rest fuel hfuel]
          have hw_eq : t + 2 + j = w := by omega
          rw [hw_eq]
    rcases encWire (out 0).val (out 0).isLt [] List.nodup_nil (fun _ h => by simp at h) with
      ⟨tag0, done1, ops1, refs1, ⟨newly1, hdone1, hlen1, hnd1, hall1⟩, hrefs1, hrbnd1, hdec1⟩
    rcases encWire (out 1).val (out 1).isLt done1 hnd1 hall1 with
      ⟨tag1, done2, ops2, refs2, ⟨newly2, hdone2, hlen2, hnd2, hall2⟩, hrefs2, hrbnd2, hdec2⟩
    have hdone2_len : done2.length ≤ C.size := nodup_lt_length_le done2 hnd2 hall2
    have hops_len : (ops1 ++ ops2).length ≤ A := by
      have h1 : done1.length = ops1.length := by rw [hdone1]; simp [hlen1]
      have h2 : done2.length = done1.length + ops2.length := by rw [hdone2]; simp [hlen2]
      simp only [List.length_append]; omega
    have hrefs_len : (refs1 ++ refs2).length ≤ A + 2 := by
      simp only [List.length_append] at hops_len ⊢; omega
    have hrbndU : ∀ r ∈ refs1 ++ refs2, r < U := by
      intro r hr
      simp only [List.mem_append] at hr
      rcases hr with hr1 | hr2
      · have h1 := hrbnd1 r hr1
        have h2 : done1.length ≤ done2.length := by rw [hdone2]; simp
        omega
      · have h2 := hrbnd2 r hr2; omega
    rcases padList_props hU_pos (refs1 ++ refs2) (A + 2) hrefs_len hrbndU with ⟨refVec, refs_rest, href_eq⟩
    let opsAll := ops1 ++ ops2
    let opVec : Fin A → Fin 3 × Fin 3 × Fin 3 := fun idx =>
      if h : idx.val < opsAll.length then opsAll[idx.val] else (0, 0, 0)
    let ops_rest : List (Fin 3 × Fin 3 × Fin 3) := List.replicate (A - opsAll.length) (0, 0, 0)
    have hop_eq : List.ofFn opVec = opsAll ++ ops_rest := by
      have hops12 : ops1.length + ops2.length ≤ A := by rwa [List.length_append] at hops_len
      apply List.ext_getElem
      · simp [ops_rest, opsAll]; omega
      · intro i h1 h2
        simp only [List.getElem_ofFn, opVec]
        by_cases hi : i < opsAll.length
        · simp only [hi, ↓reduceDIte, List.getElem_append_left hi]
        · simp only [hi, ↓reduceDIte, List.getElem_append_right (by omega : opsAll.length ≤ i),
            ops_rest, List.getElem_replicate]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨(tag0, tag1, opVec, refVec), ?_⟩
    funext i r
    dsimp only [decCode]
    rw [hop_eq, href_eq]
    have hraw_len : (raw r).length = t + 2 := by simp [raw]
    have hops1_le : ops1.length ≤ A := by simp only [List.length_append] at hops_len; omega
    have hops2_le : ops2.length ≤ A := by simp only [List.length_append] at hops_len; omega
    have hd1 := hdec1 (raw r) hraw_len (ops2 ++ ops_rest) (refs2 ++ refs_rest) A hops1_le
    simp only [List.map_nil] at hd1
    have hd2 := hdec2 (raw r) hraw_len ops_rest refs_rest A hops2_le
    have hass1 : opsAll ++ ops_rest = ops1 ++ (ops2 ++ ops_rest) := by
      dsimp only [opsAll]; exact List.append_assoc ops1 ops2 ops_rest
    have hass2 : (refs1 ++ refs2) ++ refs_rest = refs1 ++ (refs2 ++ refs_rest) :=
      List.append_assoc refs1 refs2 refs_rest
    rw [hass1, hass2, hd1, hd2]
    fin_cases i
    · simp only [Option.getD_some]
      exact hout 0 r
    · simp only [Option.getD_some]
      exact hout 1 r
  calc ((Finset.univ : Finset names).filter accepts).card
      ≤ (Finset.univ.image decCode).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset Code).card := Finset.card_image_le
    _ = 9 * 27 ^ A * U ^ (A + 2) := by
        simp [Code, Fintype.card_prod, Fintype.card_pi, Finset.prod_const]
        ring

private lemma card_matches_eq {k : Nat} (S : Finset (Fin 2 × Fin k)) (y : Fin 2 → Fin k → Bool) :
    ((Finset.univ : Finset (Fin 2 → Fin k → Bool)).filter (fun x => ∀ z ∈ S, x z.1 z.2 = y z.1 z.2)).card =
      2 ^ (2 * k - S.card) := by
  let F := (Finset.univ : Finset (Fin 2 → Fin k → Bool)).filter (fun x => ∀ z ∈ S, x z.1 z.2 = y z.1 z.2)
  have h1 : F.card = Fintype.card {x : Fin 2 → Fin k → Bool // x ∈ F} := (Fintype.card_coe F).symm
  let e : {x : Fin 2 → Fin k → Bool // x ∈ F} ≃ ({z : Fin 2 × Fin k // z ∈ Sᶜ} → Bool) :=
    { toFun := fun x z => x.1 z.1.1 z.1.2
      invFun := fun g => ⟨fun i r => if h : (i, r) ∈ S then y i r else g ⟨(i, r), Finset.mem_compl.mpr h⟩, by
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        intro z hz
        simp only [hz, ↓reduceDIte]⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        funext i r
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        by_cases h : (i, r) ∈ S
        · simp only [h, ↓reduceDIte]; exact (hx (i, r) h).symm
        · simp only [h, ↓reduceDIte]
      right_inv := fun g => by
        funext ⟨⟨i, r⟩, hz⟩
        have hnot : (i, r) ∉ S := Finset.mem_compl.mp hz
        simp only [hnot, ↓reduceDIte] }
  rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_compl]
  simp [Fintype.card_prod]

private lemma q_pow_sub_le (x d : ℚ) (hx : 0 ≤ x) (hd : 0 ≤ d) (hxd : x + d ≤ 1) :
    ∀ n : Nat, (x + d) ^ n - x ^ n ≤ (n : ℚ) * d := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hx1 : x ≤ 1 := by linarith
    have hxn : x ^ n ≤ 1 := pow_le_one₀ hx hx1
    have hxd0 : 0 ≤ x + d := by linarith
    have hstep : (x + d) ^ (n + 1) - x ^ (n + 1) = (x + d) * ((x + d) ^ n - x ^ n) + d * x ^ n := by ring
    have hsub0 : 0 ≤ (x + d) ^ n - x ^ n := by
      have : x ^ n ≤ (x + d) ^ n := pow_le_pow_left₀ hx (by linarith) n
      linarith
    have h1 : (x + d) * ((x + d) ^ n - x ^ n) ≤ 1 * ((n : ℚ) * d) := by
      calc (x + d) * ((x + d) ^ n - x ^ n) ≤ 1 * ((x + d) ^ n - x ^ n) :=
            mul_le_mul_of_nonneg_right hxd hsub0
        _ ≤ 1 * ((n : ℚ) * d) := mul_le_mul_of_nonneg_left ih (by norm_num)
    have h2 : d * x ^ n ≤ d * 1 := mul_le_mul_of_nonneg_left hxn hd
    push_cast
    linarith

private lemma q_bernoulli (ε : ℚ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∀ n : Nat, 1 - (n : ℚ) * ε ≤ (1 - ε) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 0 ≤ 1 - ε := by linarith
    have h2 : (1 - (n : ℚ) * ε) * (1 - ε) ≤ (1 - ε) ^ n * (1 - ε) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : 0 ≤ (n : ℚ) * (ε * ε) := by positivity
    push_cast
    rw [pow_succ]
    linarith

private lemma q_one_add_pow_le (x : ℚ) (hx : 0 ≤ x) :
    ∀ n : Nat, (n : ℚ) * x ≤ 1 / 2 → (1 + x) ^ n ≤ 1 + 2 * (n : ℚ) * x := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hnx
    have hnx' : (n : ℚ) * x ≤ 1 / 2 := by push_cast at hnx; nlinarith
    have hih := ih hnx'
    have h1 : (1 + x) ^ (n + 1) ≤ (1 + 2 * (n : ℚ) * x) * (1 + x) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right hih (by linarith)
    have h2 : 2 * (n : ℚ) * x * x ≤ x := by nlinarith
    push_cast
    linarith

private lemma sum_bool_wt (q0 : ℚ) :
    ∑ b : Bool, (if b then (1 - q0) else q0) = 1 := by
  simp

private lemma sum_pi_wt_one {P : Nat} (q0 : ℚ) :
    ∑ φ : Fin P → Bool, ∏ j : Fin P, (if φ j then (1 - q0) else q0) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin P) (b : Bool) => if b then (1 - q0) else q0)]
  simp

private lemma sum_pi_wt_single {P : Nat} (q0 : ℚ) (j0 : Fin P) :
    ∑ φ : Fin P → Bool, (∏ j : Fin P, (if φ j then (1 - q0) else q0)) *
      (if φ j0 = false then 1 else 0) = q0 := by
  have hrew : ∀ φ : Fin P → Bool,
      (∏ j : Fin P, (if φ j then (1 - q0) else q0)) * (if φ j0 = false then 1 else 0) =
      ∏ j : Fin P, ((if φ j then (1 - q0) else q0) * (if j = j0 then (if φ j = false then 1 else 0) else 1)) := by
    intro φ
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_eq']
    simp
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun (j : Fin P) (b : Bool) =>
    (if b then (1 - q0) else q0) * (if j = j0 then (if b = false then 1 else 0) else 1))]
  have hterm : ∀ j : Fin P,
      ∑ b : Bool, ((if b then (1 - q0) else q0) * (if j = j0 then (if b = false then 1 else 0) else 1)) =
      if j = j0 then q0 else 1 := by
    intro j
    by_cases hj : j = j0
    · simp [hj]
    · simp [hj]
  simp_rw [hterm]
  rw [Finset.prod_ite_eq']
  simp

private lemma sum_pi_wt_pair {P : Nat} (q0 : ℚ) (j1 j2 : Fin P) :
    ∑ φ : Fin P → Bool, (∏ j : Fin P, (if φ j then (1 - q0) else q0)) *
      ((if φ j1 = false then 1 else 0) * (if φ j2 = false then 1 else 0)) =
      if j1 = j2 then q0 else q0 * q0 := by
  by_cases h12 : j1 = j2
  · subst h12
    simp only [↓reduceIte]
    have hrew : ∀ φ : Fin P → Bool,
        (if φ j1 = false then (1 : ℚ) else 0) * (if φ j1 = false then 1 else 0) =
        if φ j1 = false then 1 else 0 := by
      intro φ; cases φ j1 <;> simp
    simp_rw [hrew]
    exact sum_pi_wt_single q0 j1
  · simp only [h12, ↓reduceIte]
    have hrew : ∀ φ : Fin P → Bool,
        (∏ j : Fin P, (if φ j then (1 - q0) else q0)) *
          ((if φ j1 = false then 1 else 0) * (if φ j2 = false then 1 else 0)) =
        ∏ j : Fin P, ((if φ j then (1 - q0) else q0) *
          (if j = j1 then (if φ j = false then 1 else 0) else 1) *
          (if j = j2 then (if φ j = false then 1 else 0) else 1)) := by
      intro φ
      simp_rw [mul_assoc]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_ite_eq', Finset.prod_ite_eq']
      simp
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun (j : Fin P) (b : Bool) =>
      (if b then (1 - q0) else q0) *
        (if j = j1 then (if b = false then 1 else 0) else 1) *
        (if j = j2 then (if b = false then 1 else 0) else 1))]
    have hterm : ∀ j : Fin P,
        ∑ b : Bool, ((if b then (1 - q0) else q0) *
          (if j = j1 then (if b = false then 1 else 0) else 1) *
          (if j = j2 then (if b = false then 1 else 0) else 1)) =
        (if j = j1 then q0 else 1) * (if j = j2 then q0 else 1) := by
      intro j
      by_cases h1 : j = j1
      · subst h1
        simp [h12]
      · by_cases h2 : j = j2
        · subst h2
          simp [Ne.symm h12]
        · simp [h1, h2]
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp

private lemma q_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have hp0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hfs
    exact mul_le_mul hfga (ih hfs hfgs) hp0 (le_trans hfa hfga)

private lemma exists_or_pool {V : Type*} [Fintype V] [DecidableEq V]
    {R P ℓ s_eff : Nat} (hR : 1 ≤ R) (hℓ : 1 ≤ ℓ) (hℓR : ℓ ≤ R)
    (hsR : s_eff ≤ R) (hP : 6 * ℓ * 2 ^ s_eff ≤ P)
    (cols : Finset V) (D : V → Finset (Fin R)) (y : V → Fin R → Bool)
    (hD : ∀ v ∈ cols, (D v).card ≤ ℓ * s_eff) :
    ∃ H : Fin R → Fin ℓ → Fin P → Bool,
      (cols.filter (fun v => ¬ ∃ τ : Fin ℓ → Fin P,
        ∀ u ∈ D v, (∃ r : Fin ℓ, H u r (τ r) = true) ↔ y v u = true)).card * P ≤
        6 * ℓ * 2 ^ s_eff * cols.card := by
  have hP_pos : 0 < P := by
    have : 0 < 2 ^ s_eff := Nat.two_pow_pos s_eff
    nlinarith
  let M : Nat := 8 * R * R
  have hM_pos : 0 < M := by dsimp only [M]; nlinarith
  have hM_ge8 : 8 ≤ M := by dsimp only [M]; nlinarith
  let Sset : Finset Nat := (Finset.range (M + 1)).filter (fun j : Nat => ((j : ℚ) / (M : ℚ)) ^ ℓ ≤ 1 / 2)
  have h1_mem : 1 ∈ Sset := by
    simp only [Sset, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have hq1 : (1 : ℚ) / (M : ℚ) ≤ 1 / 2 := by
      have hM8 : (8 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM_ge8
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hq0 : 0 ≤ (1 : ℚ) / (M : ℚ) := by positivity
    calc ((1 : ℚ) / (M : ℚ)) ^ ℓ ≤ ((1 : ℚ) / (M : ℚ)) ^ 1 := pow_le_pow_of_le_one hq0 (by linarith) hℓ
      _ = 1 / (M : ℚ) := pow_one _
      _ ≤ 1 / 2 := hq1
  have hSne : Sset.Nonempty := ⟨1, h1_mem⟩
  let a : Nat := Sset.max' hSne
  have ha_mem : a ∈ Sset := Finset.max'_mem Sset hSne
  have ha_ge1 : 1 ≤ a := Finset.le_max' Sset 1 h1_mem
  have ha_leM : a ≤ M := by
    have := (Finset.mem_filter.mp ha_mem).1
    rw [Finset.mem_range] at this; omega
  have ha_pow : ((a : ℚ) / (M : ℚ)) ^ ℓ ≤ 1 / 2 := (Finset.mem_filter.mp ha_mem).2
  have ha_ltM : a < M := by
    by_contra h
    have heq : a = M := by omega
    rw [heq] at ha_pow
    have hM0 : (M : ℚ) ≠ 0 := by positivity
    rw [div_self hM0, one_pow] at ha_pow
    linarith
  have ha1_gt : 1 / 2 < (((a + 1 : Nat) : ℚ) / (M : ℚ)) ^ ℓ := by
    by_contra hle
    push Not at hle
    have hmem1 : a + 1 ∈ Sset := by
      simp only [Sset, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hle⟩
    have := Finset.le_max' Sset (a + 1) hmem1
    omega
  let q0 : ℚ := (a : ℚ) / (M : ℚ)
  have hq0_pos : 0 < q0 := by
    dsimp only [q0]
    have ha0 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
    have hM0 : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM_pos
    exact div_pos ha0 hM0
  have hq0_lt1 : q0 < 1 := by
    dsimp only [q0]
    have hlt : (a : ℚ) < (M : ℚ) := by exact_mod_cast ha_ltM
    have hM0 : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM_pos
    exact (div_lt_one hM0).mpr hlt
  have hq0_le1 : q0 ≤ 1 := le_of_lt hq0_lt1
  have hq0_pow_le : q0 ^ ℓ ≤ 1 / 2 := ha_pow
  have hq0_pow_ge : 1 / 2 - 1 / (8 * (R : ℚ)) ≤ q0 ^ ℓ := by
    have hstep : (((a + 1 : Nat) : ℚ) / (M : ℚ)) = q0 + 1 / (M : ℚ) := by
      dsimp only [q0]; push_cast; ring
    have hsum_le1 : q0 + 1 / (M : ℚ) ≤ 1 := by
      rw [← hstep]
      have h1 : ((a + 1 : Nat) : ℚ) ≤ (M : ℚ) := by exact_mod_cast (by omega : a + 1 ≤ M)
      have hM0 : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM_pos
      exact (div_le_one hM0).mpr h1
    have hdiff := q_pow_sub_le q0 (1 / (M : ℚ)) (le_of_lt hq0_pos) (by positivity) hsum_le1 ℓ
    rw [← hstep] at hdiff
    have hℓM : (ℓ : ℚ) * (1 / (M : ℚ)) ≤ 1 / (8 * (R : ℚ)) := by
      have hRpos : (0 : ℚ) < (R : ℚ) := by exact_mod_cast (by omega : 0 < R)
      have hℓRq : (ℓ : ℚ) ≤ (R : ℚ) := by exact_mod_cast hℓR
      have hMeq : (M : ℚ) = 8 * (R : ℚ) * (R : ℚ) := by dsimp only [M]; push_cast; ring
      rw [hMeq]
      have : (ℓ : ℚ) * (1 / (8 * (R : ℚ) * (R : ℚ))) = (ℓ : ℚ) / (8 * (R : ℚ) * (R : ℚ)) := by ring
      rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hinv_bound : ∀ d : Nat, d ≤ ℓ * s_eff → (q0 ^ d)⁻¹ ≤ 3 * (2 : ℚ) ^ s_eff := by
    intro d hd
    have hq_d : (q0 ^ ℓ) ^ s_eff ≤ q0 ^ d := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (le_of_lt hq0_pos) hq0_le1 hd
    have hRpos : (0 : ℚ) < (R : ℚ) := by exact_mod_cast (by omega : 0 < R)
    have hRge1 : (1 : ℚ) ≤ (R : ℚ) := by exact_mod_cast hR
    have hbase : (1 / 2 : ℚ) * (1 - 1 / (4 * (R : ℚ))) ≤ q0 ^ ℓ := by
      have : (1 / 2 : ℚ) * (1 - 1 / (4 * (R : ℚ))) = 1 / 2 - 1 / (8 * (R : ℚ)) := by ring
      linarith
    have hbase0 : 0 ≤ (1 / 2 : ℚ) * (1 - 1 / (4 * (R : ℚ))) := by
      have : 1 / (4 * (R : ℚ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hbern := q_bernoulli (1 / (4 * (R : ℚ))) (by positivity) (by
      rw [div_le_one (by positivity)]; linarith) s_eff
    have hs_div : (s_eff : ℚ) * (1 / (4 * (R : ℚ))) ≤ 1 / 4 := by
      have hsRq : (s_eff : ℚ) ≤ (R : ℚ) := by exact_mod_cast hsR
      have : (s_eff : ℚ) * (1 / (4 * (R : ℚ))) = (s_eff : ℚ) / (4 * (R : ℚ)) := by ring
      rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hpow_ge : (1 / 3 : ℚ) * (1 / 2 : ℚ) ^ s_eff ≤ q0 ^ d := by
      calc (1 / 3 : ℚ) * (1 / 2 : ℚ) ^ s_eff
          ≤ (1 - (s_eff : ℚ) * (1 / (4 * (R : ℚ)))) * (1 / 2 : ℚ) ^ s_eff := by
            apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (1 - 1 / (4 * (R : ℚ))) ^ s_eff * (1 / 2 : ℚ) ^ s_eff :=
            mul_le_mul_of_nonneg_right hbern (by positivity)
        _ = ((1 / 2 : ℚ) * (1 - 1 / (4 * (R : ℚ)))) ^ s_eff := by rw [← mul_pow, mul_comm]
        _ ≤ (q0 ^ ℓ) ^ s_eff := pow_le_pow_left₀ hbase0 hbase s_eff
        _ ≤ q0 ^ d := hq_d
    have hqd_pos : 0 < q0 ^ d := pow_pos hq0_pos d
    rw [inv_le_iff_one_le_mul₀ hqd_pos]
    have hcancel : 3 * (2 : ℚ) ^ s_eff * ((1 / 3 : ℚ) * (1 / 2 : ℚ) ^ s_eff) = 1 := by
      have : (2 : ℚ) ^ s_eff * (1 / 2 : ℚ) ^ s_eff = 1 := by rw [← mul_pow]; norm_num
      linarith
    calc (1 : ℚ) = 3 * (2 : ℚ) ^ s_eff * ((1 / 3 : ℚ) * (1 / 2 : ℚ) ^ s_eff) := hcancel.symm
      _ ≤ 3 * (2 : ℚ) ^ s_eff * q0 ^ d := mul_le_mul_of_nonneg_left hpow_ge (by positivity)
  let bitWt (b : Bool) : ℚ := if b then 1 - q0 else q0
  let rowWt (ψ : Fin ℓ → Fin P → Bool) : ℚ := ∏ r : Fin ℓ, ∏ j : Fin P, bitWt (ψ r j)
  let wt (H : Fin R → Fin ℓ → Fin P → Bool) : ℚ := ∏ u : Fin R, rowWt (H u)
  have hbitWt_pos : ∀ b : Bool, 0 < bitWt b := by
    intro b; cases b <;> dsimp only [bitWt] <;> simp <;> linarith
  have hwt_pos : ∀ H, 0 < wt H := fun H =>
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => hbitWt_pos _
  have hrowWt_sum : ∑ ψ : Fin ℓ → Fin P → Bool, rowWt ψ = 1 := by
    dsimp only [rowWt]
    rw [← Fintype.prod_sum (fun (_ : Fin ℓ) (φ : Fin P → Bool) => ∏ j : Fin P, bitWt (φ j))]
    simp [bitWt, sum_pi_wt_one]
  have hwt_sum : ∑ H : Fin R → Fin ℓ → Fin P → Bool, wt H = 1 := by
    dsimp only [wt]
    rw [← Fintype.prod_sum (fun (_ : Fin R) (ψ : Fin ℓ → Fin P → Bool) => rowWt ψ)]
    simp [hrowWt_sum]
  let ind0 (τ : Fin ℓ → Fin P) (ψ : Fin ℓ → Fin P → Bool) : ℚ :=
    ∏ r : Fin ℓ, if ψ r (τ r) = false then 1 else 0
  have hind0_sum : ∀ τ : Fin ℓ → Fin P, ∑ ψ : Fin ℓ → Fin P → Bool, rowWt ψ * ind0 τ ψ = q0 ^ ℓ := by
    intro τ
    have hrew : ∀ ψ : Fin ℓ → Fin P → Bool,
        rowWt ψ * ind0 τ ψ = ∏ r : Fin ℓ, ((∏ j : Fin P, bitWt (ψ r j)) * (if ψ r (τ r) = false then 1 else 0)) := by
      intro ψ; dsimp only [rowWt, ind0]; rw [Finset.prod_mul_distrib]
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun (r : Fin ℓ) (φ : Fin P → Bool) =>
      (∏ j : Fin P, bitWt (φ j)) * (if φ (τ r) = false then 1 else 0))]
    have h1 : ∀ r : Fin ℓ,
        ∑ φ : Fin P → Bool, (∏ j : Fin P, bitWt (φ j)) * (if φ (τ r) = false then 1 else 0) = q0 :=
      fun r => sum_pi_wt_single q0 (τ r)
    simp_rw [h1]
    simp
  have hind0_pair : ∀ τ τ' : Fin ℓ → Fin P,
      ∑ ψ : Fin ℓ → Fin P → Bool, rowWt ψ * (ind0 τ ψ * ind0 τ' ψ) =
        ∏ r : Fin ℓ, if τ r = τ' r then q0 else q0 * q0 := by
    intro τ τ'
    have hrew : ∀ ψ : Fin ℓ → Fin P → Bool,
        rowWt ψ * (ind0 τ ψ * ind0 τ' ψ) =
        ∏ r : Fin ℓ, ((∏ j : Fin P, bitWt (ψ r j)) *
          ((if ψ r (τ r) = false then 1 else 0) * (if ψ r (τ' r) = false then 1 else 0))) := by
      intro ψ; dsimp only [rowWt, ind0]; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun (r : Fin ℓ) (φ : Fin P → Bool) =>
      (∏ j : Fin P, bitWt (φ j)) * ((if φ (τ r) = false then 1 else 0) * (if φ (τ' r) = false then 1 else 0)))]
    congr 1; funext r
    exact sum_pi_wt_pair q0 (τ r) (τ' r)
  have hind0_01 : ∀ τ ψ, ind0 τ ψ = 1 ↔ ∀ r : Fin ℓ, ψ r (τ r) = false := by
    intro τ ψ
    dsimp only [ind0]
    by_cases hall : ∀ r : Fin ℓ, ψ r (τ r) = false
    · simp [hall]
    · push Not at hall
      rcases hall with ⟨r0, hr0⟩
      have h0 : (∏ r : Fin ℓ, if ψ r (τ r) = false then (1 : ℚ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r0) (by simp [hr0])
      rw [h0]
      constructor
      · intro h; norm_num at h
      · intro h; exact absurd (h r0) hr0
  have hind0_cases : ∀ τ ψ, ind0 τ ψ = 0 ∨ ind0 τ ψ = 1 := by
    intro τ ψ
    by_cases hall : ∀ r : Fin ℓ, ψ r (τ r) = false
    · exact Or.inr ((hind0_01 τ ψ).mpr hall)
    · push Not at hall
      rcases hall with ⟨r0, hr0⟩
      exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ r0) (by simp [hr0]))
  have hcol_bad_prob : ∀ v ∈ cols,
      ∑ H : Fin R → Fin ℓ → Fin P → Bool,
        wt H * (if ¬ ∃ τ : Fin ℓ → Fin P,
          ∀ u ∈ D v, (∃ r : Fin ℓ, H u r (τ r) = true) ↔ y v u = true then (1 : ℚ) else 0) ≤
        6 * (ℓ : ℚ) * (2 : ℚ) ^ s_eff / (P : ℚ) := by
    intro v hv
    let indU (u : Fin R) (τ : Fin ℓ → Fin P) (ψ : Fin ℓ → Fin P → Bool) : ℚ :=
      if y v u then 1 - ind0 τ ψ else ind0 τ ψ
    let pU (u : Fin R) : ℚ := if y v u then 1 - q0 ^ ℓ else q0 ^ ℓ
    have hpU_pos : ∀ u : Fin R, 0 < pU u := by
      intro u
      dsimp only [pU]
      cases y v u
      · simp; exact pow_pos hq0_pos ℓ
      · simp; linarith
    have hindU_sum : ∀ u τ, ∑ ψ, rowWt ψ * indU u τ ψ = pU u := by
      intro u τ
      dsimp only [indU, pU]
      cases y v u
      · simp [hind0_sum]
      · simp only [↓reduceIte, mul_sub, mul_one, Finset.sum_sub_distrib, hrowWt_sum, hind0_sum]
    have hindU_pair : ∀ u τ τ',
        ∑ ψ, rowWt ψ * (indU u τ ψ * indU u τ' ψ) ≤
          (pU u) ^ 2 * ∏ r : Fin ℓ, if τ r = τ' r then q0⁻¹ else 1 := by
      intro u τ τ'
      have hprod_eq : (∏ r : Fin ℓ, if τ r = τ' r then q0 else q0 * q0) =
          (q0 ^ ℓ) ^ 2 * ∏ r : Fin ℓ, if τ r = τ' r then q0⁻¹ else 1 := by
        have h1 : (q0 ^ ℓ) ^ 2 = ∏ _r : Fin ℓ, (q0 * q0) := by
          simp [Finset.prod_const]; ring
        rw [h1, ← Finset.prod_mul_distrib]
        congr 1; funext r
        split_ifs
        · field_simp [ne_of_gt hq0_pos]
        · ring
      have hfactor_ge1 : (1 : ℚ) ≤ ∏ r : Fin ℓ, if τ r = τ' r then q0⁻¹ else 1 := by
        calc (1 : ℚ) = ∏ _r : Fin ℓ, (1 : ℚ) := by simp
          _ ≤ ∏ r : Fin ℓ, if τ r = τ' r then q0⁻¹ else 1 := by
            apply q_prod_le_prod
            · intro _ _; norm_num
            · intro r _
              split_ifs
              · exact one_le_inv₀ hq0_pos |>.mpr hq0_le1
              · exact le_rfl
      dsimp only [indU, pU]
      cases y v u
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hind0_pair τ τ', hprod_eq]
      · simp only [↓reduceIte]
        have hrew : ∀ ψ, rowWt ψ * ((1 - ind0 τ ψ) * (1 - ind0 τ' ψ)) =
            rowWt ψ - rowWt ψ * ind0 τ ψ - rowWt ψ * ind0 τ' ψ + rowWt ψ * (ind0 τ ψ * ind0 τ' ψ) := by
          intro ψ; ring
        simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, hrowWt_sum, hind0_sum, hind0_pair, hprod_eq]
        set F := ∏ r : Fin ℓ, if τ r = τ' r then q0⁻¹ else 1
        have hdiff : (1 - q0 ^ ℓ) ^ 2 * F - (1 - q0 ^ ℓ - q0 ^ ℓ + (q0 ^ ℓ) ^ 2 * F) =
            (F - 1) * (1 - 2 * q0 ^ ℓ) := by ring
        have hnonneg : 0 ≤ (F - 1) * (1 - 2 * q0 ^ ℓ) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
    let Z (τ : Fin ℓ → Fin P) (H : Fin R → Fin ℓ → Fin P → Bool) : ℚ :=
      ∏ u ∈ D v, indU u τ (H u)
    let X (H : Fin R → Fin ℓ → Fin P → Bool) : ℚ := ∑ τ : Fin ℓ → Fin P, Z τ H
    let mu0 : ℚ := ∏ u ∈ D v, pU u
    have hmu0_pos : 0 < mu0 := Finset.prod_pos fun u _ => hpU_pos u
    have hEZ : ∀ τ, ∑ H, wt H * Z τ H = mu0 := by
      intro τ
      have hrew : ∀ H, wt H * Z τ H = ∏ u : Fin R, (rowWt (H u) * if u ∈ D v then indU u τ (H u) else 1) := by
        intro H
        dsimp only [wt, Z]
        rw [Finset.prod_mul_distrib]
        congr 1
        symm
        simp
      simp_rw [hrew]
      rw [← Fintype.prod_sum (fun (u : Fin R) (ψ : Fin ℓ → Fin P → Bool) =>
        rowWt ψ * if u ∈ D v then indU u τ ψ else 1)]
      have h1 : ∀ u : Fin R,
          ∑ ψ, rowWt ψ * (if u ∈ D v then indU u τ ψ else 1) = if u ∈ D v then pU u else 1 := by
        intro u
        by_cases hu : u ∈ D v
        · simp [hu, hindU_sum]
        · simp [hu, hrowWt_sum]
      simp_rw [h1]
      simp [mu0]
    have hEX : ∑ H, wt H * X H = (P : ℚ) ^ ℓ * mu0 := by
      simp_rw [X, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [hEZ, Fintype.card_pi, Finset.prod_const]
    have hEZZ : ∀ τ τ', ∑ H, wt H * (Z τ H * Z τ' H) ≤
        mu0 ^ 2 * ∏ r : Fin ℓ, if τ r = τ' r then (q0 ^ (D v).card)⁻¹ else 1 := by
      intro τ τ'
      have hrew : ∀ H, wt H * (Z τ H * Z τ' H) =
          ∏ u : Fin R, (rowWt (H u) * if u ∈ D v then indU u τ (H u) * indU u τ' (H u) else 1) := by
        intro H
        dsimp only [wt, Z]
        rw [← Finset.prod_mul_distrib]
        have h1 : ∏ u ∈ D v, (indU u τ (H u) * indU u τ' (H u)) =
            ∏ u : Fin R, if u ∈ D v then indU u τ (H u) * indU u τ' (H u) else 1 := by
          symm; simp
        rw [h1, ← Finset.prod_mul_distrib]
      simp_rw [hrew]
      rw [← Fintype.prod_sum (fun (u : Fin R) (ψ : Fin ℓ → Fin P → Bool) =>
        rowWt ψ * if u ∈ D v then indU u τ ψ * indU u τ' ψ else 1)]
      have hfac_le : ∀ u : Fin R,
          ∑ ψ, rowWt ψ * (if u ∈ D v then indU u τ ψ * indU u τ' ψ else 1) ≤
          if u ∈ D v then (pU u) ^ 2 * ∏ r : Fin ℓ, if τ r = τ' r then q0⁻¹ else 1 else 1 := by
        intro u
        by_cases hu : u ∈ D v
        · simp only [hu, ↓reduceIte]; exact hindU_pair u τ τ'
        · simp [hu, hrowWt_sum]
      have hfac_nonneg : ∀ u : Fin R,
          0 ≤ ∑ ψ, rowWt ψ * (if u ∈ D v then indU u τ ψ * indU u τ' ψ else 1) := by
        intro u
        apply Finset.sum_nonneg
        intro ψ _
        apply mul_nonneg (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => le_of_lt (hbitWt_pos _))
        split_ifs
        · dsimp only [indU]
          cases y v u
          · rcases hind0_cases τ ψ with h1 | h1 <;> rcases hind0_cases τ' ψ with h2 | h2 <;> simp [h1, h2]
          · rcases hind0_cases τ ψ with h1 | h1 <;> rcases hind0_cases τ' ψ with h2 | h2 <;> simp [h1, h2]
        · norm_num
      calc ∏ u : Fin R, ∑ ψ, rowWt ψ * (if u ∈ D v then indU u τ ψ * indU u τ' ψ else 1)
          ≤ ∏ u : Fin R, (if u ∈ D v then (pU u) ^ 2 * ∏ r : Fin ℓ, if τ r = τ' r then q0⁻¹ else 1 else 1) :=
            q_prod_le_prod _ _ _ (fun u _ => hfac_nonneg u) (fun u _ => hfac_le u)
        _ = ∏ u ∈ D v, ((pU u) ^ 2 * ∏ r : Fin ℓ, if τ r = τ' r then q0⁻¹ else 1) := by
            simp [Finset.prod_ite]
        _ = (∏ u ∈ D v, (pU u) ^ 2) * (∏ r : Fin ℓ, if τ r = τ' r then q0⁻¹ else 1) ^ (D v).card := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
        _ = mu0 ^ 2 * ∏ r : Fin ℓ, if τ r = τ' r then (q0 ^ (D v).card)⁻¹ else 1 := by
            congr 1
            · dsimp only [mu0]; rw [Finset.prod_pow]
            · rw [← Finset.prod_pow]
              congr 1; funext r
              split_ifs
              · rw [inv_pow]
              · simp
    let c : ℚ := 3 * (2 : ℚ) ^ s_eff
    have hc_ge : (q0 ^ (D v).card)⁻¹ ≤ c := hinv_bound (D v).card (hD v hv)
    have hEX2 : ∑ H, wt H * (X H) ^ 2 ≤ ((P : ℚ) ^ ℓ * mu0) ^ 2 * (1 + c / (P : ℚ)) ^ ℓ := by
      have hsq : ∀ H, wt H * (X H) ^ 2 = ∑ τ : Fin ℓ → Fin P, ∑ τ' : Fin ℓ → Fin P, wt H * (Z τ H * Z τ' H) := by
        intro H; dsimp only [X]; rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      simp_rw [hsq]
      rw [Finset.sum_comm]
      have hswap : ∑ τ : Fin ℓ → Fin P, ∑ H, ∑ τ' : Fin ℓ → Fin P, wt H * (Z τ H * Z τ' H) =
          ∑ τ : Fin ℓ → Fin P, ∑ τ' : Fin ℓ → Fin P, ∑ H, wt H * (Z τ H * Z τ' H) := by
        congr 1; funext τ; exact Finset.sum_comm
      rw [hswap]
      have hle_sum : ∑ τ : Fin ℓ → Fin P, ∑ τ' : Fin ℓ → Fin P, ∑ H, wt H * (Z τ H * Z τ' H) ≤
          ∑ τ : Fin ℓ → Fin P, ∑ τ' : Fin ℓ → Fin P,
            mu0 ^ 2 * ∏ r : Fin ℓ, if τ r = τ' r then c else 1 := by
        apply Finset.sum_le_sum; intro τ _
        apply Finset.sum_le_sum; intro τ' _
        apply le_trans (hEZZ τ τ')
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply q_prod_le_prod
        · intro r _; split_ifs <;> positivity
        · intro r _; split_ifs; exact hc_ge; exact le_rfl
      apply le_trans hle_sum
      simp_rw [← Finset.mul_sum]
      have hdouble : ∑ τ : Fin ℓ → Fin P, ∑ τ' : Fin ℓ → Fin P,
          ∏ r : Fin ℓ, (if τ r = τ' r then c else (1 : ℚ)) =
          ((P : ℚ) * ((P : ℚ) - 1 + c)) ^ ℓ := by
        let eP : ((Fin ℓ → Fin P) × (Fin ℓ → Fin P)) ≃ (Fin ℓ → Fin P × Fin P) :=
          { toFun := fun p r => (p.1 r, p.2 r)
            invFun := fun f => (fun r => (f r).1, fun r => (f r).2)
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun _ => rfl }
        have hstep_e : ∑ p : (Fin ℓ → Fin P) × (Fin ℓ → Fin P),
            ∏ r : Fin ℓ, (if p.1 r = p.2 r then c else (1 : ℚ)) =
            ∑ f : Fin ℓ → Fin P × Fin P, ∏ r : Fin ℓ, (if (f r).1 = (f r).2 then c else (1 : ℚ)) :=
          Fintype.sum_equiv eP _ _ (fun _ => rfl)
        rw [← Fintype.sum_prod_type', hstep_e]
        rw [← Fintype.prod_sum (fun (_ : Fin ℓ) (x : Fin P × Fin P) => if x.1 = x.2 then c else (1 : ℚ))]
        have h1 : ∀ _r : Fin ℓ, ∑ x : Fin P × Fin P, (if x.1 = x.2 then c else (1 : ℚ)) =
            (P : ℚ) * ((P : ℚ) - 1 + c) := by
          intro _
          rw [Fintype.sum_prod_type]
          have hinner : ∀ x1 : Fin P, ∑ x2 : Fin P, (if x1 = x2 then c else (1 : ℚ)) = (P : ℚ) - 1 + c := by
            intro x1
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
            have hf1 : (Finset.univ.filter (fun x2 : Fin P => x1 = x2)).card = 1 := by
              have : Finset.univ.filter (fun x2 : Fin P => x1 = x2) = {x1} := by
                ext x; simp [eq_comm]
              rw [this]; simp
            have hf2 : (Finset.univ.filter (fun x2 : Fin P => ¬ x1 = x2)).card = P - 1 := by
              have : Finset.univ.filter (fun x2 : Fin P => ¬ x1 = x2) = Finset.univ.erase x1 := by
                ext x; simp [eq_comm]
              rw [this, Finset.card_erase_of_mem (Finset.mem_univ x1), Finset.card_univ, Fintype.card_fin]
            rw [hf1, hf2]
            have hP1 : (1 : Nat) ≤ P := by omega
            simp only [nsmul_eq_mul, mul_one, Nat.cast_one, one_mul, Nat.cast_sub hP1]
            ring
          simp [hinner]; ring
        rw [Finset.prod_congr rfl (fun r _ => h1 r)]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hdouble]
      have hPposq : (0 : ℚ) < (P : ℚ) := by exact_mod_cast hP_pos
      have hstep1 : (P : ℚ) * ((P : ℚ) - 1 + c) ≤ (P : ℚ) * ((P : ℚ) + c) := by nlinarith
      have hstep2 : ((P : ℚ) * ((P : ℚ) - 1 + c)) ^ ℓ ≤ ((P : ℚ) * ((P : ℚ) + c)) ^ ℓ := by
        apply pow_le_pow_left₀ _ hstep1 ℓ
        have hPge1 : (1 : ℚ) ≤ (P : ℚ) := by exact_mod_cast (by omega : 1 ≤ P)
        nlinarith [show (0 : ℚ) ≤ c by positivity]
      have hstep3 : mu0 ^ 2 * ((P : ℚ) * ((P : ℚ) + c)) ^ ℓ =
          ((P : ℚ) ^ ℓ * mu0) ^ 2 * (1 + c / (P : ℚ)) ^ ℓ := by
        have h1 : (P : ℚ) * ((P : ℚ) + c) = (P : ℚ) ^ 2 * (1 + c / (P : ℚ)) := by
          field_simp [ne_of_gt hPposq]
        rw [h1, mul_pow]
        ring
      calc mu0 ^ 2 * ((P : ℚ) * ((P : ℚ) - 1 + c)) ^ ℓ
          ≤ mu0 ^ 2 * ((P : ℚ) * ((P : ℚ) + c)) ^ ℓ := mul_le_mul_of_nonneg_left hstep2 (by positivity)
        _ = ((P : ℚ) ^ ℓ * mu0) ^ 2 * (1 + c / (P : ℚ)) ^ ℓ := hstep3
    have hbad_zero : ∀ H, (¬ ∃ τ : Fin ℓ → Fin P,
        ∀ u ∈ D v, (∃ r : Fin ℓ, H u r (τ r) = true) ↔ y v u = true) → X H = 0 := by
      intro H hbad
      apply Finset.sum_eq_zero
      intro τ _
      have hnot : ¬ ∀ u ∈ D v, (∃ r : Fin ℓ, H u r (τ r) = true) ↔ y v u = true :=
        fun h => hbad ⟨τ, h⟩
      push Not at hnot
      rcases hnot with ⟨u0, hu0, hne⟩
      apply Finset.prod_eq_zero hu0
      dsimp only [indU]
      cases hy : y v u0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hy] at hne
        have hex : ∃ r : Fin ℓ, H u0 r (τ r) = true := by
          rcases hne with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact h1
          · cases h2
        rcases hex with ⟨r0, hr0⟩
        exact Finset.prod_eq_zero (Finset.mem_univ r0) (by simp [hr0])
      · simp only [↓reduceIte]
        rw [hy] at hne
        have hall : ∀ r : Fin ℓ, H u0 r (τ r) = false := by
          rcases hne with ⟨_, h1⟩ | ⟨h2, _⟩
          · exact absurd rfl h1
          · intro r
            cases hval : H u0 r (τ r) with
            | false => rfl
            | true => exact absurd hval (h2 r)
        rw [(hind0_01 τ (H u0)).mpr hall]; ring
    set mu := (P : ℚ) ^ ℓ * mu0
    have hmu_pos : 0 < mu := by positivity
    have hcheb : mu ^ 2 * ∑ H, wt H * (if ¬ ∃ τ : Fin ℓ → Fin P,
        ∀ u ∈ D v, (∃ r : Fin ℓ, H u r (τ r) = true) ↔ y v u = true then (1 : ℚ) else 0) ≤
        ∑ H, wt H * (X H - mu) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro H _
      by_cases hgood : ∃ τ : Fin ℓ → Fin P,
          ∀ u ∈ D v, (∃ r : Fin ℓ, H u r (τ r) = true) ↔ y v u = true
      · simp only [hgood, not_true_eq_false, ↓reduceIte, mul_zero]
        exact mul_nonneg (le_of_lt (hwt_pos H)) (sq_nonneg _)
      · simp only [hgood, not_false_eq_true, ↓reduceIte, mul_one]
        rw [hbad_zero H hgood]; ring_nf; exact le_rfl
    have hvar : ∑ H, wt H * (X H - mu) ^ 2 = (∑ H, wt H * (X H) ^ 2) - mu ^ 2 := by
      have hrew : ∀ H, wt H * (X H - mu) ^ 2 = wt H * (X H) ^ 2 - 2 * mu * (wt H * X H) + mu ^ 2 * wt H := by
        intro H; ring
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hEX, hwt_sum]
      ring
    have hcx_le : (ℓ : ℚ) * (c / (P : ℚ)) ≤ 1 / 2 := by
      have hPq : (6 * ℓ * 2 ^ s_eff : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP
      have hPposq : (0 : ℚ) < (P : ℚ) := by exact_mod_cast hP_pos
      dsimp only [c]
      rw [show (ℓ : ℚ) * (3 * (2 : ℚ) ^ s_eff / (P : ℚ)) = (3 * (ℓ : ℚ) * (2 : ℚ) ^ s_eff) / (P : ℚ) by ring]
      rw [div_le_div_iff₀ hPposq (by norm_num)]
      linarith
    have hpow_lin := q_one_add_pow_le (c / (P : ℚ)) (by positivity) ℓ hcx_le
    have hvar_le : ∑ H, wt H * (X H - mu) ^ 2 ≤ mu ^ 2 * (2 * (ℓ : ℚ) * (c / (P : ℚ))) := by
      rw [hvar]
      have h1 : ∑ H, wt H * (X H) ^ 2 ≤ mu ^ 2 * (1 + 2 * (ℓ : ℚ) * (c / (P : ℚ))) :=
        le_trans hEX2 (mul_le_mul_of_nonneg_left hpow_lin (by positivity))
      linarith
    have hfin : mu ^ 2 * ∑ H, wt H * (if ¬ ∃ τ : Fin ℓ → Fin P,
        ∀ u ∈ D v, (∃ r : Fin ℓ, H u r (τ r) = true) ↔ y v u = true then (1 : ℚ) else 0) ≤
        mu ^ 2 * (6 * (ℓ : ℚ) * (2 : ℚ) ^ s_eff / (P : ℚ)) := by
      apply le_trans (le_trans hcheb hvar_le)
      dsimp only [c]
      have : 2 * (ℓ : ℚ) * (3 * (2 : ℚ) ^ s_eff / (P : ℚ)) = 6 * (ℓ : ℚ) * (2 : ℚ) ^ s_eff / (P : ℚ) := by ring
      rw [this]
    exact le_of_mul_le_mul_left hfin (by positivity)
  let badCard (H : Fin R → Fin ℓ → Fin P → Bool) : Nat :=
    (cols.filter (fun v => ¬ ∃ τ : Fin ℓ → Fin P,
      ∀ u ∈ D v, (∃ r : Fin ℓ, H u r (τ r) = true) ↔ y v u = true)).card
  have hEbad : ∑ H, wt H * (badCard H : ℚ) ≤
      (cols.card : ℚ) * (6 * (ℓ : ℚ) * (2 : ℚ) ^ s_eff / (P : ℚ)) := by
    have hbc : ∀ H, (badCard H : ℚ) = ∑ v ∈ cols,
        if ¬ ∃ τ : Fin ℓ → Fin P,
          ∀ u ∈ D v, (∃ r : Fin ℓ, H u r (τ r) = true) ↔ y v u = true then (1 : ℚ) else 0 := by
      intro H
      dsimp only [badCard]
      rw [Finset.sum_boole]
    simp_rw [hbc, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ v ∈ cols, ∑ H, wt H * (if ¬ ∃ τ : Fin ℓ → Fin P,
            ∀ u ∈ D v, (∃ r : Fin ℓ, H u r (τ r) = true) ↔ y v u = true then (1 : ℚ) else 0)
        ≤ ∑ _v ∈ cols, (6 * (ℓ : ℚ) * (2 : ℚ) ^ s_eff / (P : ℚ)) :=
          Finset.sum_le_sum hcol_bad_prob
      _ = (cols.card : ℚ) * (6 * (ℓ : ℚ) * (2 : ℚ) ^ s_eff / (P : ℚ)) := by
          simp [Finset.sum_const]
  have hex : ∃ H : Fin R → Fin ℓ → Fin P → Bool,
      (badCard H : ℚ) ≤ (cols.card : ℚ) * (6 * (ℓ : ℚ) * (2 : ℚ) ^ s_eff / (P : ℚ)) := by
    by_contra hall
    push Not at hall
    have hstrict : (cols.card : ℚ) * (6 * (ℓ : ℚ) * (2 : ℚ) ^ s_eff / (P : ℚ)) <
        ∑ H, wt H * (badCard H : ℚ) := by
      have hlhs : (cols.card : ℚ) * (6 * (ℓ : ℚ) * (2 : ℚ) ^ s_eff / (P : ℚ)) =
          ∑ H : Fin R → Fin ℓ → Fin P → Bool, wt H * ((cols.card : ℚ) * (6 * (ℓ : ℚ) * (2 : ℚ) ^ s_eff / (P : ℚ))) := by
        rw [← Finset.sum_mul, hwt_sum, one_mul]
      rw [hlhs]
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro H _
      exact mul_lt_mul_of_pos_left (hall H) (hwt_pos H)
    linarith
  rcases hex with ⟨H, hHq⟩
  refine ⟨H, ?_⟩
  have hPposq : (0 : ℚ) < (P : ℚ) := by exact_mod_cast hP_pos
  have hmul : (badCard H : ℚ) * (P : ℚ) ≤ 6 * (ℓ : ℚ) * (2 : ℚ) ^ s_eff * (cols.card : ℚ) := by
    have h1 := mul_le_mul_of_nonneg_right hHq (le_of_lt hPposq)
    have h2 : (cols.card : ℚ) * (6 * (ℓ : ℚ) * (2 : ℚ) ^ s_eff / (P : ℚ)) * (P : ℚ) =
        6 * (ℓ : ℚ) * (2 : ℚ) ^ s_eff * (cols.card : ℚ) := by
      field_simp [ne_of_gt hPposq]
    linarith
  exact_mod_cast hmul

private lemma build_row_or {t p q : Nat} (hpq : p + q = t) (B₀ : Bld t) (rowW : Nat → Nat)
    (hrow : ∀ r < 2 ^ p, rowW r < t + 2 + B₀.gates.length ∧
      ∀ a, val t B₀.toCircuit (rowW r) a = decide (∀ j < p, a.testBit (q + j) = r.testBit j))
    (pred : Fin (2 ^ p) → Bool) :
    ∃ (B : Bld t) (outW : Nat),
      Extends B₀ B ∧
      B.gates.length ≤ B₀.gates.length + 2 ^ p ∧
      outW < t + 2 + B.gates.length ∧
      ∀ (a : Nat) (ha : a < 2 ^ t), val t B.toCircuit outW a = pred ⟨a / 2 ^ q, by
        have h1 : a < 2 ^ p * 2 ^ q := by rw [← Nat.pow_add, hpq]; exact ha
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)⟩ := by
  let ws : Nat → Nat := fun i =>
    if h : i < 2 ^ p then if pred ⟨i, h⟩ then rowW i else t else t
  have hws : ∀ i < 2 ^ p, ws i < t + 2 + B₀.gates.length := by
    intro i hi
    dsimp only [ws]
    simp only [hi, ↓reduceDIte]
    split_ifs
    · exact (hrow i hi).1
    · omega
  rcases build_or_fold B₀ ws (2 ^ p) hws with ⟨B, outW, hext, hsz, hout_lt, hout_val⟩
  refine ⟨B, outW, hext, hsz, hout_lt, fun a ha => ?_⟩
  rw [hout_val a]
  set r0 := a / 2 ^ q
  set c0 := a % 2 ^ q
  have h2q_pos : 0 < 2 ^ q := Nat.two_pow_pos q
  have hc0_lt : c0 < 2 ^ q := Nat.mod_lt a h2q_pos
  have hr0_lt : r0 < 2 ^ p := by
    have h1 : a < 2 ^ p * 2 ^ q := by rw [← Nat.pow_add, hpq]; exact ha
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
  have ha_decomp : r0 * 2 ^ q + c0 = a := by
    have := Nat.div_add_mod a (2 ^ q); rw [Nat.mul_comm] at this; exact this
  have hrow_iff : ∀ r < 2 ^ p, (∀ j < p, a.testBit (q + j) = r.testBit j) ↔ r0 = r := by
    intro r hr
    constructor
    · intro hall
      apply nat_eq_of_testBit_lt hr0_lt hr
      intro j hj
      have h1 := (testBit_block_add q c0 r0 hc0_lt).2.2.2 j
      rw [ha_decomp] at h1
      rw [← h1, hall j hj]
    · rintro rfl j hj
      have h1 := (testBit_block_add q c0 r0 hc0_lt).2.2.2 j
      rw [ha_decomp] at h1
      exact h1
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, hwi⟩
    dsimp only [ws] at hwi
    simp only [hi, ↓reduceDIte] at hwi
    cases hpi : pred ⟨i, hi⟩
    · simp only [hpi, Bool.false_eq_true, ↓reduceIte] at hwi
      rw [val_t] at hwi; cases hwi
    · simp only [hpi, ↓reduceIte] at hwi
      rw [(hrow i hi).2 a, decide_eq_true_eq, hrow_iff i hi] at hwi
      have : (⟨r0, hr0_lt⟩ : Fin (2 ^ p)) = ⟨i, hi⟩ := Fin.ext hwi
      rw [this, hpi]
  · intro hpr0
    have hpr0' : pred ⟨r0, hr0_lt⟩ = true := hpr0
    refine ⟨r0, hr0_lt, ?_⟩
    dsimp only [ws]
    simp only [hr0_lt, ↓reduceDIte, hpr0', ↓reduceIte]
    rw [(hrow r0 hr0_lt).2 a, decide_eq_true_eq, hrow_iff r0 hr0_lt]

private lemma build_row_family {t p q : Nat} (hpq : p + q = t) (B₀ : Bld t) (rowW : Nat → Nat)
    (hrow : ∀ r < 2 ^ p, rowW r < t + 2 + B₀.gates.length ∧
      ∀ a, val t B₀.toCircuit (rowW r) a = decide (∀ j < p, a.testBit (q + j) = r.testBit j))
    (n : Nat) (preds : Nat → Fin (2 ^ p) → Bool) :
    ∃ (B : Bld t) (fw : Nat → Nat),
      Extends B₀ B ∧
      B.gates.length ≤ B₀.gates.length + n * 2 ^ p ∧
      ∀ i < n, fw i < t + 2 + B.gates.length ∧
        ∀ (a : Nat) (ha : a < 2 ^ t), val t B.toCircuit (fw i) a = preds i ⟨a / 2 ^ q, by
          have h1 : a < 2 ^ p * 2 ^ q := by rw [← Nat.pow_add, hpq]; exact ha
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)⟩ := by
  induction n with
  | zero =>
    exact ⟨B₀, fun _ => t, Extends.refl B₀, by simp, fun _ h => by omega⟩
  | succ n ih =>
    rcases ih with ⟨B₁, fw₁, hext₁, hsz₁, hok₁⟩
    have hlen01 := hext₁.size_le
    have hrow₁ : ∀ r < 2 ^ p, rowW r < t + 2 + B₁.gates.length ∧
        ∀ a, val t B₁.toCircuit (rowW r) a = decide (∀ j < p, a.testBit (q + j) = r.testBit j) := by
      intro r hr; rcases hrow r hr with ⟨hl, hv⟩
      exact ⟨by omega, fun a => by rw [hext₁.val_eq hl a, hv a]⟩
    rcases build_row_or hpq B₁ rowW hrow₁ (preds n) with ⟨B₂, wnew, hext₂, hsz₂, hw_lt, hw_val⟩
    have hlen12 := hext₂.size_le
    refine ⟨B₂, fun i => if i = n then wnew else fw₁ i, hext₁.trans hext₂,
      by rw [Nat.succ_mul]; omega, fun i hi => ?_⟩
    by_cases hin : i = n
    · rw [hin]; simp only [↓reduceIte]; exact ⟨hw_lt, hw_val⟩
    · have hilt : i < n := by omega
      rcases hok₁ i hilt with ⟨hl1, hv1⟩
      refine ⟨by simp [hin]; omega, fun a ha => ?_⟩
      simp only [hin, ↓reduceIte]
      rw [hext₂.val_eq hl1 a, hv1 a ha]

private lemma build_partial_lupanov {k t p q s s_eff : Nat}
    (hku : k ≤ 2 ^ t) (hpq : p + q = t) (hs_eff_pos : 0 < s_eff)
    (hs_eff_le : s_eff ≤ 2 ^ p) (hP_cond : 6 * 2 ^ p * 2 ^ p * 2 ^ s_eff ≤ 2 ^ s)
    (B₀ : Bld t) (rowW colW : Nat → Nat)
    (hrow : ∀ r < 2 ^ p, rowW r < t + 2 + B₀.gates.length ∧
      ∀ a, val t B₀.toCircuit (rowW r) a = decide (∀ j < p, a.testBit (q + j) = r.testBit j))
    (hcol : ∀ c < 2 ^ q, colW c < t + 2 + B₀.gates.length ∧
      ∀ a, val t B₀.toCircuit (colW c) a = decide (∀ j < q, a.testBit j = c.testBit j))
    (D : Finset (Fin k)) (f : Fin k → Bool) :
    ∃ (B : Bld t) (outW : Nat),
      Extends B₀ B ∧
      B.gates.length ≤ B₀.gates.length + D.card / s_eff + 10 * 2 ^ q + 2 ^ (3 * p + s) ∧
      outW < t + 2 + B.gates.length ∧
      ∀ a ∈ D, val t B.toCircuit outW a.val = f a := by
  let R := 2 ^ p
  let C := 2 ^ q
  let P := 2 ^ s
  have hR_pos : 1 ≤ R := Nat.two_pow_pos p
  have hC_pos : 0 < C := Nat.two_pow_pos q
  have hP_pos : 0 < P := Nat.two_pow_pos s
  have hRC : R * C = 2 ^ t := by dsimp only [R, C]; rw [← Nat.pow_add, hpq]
  let Dc (v : Fin C) : Finset (Fin R) :=
    Finset.univ.filter (fun u : Fin R => ∃ h : u.val * C + v.val < k, (⟨u.val * C + v.val, h⟩ : Fin k) ∈ D)
  let yc (v : Fin C) (u : Fin R) : Bool :=
    if h : u.val * C + v.val < k then f ⟨u.val * C + v.val, h⟩ else false
  let ell (v : Fin C) : Nat := ((Dc v).card + s_eff - 1) / s_eff
  have hell_le : ∀ v : Fin C, ell v ≤ R := by
    intro v
    have hcard : (Dc v).card ≤ R := by
      calc (Dc v).card ≤ (Finset.univ : Finset (Fin R)).card := Finset.card_le_univ _
        _ = R := by simp
    dsimp only [ell]
    have h1 : (Dc v).card + s_eff - 1 < (R + 1) * s_eff := by
      have hRs : R ≤ R * s_eff := by simpa using Nat.mul_le_mul_left R hs_eff_pos
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have h2 : ((Dc v).card + s_eff - 1) / s_eff < R + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
    omega
  have hD_cover : ∀ v : Fin C, (Dc v).card ≤ ell v * s_eff := by
    intro v
    by_cases h0 : (Dc v).card = 0
    · simp [h0]
    · dsimp only [ell]
      have h1 := Nat.lt_div_mul_add (a := (Dc v).card + s_eff - 1) hs_eff_pos
      have h2 : ((Dc v).card + s_eff - 1) / s_eff * s_eff + s_eff =
          (((Dc v).card + s_eff - 1) / s_eff + 1) * s_eff := by ring
      omega
  have hsum_Dc : ∑ v : Fin C, (Dc v).card = D.card := by
    let e : (Σ v : Fin C, {u : Fin R // u ∈ Dc v}) ≃ {a : Fin k // a ∈ D} :=
      { toFun := fun ⟨v, u, hu⟩ =>
          ⟨⟨u.val * C + v.val, by
            simp only [Dc, Finset.mem_filter, Finset.mem_univ, true_and] at hu
            exact hu.1⟩, by
            simp only [Dc, Finset.mem_filter, Finset.mem_univ, true_and] at hu
            exact hu.2⟩
        invFun := fun ⟨a, ha⟩ =>
          let v : Fin C := ⟨a.val % C, Nat.mod_lt a.val hC_pos⟩
          let u : Fin R := ⟨a.val / C, by
            have h1 : a.val < R * C := by rw [hRC]; exact lt_of_lt_of_le a.isLt hku
            exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)⟩
          have heq : u.val * C + v.val = a.val := by
            have := Nat.div_add_mod a.val C; rw [Nat.mul_comm] at this; exact this
          ⟨v, u, by
            simp only [Dc, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by rw [heq]; exact a.isLt, ?_⟩
            convert ha using 1
            exact Fin.ext heq⟩
        left_inv := fun ⟨v, u, hu⟩ => by
          have hdiv : (u.val * C + v.val) / C = u.val := by
            rw [Nat.mul_comm u.val C, Nat.mul_add_div hC_pos, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
          have hmod : (u.val * C + v.val) % C = v.val := by
            rw [Nat.mul_comm u.val C, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
          have hsigma_eq : ∀ {v1 v2 : Fin C} {u1 u2 : Fin R} {h1 : u1 ∈ Dc v1} {h2 : u2 ∈ Dc v2},
              v1 = v2 → u1 = u2 →
              (⟨v1, ⟨u1, h1⟩⟩ : Σ v : Fin C, {u : Fin R // u ∈ Dc v}) = ⟨v2, ⟨u2, h2⟩⟩ := by
            rintro v1 _ u1 _ h1 h2 rfl rfl; rfl
          exact hsigma_eq (Fin.ext hmod) (Fin.ext hdiv)
        right_inv := fun ⟨a, ha⟩ => by
          apply Subtype.ext
          apply Fin.ext
          have := Nat.div_add_mod a.val C; rw [Nat.mul_comm] at this; exact this }
    calc ∑ v : Fin C, (Dc v).card
        = ∑ v : Fin C, Fintype.card {u : Fin R // u ∈ Dc v} := by simp [Fintype.card_coe]
      _ = Fintype.card (Σ v : Fin C, {u : Fin R // u ∈ Dc v}) := (Fintype.card_sigma).symm
      _ = Fintype.card {a : Fin k // a ∈ D} := Fintype.card_congr e
      _ = D.card := Fintype.card_coe D
  let colsOf (ℓ : Nat) : Finset (Fin C) := Finset.univ.filter (fun v : Fin C => 0 < (Dc v).card ∧ ell v = ℓ)
  have hpool_ex : ∀ ℓ : Fin R, ∃ H : Fin R → Fin (ℓ.val + 1) → Fin P → Bool,
      ((colsOf (ℓ.val + 1)).filter (fun v => ¬ ∃ τ : Fin (ℓ.val + 1) → Fin P,
        ∀ u ∈ Dc v, (∃ r : Fin (ℓ.val + 1), H u r (τ r) = true) ↔ yc v u = true)).card * R ≤
        6 * (colsOf (ℓ.val + 1)).card := by
    intro ℓ
    have hPℓ : 6 * (ℓ.val + 1) * 2 ^ s_eff ≤ P := by
      have h1 : ℓ.val + 1 ≤ R := ℓ.isLt
      have h2 : 6 * (ℓ.val + 1) * 2 ^ s_eff ≤ 6 * R * 2 ^ s_eff := by nlinarith [Nat.two_pow_pos s_eff]
      have h3 : 6 * R * 2 ^ s_eff ≤ 6 * R * R * 2 ^ s_eff := by
        have : 6 * R * 1 ≤ 6 * R * R := Nat.mul_le_mul_left (6 * R) hR_pos
        nlinarith [Nat.two_pow_pos s_eff]
      exact le_trans (le_trans h2 h3) hP_cond
    have hDℓ : ∀ v ∈ colsOf (ℓ.val + 1), (Dc v).card ≤ (ℓ.val + 1) * s_eff := by
      intro v hv
      have heq : ell v = ℓ.val + 1 := (Finset.mem_filter.mp hv).2.2
      rw [← heq]; exact hD_cover v
    rcases exists_or_pool hR_pos (by omega : 1 ≤ ℓ.val + 1) (ℓ.isLt) hs_eff_le hPℓ
        (colsOf (ℓ.val + 1)) Dc yc hDℓ with ⟨H, hH⟩
    refine ⟨H, ?_⟩
    set Bcard := ((colsOf (ℓ.val + 1)).filter (fun v => ¬ ∃ τ : Fin (ℓ.val + 1) → Fin P,
        ∀ u ∈ Dc v, (∃ r : Fin (ℓ.val + 1), H u r (τ r) = true) ↔ yc v u = true)).card
    have hstep1 : Bcard * (6 * R * R * 2 ^ s_eff) ≤ Bcard * P := Nat.mul_le_mul_left Bcard hP_cond
    have hstep2 : Bcard * (6 * R * R * 2 ^ s_eff) ≤ 6 * (ℓ.val + 1) * 2 ^ s_eff * (colsOf (ℓ.val + 1)).card :=
      le_trans hstep1 hH
    have hstep3 : 6 * (ℓ.val + 1) * 2 ^ s_eff * (colsOf (ℓ.val + 1)).card ≤
        6 * R * 2 ^ s_eff * (colsOf (ℓ.val + 1)).card := by
      have hleR : ℓ.val + 1 ≤ R := ℓ.isLt
      have h1 : 6 * (ℓ.val + 1) ≤ 6 * R := by omega
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
    have hstep4 : (Bcard * R) * (6 * R * 2 ^ s_eff) ≤ (colsOf (ℓ.val + 1)).card * (6 * R * 2 ^ s_eff) := by
      have hl : (Bcard * R) * (6 * R * 2 ^ s_eff) = Bcard * (6 * R * R * 2 ^ s_eff) := by ring
      have hr : (colsOf (ℓ.val + 1)).card * (6 * R * 2 ^ s_eff) = 6 * R * 2 ^ s_eff * (colsOf (ℓ.val + 1)).card := by ring
      rw [hl, hr]
      exact le_trans hstep2 hstep3
    have hpos2 : 0 < 6 * R * 2 ^ s_eff := by positivity
    have hBR : Bcard * R ≤ (colsOf (ℓ.val + 1)).card := Nat.le_of_mul_le_mul_right hstep4 hpos2
    omega
  choose Hpool hHpool using hpool_ex
  let flatIdx (ℓ0 : Fin R) (r0 : Fin (ℓ0.val + 1)) (j0 : Fin P) : Nat :=
    (ℓ0.val * R + r0.val) * P + j0.val
  have hflat_lt : ∀ (ℓ0 : Fin R) (r0 : Fin (ℓ0.val + 1)) (j0 : Fin P), flatIdx ℓ0 r0 j0 < R * R * P := by
    intro ℓ0 r0 j0
    dsimp only [flatIdx]
    have h1 : ℓ0.val * R + r0.val < R * R := by
      have hℓ1 : ℓ0.val + 1 ≤ R := ℓ0.isLt
      have hr1 : r0.val < R := lt_of_lt_of_le r0.isLt hℓ1
      nlinarith
    nlinarith [j0.isLt]
  let flatPred (idx : Nat) (u : Fin R) : Bool :=
    let q1 := idx / P
    let jv := idx % P
    let ℓv := q1 / R
    let rv := q1 % R
    if hℓ : ℓv < R then
      if hr : rv < ℓv + 1 then
        if hj : jv < P then Hpool ⟨ℓv, hℓ⟩ u ⟨rv, hr⟩ ⟨jv, hj⟩ else false
      else false
    else false
  have hflatPred_eq : ∀ (ℓ0 : Fin R) (r0 : Fin (ℓ0.val + 1)) (j0 : Fin P) (u : Fin R),
      flatPred (flatIdx ℓ0 r0 j0) u = Hpool ℓ0 u r0 j0 := by
    intro ℓ0 r0 j0 u
    dsimp only [flatPred, flatIdx]
    have hq1 : ((ℓ0.val * R + r0.val) * P + j0.val) / P = ℓ0.val * R + r0.val := by
      rw [Nat.mul_comm (ℓ0.val * R + r0.val) P, Nat.mul_add_div hP_pos, Nat.div_eq_of_lt j0.isLt, Nat.add_zero]
    have hjv : ((ℓ0.val * R + r0.val) * P + j0.val) % P = j0.val := by
      rw [Nat.mul_comm (ℓ0.val * R + r0.val) P, Nat.mul_add_mod, Nat.mod_eq_of_lt j0.isLt]
    have hrlt : r0.val < R := lt_of_lt_of_le r0.isLt ℓ0.isLt
    have hℓv : (ℓ0.val * R + r0.val) / R = ℓ0.val := by
      rw [Nat.mul_comm ℓ0.val R, Nat.mul_add_div hR_pos, Nat.div_eq_of_lt hrlt, Nat.add_zero]
    have hrv : (ℓ0.val * R + r0.val) % R = r0.val := by
      rw [Nat.mul_comm ℓ0.val R, Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]
    rw [hq1, hjv, hℓv, hrv]
    simp only [ℓ0.isLt, r0.isLt, j0.isLt, ↓reduceDIte]
  rcases build_row_family hpq B₀ rowW hrow (R * R * P) flatPred with ⟨B1, poolW, hext1, hsz1, hpool1⟩
  have hlen01 := hext1.size_le
  have hrow1 : ∀ r < 2 ^ p, rowW r < t + 2 + B1.gates.length ∧
      ∀ a, val t B1.toCircuit (rowW r) a = decide (∀ j < p, a.testBit (q + j) = r.testBit j) := by
    intro r hr; rcases hrow r hr with ⟨hl, hv⟩
    exact ⟨by omega, fun a => by rw [hext1.val_eq hl a, hv a]⟩
  have hcol1 : ∀ c < 2 ^ q, colW c < t + 2 + B1.gates.length ∧
      ∀ a, val t B1.toCircuit (colW c) a = decide (∀ j < q, a.testBit j = c.testBit j) := by
    intro c hc; rcases hcol c hc with ⟨hl, hv⟩
    exact ⟨by omega, fun a => by rw [hext1.val_eq hl a, hv a]⟩
  let isCov (v : Fin C) : Prop :=
    ∃ (hd : 0 < (Dc v).card) (hℓ : ell v - 1 < R) (τ : Fin (ell v) → Fin P),
      ∀ u ∈ Dc v, (∃ r : Fin (ell v), Hpool ⟨ell v - 1, hℓ⟩ u ⟨r.val, by
        have hpos : 0 < ell v := by
          dsimp only [ell]
          exact Nat.div_pos (by omega) hs_eff_pos
        have hr := r.isLt
        dsimp only
        omega⟩ (τ r) = true) ↔ yc v u = true
  let colCost (v : Fin C) : Nat :=
    if (Dc v).card = 0 then 0
    else if isCov v then ell v + 1
    else R + 1
  have hbuild_cols : ∀ (nc : Nat) (hnc : nc ≤ C),
      ∃ (B : Bld t) (cw : Nat → Nat),
        Extends B1 B ∧
        B.gates.length ≤ B1.gates.length + (∑ c ∈ Finset.range nc,
          if hc : c < C then colCost ⟨c, hc⟩ else 0) ∧
        ∀ (c : Nat) (hc : c < nc), cw c < t + 2 + B.gates.length ∧
          ∀ (a : Nat) (ha : a < 2 ^ t), val t B.toCircuit (cw c) a =
            if a % C = c then
              if (⟨a / C, by
                have h1 : a < R * C := by rw [hRC]; exact ha
                exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)⟩ : Fin R) ∈ Dc ⟨c, by omega⟩
              then yc ⟨c, by omega⟩ ⟨a / C, by
                have h1 : a < R * C := by rw [hRC]; exact ha
                exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)⟩
              else val t B.toCircuit (cw c) a
            else false := by
    intro nc
    induction nc with
    | zero =>
      intro _
      exact ⟨B1, fun _ => t, Extends.refl B1, by simp, fun _ h => by omega⟩
    | succ c ih =>
      intro hcC
      rcases ih (by omega) with ⟨Bc, cw, hextc, hszc, hokc⟩
      have hlen1c := hextc.size_le
      have hc_lt : c < C := by omega
      let vc : Fin C := ⟨c, hc_lt⟩
      have hsum_step : ∑ i ∈ Finset.range (c + 1), (if hi : i < C then colCost ⟨i, hi⟩ else 0) =
          (∑ i ∈ Finset.range c, if hi : i < C then colCost ⟨i, hi⟩ else 0) + colCost vc := by
        rw [Finset.sum_range_succ]; simp [hc_lt, vc]
      have hcol_iff : ∀ a < 2 ^ t, (∀ j < q, a.testBit j = c.testBit j) ↔ a % C = c := by
        intro a ha
        set r0 := a / C
        set c0 := a % C
        have hc0_lt : c0 < 2 ^ q := Nat.mod_lt a hC_pos
        have ha_decomp : r0 * 2 ^ q + c0 = a := by
          have := Nat.div_add_mod a C; rw [Nat.mul_comm] at this; exact this
        constructor
        · intro hall
          apply nat_eq_of_testBit_lt hc0_lt hc_lt
          intro j hj
          have h1 := (testBit_block_add q c0 r0 hc0_lt).2.2.1 j hj
          rw [ha_decomp] at h1
          rw [← h1, hall j hj]
        · rintro rfl j hj
          have h1 := (testBit_block_add q c0 r0 hc0_lt).2.2.1 j hj
          rw [ha_decomp] at h1
          exact h1
      by_cases hd0 : (Dc vc).card = 0
      · have hcost0 : colCost vc = 0 := by dsimp only [colCost]; simp [hd0]
        refine ⟨Bc, fun c' => if c' = c then t else cw c', hextc, by rw [hsum_step, hcost0]; omega,
          fun c' hc' => ?_⟩
        by_cases hcc : c' = c
        · subst c'
          refine ⟨by simp; omega, fun a ha => ?_⟩
          simp only [↓reduceIte]
          rw [val_t]
          by_cases hmod : a % C = c
          · simp only [hmod, ↓reduceIte]
            have hnot : (⟨a / C, by
                have h1 : a < R * C := by rw [hRC]; exact ha
                exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)⟩ : Fin R) ∉ Dc ⟨c, hc_lt⟩ := by
              intro hmem
              have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
              change (Dc ⟨c, hc_lt⟩).card = 0 at hd0
              omega
            simp only [hnot, ↓reduceIte]
          · simp only [hmod, ↓reduceIte]
        · have hclt : c' < c := by omega
          rcases hokc c' hclt with ⟨hlt1, hv1⟩
          refine ⟨by simp [hcc]; exact hlt1, fun a ha => ?_⟩
          simp only [hcc, ↓reduceIte]
          exact hv1 a ha
      · have hd_pos : 0 < (Dc vc).card := by omega
        have hell_pos : 0 < ell vc := by
          dsimp only [ell]
          exact Nat.div_pos (by omega) hs_eff_pos
        by_cases hcov : isCov vc
        · rcases hcov with ⟨_, hℓlt, τ, hτ⟩
          have hℓeq : ell vc - 1 + 1 = ell vc := by omega
          let ws : Nat → Nat := fun i =>
            if hi : i < ell vc then
              poolW (flatIdx ⟨ell vc - 1, hℓlt⟩ ⟨i, by dsimp only; omega⟩ (τ ⟨i, hi⟩))
            else t
          have hws : ∀ i < ell vc, ws i < t + 2 + Bc.gates.length := by
            intro i hi
            dsimp only [ws]
            simp only [hi, ↓reduceDIte]
            have h1 := (hpool1 _ (hflat_lt ⟨ell vc - 1, hℓlt⟩ ⟨i, by dsimp only; omega⟩ (τ ⟨i, hi⟩))).1
            omega
          rcases build_or_fold Bc ws (ell vc) hws with ⟨Bc1, wOr, hextc1, hszc1, hwor_lt, hwor_val⟩
          have hlen_c1 := hextc1.size_le
          rcases hcol1 c hc_lt with ⟨hcol_lt, hcol_val⟩
          rcases bld_add_and Bc1 (u := colW c) (v := wOr) (by omega) hwor_lt with
            ⟨Bc2, hext12, hszc2, hand_val⟩
          let wnew := t + 2 + Bc1.gates.length
          have hcost_eq : colCost vc = ell vc + 1 := by
            dsimp only [colCost]
            have : isCov vc := ⟨hd_pos, hℓlt, τ, hτ⟩
            simp [hd0, this]
          refine ⟨Bc2, fun c' => if c' = c then wnew else cw c',
            hextc.trans (hextc1.trans hext12), by rw [hsum_step, hcost_eq]; omega, fun c' hc' => ?_⟩
          by_cases hcc : c' = c
          · subst c'
            refine ⟨by simp [wnew]; omega, fun a ha => ?_⟩
            simp only [↓reduceIte, wnew]
            rw [hand_val a, (hextc.trans hextc1).val_eq hcol_lt a, hcol_val a, hwor_val a]
            by_cases hmod : a % C = c
            · simp only [hmod, ↓reduceIte]
              have hcol_true : decide (∀ j < q, a.testBit j = c.testBit j) = true := by
                rw [decide_eq_true_eq, hcol_iff a ha]; exact hmod
              rw [hcol_true, Bool.true_and]
              set u0 : Fin R := ⟨a / C, by
                have h1 : a < R * C := by rw [hRC]; exact ha
                exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)⟩
              by_cases hu0 : u0 ∈ Dc ⟨c, hc_lt⟩
              · simp only [hu0, ↓reduceIte]
                rw [Bool.eq_iff_iff, decide_eq_true_eq]
                rw [← hτ u0 hu0]
                constructor
                · rintro ⟨i, hi, hwi⟩
                  dsimp only [ws] at hwi
                  simp only [hi, ↓reduceDIte] at hwi
                  have hidx := hflat_lt ⟨ell vc - 1, hℓlt⟩ ⟨i, by dsimp only; omega⟩ (τ ⟨i, hi⟩)
                  rw [hextc.val_eq (hpool1 _ hidx).1 a, (hpool1 _ hidx).2 a ha, hflatPred_eq] at hwi
                  exact ⟨⟨i, hi⟩, hwi⟩
                · rintro ⟨r, hr⟩
                  refine ⟨r.val, r.isLt, ?_⟩
                  dsimp only [ws]
                  simp only [r.isLt, ↓reduceDIte]
                  have hidx := hflat_lt ⟨ell vc - 1, hℓlt⟩ ⟨r.val, by have := r.isLt; dsimp only; omega⟩ (τ r)
                  rw [hextc.val_eq (hpool1 _ hidx).1 a, (hpool1 _ hidx).2 a ha, hflatPred_eq]
                  exact hr
              · simp only [hu0, ↓reduceIte]
            · simp only [hmod, ↓reduceIte]
              have hcol_false : decide (∀ j < q, a.testBit j = c.testBit j) = false := by
                rw [decide_eq_false_iff_not, hcol_iff a ha]; exact hmod
              rw [hcol_false, Bool.false_and]
          · have hclt : c' < c := by omega
            rcases hokc c' hclt with ⟨hlt1, hv1⟩
            have hlen_c2 := (hextc1.trans hext12).size_le
            refine ⟨by simp [hcc]; omega, fun a ha => ?_⟩
            simp only [hcc, ↓reduceIte]
            rw [(hextc1.trans hext12).val_eq hlt1 a]
            have hprev := hv1 a ha
            split_ifs at hprev ⊢
            · exact hprev
            · rfl
            · exact hprev
        · have hrowc : ∀ r < 2 ^ p, rowW r < t + 2 + Bc.gates.length ∧
              ∀ a, val t Bc.toCircuit (rowW r) a = decide (∀ j < p, a.testBit (q + j) = r.testBit j) := by
            intro r hr; rcases hrow1 r hr with ⟨hl, hv⟩
            exact ⟨by omega, fun a => by rw [hextc.val_eq hl a, hv a]⟩
          rcases build_row_or hpq Bc rowW hrowc (yc vc) with ⟨Bc1, wOr, hextc1, hszc1, hwor_lt, hwor_val⟩
          have hlen_c1 := hextc1.size_le
          rcases hcol1 c hc_lt with ⟨hcol_lt, hcol_val⟩
          rcases bld_add_and Bc1 (u := colW c) (v := wOr) (by omega) hwor_lt with
            ⟨Bc2, hext12, hszc2, hand_val⟩
          let wnew := t + 2 + Bc1.gates.length
          have hcost_eq : colCost vc = R + 1 := by
            dsimp only [colCost]; simp [hd0, hcov]
          refine ⟨Bc2, fun c' => if c' = c then wnew else cw c',
            hextc.trans (hextc1.trans hext12), by rw [hsum_step, hcost_eq]; omega, fun c' hc' => ?_⟩
          by_cases hcc : c' = c
          · subst c'
            refine ⟨by simp [wnew]; omega, fun a ha => ?_⟩
            simp only [↓reduceIte, wnew]
            rw [hand_val a, (hextc.trans hextc1).val_eq hcol_lt a, hcol_val a, hwor_val a ha]
            by_cases hmod : a % C = c
            · simp only [hmod, ↓reduceIte]
              have hcol_true : decide (∀ j < q, a.testBit j = c.testBit j) = true := by
                rw [decide_eq_true_eq, hcol_iff a ha]; exact hmod
              rw [hcol_true, Bool.true_and]
              split_ifs
              · rfl
              · rfl
            · simp only [hmod, ↓reduceIte]
              have hcol_false : decide (∀ j < q, a.testBit j = c.testBit j) = false := by
                rw [decide_eq_false_iff_not, hcol_iff a ha]; exact hmod
              rw [hcol_false, Bool.false_and]
          · have hclt : c' < c := by omega
            rcases hokc c' hclt with ⟨hlt1, hv1⟩
            have hlen_c2 := (hextc1.trans hext12).size_le
            refine ⟨by simp [hcc]; omega, fun a ha => ?_⟩
            simp only [hcc, ↓reduceIte]
            rw [(hextc1.trans hext12).val_eq hlt1 a]
            have hprev := hv1 a ha
            split_ifs at hprev ⊢
            · exact hprev
            · rfl
            · exact hprev
  rcases hbuild_cols C le_rfl with ⟨B2, cw, hext2, hsz2, hok2⟩
  rcases build_or_fold B2 cw C (fun c hc => (hok2 c hc).1) with ⟨B3, outW, hext3, hsz3, hout_lt, hout_val⟩
  have hsum_cost : (∑ c ∈ Finset.range C, if hc : c < C then colCost ⟨c, hc⟩ else 0) ≤
      D.card / s_eff + 9 * C := by
    have hrew_fin : (∑ c ∈ Finset.range C, if hc : c < C then colCost ⟨c, hc⟩ else 0) =
        ∑ v : Fin C, colCost v := by
      rw [← Fin.sum_univ_eq_sum_range (fun c => if hc : c < C then colCost ⟨c, hc⟩ else 0) C]
      congr 1; funext v; simp [v.isLt]
    rw [hrew_fin]
    let badAll : Finset (Fin C) := Finset.univ.filter (fun v : Fin C => 0 < (Dc v).card ∧ ¬ isCov v)
    have hbad_sum : badAll.card * R ≤ 6 * C := by
      have hpart : badAll = Finset.univ.biUnion (fun ℓ : Fin R =>
          (colsOf (ℓ.val + 1)).filter (fun v => ¬ ∃ τ : Fin (ℓ.val + 1) → Fin P,
            ∀ u ∈ Dc v, (∃ r : Fin (ℓ.val + 1), Hpool ℓ u r (τ r) = true) ↔ yc v u = true)) := by
        ext v
        simp only [badAll, colsOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · rintro ⟨hdpos, hncov⟩
          have hell_pos : 0 < ell v := by
            dsimp only [ell]; exact Nat.div_pos (by omega) hs_eff_pos
          have hell_leR : ell v ≤ R := hell_le v
          refine ⟨⟨ell v - 1, by omega⟩, ⟨hdpos, by dsimp only; omega⟩, ?_⟩
          rintro ⟨τ, hτ⟩
          apply hncov
          refine ⟨hdpos, by omega, fun r => τ ⟨r.val, by have := r.isLt; dsimp only; omega⟩, fun u hu => ?_⟩
          rw [← hτ u hu]
          constructor
          · rintro ⟨r, hr⟩; exact ⟨⟨r.val, by have := r.isLt; dsimp only; omega⟩, hr⟩
          · rintro ⟨r, hr⟩; exact ⟨⟨r.val, by have := r.isLt; dsimp only at this; omega⟩, hr⟩
        · rintro ⟨ℓ, ⟨hdpos, heq⟩, hnot⟩
          refine ⟨hdpos, ?_⟩
          rintro ⟨_, hℓlt, τ, hτ⟩
          apply hnot
          have hℓeq : ℓ = ⟨ell v - 1, hℓlt⟩ := Fin.ext (by dsimp only; omega)
          subst hℓeq
          refine ⟨fun r => τ ⟨r.val, by have := r.isLt; dsimp only at this; omega⟩, fun u hu => ?_⟩
          rw [← hτ u hu]
          constructor
          · rintro ⟨r, hr⟩; exact ⟨⟨r.val, by have := r.isLt; dsimp only at this; omega⟩, hr⟩
          · rintro ⟨r, hr⟩; exact ⟨⟨r.val, by have := r.isLt; dsimp only; omega⟩, hr⟩
      have hbad_le : badAll.card * R ≤ ∑ ℓ : Fin R, 6 * (colsOf (ℓ.val + 1)).card := by
        calc badAll.card * R
            ≤ (∑ ℓ : Fin R, ((colsOf (ℓ.val + 1)).filter (fun v => ¬ ∃ τ : Fin (ℓ.val + 1) → Fin P,
                ∀ u ∈ Dc v, (∃ r : Fin (ℓ.val + 1), Hpool ℓ u r (τ r) = true) ↔ yc v u = true)).card) * R := by
              rw [hpart]; exact Nat.mul_le_mul_right R Finset.card_biUnion_le
          _ = ∑ ℓ : Fin R, ((colsOf (ℓ.val + 1)).filter (fun v => ¬ ∃ τ : Fin (ℓ.val + 1) → Fin P,
                ∀ u ∈ Dc v, (∃ r : Fin (ℓ.val + 1), Hpool ℓ u r (τ r) = true) ↔ yc v u = true)).card * R :=
              Finset.sum_mul _ _ _
          _ ≤ ∑ ℓ : Fin R, 6 * (colsOf (ℓ.val + 1)).card := Finset.sum_le_sum (fun ℓ _ => hHpool ℓ)
      have hdisj_cols : ∑ ℓ : Fin R, (colsOf (ℓ.val + 1)).card ≤ C := by
        have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin R)) : Set (Fin R))
            (fun ℓ : Fin R => colsOf (ℓ.val + 1)) := by
          intro ℓ1 _ ℓ2 _ hne
          change Disjoint (colsOf (ℓ1.val + 1)) (colsOf (ℓ2.val + 1))
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          have e1 := (Finset.mem_filter.mp hv1).2.2
          have e2 := (Finset.mem_filter.mp hv2).2.2
          exact hne (Fin.ext (by omega))
        rw [← Finset.card_biUnion hpw]
        calc (Finset.univ.biUnion (fun ℓ : Fin R => colsOf (ℓ.val + 1))).card
            ≤ (Finset.univ : Finset (Fin C)).card := Finset.card_le_univ _
          _ = C := by simp
      rw [← Finset.mul_sum] at hbad_le
      exact le_trans hbad_le (Nat.mul_le_mul_left 6 hdisj_cols)
    have hsplit : ∀ v : Fin C, colCost v ≤ (Dc v).card / s_eff + 2 + (if v ∈ badAll then R else 0) := by
      intro v
      dsimp only [colCost]
      by_cases hd0 : (Dc v).card = 0
      · simp [hd0]
      · simp only [hd0, ↓reduceIte]
        by_cases hcov : isCov v
        · simp only [hcov, ↓reduceIte]
          have hell_le_div : ell v ≤ (Dc v).card / s_eff + 1 := by
            dsimp only [ell]
            have h1 : (Dc v).card + s_eff - 1 ≤ (Dc v).card + s_eff := by omega
            have h2 := Nat.div_le_div_right (c := s_eff) h1
            rw [Nat.add_div_right _ hs_eff_pos] at h2
            exact h2
          omega
        · have hmem : v ∈ badAll := by
            simp only [badAll, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by omega, hcov⟩
          simp only [hcov, hmem, ↓reduceIte]
          have h0 : 0 ≤ (Dc v).card / s_eff := Nat.zero_le _
          omega
    have hsum_div : ∑ v : Fin C, (Dc v).card / s_eff ≤ D.card / s_eff := by
      rw [← hsum_Dc]
      have hmul : (∑ v : Fin C, (Dc v).card / s_eff) * s_eff ≤ ∑ v : Fin C, (Dc v).card := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro v _
        exact Nat.div_mul_le_self (Dc v).card s_eff
      exact (Nat.le_div_iff_mul_le hs_eff_pos).mpr hmul
    calc ∑ v : Fin C, colCost v
        ≤ ∑ v : Fin C, ((Dc v).card / s_eff + 2 + (if v ∈ badAll then R else 0)) :=
          Finset.sum_le_sum (fun v _ => hsplit v)
      _ = (∑ v : Fin C, (Dc v).card / s_eff) + 2 * C + badAll.card * R := by
          simp [Finset.sum_add_distrib, Finset.sum_const]
          ring
      _ ≤ D.card / s_eff + 2 * C + 6 * C := by omega
      _ ≤ D.card / s_eff + 9 * C := by omega
  have hpool_cost : R * R * P * 2 ^ p = 2 ^ (3 * p + s) := by
    dsimp only [R, P]
    calc 2 ^ p * 2 ^ p * 2 ^ s * 2 ^ p = (2 ^ p * 2 ^ p * 2 ^ p) * 2 ^ s := by ring
      _ = 2 ^ (p + p + p) * 2 ^ s := by rw [← Nat.pow_add, ← Nat.pow_add]
      _ = 2 ^ (3 * p + s) := by rw [← Nat.pow_add]; congr 1; omega
  refine ⟨B3, outW, hext1.trans (hext2.trans hext3), ?_, hout_lt, ?_⟩
  · have htot : B3.gates.length ≤ B₀.gates.length + R * R * P * 2 ^ p +
        (D.card / s_eff + 9 * C) + C := by omega
    rw [hpool_cost] at htot
    dsimp only [C] at htot
    omega
  · intro a ha
    have ha_lt : a.val < 2 ^ t := lt_of_lt_of_le a.isLt hku
    rw [hout_val a.val]
    set c0 := a.val % C
    set r0 := a.val / C
    have hc0_lt : c0 < C := Nat.mod_lt a.val hC_pos
    have hr0_lt : r0 < R := by
      have h1 : a.val < R * C := by rw [hRC]; exact ha_lt
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
    have ha_decomp : r0 * C + c0 = a.val := by
      have := Nat.div_add_mod a.val C; rw [Nat.mul_comm] at this; exact this
    have hu_mem : (⟨r0, hr0_lt⟩ : Fin R) ∈ Dc ⟨c0, hc0_lt⟩ := by
      simp only [Dc, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rw [ha_decomp]; exact a.isLt, ?_⟩
      convert ha using 1
      exact Fin.ext ha_decomp
    have hyc_eq : yc ⟨c0, hc0_lt⟩ ⟨r0, hr0_lt⟩ = f a := by
      dsimp only [yc]
      have hlt : r0 * C + c0 < k := by rw [ha_decomp]; exact a.isLt
      simp only [hlt, ↓reduceDIte]
      congr 1; exact Fin.ext ha_decomp
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨c, hc, hwc⟩
      have hv := (hok2 c hc).2 a.val ha_lt
      have hmod0 : a.val % C = c0 := rfl
      have hdiv0 : a.val / C = r0 := rfl
      rw [hmod0] at hv
      by_cases hcc : c0 = c
      · subst hcc
        simp only [↓reduceIte, hdiv0, hu_mem] at hv
        rw [hv, hyc_eq] at hwc
        exact hwc
      · simp only [hcc, ↓reduceIte] at hv
        rw [hv] at hwc; cases hwc
    · intro hfa
      refine ⟨c0, hc0_lt, ?_⟩
      have hv := (hok2 c0 hc0_lt).2 a.val ha_lt
      have hmod0 : a.val % C = c0 := rfl
      have hdiv0 : a.val / C = r0 := rfl
      simp only [hmod0, ↓reduceIte, hdiv0, hu_mem] at hv
      rw [hv, hyc_eq, hfa]

private lemma log2_bound_1829 {a t : Nat} (_ha : 1 ≤ a) (ht : 100000 * a * a + 10000 ≤ t) :
    1000 * a * (Nat.log2 t + 1) ≤ t := by
  set L := Nat.log2 t + 1
  have ht4 : 4 ≤ t := by nlinarith
  have h2L : t < 2 ^ L := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  have hLbig : 12 ≤ L := by
    by_contra h
    have hL11 : L ≤ 11 := by omega
    have h211 : 2 ^ L ≤ 2 ^ 11 := Nat.pow_le_pow_right (by omega) hL11
    have : t < 2048 := by omega
    nlinarith
  have hpow_cb : ∀ u : Nat, 11 ≤ u → (u + 1) * (u + 1) * (u + 1) ≤ 2 ^ u := by
    intro u
    induction u with
    | zero => intro h; omega
    | succ u ih =>
      intro hu
      by_cases h11 : u < 11
      · have : u + 1 = 11 := by omega
        rw [this]; decide
      · have hih := ih (by omega)
        have hpow : 2 ^ (u + 1) = 2 * 2 ^ u := by rw [Nat.pow_succ]; ring
        nlinarith
  have hL_cube : L * L * L ≤ 2 ^ Nat.log2 t := hpow_cb (Nat.log2 t) (by omega)
  have hLt : L * L * L ≤ t := le_trans hL_cube (Nat.log2_self_le (by omega))
  by_contra hlt
  push Not at hlt
  have h2 : 100000 * a * a ≤ t := by omega
  have h3' : L * L * L * (100000 * a * a) ≤ t * t := Nat.mul_le_mul hLt h2
  have h4' : t * t < (1000 * a * L) * (1000 * a * L) := Nat.mul_lt_mul'' hlt hlt
  nlinarith

private lemma size_arith_1829 {a k t q s_eff Scard : Nat}
    (ha : 1 ≤ a) (ht : 100000 * a * a + 10000 ≤ t) (hkK : 2 ^ (100000 * a * a + 10000) ≤ k)
    (h1000aL : 1000 * a * (Nat.log2 t + 1) ≤ t)
    (hs_eff_eq : s_eff = t - 21 * (Nat.log2 t + 1))
    (h2q_t3 : 2 ^ q * t * t * t ≤ 2 ^ t) (h2t_lt_2k : 2 ^ t < 2 * k)
    (hScard : 2 * Scard + k / a ≤ 3 * k) :
    Scard / s_eff + 27 * 2 ^ q ≤ 3 * k / (2 * t) := by
  set L := Nat.log2 t + 1
  have h1000L : 1000 * L ≤ t := by nlinarith
  have hs_eff_pos : 0 < s_eff := by omega
  have h2q_bound : 27 * 2 ^ q * t * t * t ≤ 54 * k := by
    calc 27 * 2 ^ q * t * t * t = 27 * (2 ^ q * t * t * t) := by ring
      _ ≤ 27 * 2 ^ t := Nat.mul_le_mul_left 27 h2q_t3
      _ ≤ 27 * (2 * k) := Nat.mul_le_mul_left 27 (le_of_lt h2t_lt_2k)
      _ = 54 * k := by ring
  have hS_mul : (Scard / s_eff) * s_eff ≤ Scard := Nat.div_mul_le_self _ _
  have h1 : (Scard / s_eff) * (2 * t) * s_eff ≤ 2 * Scard * t := by
    calc (Scard / s_eff) * (2 * t) * s_eff = ((Scard / s_eff) * s_eff) * (2 * t) := by ring
      _ ≤ Scard * (2 * t) := Nat.mul_le_mul_right _ hS_mul
      _ = 2 * Scard * t := by ring
  have hka : k ≤ a * (k / a) + a := by
    have := Nat.lt_div_mul_add (a := k) (by omega : 0 < a)
    nlinarith
  have h2 : 2 * Scard * t + (k / a) * t ≤ 3 * k * t := by
    have := Nat.mul_le_mul_right t hScard
    rw [Nat.add_mul] at this; exact this
  have hgap : 2 * Scard * t + 63 * L * k + 108 * k ≤ 3 * k * t := by
    set T0 := 100000 * a * a + 10000
    have h2T : T0 * T0 ≤ 2 ^ T0 := sq_le_two_pow T0 (by dsimp only [T0]; nlinarith)
    have hT0_le : T0 ≤ 2 ^ T0 := le_trans (Nat.le_mul_self T0) h2T
    have hT0_ge : 100 * a ≤ T0 := by dsimp only [T0]; nlinarith
    have hk_ge_100a : 100 * a ≤ k := by omega
    have hkt_gap : (63 * L * k + 108 * k) * a ≤ (k / a) * t * a := by
      have hdiv_ge : k - a ≤ a * (k / a) := by omega
      have hL1 : 1 ≤ L := by omega
      have h2' : 2 * ((63 * L + 108) * a) ≤ t := by nlinarith
      have h3' : k ≤ 2 * (k - a) := by omega
      have h4' : (63 * L + 108) * a * k ≤ t * (k - a) := by nlinarith
      have h5' : t * (k - a) ≤ t * (a * (k / a)) := Nat.mul_le_mul_left t hdiv_ge
      have h6' : (63 * L * k + 108 * k) * a = (63 * L + 108) * a * k := by ring
      have h7' : (k / a) * t * a = t * (a * (k / a)) := by ring
      omega
    have hkt_gap' : 63 * L * k + 108 * k ≤ (k / a) * t :=
      Nat.le_of_mul_le_mul_right hkt_gap (by omega)
    omega
  have h2q_t : 27 * 2 ^ q * (2 * t) * s_eff ≤ 108 * k := by
    have hs_le_t : s_eff ≤ t := by omega
    have h1' : 27 * 2 ^ q * (2 * t) * s_eff ≤ 2 * (27 * 2 ^ q * t * t * t) := by
      have hts : t * s_eff ≤ t * t := Nat.mul_le_mul_left t hs_le_t
      have htt : t * t ≤ t * t * t := Nat.le_mul_of_pos_right _ (by omega)
      have h2t : 2 * t * s_eff ≤ 2 * t * t * t := by nlinarith
      calc 27 * 2 ^ q * (2 * t) * s_eff = 27 * 2 ^ q * (2 * t * s_eff) := by ring
        _ ≤ 27 * 2 ^ q * (2 * t * t * t) := Nat.mul_le_mul_left _ h2t
        _ = 2 * (27 * 2 ^ q * t * t * t) := by ring
    omega
  have hseff_eq : 3 * k * s_eff = 3 * k * t - 63 * L * k := by
    rw [hs_eff_eq, Nat.mul_sub_left_distrib]
    congr 1; ring
  have h4 : (Scard / s_eff + 27 * 2 ^ q) * (2 * t) * s_eff ≤ 3 * k * s_eff := by
    have h_expand : (Scard / s_eff + 27 * 2 ^ q) * (2 * t) * s_eff =
        (Scard / s_eff) * (2 * t) * s_eff + 27 * 2 ^ q * (2 * t) * s_eff := by ring
    rw [h_expand, hseff_eq]
    omega
  have h5 : (Scard / s_eff + 27 * 2 ^ q) * (2 * t) ≤ 3 * k :=
    Nat.le_of_mul_le_mul_right h4 hs_eff_pos
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * t)).mpr h5

private lemma exp_arith_1829 {a k t A Scard : Nat}
    (ha : 1 ≤ a) (ht : 100000 * a * a + 10000 ≤ t) (hkK : 2 ^ (100000 * a * a + 10000) ≤ k)
    (hkl : 2 ^ (t - 1) < k) (h1000aL : 1000 * a * (Nat.log2 t + 1) ≤ t)
    (hA : A = 3 * k / (2 * t)) (hScard : 3 * k + 2 * (k / a) ≤ 2 * Scard) :
    k / (2 * a) + (4 + 5 * A + t * A + 2 * t) ≤ Scard := by
  have hA_mul : 2 * t * A ≤ 3 * k := by rw [hA, Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hka_half : 2 * (k / (2 * a)) ≤ k / a := by
    have h1 : (k / (2 * a)) * (2 * a) ≤ k := Nat.div_mul_le_self _ _
    have h2 : (2 * (k / (2 * a))) * a ≤ k := by nlinarith
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h2
  have hka_ge : k ≤ a * (k / a) + a := by
    have := Nat.lt_div_mul_add (a := k) (by omega : 0 < a)
    nlinarith
  have ht_ge : 1000 * a ≤ t := by
    have hL1 : 1 ≤ Nat.log2 t + 1 := by omega
    nlinarith
  have h2t2 : 2 * t * t ≤ k := by
    have hpow_cb : ∀ u : Nat, 11 ≤ u → (u + 1) * (u + 1) * (u + 1) ≤ 2 ^ u := by
      intro u
      induction u with
      | zero => intro h; omega
      | succ u ih =>
        intro hu
        by_cases h11 : u < 11
        · have : u + 1 = 11 := by omega
          rw [this]; decide
        · have hih := ih (by omega)
          have hpow : 2 ^ (u + 1) = 2 * 2 ^ u := by rw [Nat.pow_succ]; ring
          nlinarith
    have hc := hpow_cb (t - 1) (by omega)
    have ht1 : t - 1 + 1 = t := by omega
    rw [ht1] at hc
    nlinarith
  set T0 := 100000 * a * a + 10000
  have h2T : T0 * T0 ≤ 2 ^ T0 := sq_le_two_pow T0 (by dsimp only [T0]; nlinarith)
  have hT0_le : T0 ≤ 2 ^ T0 := le_trans (Nat.le_mul_self T0) h2T
  have hT0_ge : 100 * a ≤ T0 := by dsimp only [T0]; nlinarith
  have hk_ge_100a : 100 * a ≤ k := by omega
  have h10A : 10 * A * t ≤ 15 * k := by nlinarith
  have h_chk : (4 + 5 * A + 2 * t) * 2 * (a * t) ≤ (k / a) * (a * t) := by
    have hka_mul : k - a ≤ a * (k / a) := by omega
    have h1 : (4 + 5 * A + 2 * t) * 2 * t ≤ 25 * k := by nlinarith
    have hk2 : k ≤ 2 * (k - a) := by omega
    have h50 : 50 * a ≤ t := by omega
    have h2 : 25 * k * a ≤ (k - a) * t := by nlinarith
    have h3 : (k - a) * t ≤ a * (k / a) * t := Nat.mul_le_mul_right t hka_mul
    calc (4 + 5 * A + 2 * t) * 2 * (a * t) = ((4 + 5 * A + 2 * t) * 2 * t) * a := by ring
      _ ≤ (25 * k) * a := Nat.mul_le_mul_right a h1
      _ ≤ (k - a) * t := h2
      _ ≤ a * (k / a) * t := h3
      _ = (k / a) * (a * t) := by ring
  have ht_small : (4 + 5 * A + 2 * t) * 2 ≤ k / a :=
    Nat.le_of_mul_le_mul_right h_chk (by nlinarith)
  have h2tA : 2 * (t * A) ≤ 3 * k := by nlinarith
  omega

private theorem main_core :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ a : Nat, 1 ≤ a → ∃ K : Nat, ∀ k t : Nat, K ≤ k → 2^(t-1) < k → k ≤ 2^t →
      let names := Fin 2 → Fin k → Bool
      let raw := fun r : Fin k => List.ofFn (fun i : Fin t => r.val.testBit i.val) ++ [false,true]
      let accepts := fun y : names => ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C ∧
        C.size ≤ 3*k/(2*t) ∧ ∃ out : Fin 2 → Fin (t+2+C.size), ∀ i r,
          (C.wires (raw r)).getD (out i).val false = y i r
      let matches_ := fun (S : Finset (Fin 2 × Fin k)) (x y : names) =>
        ∀ z ∈ S, x z.1 z.2 = y z.1 z.2
      let rare := fun (p : names → Prop) =>
        2^(k/(2*a)) * ((Finset.univ : Finset names).filter p).card ≤ 2^(2*k)
      (∀ S : Finset (Fin 2 × Fin k),
        let extends_ := fun x : names => ∃ y : names, accepts y ∧ matches_ S x y
        (2*S.card + k/a ≤ 3*k → ∀ x, extends_ x) ∧
        (3*k + 2*(k/a) ≤ 2*S.card → rare extends_)) ∧
      ∀ (m : Nat) (sets : Fin m → Finset (Fin 2 × Fin k)) (words : Fin m → names),
        m ≤ 2^(3*k/2-k/a) →
        let rejected := fun x : names => ∃ j, matches_ (sets j) x (words j)
        (∀ x, accepts x → ¬ rejected x) → rare rejected := by
  intro a ha
  let T0 := 100000 * a * a + 10000
  refine ⟨2 ^ T0, fun k t hkK hkl hku => ?_⟩
  intro names raw accepts matches_ rare
  have ht : T0 ≤ t := by
    by_contra hlt
    push Not at hlt
    have : 2 ^ t < 2 ^ T0 := Nat.pow_lt_pow_right (by omega) hlt
    omega
  have h1000aL : 1000 * a * (Nat.log2 t + 1) ≤ t := log2_bound_1829 ha ht
  set L := Nat.log2 t + 1
  have h1000L : 1000 * L ≤ t := by nlinarith
  have hL_pos : 1 ≤ L := by omega
  have ht_lt_2L : t < 2 ^ L := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  have h2t_lt_2k : 2 ^ t < 2 * k := by
    have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    omega
  have hk_ge_2t1 : 2 ^ (t - 1) < k := hkl
  let p := 3 * L
  let q := t - p
  let s := t - 12 * L
  let s_eff := t - 21 * L
  have hpq : p + q = t := by dsimp only [p, q]; omega
  have hs_eff_pos : 0 < s_eff := by dsimp only [s_eff]; omega
  have hs_eff_le : s_eff ≤ 2 ^ p := by
    have h1 : t < 2 ^ L := ht_lt_2L
    have h2 : 2 ^ L ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) (by dsimp only [p]; omega)
    dsimp only [s_eff]; omega
  have hP_cond : 6 * 2 ^ p * 2 ^ p * 2 ^ s_eff ≤ 2 ^ s := by
    have h1 : 6 ≤ 2 ^ (3 * L) := by
      have : 3 ≤ 3 * L := by omega
      have h23 : 2 ^ 3 ≤ 2 ^ (3 * L) := Nat.pow_le_pow_right (by omega) this
      omega
    have h2 : 2 ^ (3 * L) * 2 ^ p * 2 ^ p * 2 ^ s_eff = 2 ^ s := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
      congr 1; dsimp only [p, s, s_eff]; omega
    calc 6 * 2 ^ p * 2 ^ p * 2 ^ s_eff ≤ 2 ^ (3 * L) * 2 ^ p * 2 ^ p * 2 ^ s_eff := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1))
      _ = 2 ^ s := h2
  have h3p_s : 3 * p + s = q := by dsimp only [p, q, s]; omega
  have h2q_t3 : 2 ^ q * t * t * t ≤ 2 ^ t := by
    have h1 : t * t * t ≤ 2 ^ p := by
      have h1a : t ≤ 2 ^ L := le_of_lt ht_lt_2L
      calc t * t * t ≤ 2 ^ L * 2 ^ L * 2 ^ L := Nat.mul_le_mul (Nat.mul_le_mul h1a h1a) h1a
        _ = 2 ^ p := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; dsimp only [p]; omega
    calc 2 ^ q * t * t * t = 2 ^ q * (t * t * t) := by ring
      _ ≤ 2 ^ q * 2 ^ p := Nat.mul_le_mul_left _ h1
      _ = 2 ^ t := by rw [← Nat.pow_add, Nat.add_comm, hpq]
  have h2p_le_2q : 2 ^ p ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by dsimp only [p, q]; omega)
  have ht_le_2q : t ≤ 2 ^ q := by
    have h1 : t < 2 ^ L := ht_lt_2L
    have h2 : 2 ^ L ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by dsimp only [q, p]; omega)
    omega
  have hpart1a : ∀ S : Finset (Fin 2 × Fin k), 2 * S.card + k / a ≤ 3 * k →
      ∀ x : names, ∃ y : names, accepts y ∧ matches_ S x y := by
    intro S hScard x
    let S0 : Finset (Fin k) := Finset.univ.filter (fun r : Fin k => ((0 : Fin 2), r) ∈ S)
    let S1 : Finset (Fin k) := Finset.univ.filter (fun r : Fin k => ((1 : Fin 2), r) ∈ S)
    have hS01 : S0.card + S1.card = S.card := by
      let S0' := S.filter (fun z : Fin 2 × Fin k => z.1 = 0)
      let S1' := S.filter (fun z : Fin 2 × Fin k => z.1 = 1)
      have h0 : S0.card = S0'.card := by
        apply Finset.card_bij (fun r _ => ((0 : Fin 2), r))
        · intro r hr; simp only [S0, S0', Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact ⟨hr, trivial⟩
        · intro r1 _ r2 _ h; exact congrArg Prod.snd h
        · intro ⟨i, r⟩ hz
          simp only [S0', Finset.mem_filter] at hz
          rcases hz with ⟨hz1, hz2⟩
          refine ⟨r, ?_, Prod.ext hz2.symm rfl⟩
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
          rwa [hz2] at hz1
      have h1 : S1.card = S1'.card := by
        apply Finset.card_bij (fun r _ => ((1 : Fin 2), r))
        · intro r hr; simp only [S1, S1', Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact ⟨hr, trivial⟩
        · intro r1 _ r2 _ h; exact congrArg Prod.snd h
        · intro ⟨i, r⟩ hz
          simp only [S1', Finset.mem_filter] at hz
          rcases hz with ⟨hz1, hz2⟩
          refine ⟨r, ?_, Prod.ext hz2.symm rfl⟩
          simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
          rwa [hz2] at hz1
      have hdisj : Disjoint S0' S1' := by
        rw [Finset.disjoint_left]
        intro z hz0 hz1
        have e0 := (Finset.mem_filter.mp hz0).2
        have e1 := (Finset.mem_filter.mp hz1).2
        rw [e0] at e1; cases e1
      have hunion : S0' ∪ S1' = S := by
        ext ⟨i, r⟩
        simp only [S0', S1', Finset.mem_union, Finset.mem_filter]
        fin_cases i <;> simp
      rw [h0, h1, ← Finset.card_union_of_disjoint hdisj, hunion]
    rcases build_negs t t le_rfl with ⟨B0, negW, hsz0, hneg0⟩
    rcases build_minterms B0 negW hneg0 q p (by omega) with ⟨B1, rowW, hext1, hsz1, hrow1⟩
    have hneg1 : ∀ j < t, negW j < t + 2 + B1.gates.length ∧ ∀ u, val t B1.toCircuit (negW j) u = !(u.testBit j) := by
      intro j hj; rcases hneg0 j hj with ⟨hl, hv⟩; have := hext1.size_le
      exact ⟨by omega, fun u => by rw [hext1.val_eq hl u, hv u]⟩
    rcases build_minterms B1 negW hneg1 0 q (by omega) with ⟨B2, colW, hext2, hsz2, hcol2⟩
    have hrow2 : ∀ r < 2 ^ p, rowW r < t + 2 + B2.gates.length ∧
        ∀ u, val t B2.toCircuit (rowW r) u = decide (∀ j < p, u.testBit (q + j) = r.testBit j) := by
      intro r hr; rcases hrow1 r hr with ⟨hl, hv⟩; have := hext2.size_le
      exact ⟨by omega, fun u => by rw [hext2.val_eq hl u, hv u]⟩
    have hcol2' : ∀ c < 2 ^ q, colW c < t + 2 + B2.gates.length ∧
        ∀ u, val t B2.toCircuit (colW c) u = decide (∀ j < q, u.testBit j = c.testBit j) := by
      intro c hc; rcases hcol2 c hc with ⟨hl, hv⟩
      exact ⟨hl, fun u => by simpa using hv u⟩
    rcases build_partial_lupanov hku hpq hs_eff_pos hs_eff_le hP_cond B2 rowW colW hrow2 hcol2' S0 (x 0) with
      ⟨B3, w0, hext3, hsz3, hw0_lt, hw0_val⟩
    have hrow3 : ∀ r < 2 ^ p, rowW r < t + 2 + B3.gates.length ∧
        ∀ u, val t B3.toCircuit (rowW r) u = decide (∀ j < p, u.testBit (q + j) = r.testBit j) := by
      intro r hr; rcases hrow2 r hr with ⟨hl, hv⟩; have := hext3.size_le
      exact ⟨by omega, fun u => by rw [hext3.val_eq hl u, hv u]⟩
    have hcol3 : ∀ c < 2 ^ q, colW c < t + 2 + B3.gates.length ∧
        ∀ u, val t B3.toCircuit (colW c) u = decide (∀ j < q, u.testBit j = c.testBit j) := by
      intro c hc; rcases hcol2' c hc with ⟨hl, hv⟩; have := hext3.size_le
      exact ⟨by omega, fun u => by rw [hext3.val_eq hl u, hv u]⟩
    rcases build_partial_lupanov hku hpq hs_eff_pos hs_eff_le hP_cond B3 rowW colW hrow3 hcol3 S1 (x 1) with
      ⟨B4, w1, hext4, hsz4, hw1_lt, hw1_val⟩
    have hB4_size : B4.gates.length ≤ 3 * k / (2 * t) := by
      have hdiv_add : S0.card / s_eff + S1.card / s_eff ≤ S.card / s_eff := by
        rw [← hS01]
        have hmul : (S0.card / s_eff + S1.card / s_eff) * s_eff ≤ S0.card + S1.card := by
          rw [Nat.add_mul]
          exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
        exact (Nat.le_div_iff_mul_le hs_eff_pos).mpr hmul
      have htot_raw : B4.gates.length ≤ S.card / s_eff + 27 * 2 ^ q := by
        rw [h3p_s] at hsz3 hsz4
        omega
      have hsz_arith := size_arith_1829 ha ht hkK h1000aL rfl h2q_t3 h2t_lt_2k hScard
      exact le_trans htot_raw hsz_arith
    have hlen34 := hext4.size_le
    let out : Fin 2 → Fin (t + 2 + B4.toCircuit.size) := fun i =>
      if i = 0 then ⟨w0, by change w0 < t + 2 + B4.gates.length; omega⟩
      else ⟨w1, hw1_lt⟩
    have hout0 : (out 0).val = w0 := by dsimp only [out]; simp
    have hout1 : (out 1).val = w1 := by dsimp only [out]; simp
    let y : names := fun i r => (B4.toCircuit.wires (raw r)).getD (out i).val false
    refine ⟨y, ⟨B4.toCircuit, B4.legal.1, B4.legal.2, hB4_size, out, fun _ _ => rfl⟩, ?_⟩
    intro z hz
    rcases z with ⟨i, r⟩
    fin_cases i
    · dsimp only at hz ⊢
      have hr0 : r ∈ S0 := by simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]; exact hz
      change x 0 r = (B4.toCircuit.wires (raw r)).getD (out 0).val false
      rw [hout0]
      have hval := hw0_val r hr0
      have hval4 : val t B4.toCircuit w0 r.val = x 0 r := by
        rw [hext4.val_eq hw0_lt r.val, hval]
      exact hval4.symm
    · dsimp only at hz ⊢
      have hr1 : r ∈ S1 := by simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]; exact hz
      change x 1 r = (B4.toCircuit.wires (raw r)).getD (out 1).val false
      rw [hout1]
      have hval := hw1_val r hr1
      exact hval.symm
  have hpart1b : ∀ S : Finset (Fin 2 × Fin k), 3 * k + 2 * (k / a) ≤ 2 * S.card →
      rare (fun x => ∃ y : names, accepts y ∧ matches_ S x y) := by
    intro S hScard
    dsimp only [rare]
    let Acc := (Finset.univ : Finset names).filter accepts
    refine le_trans (Nat.mul_le_mul_left (2 ^ (k / (2 * a)))
      (show _ ≤ Acc.card * 2 ^ (2 * k - S.card) from ?_)) ?_
    · refine le_trans (Finset.card_le_card
        (t := Acc.biUnion (fun y => (Finset.univ : Finset names).filter (fun x => matches_ S x y))) ?_) ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨y, hy, hxy⟩
        rw [Finset.mem_biUnion]
        refine ⟨y, by simp [Acc, hy], by simp [hxy]⟩
      · calc (Acc.biUnion (fun y => (Finset.univ : Finset names).filter (fun x => matches_ S x y))).card
            ≤ ∑ y ∈ Acc, ((Finset.univ : Finset names).filter (fun x => matches_ S x y)).card :=
              Finset.card_biUnion_le
          _ = ∑ _y ∈ Acc, 2 ^ (2 * k - S.card) := by
              congr 1; funext y; exact card_matches_eq S y
          _ = Acc.card * 2 ^ (2 * k - S.card) := by simp [Finset.sum_const]
    · set A := 3 * k / (2 * t)
      have hAcc_le : Acc.card ≤ 9 * 27 ^ A * (t + 2 + A) ^ (A + 2) := card_accepts_le
      have hU_le_2t : t + 2 + A ≤ 2 ^ t := by
        have hA_le : A * (2 * t) ≤ 3 * k := Nat.div_mul_le_self _ _
        have ht_ge10 : 10 ≤ t := by omega
        have h2t_ge : t + 2 ≤ 2 ^ (t - 1) := by
          have hsq := sq_le_two_pow (t - 1) (by omega)
          have htm1 : t + 2 ≤ (t - 1) * (t - 1) := by
            have : t = (t - 1) + 1 := by omega
            nlinarith
          exact le_trans htm1 hsq
        have hA_half : A ≤ 2 ^ (t - 1) := by
          have h1 : A * (2 * t) ≤ 3 * 2 ^ t := le_trans hA_le (Nat.mul_le_mul_left 3 hku)
          have h2 : 2 ^ t = 2 * 2 ^ (t - 1) := by
            conv_lhs => rw [show t = (t - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          nlinarith
        have hpow : 2 ^ t = 2 ^ (t - 1) + 2 ^ (t - 1) := by
          have h2 : 2 ^ t = 2 * 2 ^ (t - 1) := by
            conv_lhs => rw [show t = (t - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          omega
        omega
      have hAcc_pow : Acc.card ≤ 2 ^ (4 + 5 * A + t * A + 2 * t) := by
        have h9 : 9 ≤ 2 ^ 4 := by decide
        have h27 : 27 ^ A ≤ (2 ^ 5) ^ A := Nat.pow_le_pow_left (by decide) A
        have hU : (t + 2 + A) ^ (A + 2) ≤ (2 ^ t) ^ (A + 2) := Nat.pow_le_pow_left hU_le_2t (A + 2)
        calc Acc.card ≤ 9 * 27 ^ A * (t + 2 + A) ^ (A + 2) := hAcc_le
          _ ≤ 2 ^ 4 * (2 ^ 5) ^ A * (2 ^ t) ^ (A + 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul h9 h27) hU
          _ = 2 ^ (4 + 5 * A + t * A + 2 * t) := by
              rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
              congr 1; ring
      have hS_le_2k : S.card ≤ 2 * k := by
        calc S.card ≤ (Finset.univ : Finset (Fin 2 × Fin k)).card := Finset.card_le_univ _
          _ = 2 * k := by simp [Fintype.card_prod]
      have hexp_le : k / (2 * a) + (4 + 5 * A + t * A + 2 * t) ≤ S.card :=
        exp_arith_1829 ha ht hkK hkl h1000aL rfl hScard
      calc 2 ^ (k / (2 * a)) * (Acc.card * 2 ^ (2 * k - S.card))
          ≤ 2 ^ (k / (2 * a)) * (2 ^ (4 + 5 * A + t * A + 2 * t) * 2 ^ (2 * k - S.card)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hAcc_pow)
        _ = 2 ^ (k / (2 * a) + (4 + 5 * A + t * A + 2 * t) + (2 * k - S.card)) := by
            rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
        _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨fun S => ⟨hpart1a S, hpart1b S⟩, ?_⟩
  intro m sets words hm rejected hno
  dsimp only [rare]
  have hka_le : k / a ≤ k := Nat.div_le_self k a
  have hS_big : ∀ j : Fin m, k / (2 * a) + (3 * k / 2 - k / a) ≤ (sets j).card := by
    intro j
    have hnot : ¬ (2 * (sets j).card + k / a ≤ 3 * k) := by
      intro hle
      rcases hpart1a (sets j) hle (words j) with ⟨y, hy, hmatch⟩
      have hrej : rejected y := ⟨j, fun z hz => (hmatch z hz).symm⟩
      exact hno y hy hrej
    have hka_half : 2 * (k / (2 * a)) ≤ k / a := by
      have h1 : (k / (2 * a)) * (2 * a) ≤ k := Nat.div_mul_le_self _ _
      have h2 : (2 * (k / (2 * a))) * a ≤ k := by nlinarith
      exact (Nat.le_div_iff_mul_le (by omega)).mpr h2
    omega
  refine le_trans (Nat.mul_le_mul_left (2 ^ (k / (2 * a)))
    (show _ ≤ ∑ j : Fin m, 2 ^ (2 * k - (sets j).card) from ?_)) ?_
  · refine le_trans (Finset.card_le_card
      (t := (Finset.univ : Finset (Fin m)).biUnion (fun j =>
        (Finset.univ : Finset names).filter (fun x => matches_ (sets j) x (words j)))) ?_) ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, rejected] at hx
      rcases hx with ⟨j, hj⟩
      rw [Finset.mem_biUnion]
      exact ⟨j, Finset.mem_univ j, by simp [hj]⟩
    · calc ((Finset.univ : Finset (Fin m)).biUnion (fun j =>
              (Finset.univ : Finset names).filter (fun x => matches_ (sets j) x (words j)))).card
          ≤ ∑ j : Fin m, ((Finset.univ : Finset names).filter (fun x => matches_ (sets j) x (words j))).card :=
            Finset.card_biUnion_le
        _ = ∑ j : Fin m, 2 ^ (2 * k - (sets j).card) := by
            congr 1; funext j; exact card_matches_eq (sets j) (words j)
  · have hterm : ∀ j : Fin m, 2 ^ (k / (2 * a)) * 2 ^ (2 * k - (sets j).card) ≤
        2 ^ (2 * k - (3 * k / 2 - k / a)) := by
      intro j
      have hbig := hS_big j
      have hS_le_2k : (sets j).card ≤ 2 * k := by
        calc (sets j).card ≤ (Finset.univ : Finset (Fin 2 × Fin k)).card := Finset.card_le_univ _
          _ = 2 * k := by simp [Fintype.card_prod]
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    calc 2 ^ (k / (2 * a)) * ∑ j : Fin m, 2 ^ (2 * k - (sets j).card)
        = ∑ j : Fin m, 2 ^ (k / (2 * a)) * 2 ^ (2 * k - (sets j).card) := Finset.mul_sum _ _ _
      _ ≤ ∑ _j : Fin m, 2 ^ (2 * k - (3 * k / 2 - k / a)) := Finset.sum_le_sum (fun j _ => hterm j)
      _ = m * 2 ^ (2 * k - (3 * k / 2 - k / a)) := by simp [Finset.sum_const]
      _ ≤ 2 ^ (3 * k / 2 - k / a) * 2 ^ (2 * k - (3 * k / 2 - k / a)) :=
          Nat.mul_le_mul_right _ hm
      _ = 2 ^ (2 * k) := by
          rw [← Nat.pow_add]
          congr 1
          have hsub_le : 3 * k / 2 - k / a ≤ 3 * k / 2 := Nat.sub_le _ _
          omega

end PEqualNP.Outside.L_lib_1829_aux

theorem PEqualNP.Outside.L_lib_1829 :

    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ a : Nat, 1 ≤ a → ∃ K : Nat, ∀ k t : Nat, K ≤ k → 2^(t-1) < k → k ≤ 2^t →
      let names := Fin 2 → Fin k → Bool
      let raw := fun r : Fin k => List.ofFn (fun i : Fin t => r.val.testBit i.val) ++ [false,true]
      let accepts := fun y : names => ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C ∧
        C.size ≤ 3*k/(2*t) ∧ ∃ out : Fin 2 → Fin (t+2+C.size), ∀ i r,
          (C.wires (raw r)).getD (out i).val false = y i r
      let matches_ := fun (S : Finset (Fin 2 × Fin k)) (x y : names) =>
        ∀ z ∈ S, x z.1 z.2 = y z.1 z.2
      let rare := fun (p : names → Prop) =>
        2^(k/(2*a)) * ((Finset.univ : Finset names).filter p).card ≤ 2^(2*k)
      (∀ S : Finset (Fin 2 × Fin k),
        let extends_ := fun x : names => ∃ y : names, accepts y ∧ matches_ S x y
        (2*S.card + k/a ≤ 3*k → ∀ x, extends_ x) ∧
        (3*k + 2*(k/a) ≤ 2*S.card → rare extends_)) ∧
      ∀ (m : Nat) (sets : Fin m → Finset (Fin 2 × Fin k)) (words : Fin m → names),
        m ≤ 2^(3*k/2-k/a) →
        let rejected := fun x : names => ∃ j, matches_ (sets j) x (words j)
        (∀ x, accepts x → ¬ rejected x) → rare rejected
    := by
  exact PEqualNP.Outside.L_lib_1829_aux.main_core
