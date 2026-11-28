import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1656_aux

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

private lemma attach_lupanov_mask {k t M : Nat} (hku : k ≤ 2 ^ t) (hMk : M ≤ k)
    (ht : 1000 ≤ t) (h1000L : 1000 * (Nat.log2 t + 1) ≤ 2 * t)
    (B₀ : Bld t) (u : Fin M → Bool) :
    let L := Nat.log2 t + 1
    let pr := 3 * L
    let qr := t - pr
    let sr := t - 6 * L
    let RM := (M + 2 ^ qr - 1) / 2 ^ qr
    let nM := (RM + sr - 1) / sr
    ∃ (B : Bld t) (wM : Nat),
      Extends B₀ B ∧
      B.gates.length ≤ B₀.gates.length + t + 2 * 2 ^ pr + 2 * 2 ^ qr + nM * 2 ^ sr + 2 ^ qr * (nM + 2) ∧
      wM < t + 2 + B.gates.length ∧
      ∀ a : Fin k, val t B.toCircuit wM a.val = (if h : a.val < M then u ⟨a.val, h⟩ else false) := by
  intro L pr qr sr RM nM
  have hpq : pr + qr = t := by omega
  have hs_pos : 0 < sr := by omega
  have hM2t : M ≤ 2 ^ t := le_trans hMk hku
  rcases build_negs_from B₀ t le_rfl with ⟨B₁, negW, he1, hsz1, hneg1⟩
  let fM (n : Nat) : Bool := if h : n < M then u ⟨n, h⟩ else false
  rcases lupanov_window (off := 0) (m := t) (N := M) (p := pr) (q := qr) (s := sr)
    B₁ negW hneg1 (by omega) hpq hM2t hs_pos fM (fun n hn => by simp [fM, show ¬(n < M) by omega]) with
    ⟨B₂, wM, he2, hsz2, hwM_lt, hwM_val⟩
  have hsz2' : B₂.gates.length ≤ B₁.gates.length + 2 * 2 ^ pr + 2 * 2 ^ qr + nM * 2 ^ sr + 2 ^ qr * (nM + 2) := hsz2
  refine ⟨B₂, wM, he1.trans he2, by omega, hwM_lt, fun a => ?_⟩
  rw [hwM_val a.val]
  have ha_lt : a.val < 2 ^ t := lt_of_lt_of_le a.isLt hku
  simp only [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt ha_lt, fM]

private lemma mask_cost_arith {p q k t : Nat} (hp : 0 < p) (h4pq : 4 * p < q)
    (ht : 4000000 * q * q + 1000 ≤ t) (hkl : 2 ^ (t - 1) < k) (hku : k ≤ 2 ^ t) :
    let M := p * k / q
    let L := Nat.log2 t + 1
    let pr := 3 * L
    let qr := t - pr
    let sr := t - 6 * L
    let RM := (M + 2 ^ qr - 1) / 2 ^ qr
    let nM := (RM + sr - 1) / sr
    let maskCost := t + 2 * 2 ^ pr + 2 * 2 ^ qr + nM * 2 ^ sr + 2 ^ qr * (nM + 2)
    let A := (7 * q + 4 * p) * k / (8 * q * t)
    let s := 3 * k / (2 * t)
    (1000 * L ≤ 2 * t) ∧
    (0 < A) ∧
    ((t + 2) + A * (27 ^ A * (t + 2 + A) ^ (A + 1)) < 2 ^ k) ∧
    (s + 2 * maskCost + 8 ≤ 2 * A) ∧
    (A + 2 * t + 4 + 2 * maskCost + 8 ≤ s) := by
  intro M L pr qr sr RM nM maskCost A s
  have ht_pos : 0 < t := by omega
  have h2L_gt : t < 2 ^ L := Nat.lt_log2_self
  have h2Lm1_le : 2 ^ (L - 1) ≤ t := by
    have : L - 1 = Nat.log2 t := by dsimp only [L]; omega
    rw [this]; exact Nat.log2_self_le (by omega)
  have hL_ge : 10 ≤ L := by
    by_contra hlt
    have h1 : 2 ^ L ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ 9 = 512 := by decide
    omega
  have h2L_le : 2 ^ L ≤ 2 * t := by
    have h1 : 2 ^ L = 2 * 2 ^ (L - 1) := by
      have : L = (L - 1) + 1 := by omega
      (conv_lhs => rw [this, Nat.pow_succ]); ring
    omega
  have hL_sq : L * L ≤ 4 * t := by
    have h1 : (L - 1) * (L - 1) ≤ 2 ^ (L - 1) := sq_le_two_pow (L - 1) (by omega)
    have h2 : L * L ≤ 4 * ((L - 1) * (L - 1)) := by
      set m := L - 1
      have hLm : L = m + 1 := by omega
      have hm1 : 1 ≤ m := by omega
      rw [hLm]; nlinarith
    omega
  have h1000qL : 1000 * q * L ≤ 2 * t := by
    have hsq : (1000 * q * L) * (1000 * q * L) ≤ (2 * t) * (2 * t) := by
      calc (1000 * q * L) * (1000 * q * L)
          = (1000000 * q * q) * (L * L) := by ring
        _ ≤ (1000000 * q * q) * (4 * t) := Nat.mul_le_mul_left _ hL_sq
        _ = (4000000 * q * q) * t := by ring
        _ ≤ t * t := Nat.mul_le_mul_right t (by omega)
        _ ≤ (2 * t) * (2 * t) := by nlinarith
    nlinarith
  have h1000L : 1000 * L ≤ 2 * t :=
    le_trans (Nat.mul_le_mul_right L (by omega : 1000 ≤ 1000 * q)) h1000qL
  have hs_pos : 0 < sr := by omega
  have hpq : pr + qr = t := by omega
  have hratio5 : ∀ a b : Nat, 10 * a ≤ 11 * b → a * a * a * a * a ≤ 2 * (b * b * b * b * b) := by
    intro a b hab
    have h2 := Nat.mul_le_mul hab hab
    have h4 := Nat.mul_le_mul h2 h2
    have h5 := Nat.mul_le_mul h4 hab
    have hL : (10 * a) * (10 * a) * ((10 * a) * (10 * a)) * (10 * a) = 100000 * (a * a * a * a * a) := by ring
    have hR : (11 * b) * (11 * b) * ((11 * b) * (11 * b)) * (11 * b) = 161051 * (b * b * b * b * b) := by ring
    rw [hL, hR] at h5
    omega
  have ht5_k : t * t * t * t * t ≤ k := by
    have hpow5 : ∀ u : Nat, 23 ≤ u → u * u * u * u * u ≤ 2 ^ u := by
      intro u
      induction u with
      | zero => intro h; omega
      | succ u ih =>
        intro hu
        by_cases h23 : u < 23
        · have : u + 1 = 23 := by omega
          rw [this]; decide
        · have hih := ih (by omega)
          have hp : 2 ^ (u + 1) = 2 * 2 ^ u := by rw [Nat.pow_succ]; ring
          have hst : (u + 1) * (u + 1) * (u + 1) * (u + 1) * (u + 1) ≤ 2 * (u * u * u * u * u) :=
            hratio5 (u + 1) u (by omega)
          omega
    have h6 := hpow5 (t - 2) (by omega)
    have h7 : t * t * t * t * t ≤ 2 * ((t - 2) * (t - 2) * (t - 2) * (t - 2) * (t - 2)) :=
      hratio5 t (t - 2) (by omega)
    have h8 : 2 * 2 ^ (t - 2) = 2 ^ (t - 1) := by
      have : t - 1 = (t - 2) + 1 := by omega
      (conv_rhs => rw [this, Nat.pow_succ]); ring
    omega
  have ht2_k : t * t ≤ k := by
    have h1 : t * t ≤ t * t * t * t * t := by
      have ht1 : 1 ≤ t := by omega
      have h3 : t * t * 1 ≤ t * t * t := Nat.mul_le_mul_left _ ht1
      have h4 : t * t * t * 1 ≤ t * t * t * t := Nat.mul_le_mul_left _ ht1
      have h5 : t * t * t * t * 1 ≤ t * t * t * t * t := Nat.mul_le_mul_left _ ht1
      omega
    exact le_trans h1 ht5_k
  have hqt_lt_k : 100 * q * t * t < k := by
    have h1 : 100 * q ≤ t := by
      have : 100 * q ≤ 4000000 * q * q := by
        have : 1 ≤ q := by omega
        calc 100 * q = (100 * q) * 1 := by ring
          _ ≤ (4000000 * q) * q := Nat.mul_le_mul (by omega) this
          _ = 4000000 * q * q := by ring
      omega
    have h2 : 100 * q * t * t ≤ t * t * t := by
      calc 100 * q * t * t = (100 * q) * (t * t) := by ring
        _ ≤ t * (t * t) := Nat.mul_le_mul_right _ h1
        _ = t * t * t := by ring
    have h3 : t * t * t < t * t * t * t * t := by
      have h10 : 10 ≤ t * t := by
        have : 1000 * 1000 ≤ t * t := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hpos3 : 0 < t * t * t := Nat.mul_pos (Nat.mul_pos ht_pos ht_pos) ht_pos
      calc t * t * t = t * t * t * 1 := by ring
        _ < t * t * t * (t * t) := Nat.mul_lt_mul_of_pos_left (by omega) hpos3
        _ = t * t * t * t * t := by ring
    exact lt_of_le_of_lt h2 (lt_of_lt_of_le h3 ht5_k)
  have hA_pos : 0 < A := by
    dsimp only [A]
    apply Nat.div_pos
    · have : 8 * q * t ≤ k := by
        have : 8 * q * t ≤ 100 * q * t * t := by
          have h1 : 1 ≤ t := by omega
          have h8 : 8 * q * t ≤ 100 * q * t := by
            calc 8 * q * t = 8 * (q * t) := by ring
              _ ≤ 100 * (q * t) := Nat.mul_le_mul_right _ (by omega)
              _ = 100 * q * t := by ring
          calc 8 * q * t = (8 * q * t) * 1 := by ring
            _ ≤ (100 * q * t) * t := Nat.mul_le_mul h8 h1
            _ = 100 * q * t * t := by ring
        omega
      calc 8 * q * t ≤ 1 * k := by omega
        _ ≤ (7 * q + 4 * p) * k := Nat.mul_le_mul_right k (by omega)
    · have : 0 < q := by omega
      exact Nat.mul_pos (Nat.mul_pos (by omega) this) ht_pos
  have hcount : (t + 2) + A * (27 ^ A * (t + 2 + A) ^ (A + 1)) < 2 ^ k := by
    let U := t + 2 + A
    have hA_le_kt : t * A ≤ k := by
      have h1 : (8 * q * t) * A ≤ (7 * q + 4 * p) * k := Nat.mul_div_le _ _
      have h2 : (7 * q + 4 * p) * k ≤ (8 * q) * k := Nat.mul_le_mul_right k (by omega)
      have h3 : (8 * q) * (t * A) = (8 * q * t) * A := by ring
      have h4 : (8 * q) * (t * A) ≤ (8 * q) * k := by omega
      exact Nat.le_of_mul_le_mul_left h4 (by omega)
    have h27U : 27 * U ≤ 2 ^ t := by
      have h1 : t * (t + 2) ≤ 2 ^ t := by
        have : t * (t + 2) ≤ 2 * (t * t) := by
          have : t + 2 ≤ 2 * t := by omega
          calc t * (t + 2) ≤ t * (2 * t) := Nat.mul_le_mul_left t this
            _ = 2 * (t * t) := by ring
        have h2 : 2 * (t * t) ≤ 2 * k := Nat.mul_le_mul_left 2 ht2_k
        have h3 : t * (t + 2) ≤ 2 ^ (t - 1) := by
          have : t * (t + 2) ≤ t * t * t := by
            have : t + 2 ≤ t * t := by
              have : 1000 * t ≤ t * t := Nat.mul_le_mul_right t (by omega)
              omega
            calc t * (t + 2) ≤ t * (t * t) := Nat.mul_le_mul_left t this
              _ = t * t * t := by ring
          have h35 : t * t * t ≤ t * t * t * t * t := by
            have ht1 : 1 ≤ t := by omega
            have h4 : t * t * t * 1 ≤ t * t * t * t := Nat.mul_le_mul_left _ ht1
            have h5 : t * t * t * t * 1 ≤ t * t * t * t * t := Nat.mul_le_mul_left _ ht1
            omega
          have hkk : t * t * t * t * t ≤ 2 ^ (t - 1) := by
            have hpow5 : ∀ u : Nat, 23 ≤ u → u * u * u * u * u ≤ 2 ^ u := by
              intro u; induction u with
              | zero => intro h; omega
              | succ u ih =>
                intro hu
                by_cases h23 : u < 23
                · have hu23 : u + 1 = 23 := by omega
                  rw [hu23]; decide
                · have hih := ih (by omega)
                  have hp : 2 ^ (u + 1) = 2 * 2 ^ u := by rw [Nat.pow_succ]; ring
                  have hst := hratio5 (u + 1) u (by omega)
                  omega
            have h6 := hpow5 (t - 2) (by omega)
            have h7 := hratio5 t (t - 2) (by omega)
            have h8 : 2 * 2 ^ (t - 2) = 2 ^ (t - 1) := by
              have : t - 1 = (t - 2) + 1 := by omega
              (conv_rhs => rw [this, Nat.pow_succ]); ring
            omega
          exact le_trans this (le_trans h35 hkk)
        have h4 : 2 ^ (t - 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
        exact le_trans h3 h4
      have htU : t * U ≤ 2 * 2 ^ t := by
        have : t * U = t * (t + 2) + t * A := by dsimp [U]; ring
        omega
      have hmul : t * (27 * U) ≤ t * 2 ^ t := by
        calc t * (27 * U) = 27 * (t * U) := by ring
          _ ≤ 27 * (2 * 2 ^ t) := Nat.mul_le_mul_left 27 htU
          _ = 54 * 2 ^ t := by ring
          _ ≤ t * 2 ^ t := Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_of_mul_le_mul_left hmul ht_pos
    have hU_le : U ≤ 2 ^ t := by omega
    have hterm : 27 ^ A * U ^ (A + 1) ≤ 2 ^ (t * A + t) := by
      calc 27 ^ A * U ^ (A + 1)
          = (27 * U) ^ A * U := by rw [Nat.pow_succ, Nat.mul_pow]; ring
        _ ≤ (2 ^ t) ^ A * 2 ^ t := Nat.mul_le_mul (Nat.pow_le_pow_left h27U A) hU_le
        _ = 2 ^ (t * A + t) := by rw [← Nat.pow_mul, ← Nat.pow_add]
    have htot : (t + 2) + A * (27 ^ A * U ^ (A + 1)) ≤ 2 ^ (t * A + 2 * t) := by
      have h1 : (t + 2) + A * (27 ^ A * U ^ (A + 1)) ≤ U * 2 ^ (t * A + t) := by
        have hpos2 : 1 ≤ 2 ^ (t * A + t) := Nat.two_pow_pos _
        have h1a : t + 2 ≤ (t + 2) * 2 ^ (t * A + t) := Nat.le_mul_of_pos_right _ hpos2
        have h1b : A * (27 ^ A * U ^ (A + 1)) ≤ A * 2 ^ (t * A + t) := Nat.mul_le_mul_left A hterm
        have hdist : U * 2 ^ (t * A + t) = (t + 2) * 2 ^ (t * A + t) + A * 2 ^ (t * A + t) := by dsimp [U]; ring
        omega
      calc (t + 2) + A * (27 ^ A * U ^ (A + 1))
          ≤ U * 2 ^ (t * A + t) := h1
        _ ≤ 2 ^ t * 2 ^ (t * A + t) := Nat.mul_le_mul_right _ hU_le
        _ = 2 ^ (t * A + 2 * t) := by rw [← Nat.pow_add]; congr 1; ring
    have hexp_lt : t * A + 2 * t < k := by
      have h1 : (8 * q * t) * A ≤ (7 * q + 4 * p) * k := Nat.mul_div_le _ _
      have h2 : (7 * q + 4 * p) * k ≤ (8 * q - 1) * k := Nat.mul_le_mul_right k (by omega)
      have h3 : (8 * q) * (t * A) ≤ (8 * q - 1) * k := by
        have : (8 * q) * (t * A) = (8 * q * t) * A := by ring
        omega
      have hsub : (8 * q - 1) * k + k = 8 * q * k := by
        have : (8 * q - 1) + 1 = 8 * q := by omega
        calc (8 * q - 1) * k + k = ((8 * q - 1) + 1) * k := by ring
          _ = 8 * q * k := by rw [this]
      have h16 : 16 * q * t < k := by
        have : 16 * q * t ≤ 100 * q * t * t := by
          have h1 : 1 ≤ t := by omega
          have h16le : 16 * q * t ≤ 100 * q * t := by
            calc 16 * q * t = 16 * (q * t) := by ring
              _ ≤ 100 * (q * t) := Nat.mul_le_mul_right _ (by omega)
              _ = 100 * q * t := by ring
          calc 16 * q * t = (16 * q * t) * 1 := by ring
            _ ≤ (100 * q * t) * t := Nat.mul_le_mul h16le h1
            _ = 100 * q * t * t := by ring
        omega
      have hmul_lt : (8 * q) * (t * A + 2 * t) < (8 * q) * k := by
        have : (8 * q) * (t * A + 2 * t) = (8 * q) * (t * A) + 16 * q * t := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_left hmul_lt
    exact lt_of_le_of_lt htot (Nat.pow_lt_pow_right (by omega) hexp_lt)
  have h2p_le : 2 ^ pr ≤ 8 * t * t * t := by
    have : 2 ^ pr = 2 ^ L * 2 ^ L * 2 ^ L := by dsimp [pr]; rw [← Nat.pow_add, ← Nat.pow_add]; ring_nf
    rw [this]
    calc 2 ^ L * 2 ^ L * 2 ^ L ≤ (2 * t) * (2 * t) * (2 * t) :=
          Nat.mul_le_mul (Nat.mul_le_mul h2L_le h2L_le) h2L_le
      _ = 8 * t * t * t := by ring
  have h2qr_mul : 2 ^ qr * (t * t * t) ≤ 2 * k := by
    have h1 : 2 ^ qr * 2 ^ pr = 2 ^ t := by rw [← Nat.pow_add, Nat.add_comm, hpq]
    have h2 : t * t * t ≤ 2 ^ pr := by
      have : 2 ^ pr = 2 ^ L * 2 ^ L * 2 ^ L := by dsimp [pr]; rw [← Nat.pow_add, ← Nat.pow_add]; ring_nf
      rw [this]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_of_lt h2L_gt) (le_of_lt h2L_gt)) (le_of_lt h2L_gt)
    have h3 : 2 ^ t = 2 * 2 ^ (t - 1) := by
      have ht1 : t = (t - 1) + 1 := by omega
      (conv_lhs => rw [ht1, Nat.pow_succ]); ring
    calc 2 ^ qr * (t * t * t) ≤ 2 ^ qr * 2 ^ pr := Nat.mul_le_mul_left _ h2
      _ = 2 ^ t := h1
      _ = 2 * 2 ^ (t - 1) := h3
      _ ≤ 2 * k := Nat.mul_le_mul_left 2 (le_of_lt hkl)
  have h2ps_mul : 2 ^ pr * 2 ^ sr * (t * t) ≤ k := by
    have h1 : pr + sr + 2 * L ≤ t - 1 := by omega
    have h2 : t * t ≤ 2 ^ (2 * L) := by
      have : 2 ^ (2 * L) = 2 ^ L * 2 ^ L := by rw [← Nat.pow_add]; ring_nf
      rw [this]; exact Nat.mul_le_mul (le_of_lt h2L_gt) (le_of_lt h2L_gt)
    calc 2 ^ pr * 2 ^ sr * (t * t) ≤ 2 ^ pr * 2 ^ sr * 2 ^ (2 * L) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (pr + sr + 2 * L) := by rw [← Nat.pow_add, ← Nat.pow_add]
      _ ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by omega) h1
      _ ≤ k := le_of_lt hkl
  have hnM_le : nM ≤ 2 ^ pr := by
    have h2qr_pos := Nat.two_pow_pos qr
    have hM2t : M ≤ 2 ^ (pr + qr) := by
      rw [hpq]
      have hMk : M ≤ k := Nat.div_le_of_le_mul (Nat.mul_le_mul_right k (by omega : p ≤ q))
      exact le_trans hMk hku
    have hRle : RM ≤ 2 ^ pr := by
      dsimp only [RM]
      have h1 : 2 ^ qr * 2 ^ pr = 2 ^ (pr + qr) := by rw [← Nat.pow_add, Nat.add_comm]
      have hlt : M + 2 ^ qr - 1 < (2 ^ pr + 1) * 2 ^ qr := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ pr) (2 ^ qr)]; omega
      have hdiv : (M + 2 ^ qr - 1) / 2 ^ qr < 2 ^ pr + 1 :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
      omega
    dsimp only [nM]
    apply Nat.div_le_of_le_mul
    have h2 : sr ≤ 2 ^ pr := by
      have : 2 ^ L ≤ 2 ^ pr := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h3 : 2 ^ pr + sr ≤ 2 * 2 ^ pr := by omega
    have h4 : 2 * 2 ^ pr ≤ sr * 2 ^ pr := Nat.mul_le_mul_right _ (by omega : 2 ≤ sr)
    omega
  have hsr_nM : sr * (2 ^ qr * nM) ≤ M + 2 * sr * 2 ^ qr := by
    have h1 : sr * nM ≤ RM + sr :=
      le_trans (Nat.mul_div_le (RM + sr - 1) sr) (Nat.sub_le _ 1)
    have h2 : RM * 2 ^ qr ≤ M + 2 ^ qr := by
      have hdiv : 2 ^ qr * RM ≤ M + 2 ^ qr - 1 := Nat.mul_div_le (M + 2 ^ qr - 1) (2 ^ qr)
      rw [Nat.mul_comm] at hdiv
      exact le_trans hdiv (Nat.sub_le _ 1)
    calc sr * (2 ^ qr * nM) = (sr * nM) * 2 ^ qr := by ring
      _ ≤ (RM + sr) * 2 ^ qr := Nat.mul_le_mul_right _ h1
      _ = RM * 2 ^ qr + sr * 2 ^ qr := by ring
      _ ≤ (M + 2 ^ qr) + sr * 2 ^ qr := Nat.add_le_add_right h2 _
      _ ≤ M + 2 * sr * 2 ^ qr := by
        have h1s : 2 ^ qr ≤ sr * 2 ^ qr := Nat.le_mul_of_pos_left _ hs_pos
        have h2s : 2 * sr * 2 ^ qr = sr * 2 ^ qr + sr * 2 ^ qr := by ring
        omega
  have hmask_bound : t * (sr * maskCost) ≤ t * M + 40 * k := by
    have hraw : maskCost ≤ 2 ^ qr * nM + (t + 2 * 2 ^ pr + 4 * 2 ^ qr + 2 ^ pr * 2 ^ sr) := by
      dsimp only [maskCost]
      have h1 : nM * 2 ^ sr ≤ 2 ^ pr * 2 ^ sr := Nat.mul_le_mul_right _ hnM_le
      have h2 : 2 ^ qr * (nM + 2) = 2 ^ qr * nM + 2 * 2 ^ qr := by ring
      omega
    have hsr_raw : sr * maskCost ≤ M + sr * (t + 2 * 2 ^ pr + 6 * 2 ^ qr + 2 ^ pr * 2 ^ sr) := by
      calc sr * maskCost
          ≤ sr * (2 ^ qr * nM + (t + 2 * 2 ^ pr + 4 * 2 ^ qr + 2 ^ pr * 2 ^ sr)) :=
            Nat.mul_le_mul_left sr hraw
        _ = sr * (2 ^ qr * nM) + sr * (t + 2 * 2 ^ pr + 4 * 2 ^ qr + 2 ^ pr * 2 ^ sr) := by ring
        _ ≤ (M + 2 * sr * 2 ^ qr) + sr * (t + 2 * 2 ^ pr + 4 * 2 ^ qr + 2 ^ pr * 2 ^ sr) :=
            Nat.add_le_add_right hsr_nM _
        _ = M + sr * (t + 2 * 2 ^ pr + 6 * 2 ^ qr + 2 ^ pr * 2 ^ sr) := by ring
    have hs_le_t : sr ≤ t := by omega
    have htt_le : t * t ≤ t * t * t := by
      calc t * t = t * t * 1 := by ring
        _ ≤ t * t * t := Nat.mul_le_mul_left _ (by omega)
    have hA1 : t * (sr * (t + 2 * 2 ^ pr)) ≤ 20 * k := by
      have h2 : t + 2 * 2 ^ pr ≤ 20 * (t * t * t) := by
        have h16 : 2 * 2 ^ pr ≤ 16 * (t * t * t) := by
          calc 2 * 2 ^ pr ≤ 2 * (8 * t * t * t) := Nat.mul_le_mul_left 2 h2p_le
            _ = 16 * (t * t * t) := by ring
        have ht3 : t ≤ t * t * t := by
          have : t * 1 ≤ t * t := Nat.mul_le_mul_left t (by omega)
          omega
        omega
      calc t * (sr * (t + 2 * 2 ^ pr)) ≤ t * (t * (t + 2 * 2 ^ pr)) :=
            Nat.mul_le_mul_left t (Nat.mul_le_mul_right _ hs_le_t)
        _ ≤ t * (t * (20 * (t * t * t))) := Nat.mul_le_mul_left t (Nat.mul_le_mul_left t h2)
        _ = 20 * (t * t * t * t * t) := by ring
        _ ≤ 20 * k := Nat.mul_le_mul_left 20 ht5_k
    have hA2 : t * (sr * (6 * 2 ^ qr)) ≤ 12 * k := by
      calc t * (sr * (6 * 2 ^ qr)) ≤ t * (t * (6 * 2 ^ qr)) :=
            Nat.mul_le_mul_left t (Nat.mul_le_mul_right _ hs_le_t)
        _ = 6 * (2 ^ qr * (t * t)) := by ring
        _ ≤ 6 * (2 ^ qr * (t * t * t)) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left _ htt_le)
        _ ≤ 6 * (2 * k) := Nat.mul_le_mul_left 6 h2qr_mul
        _ = 12 * k := by ring
    have hA3 : t * (sr * (2 ^ pr * 2 ^ sr)) ≤ k := by
      calc t * (sr * (2 ^ pr * 2 ^ sr)) ≤ t * (t * (2 ^ pr * 2 ^ sr)) :=
            Nat.mul_le_mul_left t (Nat.mul_le_mul_right _ hs_le_t)
        _ = 2 ^ pr * 2 ^ sr * (t * t) := by ring
        _ ≤ k := h2ps_mul
    have hover : t * (sr * (t + 2 * 2 ^ pr + 6 * 2 ^ qr + 2 ^ pr * 2 ^ sr)) ≤ 40 * k := by
      have hdist : t * (sr * (t + 2 * 2 ^ pr + 6 * 2 ^ qr + 2 ^ pr * 2 ^ sr)) =
          t * (sr * (t + 2 * 2 ^ pr)) + t * (sr * (6 * 2 ^ qr)) + t * (sr * (2 ^ pr * 2 ^ sr)) := by ring
      omega
    calc t * (sr * maskCost)
        ≤ t * (M + sr * (t + 2 * 2 ^ pr + 6 * 2 ^ qr + 2 ^ pr * 2 ^ sr)) :=
          Nat.mul_le_mul_left t hsr_raw
      _ = t * M + t * (sr * (t + 2 * 2 ^ pr + 6 * 2 ^ qr + 2 ^ pr * 2 ^ sr)) := by ring
      _ ≤ t * M + 40 * k := Nat.add_le_add_left hover _
  have hM_le : q * M ≤ p * k := Nat.mul_div_le _ _
  have h8qt_pos : 0 < 8 * q * t := by
    have : 0 < q := by omega
    exact Nat.mul_pos (Nat.mul_pos (by omega) this) ht_pos
  have hA_lo : (7 * q + 4 * p) * k < (8 * q * t) * (A + 1) := by
    calc (7 * q + 4 * p) * k < ((7 * q + 4 * p) * k / (8 * q * t)) * (8 * q * t) + 8 * q * t :=
          Nat.lt_div_mul_add h8qt_pos
      _ = (8 * q * t) * (A + 1) := by dsimp only [A]; ring
  have hA_hi : (8 * q * t) * A ≤ (7 * q + 4 * p) * k := Nat.mul_div_le _ _
  have hs_hi : (2 * t) * s ≤ 3 * k := Nat.mul_div_le _ _
  have hs_lo : 3 * k < (2 * t) * (s + 1) := by
    calc 3 * k < (3 * k / (2 * t)) * (2 * t) + 2 * t := Nat.lt_div_mul_add (by omega : 0 < 2 * t)
      _ = (2 * t) * (s + 1) := by dsimp only [s]; ring
  have hsr_add : sr + 6 * L = t := by dsimp only [sr]; omega
  have hmask_q : 8 * q * t * sr * maskCost ≤ 8 * p * t * k + 320 * q * k := by
    calc 8 * q * t * sr * maskCost
        = 8 * q * (t * (sr * maskCost)) := by ring
      _ ≤ 8 * q * (t * M + 40 * k) := Nat.mul_le_mul_left _ hmask_bound
      _ = 8 * t * (q * M) + 320 * q * k := by ring
      _ ≤ 8 * t * (p * k) + 320 * q * k := Nat.add_le_add_right (Nat.mul_le_mul_left _ hM_le) _
      _ = 8 * p * t * k + 320 * q * k := by ring
  have hgap1 : (2 * q - 8 * p) * t * k ≥ 2 * t * k := by
    have : 2 ≤ 2 * q - 8 * p := by omega
    calc 2 * t * k = 2 * (t * k) := by ring
      _ ≤ (2 * q - 8 * p) * (t * k) := Nat.mul_le_mul_right _ this
      _ = (2 * q - 8 * p) * t * k := by ring
  have herr_small : 120 * q * L * k + 800 * q * k + 64 * q * t * t * t ≤ t * k := by
    have h1' : 120 * q * L * k ≤ t * k / 4 := by
      have h480 : 4 * (120 * q * L) ≤ t := by
        have h960 : 2 * (4 * (120 * q * L)) ≤ 1000 * q * L := by
          have : 2 * (4 * (120 * q * L)) = 960 * (q * L) := by ring
          have : 1000 * q * L = 1000 * (q * L) := by ring
          omega
        omega
      have hmul : (120 * q * L * k) * 4 ≤ t * k := by
        calc (120 * q * L * k) * 4 = (4 * (120 * q * L)) * k := by ring
          _ ≤ t * k := Nat.mul_le_mul_right k h480
      exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
    have h2 : 800 * q * k ≤ t * k / 4 := by
      have : 4 * (800 * q) ≤ t := by
        have : 3200 * q ≤ 4000000 * q * q := by
          have : 1 ≤ q := by omega
          calc 3200 * q = (3200 * q) * 1 := by ring
            _ ≤ (4000000 * q) * q := Nat.mul_le_mul (by omega) this
            _ = 4000000 * q * q := by ring
        omega
      have hmul : (800 * q * k) * 4 ≤ t * k := by
        calc (800 * q * k) * 4 = (4 * (800 * q)) * k := by ring
          _ ≤ t * k := Nat.mul_le_mul_right k this
      exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
    have h3 : 64 * q * t * t * t ≤ t * k / 4 := by
      have : 4 * (64 * q * t * t * t) = t * (256 * q * t * t) := by ring
      have hq3 : 256 * q * t * t ≤ k := by
        have hqle : 256 * q ≤ t := by
          have : 256 * q ≤ 4000000 * q * q := by
            have : 1 ≤ q := by omega
            calc 256 * q = (256 * q) * 1 := by ring
              _ ≤ (4000000 * q) * q := Nat.mul_le_mul (by omega) this
              _ = 4000000 * q * q := by ring
          omega
        have h1 : 256 * q * t * t ≤ t * t * t := by
          calc 256 * q * t * t = (256 * q) * (t * t) := by ring
            _ ≤ t * (t * t) := Nat.mul_le_mul_right _ hqle
            _ = t * t * t := by ring
        have h2 : t * t * t ≤ t * t * t * t * t := by
          have ht1 : 1 ≤ t := by omega
          have h4 : t * t * t * 1 ≤ t * t * t * t := Nat.mul_le_mul_left _ ht1
          have h5 : t * t * t * t * 1 ≤ t * t * t * t * t := Nat.mul_le_mul_left _ ht1
          omega
        exact le_trans h1 (le_trans h2 ht5_k)
      have hmul : (64 * q * t * t * t) * 4 ≤ t * k := by
        calc (64 * q * t * t * t) * 4 = t * (256 * q * t * t) := by ring
          _ ≤ t * k := Nat.mul_le_mul_left t hq3
      exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
    omega
  have h640_le : 640 * q * k ≤ 800 * q * k := by
    calc 640 * q * k = 640 * (q * k) := by ring
      _ ≤ 800 * (q * k) := Nat.mul_le_mul_right _ (by omega)
      _ = 800 * q * k := by ring
  have h72_le : 72 * q * L * k ≤ 120 * q * L * k := by
    calc 72 * q * L * k = 72 * (q * L * k) := by ring
      _ ≤ 120 * (q * L * k) := Nat.mul_le_mul_right _ (by omega)
      _ = 120 * q * L * k := by ring
  have hineq1 : s + 2 * maskCost + 8 ≤ 2 * A := by
    have hmul : 8 * q * t * sr * (s + 2 * maskCost + 8) ≤ 8 * q * t * sr * (2 * A) := by
      have hL : 8 * q * t * sr * (s + 2 * maskCost + 8) ≤
          (12 * q + 16 * p) * t * k + 640 * q * k + 64 * q * t * t := by
        have h1 : 8 * q * t * sr * s ≤ 12 * q * sr * k := by
          calc 8 * q * t * sr * s = 4 * q * sr * ((2 * t) * s) := by ring
            _ ≤ 4 * q * sr * (3 * k) := Nat.mul_le_mul_left _ hs_hi
            _ = 12 * q * sr * k := by ring
        have h1' : 12 * q * sr * k ≤ 12 * q * t * k :=
          Nat.mul_le_mul_right k (Nat.mul_le_mul_left (12 * q) (by omega : sr ≤ t))
        have h2 : 8 * q * t * sr * (2 * maskCost) ≤ 16 * p * t * k + 640 * q * k := by
          calc 8 * q * t * sr * (2 * maskCost) = 2 * (8 * q * t * sr * maskCost) := by ring
            _ ≤ 2 * (8 * p * t * k + 320 * q * k) := Nat.mul_le_mul_left 2 hmask_q
            _ = 16 * p * t * k + 640 * q * k := by ring
        have h3 : 8 * q * t * sr * 8 ≤ 64 * q * t * t := by
          calc 8 * q * t * sr * 8 = (64 * q * t) * sr := by ring
            _ ≤ (64 * q * t) * t := Nat.mul_le_mul_left _ (by omega : sr ≤ t)
            _ = 64 * q * t * t := by ring
        have hdist : 8 * q * t * sr * (s + 2 * maskCost + 8) =
            8 * q * t * sr * s + 8 * q * t * sr * (2 * maskCost) + 8 * q * t * sr * 8 := by ring
        have hadd : 12 * q * t * k + 16 * p * t * k = (12 * q + 16 * p) * t * k := by ring
        omega
      have hR : (14 * q + 8 * p) * t * k ≤ 8 * q * t * sr * (2 * A) + 120 * q * L * k + 16 * q * t * t := by
        have h1 : (14 * q + 8 * p) * sr * k ≤ 8 * q * t * sr * (2 * A) + 16 * q * t * sr := by
          have hlo : (7 * q + 4 * p) * k ≤ (8 * q * t) * A + 8 * q * t := by
            have : (8 * q * t) * (A + 1) = (8 * q * t) * A + 8 * q * t := by ring
            omega
          calc (14 * q + 8 * p) * sr * k = 2 * sr * ((7 * q + 4 * p) * k) := by ring
            _ ≤ 2 * sr * ((8 * q * t) * A + 8 * q * t) := Nat.mul_le_mul_left _ hlo
            _ = 8 * q * t * sr * (2 * A) + 16 * q * t * sr := by ring
        have h2 : (14 * q + 8 * p) * t * k = (14 * q + 8 * p) * sr * k + (14 * q + 8 * p) * (6 * L) * k := by
          calc (14 * q + 8 * p) * t * k = (14 * q + 8 * p) * (sr + 6 * L) * k := by rw [← hsr_add]
            _ = (14 * q + 8 * p) * sr * k + (14 * q + 8 * p) * (6 * L) * k := by ring
        have h3 : (14 * q + 8 * p) * (6 * L) * k ≤ 120 * q * L * k := by
          have : (14 * q + 8 * p) * 6 ≤ 120 * q := by omega
          calc (14 * q + 8 * p) * (6 * L) * k = ((14 * q + 8 * p) * 6) * (L * k) := by ring
            _ ≤ (120 * q) * (L * k) := Nat.mul_le_mul_right _ this
            _ = 120 * q * L * k := by ring
        have h4 : 16 * q * t * sr ≤ 16 * q * t * t := Nat.mul_le_mul_left _ (by omega : sr ≤ t)
        omega
      have hdiff : (12 * q + 16 * p) * t * k + (2 * q - 8 * p) * t * k = (14 * q + 8 * p) * t * k := by
        have : (12 * q + 16 * p) + (2 * q - 8 * p) = 14 * q + 8 * p := by omega
        calc (12 * q + 16 * p) * t * k + (2 * q - 8 * p) * t * k
            = ((12 * q + 16 * p) + (2 * q - 8 * p)) * (t * k) := by ring
          _ = (14 * q + 8 * p) * (t * k) := by rw [this]
          _ = (14 * q + 8 * p) * t * k := by ring
      have ht23 : 64 * q * t * t + 16 * q * t * t ≤ 64 * q * t * t * t := by
        have : 80 ≤ 64 * t := by omega
        calc 64 * q * t * t + 16 * q * t * t = 80 * (q * t * t) := by ring
          _ ≤ (64 * t) * (q * t * t) := Nat.mul_le_mul_right _ this
          _ = 64 * q * t * t * t := by ring
      have h2tk : 2 * t * k = 2 * (t * k) := by ring
      omega
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos h8qt_pos hs_pos)
  have hineq2 : A + 2 * t + 4 + 2 * maskCost + 8 ≤ s := by
    have hmul : 8 * q * t * sr * (A + 2 * t + 4 + 2 * maskCost + 8) ≤ 8 * q * t * sr * s := by
      have hL : 8 * q * t * sr * (A + 2 * t + 4 + 2 * maskCost + 8) ≤
          (7 * q + 20 * p) * t * k + 640 * q * k + 32 * q * t * t * t := by
        have h1 : 8 * q * t * sr * A ≤ (7 * q + 4 * p) * t * k := by
          calc 8 * q * t * sr * A = sr * ((8 * q * t) * A) := by ring
            _ ≤ sr * ((7 * q + 4 * p) * k) := Nat.mul_le_mul_left sr hA_hi
            _ ≤ t * ((7 * q + 4 * p) * k) := Nat.mul_le_mul_right _ (by omega : sr ≤ t)
            _ = (7 * q + 4 * p) * t * k := by ring
        have h2 : 8 * q * t * sr * (2 * maskCost) ≤ 16 * p * t * k + 640 * q * k := by
          calc 8 * q * t * sr * (2 * maskCost) = 2 * (8 * q * t * sr * maskCost) := by ring
            _ ≤ 2 * (8 * p * t * k + 320 * q * k) := Nat.mul_le_mul_left 2 hmask_q
            _ = 16 * p * t * k + 640 * q * k := by ring
        have h3 : 8 * q * t * sr * (2 * t + 12) ≤ 32 * q * t * t * t := by
          have : 2 * t + 12 ≤ 4 * t := by omega
          calc 8 * q * t * sr * (2 * t + 12) ≤ 8 * q * t * t * (4 * t) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : sr ≤ t)) this
            _ = 32 * q * t * t * t := by ring
        have hdist : 8 * q * t * sr * (A + 2 * t + 4 + 2 * maskCost + 8) =
            8 * q * t * sr * A + 8 * q * t * sr * (2 * maskCost) + 8 * q * t * sr * (2 * t + 12) := by ring
        have hadd : (7 * q + 4 * p) * t * k + 16 * p * t * k = (7 * q + 20 * p) * t * k := by ring
        omega
      have hR : 12 * q * t * k ≤ 8 * q * t * sr * s + 72 * q * L * k + 8 * q * t * t := by
        have h1 : 12 * q * sr * k ≤ 8 * q * t * sr * s + 8 * q * t * sr := by
          have hlo : 3 * k ≤ (2 * t) * s + 2 * t := by
            have : (2 * t) * (s + 1) = (2 * t) * s + 2 * t := by ring
            omega
          calc 12 * q * sr * k = 4 * q * sr * (3 * k) := by ring
            _ ≤ 4 * q * sr * ((2 * t) * s + 2 * t) := Nat.mul_le_mul_left _ hlo
            _ = 8 * q * t * sr * s + 8 * q * t * sr := by ring
        have h2 : 12 * q * t * k = 12 * q * sr * k + 72 * q * L * k := by
          calc 12 * q * t * k = 12 * q * (sr + 6 * L) * k := by rw [← hsr_add]
            _ = 12 * q * sr * k + 72 * q * L * k := by ring
        have h3 : 8 * q * t * sr ≤ 8 * q * t * t := Nat.mul_le_mul_left _ (by omega : sr ≤ t)
        omega
      have hdiff : (7 * q + 20 * p) * t * k + (5 * q - 20 * p) * t * k = 12 * q * t * k := by
        have : (7 * q + 20 * p) + (5 * q - 20 * p) = 12 * q := by omega
        calc (7 * q + 20 * p) * t * k + (5 * q - 20 * p) * t * k
            = ((7 * q + 20 * p) + (5 * q - 20 * p)) * (t * k) := by ring
          _ = 12 * q * (t * k) := by rw [this]
          _ = 12 * q * t * k := by ring
      have hgap2 : 5 * t * k ≤ (5 * q - 20 * p) * t * k := by
        have : 5 ≤ 5 * q - 20 * p := by omega
        calc 5 * t * k = 5 * (t * k) := by ring
          _ ≤ (5 * q - 20 * p) * (t * k) := Nat.mul_le_mul_right _ this
          _ = (5 * q - 20 * p) * t * k := by ring
      have ht23 : 32 * q * t * t * t + 8 * q * t * t ≤ 64 * q * t * t * t := by
        have h8 : 8 * q * t * t ≤ 32 * q * t * t * t := by
          have : 8 ≤ 32 * t := by omega
          calc 8 * q * t * t = 8 * (q * t * t) := by ring
            _ ≤ (32 * t) * (q * t * t) := Nat.mul_le_mul_right _ this
            _ = 32 * q * t * t * t := by ring
        have hsum : 32 * q * t * t * t + 32 * q * t * t * t = 64 * q * t * t * t := by ring
        omega
      have h5tk : 5 * t * k = 5 * (t * k) := by ring
      omega
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos h8qt_pos hs_pos)
  exact ⟨h1000L, hA_pos, hcount, hineq1, hineq2⟩

private theorem main_core :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ p q : Nat, 0 < p → 4 * p < q → ∃ K : Nat, ∀ k t : Nat,
      K ≤ k → 2 ^ (t - 1) < k → k ≤ 2 ^ t →
      let M := p * k / q
      let s := 3 * k / (2 * t)
      let raw := fun a : Fin k => List.ofFn (fun j : Fin t => a.val.testBit j.val) ++ [false, true]
      let legal := fun C : Circuit => FanInTwo C ∧ ReadsBack (t + 2) C
      let atWire := fun (C : Circuit) (i : Fin (t + 2 + C.size)) (a : Fin k) =>
        (C.wires (raw a)).getD i.val false
      let price := fun f : Fin k → Bool => sInf {v : Nat |
        ∃ C : Circuit, legal C ∧ C.size = v ∧ ∃ i, atWire C i = f}
      ∃ H : Fin k → Bool,
        let name := fun (u : Fin M → Bool) (a : Fin k) =>
          Bool.xor (H a) (if h : a.val < M then u ⟨a.val, h⟩ else false)
        0 < M ∧ M ≤ k ∧ Function.Injective name ∧
        (∀ u, s < 2 * price (name u)) ∧
        ∀ u v, u ≠ v → ∃ C : Circuit,
          legal C ∧ C.size ≤ s ∧ C.size < price (name u) + price (name v) ∧
          ∃ i j, atWire C i = name u ∧ atWire C j = name v := by
  intro p q hp h4pq
  let T0 := 4000000 * q * q + 1000
  refine ⟨2 ^ T0, fun k t hkK hkl hku => ?_⟩
  have ht : T0 ≤ t := by
    by_contra hlt
    have h1 : 2 ^ t < 2 ^ T0 := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  intro M s raw legal atWire price
  have hMk : M ≤ k := Nat.div_le_of_le_mul (Nat.mul_le_mul_right k (by omega : p ≤ q))
  have hM_pos : 0 < M := by
    dsimp only [M]
    apply Nat.div_pos
    · have hqk : q ≤ k := by
        have h1 : q ≤ t := by
          have : 1 ≤ q := by omega
          have : q ≤ 4000000 * q * q := by
            calc q = q * 1 := by ring
              _ ≤ (4000000 * q) * q := Nat.mul_le_mul (by omega) this
              _ = 4000000 * q * q := by ring
          omega
        have h2 : t ≤ 2 ^ (t - 1) := by
          have := sq_le_two_pow (t - 1) (by omega)
          have h3 : t ≤ (t - 1) * (t - 1) := by
            have : 100 * (t - 1) ≤ (t - 1) * (t - 1) := Nat.mul_le_mul_right _ (by omega)
            omega
          exact le_trans h3 this
        omega
      calc q ≤ 1 * k := by omega
        _ ≤ p * k := Nat.mul_le_mul_right k hp
    · omega
  let L := Nat.log2 t + 1
  let pr := 3 * L
  let qr := t - pr
  let sr := t - 6 * L
  let RM := (M + 2 ^ qr - 1) / 2 ^ qr
  let nM := (RM + sr - 1) / sr
  let maskCost := t + 2 * 2 ^ pr + 2 * 2 ^ qr + nM * 2 ^ sr + 2 ^ qr * (nM + 2)
  let A := (7 * q + 4 * p) * k / (8 * q * t)
  rcases mask_cost_arith hp h4pq ht hkl hku with ⟨h1000L, hA_pos, hcount_lt, hineq1, hineq2⟩
  have hprice_ne : ∀ f : Fin k → Bool,
      ({v : Nat | ∃ C : Circuit, legal C ∧ C.size = v ∧ ∃ i, atWire C i = f}).Nonempty := by
    intro f
    rcases attach_lupanov_mask hku le_rfl (by omega) h1000L (Bld.empty t) f with ⟨B, w, _, _, hw_lt, hw_val⟩
    refine ⟨B.toCircuit.size, B.toCircuit, B.legal, rfl, ⟨w, hw_lt⟩, ?_⟩
    funext a
    have h1 := hw_val a
    simp only [a.isLt, ↓reduceDIte] at h1
    exact h1
  have hprice_mem : ∀ f : Fin k → Bool,
      ∃ C : Circuit, legal C ∧ C.size = price f ∧ ∃ i, atWire C i = f :=
    fun f => Nat.sInf_mem (hprice_ne f)
  have hprice_le : ∀ (f : Fin k → Bool) (C : Circuit), legal C → (∃ i, atWire C i = f) →
      price f ≤ C.size :=
    fun f C hL hi => Nat.sInf_le ⟨C, hL, rfl, hi⟩
  have hex_hard : ∃ Hstar : Fin k → Bool, A < price Hstar := by
    let small : Finset (Fin k → Bool) :=
      Finset.univ.filter (fun f : Fin k → Bool =>
        ∃ C : Circuit, legal C ∧ C.size ≤ A ∧ ∃ i, atWire C i = f)
    have hcard_small : small.card < (Finset.univ : Finset (Fin k → Bool)).card := by
      have h1 := card_computable_le (k := k) (t := t) hA_pos
      have h2 : (Finset.univ : Finset (Fin k → Bool)).card = 2 ^ k := by
        simp [Fintype.card_pi, Finset.prod_const]
      have hfeq : small = Finset.univ.filter (fun f : Fin k → Bool =>
          ∃ C : Circuit, (FanInTwo C ∧ ReadsBack (t + 2) C) ∧ C.size ≤ A ∧
            ∃ i : Fin (t + 2 + C.size), (fun a : Fin k => (C.wires (List.ofFn (fun j : Fin t => a.val.testBit j.val) ++ [false, true])).getD i.val false) = f) := by
        ext f; simp [small, legal, atWire, raw]
      have hsmall_le : small.card ≤ (t + 2) + A * (27 ^ A * (t + 2 + A) ^ (A + 1)) := by
        rw [hfeq]; exact h1
      have hcount_lt' : (t + 2) + A * (27 ^ A * (t + 2 + A) ^ (A + 1)) < 2 ^ k := hcount_lt
      omega
    have hne : ((Finset.univ : Finset (Fin k → Bool)) \ small).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset (Fin k → Bool)) ⊆ small := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub
      omega
    rcases hne with ⟨Hstar, hHstar⟩
    rw [Finset.mem_sdiff] at hHstar
    refine ⟨Hstar, ?_⟩
    by_contra hle
    rcases hprice_mem Hstar with ⟨C, hL, hsz, hi⟩
    have hmem : Hstar ∈ small := by
      simp only [small, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨C, hL, by omega, hi⟩
    exact hHstar.2 hmem
  rcases hex_hard with ⟨Hstar, hHstar⟩
  let walk (m : Nat) : Fin k → Bool := fun a => if a.val < m then Hstar a else false
  have hwalk0 : price (walk 0) = 0 := by
    have hle : price (walk 0) ≤ (Bld.empty t).toCircuit.size := by
      apply hprice_le (walk 0) (Bld.empty t).toCircuit (Bld.empty t).legal
      refine ⟨⟨t, by simp [Bld.empty, Bld.toCircuit, Circuit.size]⟩, ?_⟩
      funext a
      exact val_t t (Bld.empty t).toCircuit a.val
    simp [Bld.empty, Bld.toCircuit, Circuit.size] at hle
    omega
  have hwalk_step : ∀ m < k, price (walk (m + 1)) ≤ price (walk m) + 2 * t + 4 := by
    intro m hm
    by_cases hbit : Hstar ⟨m, hm⟩ = false
    · have heq : walk (m + 1) = walk m := by
        funext a; dsimp only [walk]
        by_cases hlt : a.val < m
        · simp [hlt, show a.val < m + 1 by omega]
        · by_cases heq' : a.val = m
          · simp only [show ¬(a.val < m) by omega, show a.val < m + 1 by omega, ↓reduceIte]
            have hfin : a = ⟨m, hm⟩ := Fin.ext heq'
            rw [hfin, hbit]
          · simp [hlt, show ¬(a.val < m + 1) by omega]
      rw [heq]; omega
    · have htrue : Hstar ⟨m, hm⟩ = true := by cases h : Hstar ⟨m, hm⟩ <;> simp [h] at hbit ⊢
      rcases hprice_mem (walk m) with ⟨C, hL, hszC, ⟨wPrev, hwPrev_lt⟩, hwPrev_val⟩
      let B0 := Bld.ofLegal C hL
      have hB0_len : B0.gates.length = price (walk m) := hszC
      rcases build_negs_from B0 t le_rfl with ⟨B1, negW, he1, hsz1, hneg1⟩
      rcases bld_add_eq_const B1 negW hneg1 m t le_rfl with ⟨B2, wEq, he2, hsz2, hwEq_lt, hwEq_val⟩
      have hlen02 := (he1.trans he2).size_le
      rcases bld_add_xor B2 (u := wPrev) (v := wEq) (by omega) hwEq_lt with
        ⟨B3, wNew, he3, hsz3, hwNew_lt, hwNew_val⟩
      have hle := hprice_le (walk (m + 1)) B3.toCircuit B3.legal ⟨⟨wNew, hwNew_lt⟩, ?_⟩
      · change price (walk (m + 1)) ≤ B3.gates.length at hle
        omega
      · funext a
        change val t B3.toCircuit wNew a.val = walk (m + 1) a
        rw [hwNew_val a.val, (he1.trans he2).val_eq hwPrev_lt a.val, hwEq_val a.val]
        have hprev : val t B0.toCircuit wPrev a.val = walk m a := congrFun hwPrev_val a
        rw [hprev]
        have heq_iff : (∀ j < t, a.val.testBit j = m.testBit j) ↔ a.val = m := by
          constructor
          · intro hall
            exact nat_eq_of_testBit_lt (lt_of_lt_of_le a.isLt hku) (lt_of_lt_of_le hm hku) hall
          · rintro rfl j _; rfl
        have hdec : decide (∀ j < t, a.val.testBit j = m.testBit j) = decide (a.val = m) := by
          rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; exact heq_iff
        rw [hdec]
        dsimp only [walk]
        by_cases hlt : a.val < m
        · have hne : a.val ≠ m := by omega
          simp [hlt, hne, show a.val < m + 1 by omega]
        · by_cases heq' : a.val = m
          · simp only [heq', Nat.lt_irrefl, decide_true, ↓reduceIte, show m < m + 1 by omega]
            have hfin : a = ⟨m, hm⟩ := Fin.ext heq'
            rw [hfin, htrue]; rfl
          · simp [hlt, heq', show ¬(a.val < m + 1) by omega]
  have hex_m : ∃ m : Nat, m ≤ k ∧ A < price (walk m) := by
    refine ⟨k, le_rfl, ?_⟩
    have heq : walk k = Hstar := by funext a; simp [walk, a.isLt]
    rw [heq]; exact hHstar
  set m0 := Nat.find hex_m
  rcases Nat.find_spec hex_m with ⟨hm0_le, hm0_gt⟩
  have hm0_gt' : A < price (walk m0) := hm0_gt
  have hm0_pos : 0 < m0 := by
    by_contra h0
    have hm00 : m0 = 0 := by omega
    rw [hm00, hwalk0] at hm0_gt'
    omega
  have hm0_prev : price (walk (m0 - 1)) ≤ A := by
    by_contra hgt
    have hlt : m0 - 1 < m0 := by omega
    exact Nat.find_min hex_m hlt ⟨by omega, by omega⟩
  let H : Fin k → Bool := walk m0
  have hH_gt : A < price H := hm0_gt'
  have hH_le : price H ≤ A + 2 * t + 4 := by
    have hst := hwalk_step (m0 - 1) (by omega)
    have hsucc : m0 - 1 + 1 = m0 := by omega
    rw [hsucc] at hst
    exact le_trans hst (by omega)
  refine ⟨H, ?_⟩
  intro name
  have hlo_all : ∀ u : Fin M → Bool, s < 2 * price (name u) := by
    intro u
    rcases hprice_mem (name u) with ⟨Cu, hLu, hszCu, ⟨wU, hwU_lt⟩, hwU_val⟩
    let B0 := Bld.ofLegal Cu hLu
    have hB0_len : B0.gates.length = price (name u) := hszCu
    rcases attach_lupanov_mask hku hMk (by omega) h1000L B0 u with
      ⟨B1, wM, he1, hsz1, hwM_lt, hwM_val⟩
    have hsz1' : B1.gates.length ≤ B0.gates.length + maskCost := by
      dsimp only [maskCost, RM, nM, pr, qr, sr, L]; omega
    have hlen01 := he1.size_le
    rcases bld_add_xor B1 (u := wU) (v := wM) (by omega) hwM_lt with
      ⟨B2, wH, he2, hsz2, hwH_lt, hwH_val⟩
    have hH_le_u : price H ≤ B2.toCircuit.size := by
      apply hprice_le H B2.toCircuit B2.legal
      refine ⟨⟨wH, hwH_lt⟩, ?_⟩
      funext a
      change val t B2.toCircuit wH a.val = H a
      rw [hwH_val a.val, he1.val_eq hwU_lt a.val, hwM_val a]
      have h1 : val t B0.toCircuit wU a.val = name u a := congrFun hwU_val a
      rw [h1]
      by_cases hlt : a.val < M
      · simp only [name, hlt, ↓reduceDIte]
        cases H a <;> cases u ⟨a.val, hlt⟩ <;> rfl
      · simp only [name, hlt, ↓reduceDIte]
        cases H a <;> rfl
    change price H ≤ B2.gates.length at hH_le_u
    have hineq1' : s + 2 * maskCost + 8 ≤ 2 * A := hineq1
    omega
  refine ⟨hM_pos, hMk, ?_, hlo_all, ?_⟩
  · intro u1 u2 heq
    funext i
    have h := congrFun heq ⟨i.val, lt_of_lt_of_le i.isLt hMk⟩
    simp only [name, i.isLt, ↓reduceDIte] at h
    cases h1 : u1 i <;> cases h2 : u2 i <;> cases h3 : H ⟨i.val, lt_of_lt_of_le i.isLt hMk⟩ <;>
      simp [h1, h2, h3] at h ⊢
  · intro u v _
    have hlo_u := hlo_all u
    have hlo_v := hlo_all v
    rcases hprice_mem H with ⟨CH, hLH, hszCH, ⟨wH, hwH_lt⟩, hwH_val⟩
    let B0 := Bld.ofLegal CH hLH
    have hB0_len : B0.gates.length = price H := hszCH
    rcases attach_lupanov_mask hku hMk (by omega) h1000L B0 u with
      ⟨B1, wMu, he1, hsz1, hwMu_lt, hwMu_val⟩
    have hsz1' : B1.gates.length ≤ B0.gates.length + maskCost := by
      dsimp only [maskCost, RM, nM, pr, qr, sr, L]; omega
    have hlen01 := he1.size_le
    rcases attach_lupanov_mask hku hMk (by omega) h1000L B1 v with
      ⟨B2, wMv, he2, hsz2, hwMv_lt, hwMv_val⟩
    have hsz2' : B2.gates.length ≤ B1.gates.length + maskCost := by
      dsimp only [maskCost, RM, nM, pr, qr, sr, L]; omega
    have hlen12 := he2.size_le
    rcases bld_add_xor B2 (u := wH) (v := wMu) (by omega) (by omega) with
      ⟨B3, wOutU, he3, hsz3, hwOutU_lt, hwOutU_val⟩
    have hlen23 := he3.size_le
    rcases bld_add_xor B3 (u := wH) (v := wMv) (by omega) (by omega) with
      ⟨B4, wOutV, he4, hsz4, hwOutV_lt, hwOutV_val⟩
    have hlen34 := he4.size_le
    have hineq2' : A + 2 * t + 4 + 2 * maskCost + 8 ≤ s := hineq2
    have hB4_le_s : B4.toCircuit.size ≤ s := by
      change B4.gates.length ≤ s
      omega
    refine ⟨B4.toCircuit, B4.legal, hB4_le_s, by omega,
      ⟨wOutU, by change wOutU < t + 2 + B4.gates.length; omega⟩,
      ⟨wOutV, hwOutV_lt⟩, ?_, ?_⟩
    · funext a
      change val t B4.toCircuit wOutU a.val = name u a
      rw [he4.val_eq hwOutU_lt a.val, hwOutU_val a.val, (he1.trans he2).val_eq hwH_lt a.val,
        he2.val_eq hwMu_lt a.val, hwMu_val a]
      have h1 : val t B0.toCircuit wH a.val = H a := congrFun hwH_val a
      rw [h1]
      by_cases hlt : a.val < M <;> simp [name, hlt]
    · funext a
      change val t B4.toCircuit wOutV a.val = name v a
      rw [hwOutV_val a.val, (he1.trans (he2.trans he3)).val_eq hwH_lt a.val,
        he3.val_eq hwMv_lt a.val, hwMv_val a]
      have h1 : val t B0.toCircuit wH a.val = H a := congrFun hwH_val a
      rw [h1]
      by_cases hlt : a.val < M <;> simp [name, hlt]

end PEqualNP.Outside.L_lib_1656_aux

theorem PEqualNP.Outside.L_lib_1656 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ p q : Nat, 0 < p → 4*p < q → ∃ K : Nat, ∀ k t : Nat,
      K ≤ k → 2^(t-1) < k → k ≤ 2^t →
      let M := p*k/q
      let s := 3*k/(2*t)
      let raw := fun a : Fin k => List.ofFn (fun j : Fin t => a.val.testBit j.val) ++ [false,true]
      let legal := fun C : PEqualNP.CircuitLowerBounds.Circuit =>
        PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C
      let atWire := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (i : Fin (t+2+C.size))
          (a : Fin k) => (C.wires (raw a)).getD i.val false
      let price := fun f : Fin k → Bool => sInf {v : Nat |
        ∃ C : PEqualNP.CircuitLowerBounds.Circuit, legal C ∧ C.size = v ∧ ∃ i, atWire C i = f}
      ∃ H : Fin k → Bool,
        let name := fun (u : Fin M → Bool) (a : Fin k) =>
          Bool.xor (H a) (if h : a.val < M then u ⟨a.val,h⟩ else false)
        0 < M ∧ M ≤ k ∧ Function.Injective name ∧
        (∀ u, s < 2 * price (name u)) ∧
        ∀ u v, u ≠ v → ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
          legal C ∧ C.size ≤ s ∧ C.size < price (name u) + price (name v) ∧
          ∃ i j, atWire C i = name u ∧ atWire C j = name v := by
  exact PEqualNP.Outside.L_lib_1656_aux.main_core
