import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1728_aux

open PEqualNP.CircuitLowerBounds

private def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

private lemma wiresFrom_append (gs1 gs2 : List Gate) (w : List Bool) :
    wiresFrom (gs1 ++ gs2) w = wiresFrom gs2 (wiresFrom gs1 w) := by
  simp [wiresFrom, List.foldl_append]

private lemma wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have hstep : wiresFrom (g :: gs) w =
        wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [hstep, ht]; simp

private lemma length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

private lemma getD_append_left {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (h : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD, List.getElem?_append_left h]

private lemma getD_append_right {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (h : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp [List.getD, List.getElem?_append_right h]

private lemma getD_map {α β : Type*} (f : α → β) (l : List α) (i : ℕ) (da : α) (db : β)
    (h : i < l.length) :
    (l.map f).getD i db = f (l.getD i da) := by
  simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem h]

private lemma getD_range (n i d : ℕ) (h : i < n) :
    (List.range n).getD i d = i := by
  simp [List.getD, List.getElem?_range h]

private lemma getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (i : ℕ) (d : α) (h : i < n) :
    (List.ofFn f).getD i d = f ⟨i, h⟩ := by
  simp [List.getD, h]

private lemma any_congr_mem {α : Type*} (l : List α) (f g : α → Bool)
    (h : ∀ a ∈ l, f a = g a) : l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons, h x (List.mem_cons_self ..), ih (fun a ha => h a (List.mem_cons_of_mem x ha))]

private lemma getD_wiresFrom_lt (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, getD_append_left _ _ _ _ h]

private lemma getD_wiresFrom_single (g : Gate) (w : List Bool) :
    (wiresFrom [g] w).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  have h : wiresFrom [g] w = w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)] := rfl
  rw [h, getD_append_right _ _ _ _ (le_refl _)]
  simp

private lemma getD_wiresFrom_parallel (gs : List Gate) :
    ∀ (w : List Bool) (idx : ℕ),
      (∀ g ∈ gs, ∀ i ∈ g.inputs, i < w.length) →
      idx < gs.length →
      (wiresFrom gs w).getD (w.length + idx) false =
        (gs.getD idx ⟨GateOp.or, []⟩).op.eval
          ((gs.getD idx ⟨GateOp.or, []⟩).inputs.map fun i => w.getD i false) := by
  induction gs with
  | nil => intro w idx _ hidx; simp at hidx
  | cons g gs ih =>
    intro w idx hlt hidx
    let v : Bool := g.op.eval (g.inputs.map fun i => w.getD i false)
    let w' : List Bool := w ++ [v]
    have hstep : wiresFrom (g :: gs) w = wiresFrom gs w' := rfl
    rw [hstep]
    cases idx with
    | zero =>
      have hlen : w.length < w'.length := by simp [w']
      rw [Nat.add_zero, getD_wiresFrom_lt gs w' w.length hlen]
      simp [w', v, getD_append_right _ _ _ _ (le_refl _)]
    | succ k =>
      have hk : k < gs.length := Nat.lt_of_succ_lt_succ hidx
      have hpos : w.length + (k + 1) = w'.length + k := by simp [w']; omega
      rw [hpos]
      have hlt' : ∀ g' ∈ gs, ∀ i ∈ g'.inputs, i < w'.length := by
        intro g' hg' i hi
        have := hlt g' (List.mem_cons_of_mem g hg') i hi
        simp [w']; omega
      rw [ih w' k hlt' hk]
      have hmem : gs.getD k ⟨GateOp.or, []⟩ ∈ gs := by
        simp [List.getD, List.getElem?_eq_getElem hk]
      have hmap :
          ((gs.getD k ⟨GateOp.or, []⟩).inputs.map fun i => w'.getD i false) =
            ((gs.getD k ⟨GateOp.or, []⟩).inputs.map fun i => w.getD i false) := by
        refine List.map_congr_left (fun i hi => ?_)
        have hiw : i < w.length := hlt _ (List.mem_cons_of_mem g hmem) i hi
        exact getD_append_left w [v] i false hiw
      simpa using congrArg (gs.getD k ⟨GateOp.or, []⟩).op.eval hmap

private def GoodGate (bound : ℕ) (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
  g.inputs.length ≤ 2 ∧
  ∀ i ∈ g.inputs, i < bound

private lemma goodGate_mono {b1 b2 : ℕ} {g : Gate} (h : b1 ≤ b2) (hg : GoodGate b1 g) :
    GoodGate b2 g :=
  ⟨hg.1, hg.2.1, fun i hi => lt_of_lt_of_le (hg.2.2 i hi) h⟩

private def GoodGates (m : ℕ) (gs : List Gate) : Prop :=
  ∀ j < gs.length, GoodGate (m + j) (gs.getD j ⟨GateOp.or, []⟩)

private lemma goodGates_nil (m : ℕ) : GoodGates m [] := by
  intro j hj; simp at hj

private lemma goodGates_single {m : ℕ} {g : Gate} (hg : GoodGate m g) : GoodGates m [g] := by
  intro j hj
  have hj0 : j = 0 := by simp at hj; omega
  subst hj0
  simpa using hg

private lemma goodGates_append {m : ℕ} {gs1 gs2 : List Gate}
    (h1 : GoodGates m gs1) (h2 : GoodGates (m + gs1.length) gs2) :
    GoodGates m (gs1 ++ gs2) := by
  intro j hj
  by_cases hj1 : j < gs1.length
  · rw [getD_append_left gs1 gs2 j _ hj1]
    exact h1 j hj1
  · have hge : gs1.length ≤ j := Nat.le_of_not_lt hj1
    have hj2 : j - gs1.length < gs2.length := by simp at hj; omega
    rw [getD_append_right gs1 gs2 j _ hge]
    have hadd : m + gs1.length + (j - gs1.length) = m + j := by omega
    rw [← hadd]
    exact h2 (j - gs1.length) hj2

private lemma goodGates_of_all {m : ℕ} {gs : List Gate} (hall : ∀ g ∈ gs, GoodGate m g) :
    GoodGates m gs := by
  intro j hj
  have hmem : gs.getD j ⟨GateOp.or, []⟩ ∈ gs := by
    simp [List.getD, List.getElem?_eq_getElem hj]
  exact goodGate_mono (Nat.le_add_right m j) (hall _ hmem)

private lemma fanInTwo_of_goodGates {m : ℕ} {C : Circuit} (h : GoodGates m C.gates) :
    PEqualNP.MetaComplexity.FanInTwo C := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
  have hgj := h j hj
  have hget : C.gates.getD j ⟨GateOp.or, []⟩ = C.gates[j] := by
    simp [List.getD, List.getElem?_eq_getElem hj]
  rw [hget] at hgj
  exact ⟨hgj.1, hgj.2.1⟩

private lemma readsBack_of_goodGates {n : ℕ} {C : Circuit} (h : GoodGates n C.gates) :
    PEqualNP.MetaComplexity.NestedCover.ReadsBack n C := by
  intro j hj i hi
  exact (h j hj).2.2 i hi

private lemma testBit_eq_decide_div_mod (z k : ℕ) :
    z.testBit k = decide ((z / 2 ^ k) % 2 = 1) := by
  unfold Nat.testBit
  rw [Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  have hlt : (z / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases h : (z / 2 ^ k) % 2 with
  | zero => decide
  | succ m =>
    have hm : m = 0 := by omega
    subst hm
    decide

private lemma div_mod_two_pow_succ (z s r : ℕ) :
    (z / 2 ^ s) % 2 ^ (r + 1) =
      (z / 2 ^ s) % 2 ^ r + (if z.testBit (s + r) then 2 ^ r else 0) := by
  set v := z / 2 ^ s
  have hdiv : v / 2 ^ r = z / 2 ^ (s + r) := by
    rw [pow_add, ← Nat.div_div_eq_div_mul]
  have hbit : z.testBit (s + r) = decide ((v / 2 ^ r) % 2 = 1) := by
    rw [hdiv, testBit_eq_decide_div_mod]
  have h1 := Nat.div_add_mod v (2 ^ r)
  have h2 := Nat.div_add_mod (v / 2 ^ r) 2
  have hrem : v % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos r)
  have hb2 : (v / 2 ^ r) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := by ring
  have hdecomp : v = 2 ^ (r + 1) * (v / 2 ^ r / 2) + (v % 2 ^ r + (v / 2 ^ r) % 2 * 2 ^ r) := by
    calc v = 2 ^ r * (v / 2 ^ r) + v % 2 ^ r := h1.symm
      _ = 2 ^ r * (2 * (v / 2 ^ r / 2) + (v / 2 ^ r) % 2) + v % 2 ^ r :=
            congrArg (fun x => 2 ^ r * x + v % 2 ^ r) h2.symm
      _ = (2 ^ r * 2) * (v / 2 ^ r / 2) + (v % 2 ^ r + (v / 2 ^ r) % 2 * 2 ^ r) := by ring
      _ = 2 ^ (r + 1) * (v / 2 ^ r / 2) + (v % 2 ^ r + (v / 2 ^ r) % 2 * 2 ^ r) := by rw [← hpow]
  have hlt : v % 2 ^ r + (v / 2 ^ r) % 2 * 2 ^ r < 2 ^ (r + 1) := by
    rw [hpow]
    have hmul : (v / 2 ^ r) % 2 * 2 ^ r ≤ 1 * 2 ^ r := Nat.mul_le_mul_right _ (by omega)
    omega
  have hmod : v % 2 ^ (r + 1) = v % 2 ^ r + (v / 2 ^ r) % 2 * 2 ^ r := by
    conv_lhs => rw [hdecomp]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hmod, hbit]
  cases h : (v / 2 ^ r) % 2 with
  | zero => simp
  | succ m =>
    have hm : m = 0 := by omega
    subst hm
    simp

private def negGates (t : ℕ) : List Gate :=
  (List.range t).map (fun b => ⟨GateOp.not, [b]⟩)

private lemma negGates_length (t : ℕ) : (negGates t).length = t := by
  simp [negGates]

private lemma negGates_good (t : ℕ) : GoodGates (t + 2) (negGates t) := by
  refine goodGates_of_all (fun g hg => ?_)
  simp only [negGates, List.mem_map, List.mem_range] at hg
  obtain ⟨b, hb, rfl⟩ := hg
  refine ⟨by simp, by simp, ?_⟩
  intro i hi
  simp only [List.mem_singleton] at hi
  subst hi
  omega

private lemma negGates_eval (t : ℕ) (w : List Bool) (hw : w.length = t + 2) (b : ℕ) (hb : b < t) :
    (wiresFrom (negGates t) w).getD (t + 2 + b) false = !(w.getD b false) := by
  rw [← hw]
  have hlt : ∀ g ∈ negGates t, ∀ i ∈ g.inputs, i < w.length := by
    intro g hg i hi
    simp only [negGates, List.mem_map, List.mem_range] at hg
    obtain ⟨c, hc, rfl⟩ := hg
    simp only [List.mem_singleton] at hi
    subst hi
    omega
  have hb' : b < (negGates t).length := by simp [negGates, hb]
  rw [getD_wiresFrom_parallel (negGates t) w b hlt hb']
  have hget : (negGates t).getD b ⟨GateOp.or, []⟩ = ⟨GateOp.not, [b]⟩ := by
    unfold negGates
    rw [getD_map _ _ b 0 _ (by simp [hb]), getD_range t b 0 hb]
  rw [hget]
  simp [GateOp.eval]

private def decoder (wireT t start : ℕ) : ℕ → ℕ → (List Gate × List ℕ)
  | 0, _ => ([], [wireT])
  | r + 1, m =>
      let res := decoder wireT t start r m
      let gs1 := res.1
      let inds := res.2
      let m1 := m + gs1.length
      let b := start + r
      let g0 := inds.map (fun u => ⟨GateOp.and, [u, t + 2 + b]⟩)
      let g1 := inds.map (fun u => ⟨GateOp.and, [u, b]⟩)
      let w0 := (List.range inds.length).map (fun x => m1 + x)
      let w1 := (List.range inds.length).map (fun x => m1 + inds.length + x)
      (gs1 ++ g0 ++ g1, w0 ++ w1)

private lemma decoder_wires_len (wireT t start : ℕ) :
    ∀ r m, (decoder wireT t start r m).2.length = 2 ^ r
  | 0, _ => by simp [decoder]
  | r + 1, m => by
    simp only [decoder, List.length_append, List.length_map, List.length_range]
    rw [decoder_wires_len wireT t start r m]
    ring

private lemma decoder_gates_len (wireT t start : ℕ) :
    ∀ r m, (decoder wireT t start r m).1.length ≤ 2 * 2 ^ r
  | 0, _ => by simp [decoder]
  | r + 1, m => by
    simp only [decoder, List.length_append, List.length_map]
    have h1 := decoder_gates_len wireT t start r m
    have h2 := decoder_wires_len wireT t start r m
    rw [h2]
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    omega

private lemma decoder_wires_lt (wireT t start : ℕ) :
    ∀ r m, wireT < m →
      ∀ u ∈ (decoder wireT t start r m).2, u < m + (decoder wireT t start r m).1.length
  | 0, m, hT => by
    intro u hu
    simp only [decoder, List.mem_singleton] at hu
    subst hu; simpa [decoder] using hT
  | r + 1, m, _ => by
    intro u hu
    simp only [decoder, List.mem_append, List.mem_map, List.mem_range,
      List.length_append, List.length_map] at hu ⊢
    rcases hu with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> omega

private lemma decoder_good (wireT t start : ℕ) :
    ∀ r m, wireT < m → 2 * t + 2 ≤ m → start + r ≤ t →
      GoodGates m (decoder wireT t start r m).1
  | 0, m, _, _, _ => goodGates_nil m
  | r + 1, m, hT, hm, hst => by
    simp only [decoder]
    have hg1 := decoder_good wireT t start r m hT hm (by omega)
    have hlt1 := decoder_wires_lt wireT t start r m hT
    set res := decoder wireT t start r m
    set m1 := m + res.1.length
    have hg0 : GoodGates m1 (res.2.map (fun u => Gate.mk GateOp.and [u, t + 2 + (start + r)])) := by
      refine goodGates_of_all (fun g hg => ?_)
      simp only [List.mem_map] at hg
      obtain ⟨u, hu, rfl⟩ := hg
      refine ⟨by simp, by simp, ?_⟩
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with hi | hi <;> rw [hi]
      · exact hlt1 u hu
      · omega
    have hg1' : GoodGates (m1 + (res.2.map (fun u => Gate.mk GateOp.and [u, t + 2 + (start + r)])).length)
        (res.2.map (fun u => Gate.mk GateOp.and [u, start + r])) := by
      refine goodGates_of_all (fun g hg => ?_)
      simp only [List.mem_map] at hg
      obtain ⟨u, hu, rfl⟩ := hg
      refine ⟨by simp, by simp, ?_⟩
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with hi | hi <;> rw [hi]
      · have := hlt1 u hu; simp; omega
      · simp; omega
    have h01 := goodGates_append hg1 hg0
    exact goodGates_append h01 (by simpa [m1, List.length_append, Nat.add_assoc] using hg1')

private lemma decoder_eval (wireT t start z : ℕ) :
    ∀ r m (w : List Bool),
      w.length = m → wireT < m → 2 * t + 2 ≤ m → start + r ≤ t →
      w.getD wireT false = true →
      (∀ b < t, w.getD b false = z.testBit b ∧ w.getD (t + 2 + b) false = !(z.testBit b)) →
      ∀ x < 2 ^ r,
        (wiresFrom (decoder wireT t start r m).1 w).getD ((decoder wireT t start r m).2.getD x 0) false =
          decide ((z / 2 ^ start) % 2 ^ r = x)
  | 0, m, w, _, _, _, _, hTval, _, x, hx => by
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0
    simp only [decoder, wiresFrom, List.foldl_nil, List.getD_cons_zero]
    rw [hTval]
    simp [Nat.mod_one]
  | r + 1, m, w, hw, hT, hm, hst, hTval, hbits, x, hx => by
    set res := decoder wireT t start r m
    set gs1 := res.1
    set inds := res.2
    set m1 := m + gs1.length
    set b := start + r
    set g0 : List Gate := inds.map (fun u => Gate.mk GateOp.and [u, t + 2 + b])
    set g1 : List Gate := inds.map (fun u => Gate.mk GateOp.and [u, b])
    have hinds_len : inds.length = 2 ^ r := decoder_wires_len wireT t start r m
    have hinds_lt : ∀ u ∈ inds, u < m1 := decoder_wires_lt wireT t start r m hT
    set w1 := wiresFrom gs1 w
    have hw1_len : w1.length = m1 := by rw [length_wiresFrom, hw]
    set w2 := wiresFrom g0 w1
    have hw2_len : w2.length = m1 + inds.length := by
      rw [length_wiresFrom, hw1_len]; simp [g0]
    have hgs_eq : (decoder wireT t start (r + 1) m).1 = gs1 ++ g0 ++ g1 := rfl
    have hws_eq : (decoder wireT t start (r + 1) m).2 =
        (List.range inds.length).map (fun x => m1 + x) ++
        (List.range inds.length).map (fun x => m1 + inds.length + x) := rfl
    rw [hgs_eq, hws_eq, wiresFrom_append, wiresFrom_append]
    have hb_lt : b < t := by omega
    have hb_pos : w1.getD b false = z.testBit b := by
      rw [getD_wiresFrom_lt gs1 w b (by omega)]
      exact (hbits b hb_lt).1
    have hb_neg : w1.getD (t + 2 + b) false = !(z.testBit b) := by
      rw [getD_wiresFrom_lt gs1 w (t + 2 + b) (by omega)]
      exact (hbits b hb_lt).2
    have hdec : (z / 2 ^ start) % 2 ^ (r + 1) =
        (z / 2 ^ start) % 2 ^ r + (if z.testBit b then 2 ^ r else 0) :=
      div_mod_two_pow_succ z start r
    have hmod_lt : (z / 2 ^ start) % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos r)
    by_cases hxr : x < 2 ^ r
    · have hidx_eq :
          ((List.range inds.length).map (fun y => m1 + y) ++
            (List.range inds.length).map (fun y => m1 + inds.length + y)).getD x 0 = m1 + x := by
        rw [getD_append_left _ _ x 0 (by simp [hinds_len, hxr]),
          getD_map _ _ x 0 0 (by simp [hinds_len, hxr]), getD_range _ x 0 (by omega)]
      rw [hidx_eq]
      rw [getD_wiresFrom_lt g1 w2 (m1 + x) (by omega)]
      have hg0_lt : ∀ g ∈ g0, ∀ i ∈ g.inputs, i < w1.length := by
        intro g hg i hi
        simp only [g0, List.mem_map] at hg
        obtain ⟨u, hu, rfl⟩ := hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with hi | hi <;> rw [hi]
        · rw [hw1_len]; exact hinds_lt u hu
        · rw [hw1_len]; omega
      have hgx : x < g0.length := by simp [g0, hinds_len, hxr]
      rw [← hw1_len, getD_wiresFrom_parallel g0 w1 x hg0_lt hgx]
      have hget0 : g0.getD x ⟨GateOp.or, []⟩ = ⟨GateOp.and, [inds.getD x 0, t + 2 + b]⟩ := by
        unfold g0
        rw [getD_map _ _ x 0 _ (by omega)]
      rw [hget0]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
        id_eq, Bool.and_true]
      have hih := decoder_eval wireT t start z r m w hw hT hm (by omega) hTval hbits x hxr
      rw [hih, hb_neg, hdec]
      cases hzb : z.testBit b
      · simp
      · simp only [Bool.not_true, Bool.and_false, ite_true]
        exact (decide_eq_false (by omega)).symm
    · have hxge : 2 ^ r ≤ x := Nat.le_of_not_lt hxr
      have hx' : x - 2 ^ r < 2 ^ r := by
        have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
        omega
      have hidx_eq :
          ((List.range inds.length).map (fun y => m1 + y) ++
            (List.range inds.length).map (fun y => m1 + inds.length + y)).getD x 0 =
              m1 + inds.length + (x - 2 ^ r) := by
        rw [getD_append_right _ _ x 0 (by simp [hinds_len, hxge])]
        simp only [List.length_map, List.length_range, hinds_len]
        rw [getD_map _ _ (x - 2 ^ r) 0 0 (by simp [hx']),
          getD_range _ (x - 2 ^ r) 0 (by simp [hx'])]
      rw [hidx_eq]
      have hg1_lt : ∀ g ∈ g1, ∀ i ∈ g.inputs, i < w2.length := by
        intro g hg i hi
        simp only [g1, List.mem_map] at hg
        obtain ⟨u, hu, rfl⟩ := hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with hi | hi <;> rw [hi]
        · have := hinds_lt u hu; omega
        · omega
      have hgx : x - 2 ^ r < g1.length := by simp [g1, hinds_len, hx']
      rw [← hw2_len, getD_wiresFrom_parallel g1 w2 (x - 2 ^ r) hg1_lt hgx]
      have hget1 : g1.getD (x - 2 ^ r) ⟨GateOp.or, []⟩ = ⟨GateOp.and, [inds.getD (x - 2 ^ r) 0, b]⟩ := by
        unfold g1
        rw [getD_map _ _ (x - 2 ^ r) 0 _ (by omega)]
      rw [hget1]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
        id_eq, Bool.and_true]
      have hmemu : inds.getD (x - 2 ^ r) 0 ∈ inds := by
        simp [List.getD, List.getElem?_eq_getElem (show x - 2 ^ r < inds.length by omega)]
      have hu_lt : inds.getD (x - 2 ^ r) 0 < w1.length := by
        rw [hw1_len]; exact hinds_lt _ hmemu
      rw [getD_wiresFrom_lt g0 w1 _ hu_lt, getD_wiresFrom_lt g0 w1 b (by omega)]
      have hih := decoder_eval wireT t start z r m w hw hT hm (by omega) hTval hbits (x - 2 ^ r) hx'
      rw [hih, hb_pos, hdec]
      cases hzb : z.testBit b
      · simp only [Bool.and_false, Bool.false_eq_true, ite_false, Nat.add_zero]
        exact (decide_eq_false (by omega)).symm
      · simp only [Bool.and_true, ite_true]
        by_cases heq : (z / 2 ^ start) % 2 ^ r = x - 2 ^ r
        · rw [decide_eq_true heq, decide_eq_true (by omega)]
        · rw [decide_eq_false heq, decide_eq_false (by omega)]

private def maskIdx : List Bool → ℕ
  | [] => 0
  | b :: bs => if b then 2 ^ bs.length + maskIdx bs else maskIdx bs

private lemma maskIdx_lt : ∀ bs : List Bool, maskIdx bs < 2 ^ bs.length
  | [] => by simp [maskIdx]
  | b :: bs => by
    have ih := maskIdx_lt bs
    have hpow : 2 ^ (bs.length + 1) = 2 ^ bs.length + 2 ^ bs.length := by ring
    cases b <;> simp [maskIdx, hpow] <;> omega

private def subOr (wireF : ℕ) : List ℕ → ℕ → (List Gate × List ℕ)
  | [], _ => ([], [wireF])
  | u :: us, m =>
      let res := subOr wireF us m
      let gs1 := res.1
      let subs1 := res.2
      let m1 := m + gs1.length
      let gNew := subs1.map (fun s => ⟨GateOp.or, [s, u]⟩)
      let wNew := (List.range subs1.length).map (fun x => m1 + x)
      (gs1 ++ gNew, subs1 ++ wNew)

private lemma subOr_wires_len (wireF : ℕ) :
    ∀ (ws : List ℕ) (m : ℕ), (subOr wireF ws m).2.length = 2 ^ ws.length
  | [], _ => by simp [subOr]
  | u :: us, m => by
    simp only [subOr, List.length_append, List.length_map, List.length_range, List.length_cons]
    rw [subOr_wires_len wireF us m]
    ring

private lemma subOr_gates_len (wireF : ℕ) :
    ∀ (ws : List ℕ) (m : ℕ), (subOr wireF ws m).1.length ≤ 2 ^ ws.length
  | [], _ => by simp [subOr]
  | u :: us, m => by
    simp only [subOr, List.length_append, List.length_map, List.length_cons]
    have h1 := subOr_gates_len wireF us m
    have h2 := subOr_wires_len wireF us m
    rw [h2]
    have hpow : 2 ^ (us.length + 1) = 2 ^ us.length + 2 ^ us.length := by ring
    omega

private lemma subOr_wires_lt (wireF : ℕ) :
    ∀ (ws : List ℕ) (m : ℕ), wireF < m →
      ∀ s ∈ (subOr wireF ws m).2, s < m + (subOr wireF ws m).1.length
  | [], m, hF => by
    intro s hs; simp only [subOr, List.mem_singleton] at hs; subst hs; simpa [subOr] using hF
  | u :: us, m, hF => by
    intro s hs
    simp only [subOr, List.mem_append, List.mem_map, List.mem_range,
      List.length_append, List.length_map] at hs ⊢
    rcases hs with hs1 | ⟨x, hx, rfl⟩
    · have := subOr_wires_lt wireF us m hF s hs1; omega
    · omega

private lemma subOr_good (wireF : ℕ) :
    ∀ (ws : List ℕ) (m : ℕ), wireF < m → (∀ u ∈ ws, u < m) →
      GoodGates m (subOr wireF ws m).1
  | [], m, _, _ => goodGates_nil m
  | u :: us, m, hF, hws => by
    simp only [subOr]
    have hg1 := subOr_good wireF us m hF (fun v hv => hws v (List.mem_cons_of_mem u hv))
    have hlt1 := subOr_wires_lt wireF us m hF
    have hu : u < m := hws u (List.mem_cons_self ..)
    refine goodGates_append hg1 (goodGates_of_all (fun g hg => ?_))
    simp only [List.mem_map] at hg
    obtain ⟨s, hs, rfl⟩ := hg
    refine ⟨by simp, by simp, ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> rw [hi]
    · exact hlt1 s hs
    · omega

private lemma subOr_eval (wireF : ℕ) :
    ∀ (ws : List ℕ) (bs : List Bool) (m : ℕ) (w : List Bool),
      ws.length = bs.length →
      w.length = m → wireF < m → (∀ u ∈ ws, u < m) →
      w.getD wireF false = false →
      (wiresFrom (subOr wireF ws m).1 w).getD ((subOr wireF ws m).2.getD (maskIdx bs) 0) false =
        (ws.zip bs).any (fun p => p.2 && w.getD p.1 false)
  | [], [], _, w, _, _, _, _, hFval => by
    simp only [subOr, maskIdx, wiresFrom, List.foldl_nil, List.getD_cons_zero,
      List.zip_nil_left, List.any_nil]
    exact hFval
  | [], _ :: _, _, _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _, _, _ => by simp at hlen
  | u :: us, b :: bs, m, w, hlen, hw, hF, hws, hFval => by
    have hlen' : us.length = bs.length := by simp at hlen; exact hlen
    have hu_lt : u < m := hws u (List.mem_cons_self ..)
    have hus_lt : ∀ v ∈ us, v < m := fun v hv => hws v (List.mem_cons_of_mem u hv)
    set res := subOr wireF us m
    set gs1 := res.1
    set subs1 := res.2
    set m1 := m + gs1.length
    set gNew : List Gate := subs1.map (fun s => Gate.mk GateOp.or [s, u])
    set wNew := (List.range subs1.length).map (fun x => m1 + x)
    have hsubs_len : subs1.length = 2 ^ bs.length := by
      rw [← hlen']; exact subOr_wires_len wireF us m
    have hsubs_lt : ∀ s ∈ subs1, s < m1 := subOr_wires_lt wireF us m hF
    set w1 := wiresFrom gs1 w
    have hw1_len : w1.length = m1 := by rw [length_wiresFrom, hw]
    have hidx_lt : maskIdx bs < 2 ^ bs.length := maskIdx_lt bs
    have hih := subOr_eval wireF us bs m w hlen' hw hF hus_lt hFval
    have hgs_eq : (subOr wireF (u :: us) m).1 = gs1 ++ gNew := rfl
    have hws_eq : (subOr wireF (u :: us) m).2 = subs1 ++ wNew := rfl
    rw [hgs_eq, hws_eq, wiresFrom_append]
    cases b with
    | false =>
      have hmi : maskIdx (false :: bs) = maskIdx bs := rfl
      rw [hmi]
      rw [getD_append_left subs1 wNew (maskIdx bs) 0 (by omega)]
      have hmem : subs1.getD (maskIdx bs) 0 ∈ subs1 := by
        simp [List.getD, List.getElem?_eq_getElem (show maskIdx bs < subs1.length by omega)]
      have hslt : subs1.getD (maskIdx bs) 0 < w1.length := by
        rw [hw1_len]; exact hsubs_lt _ hmem
      rw [getD_wiresFrom_lt gNew w1 _ hslt, hih]
      simp
    | true =>
      have hmi : maskIdx (true :: bs) = 2 ^ bs.length + maskIdx bs := rfl
      rw [hmi]
      have hgetw : (subs1 ++ wNew).getD (2 ^ bs.length + maskIdx bs) 0 = m1 + maskIdx bs := by
        rw [getD_append_right subs1 wNew _ 0 (by omega)]
        have hsub : 2 ^ bs.length + maskIdx bs - subs1.length = maskIdx bs := by omega
        rw [hsub]
        unfold wNew
        rw [getD_map _ _ (maskIdx bs) 0 0 (by simp; omega), getD_range _ _ 0 (by omega)]
      rw [hgetw]
      have hgNew_lt : ∀ g ∈ gNew, ∀ i ∈ g.inputs, i < w1.length := by
        intro g hg i hi
        simp only [gNew, List.mem_map] at hg
        obtain ⟨s, hs, rfl⟩ := hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with hi | hi <;> rw [hi]
        · rw [hw1_len]; exact hsubs_lt s hs
        · rw [hw1_len]; omega
      have hgi : maskIdx bs < gNew.length := by simp [gNew]; omega
      rw [← hw1_len, getD_wiresFrom_parallel gNew w1 (maskIdx bs) hgNew_lt hgi]
      have hgetg : gNew.getD (maskIdx bs) ⟨GateOp.or, []⟩ =
          ⟨GateOp.or, [subs1.getD (maskIdx bs) 0, u]⟩ := by
        unfold gNew
        rw [getD_map _ _ (maskIdx bs) 0 _ (by omega)]
      rw [hgetg]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
        id_eq, Bool.or_false]
      rw [hih, getD_wiresFrom_lt gs1 w u (by omega)]
      simp [Bool.or_comm]

private def groupWires (wireF : ℕ) (bank : List ℕ) (N d r : ℕ) : List ℕ :=
  List.ofFn (fun s : Fin d => if r * d + s.val < N then bank.getD (r * d + s.val) wireF else wireF)

private lemma groupWires_len (wireF : ℕ) (bank : List ℕ) (N d r : ℕ) :
    (groupWires wireF bank N d r).length = d := by
  simp [groupWires]

private lemma groupWires_lt (wireF : ℕ) (bank : List ℕ) (N d r m : ℕ)
    (hF : wireF < m) (hbank : ∀ x < N, bank.getD x wireF < m) :
    ∀ u ∈ groupWires wireF bank N d r, u < m := by
  intro u hu
  simp only [groupWires, List.mem_ofFn] at hu
  obtain ⟨s, rfl⟩ := hu
  split_ifs with hlt
  · exact hbank _ hlt
  · exact hF

private def subOrBank (wireF : ℕ) (bank : List ℕ) (N d : ℕ) : ℕ → ℕ → (List Gate × List (List ℕ))
  | 0, _ => ([], [])
  | G + 1, m =>
      let res1 := subOrBank wireF bank N d G m
      let m1 := m + res1.1.length
      let res2 := subOr wireF (groupWires wireF bank N d G) m1
      (res1.1 ++ res2.1, res1.2 ++ [res2.2])

private lemma subOrBank_len (wireF : ℕ) (bank : List ℕ) (N d : ℕ) :
    ∀ G m, (subOrBank wireF bank N d G m).2.length = G
  | 0, _ => rfl
  | G + 1, m => by
    simp [subOrBank, subOrBank_len wireF bank N d G m]

private lemma subOrBank_gates_len (wireF : ℕ) (bank : List ℕ) (N d : ℕ) :
    ∀ G m, (subOrBank wireF bank N d G m).1.length ≤ G * 2 ^ d
  | 0, _ => by simp [subOrBank]
  | G + 1, m => by
    simp only [subOrBank, List.length_append]
    have h1 := subOrBank_gates_len wireF bank N d G m
    have h2 := subOr_gates_len wireF (groupWires wireF bank N d G) (m + (subOrBank wireF bank N d G m).1.length)
    rw [groupWires_len] at h2
    have hmul : (G + 1) * 2 ^ d = G * 2 ^ d + 2 ^ d := by ring
    omega

private lemma subOrBank_wires_lt (wireF : ℕ) (bank : List ℕ) (N d : ℕ) :
    ∀ G m, wireF < m →
      ∀ r < G, ∀ x < 2 ^ d,
        ((subOrBank wireF bank N d G m).2.getD r []).getD x wireF <
          m + (subOrBank wireF bank N d G m).1.length
  | 0, _, _, r, hr, _, _ => by omega
  | G + 1, m, hF, r, hr, x, hx => by
    simp only [subOrBank, List.length_append]
    set res1 := subOrBank wireF bank N d G m
    set m1 := m + res1.1.length
    set res2 := subOr wireF (groupWires wireF bank N d G) m1
    by_cases hrG : r < G
    · rw [getD_append_left res1.2 [res2.2] r [] (by rw [subOrBank_len]; exact hrG)]
      have hih : (res1.2.getD r []).getD x wireF < m + res1.1.length :=
        subOrBank_wires_lt wireF bank N d G m hF r hrG x hx
      omega
    · have hreq : r = G := by omega
      rw [hreq]
      rw [getD_append_right res1.2 [res2.2] G [] (by rw [subOrBank_len])]
      have hsub : G - res1.2.length = 0 := by rw [subOrBank_len]; omega
      rw [hsub]
      simp only [List.getD_cons_zero]
      have hxlen : x < res2.2.length := by
        rw [subOr_wires_len, groupWires_len]; exact hx
      have hmem : res2.2.getD x wireF ∈ res2.2 := by
        simp [List.getD, List.getElem?_eq_getElem hxlen]
      have hlt2 : res2.2.getD x wireF < m1 + res2.1.length :=
        subOr_wires_lt wireF (groupWires wireF bank N d G) m1 (by omega) _ hmem
      omega

private lemma subOrBank_good (wireF : ℕ) (bank : List ℕ) (N d : ℕ) :
    ∀ G m, wireF < m → (∀ x < N, bank.getD x wireF < m) →
      GoodGates m (subOrBank wireF bank N d G m).1
  | 0, m, _, _ => goodGates_nil m
  | G + 1, m, hF, hbank => by
    simp only [subOrBank]
    have hg1 := subOrBank_good wireF bank N d G m hF hbank
    set m1 := m + (subOrBank wireF bank N d G m).1.length
    have hg2 := subOr_good wireF (groupWires wireF bank N d G) m1 (by omega)
      (groupWires_lt wireF bank N d G m1 (by omega) (fun x hx => lt_of_lt_of_le (hbank x hx) (Nat.le_add_right ..)))
    exact goodGates_append hg1 hg2

private lemma subOrBank_eval (wireF : ℕ) (bank : List ℕ) (N d : ℕ) :
    ∀ G m (w : List Bool),
      w.length = m → wireF < m → (∀ x < N, bank.getD x wireF < m) →
      w.getD wireF false = false →
      ∀ r < G, ∀ (bs : List Bool), bs.length = d →
        (wiresFrom (subOrBank wireF bank N d G m).1 w).getD
          (((subOrBank wireF bank N d G m).2.getD r []).getD (maskIdx bs) wireF) false =
          ((groupWires wireF bank N d r).zip bs).any (fun p => p.2 && w.getD p.1 false)
  | 0, _, _, _, _, _, _, r, hr, _, _ => by omega
  | G + 1, m, w, hw, hF, hbank, hFval, r, hr, bs, hbs => by
    set res1 := subOrBank wireF bank N d G m
    set m1 := m + res1.1.length
    set res2 := subOr wireF (groupWires wireF bank N d G) m1
    set w1 := wiresFrom res1.1 w
    have hw1_len : w1.length = m1 := by rw [length_wiresFrom, hw]
    have hgs_eq : (subOrBank wireF bank N d (G + 1) m).1 = res1.1 ++ res2.1 := rfl
    have hws_eq : (subOrBank wireF bank N d (G + 1) m).2 = res1.2 ++ [res2.2] := rfl
    rw [hgs_eq, hws_eq, wiresFrom_append]
    by_cases hrG : r < G
    · rw [getD_append_left res1.2 [res2.2] r [] (by rw [subOrBank_len]; exact hrG)]
      have hidx_lt : (res1.2.getD r []).getD (maskIdx bs) wireF < w1.length := by
        rw [hw1_len]
        have hmi : maskIdx bs < 2 ^ d := by rw [← hbs]; exact maskIdx_lt bs
        exact subOrBank_wires_lt wireF bank N d G m hF r hrG (maskIdx bs) hmi
      rw [getD_wiresFrom_lt res2.1 w1 _ hidx_lt]
      exact subOrBank_eval wireF bank N d G m w hw hF hbank hFval r hrG bs hbs
    · have hreq : r = G := by omega
      rw [hreq]
      rw [getD_append_right res1.2 [res2.2] G [] (by rw [subOrBank_len])]
      have hsub : G - res1.2.length = 0 := by rw [subOrBank_len]; omega
      rw [hsub]
      simp only [List.getD_cons_zero]
      have hmi : maskIdx bs < res2.2.length := by
        rw [subOr_wires_len, groupWires_len, ← hbs]; exact maskIdx_lt bs
      have hdef_eq : res2.2.getD (maskIdx bs) wireF = res2.2.getD (maskIdx bs) 0 := by
        simp [List.getD, List.getElem?_eq_getElem hmi]
      rw [hdef_eq]
      have hgw_lt : ∀ u ∈ groupWires wireF bank N d G, u < m1 :=
        groupWires_lt wireF bank N d G m1 (by omega)
          (fun x hx => lt_of_lt_of_le (hbank x hx) (Nat.le_add_right ..))
      have hF1 : w1.getD wireF false = false := by
        rw [getD_wiresFrom_lt res1.1 w wireF (by omega)]; exact hFval
      rw [subOr_eval wireF (groupWires wireF bank N d G) bs m1 w1
        (by rw [groupWires_len, hbs]) hw1_len (by omega) hgw_lt hF1]
      refine any_congr_mem ((groupWires wireF bank N d G).zip bs) _ _ (fun p hp => ?_)
      have hp1 : p.1 ∈ groupWires wireF bank N d G := (List.of_mem_zip hp).1
      have hp1_lt : p.1 < w.length := by
        rw [hw]
        exact groupWires_lt wireF bank N d G m hF hbank p.1 hp1
      rw [getD_wiresFrom_lt res1.1 w p.1 hp1_lt]

private def orListAux : ℕ → List ℕ → ℕ → (List Gate × ℕ)
  | acc, [], _ => ([], acc)
  | acc, u :: us, m =>
      let res := orListAux m us (m + 1)
      (⟨GateOp.or, [acc, u]⟩ :: res.1, res.2)

private lemma orListAux_len :
    ∀ (us : List ℕ) (acc m : ℕ), (orListAux acc us m).1.length = us.length
  | [], _, _ => rfl
  | _ :: us, _, m => by simp [orListAux, orListAux_len us m (m + 1)]

private lemma orListAux_out_lt :
    ∀ (us : List ℕ) (acc m : ℕ), acc < m →
      (orListAux acc us m).2 < m + (orListAux acc us m).1.length
  | [], acc, m, hacc => by simpa [orListAux] using hacc
  | u :: us, acc, m, _ => by
    simp only [orListAux, List.length_cons]
    have hih := orListAux_out_lt us m (m + 1) (Nat.lt_succ_self m)
    omega

private lemma orListAux_good :
    ∀ (us : List ℕ) (acc m : ℕ), acc < m → (∀ u ∈ us, u < m) →
      GoodGates m (orListAux acc us m).1
  | [], _, m, _, _ => goodGates_nil m
  | u :: us, acc, m, hacc, hus => by
    simp only [orListAux]
    have hg0 : GoodGate m ⟨GateOp.or, [acc, u]⟩ := by
      refine ⟨by simp, by simp, ?_⟩
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with hi | hi <;> rw [hi]
      · exact hacc
      · exact hus u (List.mem_cons_self ..)
    have hrest : GoodGates (m + 1) (orListAux m us (m + 1)).1 :=
      orListAux_good us m (m + 1) (Nat.lt_succ_self m)
        (fun v hv => lt_trans (hus v (List.mem_cons_of_mem u hv)) (Nat.lt_succ_self m))
    have hcons : ⟨GateOp.or, [acc, u]⟩ :: (orListAux m us (m + 1)).1 =
        [⟨GateOp.or, [acc, u]⟩] ++ (orListAux m us (m + 1)).1 := rfl
    rw [hcons]
    exact goodGates_append (goodGates_single hg0) (by simpa using hrest)

private lemma orListAux_eval :
    ∀ (us : List ℕ) (acc m : ℕ) (w : List Bool),
      w.length = m → acc < m → (∀ u ∈ us, u < m) →
      (wiresFrom (orListAux acc us m).1 w).getD (orListAux acc us m).2 false =
        (w.getD acc false || us.any (fun u => w.getD u false))
  | [], acc, _, w, _, _, _ => by simp [orListAux, wiresFrom]
  | u :: us, acc, m, w, hw, hacc, hus => by
    have hu : u < m := hus u (List.mem_cons_self ..)
    have hstep : wiresFrom (orListAux acc (u :: us) m).1 w =
        wiresFrom (orListAux m us (m + 1)).1 (wiresFrom [⟨GateOp.or, [acc, u]⟩] w) := rfl
    have hout : (orListAux acc (u :: us) m).2 = (orListAux m us (m + 1)).2 := rfl
    rw [hstep, hout]
    set w1 := wiresFrom [⟨GateOp.or, [acc, u]⟩] w
    have hw1_len : w1.length = m + 1 := by rw [length_wiresFrom, hw]; simp
    have hus1 : ∀ v ∈ us, v < m + 1 := fun v hv =>
      lt_trans (hus v (List.mem_cons_of_mem u hv)) (Nat.lt_succ_self m)
    rw [orListAux_eval us m (m + 1) w1 hw1_len (Nat.lt_succ_self m) hus1]
    have hm_val : w1.getD m false = (w.getD acc false || w.getD u false) := by
      rw [← hw, getD_wiresFrom_single]
      simp [GateOp.eval]
    have hany : us.any (fun v => w1.getD v false) = us.any (fun v => w.getD v false) := by
      refine any_congr_mem us _ _ (fun v hv => ?_)
      exact getD_wiresFrom_lt [⟨GateOp.or, [acc, u]⟩] w v (by rw [hw]; exact hus v (List.mem_cons_of_mem u hv))
    rw [hm_val, hany]
    simp [Bool.or_assoc]

private def orList (wireF : ℕ) (ws : List ℕ) (m : ℕ) : (List Gate × ℕ) :=
  match ws with
  | [] => ([], wireF)
  | u :: us => orListAux u us m

private lemma orList_len (wireF : ℕ) (ws : List ℕ) (m : ℕ) :
    (orList wireF ws m).1.length = ws.length - 1 := by
  cases ws with
  | nil => rfl
  | cons u us => simp [orList, orListAux_len]

private lemma orList_out_lt (wireF : ℕ) (ws : List ℕ) (m : ℕ)
    (hF : wireF < m) (hws : ∀ u ∈ ws, u < m) :
    (orList wireF ws m).2 < m + (orList wireF ws m).1.length := by
  cases ws with
  | nil => simpa [orList] using hF
  | cons u us => exact orListAux_out_lt us u m (hws u (List.mem_cons_self ..))

private lemma orList_good (wireF : ℕ) (ws : List ℕ) (m : ℕ) (hws : ∀ u ∈ ws, u < m) :
    GoodGates m (orList wireF ws m).1 := by
  cases ws with
  | nil => exact goodGates_nil m
  | cons u us =>
    exact orListAux_good us u m (hws u (List.mem_cons_self ..))
      (fun v hv => hws v (List.mem_cons_of_mem u hv))

private lemma orList_eval (wireF : ℕ) (ws : List ℕ) (m : ℕ) (w : List Bool)
    (hw : w.length = m) (hws : ∀ u ∈ ws, u < m) (hFval : w.getD wireF false = false) :
    (wiresFrom (orList wireF ws m).1 w).getD (orList wireF ws m).2 false =
      ws.any (fun u => w.getD u false) := by
  cases ws with
  | nil =>
    simp only [orList, wiresFrom, List.foldl_nil, List.any_nil]
    exact hFval
  | cons u us =>
    simpa [orList] using orListAux_eval us u m w hw (hws u (List.mem_cons_self ..))
      (fun v hv => hws v (List.mem_cons_of_mem u hv))

private def selWires (wireF : ℕ) (subs : List (List ℕ)) (N d G : ℕ) (pred : ℕ → Bool) : List ℕ :=
  (List.range G).map (fun r =>
    (subs.getD r []).getD
      (maskIdx (List.ofFn (fun s : Fin d => decide (r * d + s.val < N) && pred (r * d + s.val))))
      wireF)

private lemma selWires_len (wireF : ℕ) (subs : List (List ℕ)) (N d G : ℕ) (pred : ℕ → Bool) :
    (selWires wireF subs N d G pred).length = G := by
  simp [selWires]

private lemma selWires_lt (wireF : ℕ) (subs : List (List ℕ)) (N d G m : ℕ) (pred : ℕ → Bool)
    (hsubs : ∀ r < G, ∀ x < 2 ^ d, (subs.getD r []).getD x wireF < m) :
    ∀ u ∈ selWires wireF subs N d G pred, u < m := by
  intro u hu
  simp only [selWires, List.mem_map, List.mem_range] at hu
  obtain ⟨r, hr, rfl⟩ := hu
  refine hsubs r hr _ ?_
  have hmi := maskIdx_lt (List.ofFn (fun s : Fin d => decide (r * d + s.val < N) && pred (r * d + s.val)))
  simpa using hmi

private def buildBlock (wireF : ℕ) (subs : List (List ℕ)) (indH_h : ℕ)
    (N d G : ℕ) (pred : ℕ → Bool) (acc m : ℕ) : (List Gate × ℕ) :=
  let sel := selWires wireF subs N d G pred
  let resOr := orList wireF sel m
  let m1 := m + resOr.1.length
  let gAnd : Gate := ⟨GateOp.and, [resOr.2, indH_h]⟩
  let gAcc : Gate := ⟨GateOp.or, [acc, m1]⟩
  (resOr.1 ++ [gAnd, gAcc], m1 + 1)

private lemma buildBlock_len (wireF : ℕ) (subs : List (List ℕ)) (indH_h N d G : ℕ)
    (pred : ℕ → Bool) (acc m : ℕ) (hG : 1 ≤ G) :
    (buildBlock wireF subs indH_h N d G pred acc m).1.length = G + 1 := by
  simp only [buildBlock, List.length_append, List.length_cons, List.length_nil,
    orList_len, selWires_len]
  omega

private lemma buildBlock_out_lt (wireF : ℕ) (subs : List (List ℕ)) (indH_h N d G : ℕ)
    (pred : ℕ → Bool) (acc m : ℕ) :
    (buildBlock wireF subs indH_h N d G pred acc m).2 <
      m + (buildBlock wireF subs indH_h N d G pred acc m).1.length := by
  simp only [buildBlock, List.length_append, List.length_cons, List.length_nil]
  omega

private lemma buildBlock_good (wireF : ℕ) (subs : List (List ℕ)) (indH_h N d G : ℕ)
    (pred : ℕ → Bool) (acc m : ℕ)
    (hF : wireF < m) (hH : indH_h < m) (hacc : acc < m)
    (hsubs : ∀ r < G, ∀ x < 2 ^ d, (subs.getD r []).getD x wireF < m) :
    GoodGates m (buildBlock wireF subs indH_h N d G pred acc m).1 := by
  simp only [buildBlock]
  have hsel := selWires_lt wireF subs N d G m pred hsubs
  have hgOr := orList_good wireF (selWires wireF subs N d G pred) m hsel
  have hout := orList_out_lt wireF (selWires wireF subs N d G pred) m hF hsel
  set resOr := orList wireF (selWires wireF subs N d G pred) m
  set m1 := m + resOr.1.length
  have hgAnd : GoodGate m1 ⟨GateOp.and, [resOr.2, indH_h]⟩ := by
    refine ⟨by simp, by simp, ?_⟩
    intro i hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact hout
    · omega
  have hgAcc : GoodGate (m1 + 1) ⟨GateOp.or, [acc, m1]⟩ := by
    refine ⟨by simp, by simp, ?_⟩
    intro i hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · omega
    · omega
  have hpair : GoodGates m1 [⟨GateOp.and, [resOr.2, indH_h]⟩, ⟨GateOp.or, [acc, m1]⟩] := by
    have hsplit : ([⟨GateOp.and, [resOr.2, indH_h]⟩, ⟨GateOp.or, [acc, m1]⟩] : List Gate) =
        [⟨GateOp.and, [resOr.2, indH_h]⟩] ++ [⟨GateOp.or, [acc, m1]⟩] := rfl
    rw [hsplit]
    exact goodGates_append (goodGates_single hgAnd) (by simpa using goodGates_single hgAcc)
  exact goodGates_append hgOr hpair

private lemma selWires_any_eval (wireF : ℕ) (subs : List (List ℕ)) (N d G idx0 : ℕ)
    (pred : ℕ → Bool) (w : List Bool)
    (hd : 0 < d) (hidx : idx0 < N) (hN : N ≤ G * d)
    (hsub_eval : ∀ r < G, ∀ bs : List Bool, bs.length = d →
      w.getD ((subs.getD r []).getD (maskIdx bs) wireF) false =
        (List.ofFn (fun s : Fin d =>
          bs.getD s.val false && (decide (r * d + s.val < N) && decide (idx0 = r * d + s.val)))).any id) :
    (selWires wireF subs N d G pred).any (fun u => w.getD u false) = pred idx0 := by
  have hiff : (selWires wireF subs N d G pred).any (fun u => w.getD u false) = true ↔
      pred idx0 = true := by
    simp only [selWires, List.any_map, List.any_eq_true, List.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨r, hr, hval⟩
      let bs : List Bool := List.ofFn (fun s : Fin d => decide (r * d + s.val < N) && pred (r * d + s.val))
      rw [hsub_eval r hr bs (by simp [bs])] at hval
      simp only [List.any_eq_true, List.mem_ofFn, id_eq] at hval
      obtain ⟨b, ⟨s, rfl⟩, hb⟩ := hval
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      have hbs := hb.1
      rw [getD_ofFn _ s.val false s.isLt] at hbs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbs
      rw [hb.2.2]
      exact hbs.2
    · intro hpred
      let r0 : ℕ := idx0 / d
      let s0 : ℕ := idx0 % d
      have hs0 : s0 < d := Nat.mod_lt idx0 hd
      have hr0 : r0 < G := by
        have hlt : idx0 < G * d := lt_of_lt_of_le hidx hN
        exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)
      have hdecomp : r0 * d + s0 = idx0 := by
        have := Nat.div_add_mod idx0 d
        rw [mul_comm] at this
        exact this
      refine ⟨r0, hr0, ?_⟩
      let bs : List Bool := List.ofFn (fun s : Fin d => decide (r0 * d + s.val < N) && pred (r0 * d + s.val))
      rw [hsub_eval r0 hr0 bs (by simp [bs])]
      simp only [List.any_eq_true, List.mem_ofFn, id_eq]
      refine ⟨_, ⟨⟨s0, hs0⟩, rfl⟩, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [getD_ofFn _ s0 false hs0]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, by rw [hdecomp]; exact hpred⟩, by omega, hdecomp.symm⟩
  exact Bool.eq_iff_iff.mpr hiff

private lemma buildBlock_eval (wireF : ℕ) (subs : List (List ℕ)) (indH_h N d G idx0 : ℕ)
    (pred : ℕ → Bool) (acc m : ℕ) (w : List Bool)
    (hw : w.length = m) (hF : wireF < m) (hH : indH_h < m) (hacc : acc < m)
    (hd : 0 < d) (hidx : idx0 < N) (hN : N ≤ G * d)
    (hFval : w.getD wireF false = false)
    (hsubs_lt : ∀ r < G, ∀ x < 2 ^ d, (subs.getD r []).getD x wireF < m)
    (hsub_eval : ∀ r < G, ∀ bs : List Bool, bs.length = d →
      w.getD ((subs.getD r []).getD (maskIdx bs) wireF) false =
        (List.ofFn (fun s : Fin d =>
          bs.getD s.val false && (decide (r * d + s.val < N) && decide (idx0 = r * d + s.val)))).any id) :
    (wiresFrom (buildBlock wireF subs indH_h N d G pred acc m).1 w).getD
      (buildBlock wireF subs indH_h N d G pred acc m).2 false =
      (w.getD acc false || (pred idx0 && w.getD indH_h false)) := by
  set sel := selWires wireF subs N d G pred
  set resOr := orList wireF sel m
  set m1 := m + resOr.1.length
  set gAnd : Gate := ⟨GateOp.and, [resOr.2, indH_h]⟩
  set gAcc : Gate := ⟨GateOp.or, [acc, m1]⟩
  have hsel_lt : ∀ u ∈ sel, u < m := selWires_lt wireF subs N d G m pred hsubs_lt
  have hgs_eq : (buildBlock wireF subs indH_h N d G pred acc m).1 =
      resOr.1 ++ ([gAnd] ++ [gAcc]) := rfl
  have hout_eq : (buildBlock wireF subs indH_h N d G pred acc m).2 = m1 + 1 := rfl
  rw [hgs_eq, hout_eq, wiresFrom_append, wiresFrom_append]
  set w1 := wiresFrom resOr.1 w
  have hw1_len : w1.length = m1 := by rw [length_wiresFrom, hw]
  set w2 := wiresFrom [gAnd] w1
  have hw2_len : w2.length = m1 + 1 := by rw [length_wiresFrom, hw1_len]; simp
  rw [← hw2_len, getD_wiresFrom_single]
  simp only [gAcc, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
    id_eq, Bool.or_false]
  have hacc_val : w2.getD acc false = w.getD acc false := by
    rw [getD_wiresFrom_lt [gAnd] w1 acc (by omega), getD_wiresFrom_lt resOr.1 w acc (by omega)]
  have hm1_val : w2.getD m1 false = (pred idx0 && w.getD indH_h false) := by
    rw [← hw1_len, getD_wiresFrom_single]
    simp only [gAnd, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
      id_eq, Bool.and_true]
    have hor_val : w1.getD resOr.2 false = pred idx0 := by
      rw [orList_eval wireF sel m w hw hsel_lt hFval]
      exact selWires_any_eval wireF subs N d G idx0 pred w hd hidx hN hsub_eval
    have hH_val : w1.getD indH_h false = w.getD indH_h false :=
      getD_wiresFrom_lt resOr.1 w indH_h (by omega)
    rw [hor_val, hH_val]
  rw [hacc_val, hm1_val]

private def buildTable (wireF : ℕ) (subs : List (List ℕ)) (indH : List ℕ)
    (N d G : ℕ) (tbl : ℕ → ℕ → Bool) : ℕ → ℕ → (List Gate × ℕ)
  | 0, _ => ([], wireF)
  | H + 1, m =>
      let res1 := buildTable wireF subs indH N d G tbl H m
      let m1 := m + res1.1.length
      let res2 := buildBlock wireF subs (indH.getD H wireF) N d G (tbl H) res1.2 m1
      (res1.1 ++ res2.1, res2.2)

private lemma buildTable_len (wireF : ℕ) (subs : List (List ℕ)) (indH : List ℕ)
    (N d G : ℕ) (tbl : ℕ → ℕ → Bool) (hG : 1 ≤ G) :
    ∀ H m, (buildTable wireF subs indH N d G tbl H m).1.length = H * (G + 1)
  | 0, _ => by simp [buildTable]
  | H + 1, m => by
    simp only [buildTable, List.length_append]
    rw [buildTable_len wireF subs indH N d G tbl hG H m,
      buildBlock_len wireF subs _ N d G _ _ _ hG]
    ring

private lemma buildTable_out_lt (wireF : ℕ) (subs : List (List ℕ)) (indH : List ℕ)
    (N d G : ℕ) (tbl : ℕ → ℕ → Bool) :
    ∀ H m, wireF < m →
      (buildTable wireF subs indH N d G tbl H m).2 <
        m + (buildTable wireF subs indH N d G tbl H m).1.length
  | 0, m, hF => by simpa [buildTable] using hF
  | H + 1, m, _ => by
    simp only [buildTable, List.length_append]
    have h2 := buildBlock_out_lt wireF subs (indH.getD H wireF) N d G (tbl H)
      (buildTable wireF subs indH N d G tbl H m).2
      (m + (buildTable wireF subs indH N d G tbl H m).1.length)
    omega

private lemma buildTable_good (wireF : ℕ) (subs : List (List ℕ)) (indH : List ℕ)
    (N d G : ℕ) (tbl : ℕ → ℕ → Bool) :
    ∀ H m, wireF < m →
      (∀ h < H, indH.getD h wireF < m) →
      (∀ r < G, ∀ x < 2 ^ d, (subs.getD r []).getD x wireF < m) →
      GoodGates m (buildTable wireF subs indH N d G tbl H m).1
  | 0, m, _, _, _ => goodGates_nil m
  | H + 1, m, hF, hindH, hsubs => by
    simp only [buildTable]
    have hg1 := buildTable_good wireF subs indH N d G tbl H m hF
      (fun h hh => hindH h (by omega)) hsubs
    set res1 := buildTable wireF subs indH N d G tbl H m
    set m1 := m + res1.1.length
    have hacc := buildTable_out_lt wireF subs indH N d G tbl H m hF
    have hg2 := buildBlock_good wireF subs (indH.getD H wireF) N d G (tbl H) res1.2 m1
      (by omega) (lt_of_lt_of_le (hindH H (Nat.lt_succ_self H)) (Nat.le_add_right ..)) hacc
      (fun r hr x hx => lt_of_lt_of_le (hsubs r hr x hx) (Nat.le_add_right ..))
    exact goodGates_append hg1 hg2

private lemma buildTable_eval (wireF : ℕ) (subs : List (List ℕ)) (indH : List ℕ)
    (N d G h0 idx0 : ℕ) (tbl : ℕ → ℕ → Bool) :
    ∀ H m (w : List Bool),
      w.length = m → wireF < m →
      (∀ h < H, indH.getD h wireF < m) →
      (∀ r < G, ∀ x < 2 ^ d, (subs.getD r []).getD x wireF < m) →
      0 < d → idx0 < N → N ≤ G * d →
      w.getD wireF false = false →
      (∀ h < H, w.getD (indH.getD h wireF) false = decide (h0 = h)) →
      (∀ r < G, ∀ bs : List Bool, bs.length = d →
        w.getD ((subs.getD r []).getD (maskIdx bs) wireF) false =
          (List.ofFn (fun s : Fin d =>
            bs.getD s.val false && (decide (r * d + s.val < N) && decide (idx0 = r * d + s.val)))).any id) →
      (wiresFrom (buildTable wireF subs indH N d G tbl H m).1 w).getD
        (buildTable wireF subs indH N d G tbl H m).2 false =
        (decide (h0 < H) && tbl h0 idx0)
  | 0, _, w, _, _, _, _, _, _, _, hFval, _, _ => by
    simp only [buildTable, wiresFrom, List.foldl_nil, Nat.not_lt_zero, decide_false, Bool.false_and]
    exact hFval
  | H + 1, m, w, hw, hF, hindH, hsubs, hd, hidx, hN, hFval, hHval, hsub_eval => by
    set res1 := buildTable wireF subs indH N d G tbl H m
    set m1 := m + res1.1.length
    set res2 := buildBlock wireF subs (indH.getD H wireF) N d G (tbl H) res1.2 m1
    set w1 := wiresFrom res1.1 w
    have hw1_len : w1.length = m1 := by rw [length_wiresFrom, hw]
    have hgs_eq : (buildTable wireF subs indH N d G tbl (H + 1) m).1 = res1.1 ++ res2.1 := rfl
    have hout_eq : (buildTable wireF subs indH N d G tbl (H + 1) m).2 = res2.2 := rfl
    rw [hgs_eq, hout_eq, wiresFrom_append]
    have hacc_lt : res1.2 < m1 := buildTable_out_lt wireF subs indH N d G tbl H m hF
    have hH_lt : indH.getD H wireF < m := hindH H (Nat.lt_succ_self H)
    have hF1 : w1.getD wireF false = false := by
      rw [getD_wiresFrom_lt res1.1 w wireF (by omega)]; exact hFval
    have hsub1 : ∀ r < G, ∀ bs : List Bool, bs.length = d →
        w1.getD ((subs.getD r []).getD (maskIdx bs) wireF) false =
          (List.ofFn (fun s : Fin d =>
            bs.getD s.val false && (decide (r * d + s.val < N) && decide (idx0 = r * d + s.val)))).any id := by
      intro r hr bs hbs
      have hmi : maskIdx bs < 2 ^ d := by rw [← hbs]; exact maskIdx_lt bs
      have hlt := hsubs r hr (maskIdx bs) hmi
      rw [getD_wiresFrom_lt res1.1 w _ (by omega)]
      exact hsub_eval r hr bs hbs
    rw [buildBlock_eval wireF subs (indH.getD H wireF) N d G idx0 (tbl H) res1.2 m1 w1
      hw1_len (by omega) (by omega) hacc_lt hd hidx hN hF1
      (fun r hr x hx => lt_of_lt_of_le (hsubs r hr x hx) (Nat.le_add_right ..)) hsub1]
    have hih := buildTable_eval wireF subs indH N d G h0 idx0 tbl H m w hw hF
      (fun h hh => hindH h (by omega)) hsubs hd hidx hN hFval
      (fun h hh => hHval h (by omega)) hsub_eval
    have hHH : w1.getD (indH.getD H wireF) false = decide (h0 = H) := by
      rw [getD_wiresFrom_lt res1.1 w _ (by omega)]
      exact hHval H (Nat.lt_succ_self H)
    rw [hih, hHH]
    by_cases hlt : h0 < H
    · have hne : h0 ≠ H := by omega
      have hlt1 : h0 < H + 1 := by omega
      simp [hlt, hne, hlt1]
    · by_cases heq : h0 = H
      · subst heq
        simp
      · have hnlt1 : ¬ (h0 < H + 1) := by omega
        simp [hlt, heq, hnlt1]

private def buildTags (wireF : ℕ) (subsV : List (List ℕ)) (indH : List ℕ)
    (V d j H : ℕ) (tagsNat : ℕ → ℕ → Bool) : ℕ → ℕ → (List Gate × List ℕ)
  | 0, _ => ([], [])
  | r + 1, m =>
      let res1 := buildTags wireF subsV indH V d j H tagsNat r m
      let m1 := m + res1.1.length
      let res2 := buildTable wireF subsV indH V d j (fun h y => tagsNat r (h * V + y)) H m1
      (res1.1 ++ res2.1, res1.2 ++ [res2.2])

private lemma buildTags_wires_len (wireF : ℕ) (subsV : List (List ℕ)) (indH : List ℕ)
    (V d j H : ℕ) (tagsNat : ℕ → ℕ → Bool) :
    ∀ r m, (buildTags wireF subsV indH V d j H tagsNat r m).2.length = r
  | 0, _ => rfl
  | r + 1, m => by simp [buildTags, buildTags_wires_len wireF subsV indH V d j H tagsNat r m]

private lemma buildTags_gates_len (wireF : ℕ) (subsV : List (List ℕ)) (indH : List ℕ)
    (V d j H : ℕ) (tagsNat : ℕ → ℕ → Bool) (hj : 1 ≤ j) :
    ∀ r m, (buildTags wireF subsV indH V d j H tagsNat r m).1.length = r * (H * (j + 1))
  | 0, _ => by simp [buildTags]
  | r + 1, m => by
    simp only [buildTags, List.length_append]
    rw [buildTags_gates_len wireF subsV indH V d j H tagsNat hj r m,
      buildTable_len wireF subsV indH V d j _ hj H _]
    ring

private lemma buildTags_wires_lt (wireF : ℕ) (subsV : List (List ℕ)) (indH : List ℕ)
    (V d j H : ℕ) (tagsNat : ℕ → ℕ → Bool) :
    ∀ r m, wireF < m →
      ∀ i < r,
        (buildTags wireF subsV indH V d j H tagsNat r m).2.getD i wireF <
          m + (buildTags wireF subsV indH V d j H tagsNat r m).1.length
  | 0, _, _, i, hi => by omega
  | r + 1, m, hF, i, hi => by
    simp only [buildTags, List.length_append]
    set res1 := buildTags wireF subsV indH V d j H tagsNat r m
    set m1 := m + res1.1.length
    set res2 := buildTable wireF subsV indH V d j (fun h y => tagsNat r (h * V + y)) H m1
    by_cases hir : i < r
    · rw [getD_append_left res1.2 [res2.2] i wireF (by rw [buildTags_wires_len]; exact hir)]
      have hih : res1.2.getD i wireF < m + res1.1.length :=
        buildTags_wires_lt wireF subsV indH V d j H tagsNat r m hF i hir
      omega
    · have hieq : i = r := by omega
      rw [hieq]
      rw [getD_append_right res1.2 [res2.2] r wireF (by rw [buildTags_wires_len])]
      have hsub : r - res1.2.length = 0 := by rw [buildTags_wires_len]; omega
      rw [hsub]
      simp only [List.getD_cons_zero]
      have hlt2 : res2.2 < m1 + res2.1.length :=
        buildTable_out_lt wireF subsV indH V d j (fun h y => tagsNat r (h * V + y)) H m1 (by omega)
      omega

private lemma buildTags_good (wireF : ℕ) (subsV : List (List ℕ)) (indH : List ℕ)
    (V d j H : ℕ) (tagsNat : ℕ → ℕ → Bool) :
    ∀ r m, wireF < m →
      (∀ h < H, indH.getD h wireF < m) →
      (∀ g0 < j, ∀ x < 2 ^ d, (subsV.getD g0 []).getD x wireF < m) →
      GoodGates m (buildTags wireF subsV indH V d j H tagsNat r m).1
  | 0, m, _, _, _ => goodGates_nil m
  | r + 1, m, hF, hindH, hsubs => by
    simp only [buildTags]
    have hg1 := buildTags_good wireF subsV indH V d j H tagsNat r m hF hindH hsubs
    set m1 := m + (buildTags wireF subsV indH V d j H tagsNat r m).1.length
    have hg2 := buildTable_good wireF subsV indH V d j (fun h y => tagsNat r (h * V + y)) H m1
      (by omega)
      (fun h hh => lt_of_lt_of_le (hindH h hh) (Nat.le_add_right ..))
      (fun g0 hg0 x hx => lt_of_lt_of_le (hsubs g0 hg0 x hx) (Nat.le_add_right ..))
    exact goodGates_append hg1 hg2

private lemma buildTags_eval (wireF : ℕ) (subsV : List (List ℕ)) (indH : List ℕ)
    (V d j H h0 y0 : ℕ) (tagsNat : ℕ → ℕ → Bool) :
    ∀ r m (w : List Bool),
      w.length = m → wireF < m →
      (∀ h < H, indH.getD h wireF < m) →
      (∀ g0 < j, ∀ x < 2 ^ d, (subsV.getD g0 []).getD x wireF < m) →
      0 < d → y0 < V → V ≤ j * d → h0 < H →
      w.getD wireF false = false →
      (∀ h < H, w.getD (indH.getD h wireF) false = decide (h0 = h)) →
      (∀ g0 < j, ∀ bs : List Bool, bs.length = d →
        w.getD ((subsV.getD g0 []).getD (maskIdx bs) wireF) false =
          (List.ofFn (fun s : Fin d =>
            bs.getD s.val false && (decide (g0 * d + s.val < V) && decide (y0 = g0 * d + s.val)))).any id) →
      ∀ i < r,
        (wiresFrom (buildTags wireF subsV indH V d j H tagsNat r m).1 w).getD
          ((buildTags wireF subsV indH V d j H tagsNat r m).2.getD i wireF) false =
          tagsNat i (h0 * V + y0)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, i, hi => by omega
  | r + 1, m, w, hw, hF, hindH, hsubs, hd, hy0, hV, hh0, hFval, hHval, hsub_eval, i, hi => by
    set res1 := buildTags wireF subsV indH V d j H tagsNat r m
    set m1 := m + res1.1.length
    set res2 := buildTable wireF subsV indH V d j (fun h y => tagsNat r (h * V + y)) H m1
    set w1 := wiresFrom res1.1 w
    have hw1_len : w1.length = m1 := by rw [length_wiresFrom, hw]
    have hgs_eq : (buildTags wireF subsV indH V d j H tagsNat (r + 1) m).1 = res1.1 ++ res2.1 := rfl
    have hws_eq : (buildTags wireF subsV indH V d j H tagsNat (r + 1) m).2 = res1.2 ++ [res2.2] := rfl
    rw [hgs_eq, hws_eq, wiresFrom_append]
    by_cases hir : i < r
    · rw [getD_append_left res1.2 [res2.2] i wireF (by rw [buildTags_wires_len]; exact hir)]
      have hi_lt : res1.2.getD i wireF < w1.length := by
        rw [hw1_len]
        exact buildTags_wires_lt wireF subsV indH V d j H tagsNat r m hF i hir
      rw [getD_wiresFrom_lt res2.1 w1 _ hi_lt]
      exact buildTags_eval wireF subsV indH V d j H h0 y0 tagsNat r m w hw hF hindH hsubs
        hd hy0 hV hh0 hFval hHval hsub_eval i hir
    · have hieq : i = r := by omega
      rw [hieq]
      rw [getD_append_right res1.2 [res2.2] r wireF (by rw [buildTags_wires_len])]
      have hsub : r - res1.2.length = 0 := by rw [buildTags_wires_len]; omega
      rw [hsub]
      simp only [List.getD_cons_zero]
      have hF1 : w1.getD wireF false = false := by
        rw [getD_wiresFrom_lt res1.1 w wireF (by omega)]; exact hFval
      have hH1 : ∀ h < H, w1.getD (indH.getD h wireF) false = decide (h0 = h) := by
        intro h hh
        rw [getD_wiresFrom_lt res1.1 w _ (by rw [hw]; exact hindH h hh)]
        exact hHval h hh
      have hsub1 : ∀ g0 < j, ∀ bs : List Bool, bs.length = d →
          w1.getD ((subsV.getD g0 []).getD (maskIdx bs) wireF) false =
            (List.ofFn (fun s : Fin d =>
              bs.getD s.val false && (decide (g0 * d + s.val < V) && decide (y0 = g0 * d + s.val)))).any id := by
        intro g0 hg0 bs hbs
        have hmi : maskIdx bs < 2 ^ d := by rw [← hbs]; exact maskIdx_lt bs
        rw [getD_wiresFrom_lt res1.1 w _ (by rw [hw]; exact hsubs g0 hg0 (maskIdx bs) hmi)]
        exact hsub_eval g0 hg0 bs hbs
      rw [buildTable_eval wireF subsV indH V d j h0 y0 (fun h y => tagsNat r (h * V + y)) H m1 w1
        hw1_len (by omega)
        (fun h hh => lt_of_lt_of_le (hindH h hh) (Nat.le_add_right ..))
        (fun g0 hg0 x hx => lt_of_lt_of_le (hsubs g0 hg0 x hx) (Nat.le_add_right ..))
        hd hy0 hV hF1 hH1 hsub1]
      simp [hh0]

private lemma zip_groupWires_any (wireF : ℕ) (bank : List ℕ) (N d r idx0 : ℕ)
    (bs : List Bool) (w : List Bool) (hbs : bs.length = d)
    (hFval : w.getD wireF false = false)
    (hbank_val : ∀ x < N, w.getD (bank.getD x wireF) false = decide (idx0 = x)) :
    ((groupWires wireF bank N d r).zip bs).any (fun p => p.2 && w.getD p.1 false) =
      (List.ofFn (fun s : Fin d =>
        bs.getD s.val false && (decide (r * d + s.val < N) && decide (idx0 = r * d + s.val)))).any id := by
  have hlen1 : (groupWires wireF bank N d r).length = d := groupWires_len wireF bank N d r
  have hzip_len : ((groupWires wireF bank N d r).zip bs).length = d := by
    rw [List.length_zip, hlen1, hbs, min_self]
  have hiff : ((groupWires wireF bank N d r).zip bs).any (fun p => p.2 && w.getD p.1 false) = true ↔
      (List.ofFn (fun s : Fin d =>
        bs.getD s.val false && (decide (r * d + s.val < N) && decide (idx0 = r * d + s.val)))).any id = true := by
    rw [List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨p, hp, hval⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
      have hidx_d : idx < d := by omega
      have hget_zip : ((groupWires wireF bank N d r).zip bs)[idx] =
          ((groupWires wireF bank N d r).getD idx wireF, bs.getD idx false) := by
        simp [List.getElem_zip, List.getD, List.getElem?_eq_getElem (show idx < (groupWires wireF bank N d r).length by omega),
          List.getElem?_eq_getElem (show idx < bs.length by omega)]
      rw [hget_zip] at hval
      have hgw : (groupWires wireF bank N d r).getD idx wireF =
          if r * d + idx < N then bank.getD (r * d + idx) wireF else wireF := by
        unfold groupWires
        rw [getD_ofFn _ idx wireF hidx_d]
      rw [hgw] at hval
      simp only [Bool.and_eq_true] at hval
      by_cases hlt : r * d + idx < N
      · rw [if_pos hlt, hbank_val _ hlt, decide_eq_true_eq] at hval
        refine ⟨bs.getD idx false && (decide (r * d + idx < N) && decide (idx0 = r * d + idx)), ?_, ?_⟩
        · rw [List.mem_ofFn]; exact ⟨⟨idx, hidx_d⟩, rfl⟩
        · simp only [id_eq, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hval.1, hlt, hval.2⟩
      · rw [if_neg hlt, hFval] at hval
        exact absurd hval.2 (by decide)
    · rintro ⟨b, hb, hbt⟩
      rw [List.mem_ofFn] at hb
      obtain ⟨s, rfl⟩ := hb
      simp only [id_eq, Bool.and_eq_true, decide_eq_true_eq] at hbt
      refine ⟨((groupWires wireF bank N d r).getD s.val wireF, bs.getD s.val false), ?_, ?_⟩
      · rw [List.mem_iff_getElem]
        refine ⟨s.val, by rw [hzip_len]; exact s.isLt, ?_⟩
        simp [List.getElem_zip, List.getD, List.getElem?_eq_getElem (show s.val < (groupWires wireF bank N d r).length by omega),
          List.getElem?_eq_getElem (show s.val < bs.length by omega)]
      · have hgw : (groupWires wireF bank N d r).getD s.val wireF =
            if r * d + s.val < N then bank.getD (r * d + s.val) wireF else wireF := by
          unfold groupWires
          rw [getD_ofFn _ s.val wireF s.isLt]
        rw [hgw, if_pos hbt.2.1, hbank_val _ hbt.2.1]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hbt.1, hbt.2.2⟩
  exact Bool.eq_iff_iff.mpr hiff

private lemma ceil_div_mul_ge (N d : ℕ) (hd : 0 < d) : N ≤ ((N + d - 1) / d) * d := by
  have hlt := Nat.lt_div_mul_add (a := N + d - 1) hd
  have h1 : N + d - 1 < ((N + d - 1) / d) * d + d := by
    simpa [mul_comm] using hlt
  omega

private lemma ceil_div_pos (N d : ℕ) (hN : 1 ≤ N) (hd : 0 < d) : 1 ≤ (N + d - 1) / d := by
  have hle : d ≤ N + d - 1 := by omega
  exact Nat.div_pos hle hd

private lemma ceil_div_le_of_mul (k W M : ℕ) (hW : 1 ≤ W) (hk : k ≤ M * W) :
    (k + W - 1) / W ≤ M := by
  have hlt : k + W - 1 < (M + 1) * W := by
    have hmul : (M + 1) * W = M * W + W := by ring
    omega
  have hdiv := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)
  omega

private lemma block_budget : ∀ (t u a d k q : Nat), a ≤ u → u ≤ t → 0 < d → k ≤ 2^t →
  let W := 2^u
  let V := 2^(u-a)
  let A := 2^a
  let H := (k+W-1)/W
  let g := (W+d-1)/d
  let j := (V+d-1)/d
  let price := t + 2*(W+V+2^(t-u)) + (g+j)*2^d + H*(g+q*j+q+1)
  ∀ (f : Fin k → Bool) (tags : Fin q → Nat → Bool),
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C ∧ C.size ≤ price ∧
      ∃ (payload : Fin (t+2+C.size)) (out : Fin q → Fin (t+2+C.size)),
        ∀ z : Fin k,
          let raw := List.ofFn (fun i : Fin t => z.val.testBit i.val) ++ [false,true]
          (C.wires raw).getD payload.val false = f z ∧
          ∀ i, (C.wires raw).getD (out i).val false = tags i (z.val/A) := by
  intro t u a d k q hau hut hd hkt
  dsimp only
  set W := 2 ^ u
  set V := 2 ^ (u - a)
  set A := 2 ^ a
  set H := (k + W - 1) / W
  set g := (W + d - 1) / d
  set j := (V + d - 1) / d
  set price := t + 2 * (W + V + 2 ^ (t - u)) + (g + j) * 2 ^ d + H * (g + q * j + q + 1)
  intro f tags
  let wireF : ℕ := t
  let wireT : ℕ := t + 1
  have hW_pos : 1 ≤ W := Nat.one_le_two_pow
  have hV_pos : 1 ≤ V := Nat.one_le_two_pow
  have hg_pos : 1 ≤ g := ceil_div_pos W d hW_pos hd
  have hj_pos : 1 ≤ j := ceil_div_pos V d hV_pos hd
  have hW_le : W ≤ g * d := ceil_div_mul_ge W d hd
  have hV_le : V ≤ j * d := ceil_div_mul_ge V d hd
  have hk_le_HW : k ≤ H * W := ceil_div_mul_ge k W hW_pos
  have hH_le : H ≤ 2 ^ (t - u) := by
    apply ceil_div_le_of_mul k W (2 ^ (t - u)) hW_pos
    have hpow : 2 ^ (t - u) * W = 2 ^ t := by
      simp only [W, ← pow_add]
      congr 1; omega
    omega
  let fNat : ℕ → Bool := fun m => if hm : m < k then f ⟨m, hm⟩ else false
  let tagsNat : ℕ → ℕ → Bool := fun i m => if hi : i < q then tags ⟨i, hi⟩ m else false
  let gsNeg := negGates t
  let m1 := t + 2 + gsNeg.length
  have hm1_eq : m1 = 2 * t + 2 := by simp [m1, gsNeg, negGates_length]; omega
  let resW := decoder wireT t 0 u m1
  let m2 := m1 + resW.1.length
  let resV := decoder wireT t a (u - a) m2
  let m3 := m2 + resV.1.length
  let resH := decoder wireT t u (t - u) m3
  let m4 := m3 + resH.1.length
  let resSubW := subOrBank wireF resW.2 W d g m4
  let m5 := m4 + resSubW.1.length
  let resSubV := subOrBank wireF resV.2 V d j m5
  let m6 := m5 + resSubV.1.length
  let resPay := buildTable wireF resSubW.2 resH.2 W d g (fun h x => fNat (h * W + x)) H m6
  let m7 := m6 + resPay.1.length
  let resTags := buildTags wireF resSubV.2 resH.2 V d j H tagsNat q m7
  let m8 := m7 + resTags.1.length
  let gsAll : List Gate :=
    gsNeg ++ resW.1 ++ resV.1 ++ resH.1 ++ resSubW.1 ++ resSubV.1 ++ resPay.1 ++ resTags.1
  let C : Circuit := ⟨gsAll, 0⟩
  have hCsize : C.size =
      gsNeg.length + resW.1.length + resV.1.length + resH.1.length +
      resSubW.1.length + resSubV.1.length + resPay.1.length + resTags.1.length := by
    simp [Circuit.size, C, gsAll, List.length_append, Nat.add_assoc]
  have hm8_eq : t + 2 + C.size = m8 := by
    simp only [hCsize, m8, m7, m6, m5, m4, m3, m2, m1]; omega
  have hW_lt : ∀ x < W, resW.2.getD x wireF < m2 := by
    intro x hx
    have hlen : resW.2.length = W := decoder_wires_len wireT t 0 u m1
    have hmem : resW.2.getD x wireF ∈ resW.2 := by
      simp [List.getD, List.getElem?_eq_getElem (show x < resW.2.length by omega)]
    exact decoder_wires_lt wireT t 0 u m1 (by omega) _ hmem
  have hV_lt : ∀ y < V, resV.2.getD y wireF < m3 := by
    intro y hy
    have hlen : resV.2.length = V := decoder_wires_len wireT t a (u - a) m2
    have hmem : resV.2.getD y wireF ∈ resV.2 := by
      simp [List.getD, List.getElem?_eq_getElem (show y < resV.2.length by omega)]
    exact decoder_wires_lt wireT t a (u - a) m2 (by omega) _ hmem
  have hH_lt : ∀ h < H, resH.2.getD h wireF < m4 := by
    intro h hh
    have hlen : resH.2.length = 2 ^ (t - u) := decoder_wires_len wireT t u (t - u) m3
    have hmem : resH.2.getD h wireF ∈ resH.2 := by
      simp [List.getD, List.getElem?_eq_getElem (show h < resH.2.length by omega)]
    exact decoder_wires_lt wireT t u (t - u) m3 (by omega) _ hmem
  have hSubW_lt : ∀ r < g, ∀ x < 2 ^ d, (resSubW.2.getD r []).getD x wireF < m5 :=
    subOrBank_wires_lt wireF resW.2 W d g m4 (by omega)
  have hSubV_lt : ∀ r < j, ∀ x < 2 ^ d, (resSubV.2.getD r []).getD x wireF < m6 :=
    subOrBank_wires_lt wireF resV.2 V d j m5 (by omega)
  have hPay_lt : resPay.2 < m7 :=
    buildTable_out_lt wireF resSubW.2 resH.2 W d g (fun h x => fNat (h * W + x)) H m6 (by omega)
  have hTags_lt : ∀ i < q, resTags.2.getD i wireF < m8 :=
    buildTags_wires_lt wireF resSubV.2 resH.2 V d j H tagsNat q m7 (by omega)
  have hGoodAll : GoodGates (t + 2) gsAll := by
    have hg0 : GoodGates (t + 2) gsNeg := negGates_good t
    have hg1 : GoodGates m1 resW.1 := decoder_good wireT t 0 u m1 (by omega) (by omega) (by omega)
    have hg2 : GoodGates m2 resV.1 := decoder_good wireT t a (u - a) m2 (by omega) (by omega) (by omega)
    have hg3 : GoodGates m3 resH.1 := decoder_good wireT t u (t - u) m3 (by omega) (by omega) (by omega)
    have hg4 : GoodGates m4 resSubW.1 :=
      subOrBank_good wireF resW.2 W d g m4 (by omega) (fun x hx => lt_of_lt_of_le (hW_lt x hx) (by omega))
    have hg5 : GoodGates m5 resSubV.1 :=
      subOrBank_good wireF resV.2 V d j m5 (by omega) (fun y hy => lt_of_lt_of_le (hV_lt y hy) (by omega))
    have hg6 : GoodGates m6 resPay.1 :=
      buildTable_good wireF resSubW.2 resH.2 W d g (fun h x => fNat (h * W + x)) H m6 (by omega)
        (fun h hh => lt_of_lt_of_le (hH_lt h hh) (by omega))
        (fun r hr x hx => lt_of_lt_of_le (hSubW_lt r hr x hx) (by omega))
    have hg7 : GoodGates m7 resTags.1 :=
      buildTags_good wireF resSubV.2 resH.2 V d j H tagsNat q m7 (by omega)
        (fun h hh => lt_of_lt_of_le (hH_lt h hh) (by omega))
        (fun r hr x hx => lt_of_lt_of_le (hSubV_lt r hr x hx) (by omega))
    have h01 := goodGates_append hg0 hg1
    have h02 := goodGates_append h01 (by simpa [m2, m1, List.length_append, Nat.add_assoc] using hg2)
    have h03 := goodGates_append h02 (by simpa [m3, m2, m1, List.length_append, Nat.add_assoc] using hg3)
    have h04 := goodGates_append h03 (by simpa [m4, m3, m2, m1, List.length_append, Nat.add_assoc] using hg4)
    have h05 := goodGates_append h04 (by simpa [m5, m4, m3, m2, m1, List.length_append, Nat.add_assoc] using hg5)
    have h06 := goodGates_append h05 (by simpa [m6, m5, m4, m3, m2, m1, List.length_append, Nat.add_assoc] using hg6)
    exact goodGates_append h06 (by simpa [m7, m6, m5, m4, m3, m2, m1, List.length_append, Nat.add_assoc] using hg7)
  have hSizeLe : C.size ≤ price := by
    have l0 : gsNeg.length = t := negGates_length t
    have l1 : resW.1.length ≤ 2 * W := decoder_gates_len wireT t 0 u m1
    have l2 : resV.1.length ≤ 2 * V := decoder_gates_len wireT t a (u - a) m2
    have l3 : resH.1.length ≤ 2 * 2 ^ (t - u) := decoder_gates_len wireT t u (t - u) m3
    have l4 : resSubW.1.length ≤ g * 2 ^ d := subOrBank_gates_len wireF resW.2 W d g m4
    have l5 : resSubV.1.length ≤ j * 2 ^ d := subOrBank_gates_len wireF resV.2 V d j m5
    have l6 : resPay.1.length = H * (g + 1) :=
      buildTable_len wireF resSubW.2 resH.2 W d g _ hg_pos H m6
    have l7 : resTags.1.length = q * (H * (j + 1)) :=
      buildTags_gates_len wireF resSubV.2 resH.2 V d j H tagsNat hj_pos q m7
    have hprice_eq : price =
        t + (2 * W + 2 * V + 2 * 2 ^ (t - u)) + (g * 2 ^ d + j * 2 ^ d) +
          (H * (g + 1) + q * (H * (j + 1))) := by
      dsimp only [price]; ring
    rw [hCsize, hprice_eq]
    omega
  refine ⟨C, fanInTwo_of_goodGates hGoodAll, readsBack_of_goodGates hGoodAll, hSizeLe,
    ⟨resPay.2, by omega⟩, fun i => ⟨resTags.2.getD i.val wireF, by have := hTags_lt i.val i.isLt; omega⟩, ?_⟩
  intro z
  dsimp only
  set raw := List.ofFn (fun i : Fin t => z.val.testBit i.val) ++ [false, true]
  have hraw_len : raw.length = t + 2 := by simp [raw]
  have hraw_F : raw.getD wireF false = false := by
    rw [getD_append_right _ _ wireF false (by simp [wireF])]
    simp [wireF]
  have hraw_T : raw.getD wireT false = true := by
    rw [getD_append_right _ _ wireT false (by simp [wireT])]
    simp [wireT]
  have hraw_bit : ∀ b < t, raw.getD b false = z.val.testBit b := by
    intro b hb
    rw [getD_append_left _ _ b false (by simp [hb]), getD_ofFn _ b false hb]
  set w1 := wiresFrom gsNeg raw
  set w2 := wiresFrom resW.1 w1
  set w3 := wiresFrom resV.1 w2
  set w4 := wiresFrom resH.1 w3
  set w5 := wiresFrom resSubW.1 w4
  set w6 := wiresFrom resSubV.1 w5
  set w7 := wiresFrom resPay.1 w6
  set w8 := wiresFrom resTags.1 w7
  have hw1_len : w1.length = m1 := by rw [length_wiresFrom, hraw_len]
  have hw2_len : w2.length = m2 := by rw [length_wiresFrom, hw1_len]
  have hw3_len : w3.length = m3 := by rw [length_wiresFrom, hw2_len]
  have hw4_len : w4.length = m4 := by rw [length_wiresFrom, hw3_len]
  have hw5_len : w5.length = m5 := by rw [length_wiresFrom, hw4_len]
  have hw6_len : w6.length = m6 := by rw [length_wiresFrom, hw5_len]
  have hw7_len : w7.length = m7 := by rw [length_wiresFrom, hw6_len]
  have hCwires : C.wires raw = w8 := by
    change wiresFrom gsAll raw = w8
    simp only [gsAll, wiresFrom_append, w1, w2, w3, w4, w5, w6, w7, w8]
  have hw1_F : w1.getD wireF false = false := by
    rw [getD_wiresFrom_lt gsNeg raw wireF (by omega)]; exact hraw_F
  have hw1_T : w1.getD wireT false = true := by
    rw [getD_wiresFrom_lt gsNeg raw wireT (by omega)]; exact hraw_T
  have hw1_bits : ∀ b < t, w1.getD b false = z.val.testBit b ∧ w1.getD (t + 2 + b) false = !(z.val.testBit b) := by
    intro b hb
    constructor
    · rw [getD_wiresFrom_lt gsNeg raw b (by omega)]; exact hraw_bit b hb
    · rw [negGates_eval t raw hraw_len b hb, hraw_bit b hb]
  have hw2_T : w2.getD wireT false = true := by
    rw [getD_wiresFrom_lt resW.1 w1 wireT (by omega)]; exact hw1_T
  have hw2_bits : ∀ b < t, w2.getD b false = z.val.testBit b ∧ w2.getD (t + 2 + b) false = !(z.val.testBit b) := by
    intro b hb
    exact ⟨by rw [getD_wiresFrom_lt resW.1 w1 b (by omega)]; exact (hw1_bits b hb).1,
      by rw [getD_wiresFrom_lt resW.1 w1 (t + 2 + b) (by omega)]; exact (hw1_bits b hb).2⟩
  have hw3_T : w3.getD wireT false = true := by
    rw [getD_wiresFrom_lt resV.1 w2 wireT (by omega)]; exact hw2_T
  have hw3_bits : ∀ b < t, w3.getD b false = z.val.testBit b ∧ w3.getD (t + 2 + b) false = !(z.val.testBit b) := by
    intro b hb
    exact ⟨by rw [getD_wiresFrom_lt resV.1 w2 b (by omega)]; exact (hw2_bits b hb).1,
      by rw [getD_wiresFrom_lt resV.1 w2 (t + 2 + b) (by omega)]; exact (hw2_bits b hb).2⟩
  have hw4_F : w4.getD wireF false = false := by
    rw [getD_wiresFrom_lt resH.1 w3 wireF (by omega), getD_wiresFrom_lt resV.1 w2 wireF (by omega),
      getD_wiresFrom_lt resW.1 w1 wireF (by omega)]
    exact hw1_F
  have hw5_F : w5.getD wireF false = false := by
    rw [getD_wiresFrom_lt resSubW.1 w4 wireF (by omega)]; exact hw4_F
  have hw6_F : w6.getD wireF false = false := by
    rw [getD_wiresFrom_lt resSubV.1 w5 wireF (by omega)]; exact hw5_F
  have hw7_F : w7.getD wireF false = false := by
    rw [getD_wiresFrom_lt resPay.1 w6 wireF (by omega)]; exact hw6_F
  have hw4_W : ∀ x < W, w4.getD (resW.2.getD x wireF) false = decide (z.val % W = x) := by
    intro x hx
    have hxw_lt : resW.2.getD x wireF < m2 := hW_lt x hx
    rw [getD_wiresFrom_lt resH.1 w3 _ (by omega), getD_wiresFrom_lt resV.1 w2 _ (by omega)]
    have hlen : resW.2.length = W := decoder_wires_len wireT t 0 u m1
    have hdef : resW.2.getD x wireF = resW.2.getD x 0 := by
      simp [List.getD, List.getElem?_eq_getElem (show x < resW.2.length by omega)]
    rw [hdef]
    simpa [W] using decoder_eval wireT t 0 z.val u m1 w1 hw1_len (by omega) (by omega) (by omega) hw1_T hw1_bits x hx
  have hw5_V : ∀ y < V, w5.getD (resV.2.getD y wireF) false = decide ((z.val / A) % V = y) := by
    intro y hy
    have hyv_lt : resV.2.getD y wireF < m3 := hV_lt y hy
    rw [getD_wiresFrom_lt resSubW.1 w4 _ (by omega), getD_wiresFrom_lt resH.1 w3 _ (by omega)]
    have hlen : resV.2.length = V := decoder_wires_len wireT t a (u - a) m2
    have hdef : resV.2.getD y wireF = resV.2.getD y 0 := by
      simp [List.getD, List.getElem?_eq_getElem (show y < resV.2.length by omega)]
    rw [hdef]
    simpa [A, V] using decoder_eval wireT t a z.val (u - a) m2 w2 hw2_len (by omega) (by omega) (by omega) hw2_T hw2_bits y hy
  have hz_div_lt_pow : z.val / W < 2 ^ (t - u) := by
    have hpow : W * 2 ^ (t - u) = 2 ^ t := by simp only [W, ← pow_add]; congr 1; omega
    have hlt : z.val < W * 2 ^ (t - u) := by have := z.isLt; omega
    exact Nat.div_lt_of_lt_mul hlt
  have hw4_H : ∀ h < H, w4.getD (resH.2.getD h wireF) false = decide (z.val / W = h) := by
    intro h hh
    have hlt2 : h < 2 ^ (t - u) := lt_of_lt_of_le hh hH_le
    have hlen : resH.2.length = 2 ^ (t - u) := decoder_wires_len wireT t u (t - u) m3
    have hdef : resH.2.getD h wireF = resH.2.getD h 0 := by
      simp [List.getD, List.getElem?_eq_getElem (show h < resH.2.length by omega)]
    rw [hdef]
    have hev := decoder_eval wireT t u z.val (t - u) m3 w3 hw3_len (by omega) (by omega) (by omega) hw3_T hw3_bits h hlt2
    rw [Nat.mod_eq_of_lt hz_div_lt_pow] at hev
    exact hev
  have hw6_H : ∀ h < H, w6.getD (resH.2.getD h wireF) false = decide (z.val / W = h) := by
    intro h hh
    have hlt := hH_lt h hh
    rw [getD_wiresFrom_lt resSubV.1 w5 _ (by omega), getD_wiresFrom_lt resSubW.1 w4 _ (by omega)]
    exact hw4_H h hh
  have hw7_H : ∀ h < H, w7.getD (resH.2.getD h wireF) false = decide (z.val / W = h) := by
    intro h hh
    have hlt := hH_lt h hh
    rw [getD_wiresFrom_lt resPay.1 w6 _ (by omega)]
    exact hw6_H h hh
  have hw6_subW : ∀ r < g, ∀ bs : List Bool, bs.length = d →
      w6.getD ((resSubW.2.getD r []).getD (maskIdx bs) wireF) false =
        (List.ofFn (fun s : Fin d =>
          bs.getD s.val false && (decide (r * d + s.val < W) && decide (z.val % W = r * d + s.val)))).any id := by
    intro r hr bs hbs
    have hmi : maskIdx bs < 2 ^ d := by rw [← hbs]; exact maskIdx_lt bs
    have hlt := hSubW_lt r hr (maskIdx bs) hmi
    rw [getD_wiresFrom_lt resSubV.1 w5 _ (by omega)]
    rw [subOrBank_eval wireF resW.2 W d g m4 w4 hw4_len (by omega)
      (fun x hx => lt_of_lt_of_le (hW_lt x hx) (by omega)) hw4_F r hr bs hbs]
    exact zip_groupWires_any wireF resW.2 W d r (z.val % W) bs w4 hbs hw4_F hw4_W
  have hw7_subV : ∀ r < j, ∀ bs : List Bool, bs.length = d →
      w7.getD ((resSubV.2.getD r []).getD (maskIdx bs) wireF) false =
        (List.ofFn (fun s : Fin d =>
          bs.getD s.val false && (decide (r * d + s.val < V) && decide ((z.val / A) % V = r * d + s.val)))).any id := by
    intro r hr bs hbs
    have hmi : maskIdx bs < 2 ^ d := by rw [← hbs]; exact maskIdx_lt bs
    have hlt := hSubV_lt r hr (maskIdx bs) hmi
    rw [getD_wiresFrom_lt resPay.1 w6 _ (by omega)]
    rw [subOrBank_eval wireF resV.2 V d j m5 w5 hw5_len (by omega)
      (fun y hy => lt_of_lt_of_le (hV_lt y hy) (by omega)) hw5_F r hr bs hbs]
    exact zip_groupWires_any wireF resV.2 V d r ((z.val / A) % V) bs w5 hbs hw5_F hw5_V
  have hz_div_lt_H : z.val / W < H := by
    have hlt : z.val < W * H := by have := z.isLt; rw [mul_comm]; omega
    exact Nat.div_lt_of_lt_mul hlt
  have hAV_eq_W : A * V = W := by
    simp only [A, V, W, ← pow_add]
    congr 1; omega
  have hdiv_decomp_W : z.val / W * W + z.val % W = z.val := by
    have := Nat.div_add_mod z.val W; rw [mul_comm] at this; exact this
  have hdiv_decomp_V : z.val / W * V + (z.val / A) % V = z.val / A := by
    have hdiv : z.val / W = (z.val / A) / V := by
      rw [← hAV_eq_W, ← Nat.div_div_eq_div_mul]
    rw [hdiv]
    have := Nat.div_add_mod (z.val / A) V; rw [mul_comm] at this; exact this
  have hm4_le_m6 : m4 ≤ m6 := Nat.le_trans (Nat.le_add_right m4 resSubW.1.length) (Nat.le_add_right m5 resSubV.1.length)
  have hm5_le_m6 : m5 ≤ m6 := Nat.le_add_right m5 resSubV.1.length
  have hm6_le_m7 : m6 ≤ m7 := Nat.le_add_right m6 resPay.1.length
  have hm4_le_m7 : m4 ≤ m7 := Nat.le_trans hm4_le_m6 hm6_le_m7
  have hF_lt_m6 : wireF < m6 := by
    have h1 : wireF < m1 := by omega
    exact lt_of_lt_of_le h1 (Nat.le_trans (Nat.le_add_right ..)
      (Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans (Nat.le_add_right ..) hm4_le_m6)))
  have hF_lt_m7 : wireF < m7 := lt_of_lt_of_le hF_lt_m6 hm6_le_m7
  have hH_lt_m6 : ∀ h < H, resH.2.getD h wireF < m6 := fun h hh => lt_of_lt_of_le (hH_lt h hh) hm4_le_m6
  have hH_lt_m7 : ∀ h < H, resH.2.getD h wireF < m7 := fun h hh => lt_of_lt_of_le (hH_lt h hh) hm4_le_m7
  have hSubW_lt_m6 : ∀ r < g, ∀ x < 2 ^ d, (resSubW.2.getD r []).getD x wireF < m6 :=
    fun r hr x hx => lt_of_lt_of_le (hSubW_lt r hr x hx) hm5_le_m6
  have hSubV_lt_m7 : ∀ r < j, ∀ x < 2 ^ d, (resSubV.2.getD r []).getD x wireF < m7 :=
    fun r hr x hx => lt_of_lt_of_le (hSubV_lt r hr x hx) hm6_le_m7
  have hPay_lt_w7 : resPay.2 < w7.length := by rw [hw7_len]; exact hPay_lt
  rw [hCwires]
  constructor
  · rw [getD_wiresFrom_lt resTags.1 w7 resPay.2 hPay_lt_w7]
    rw [buildTable_eval wireF resSubW.2 resH.2 W d g (z.val / W) (z.val % W)
      (fun h x => fNat (h * W + x)) H m6 w6 hw6_len hF_lt_m6 hH_lt_m6 hSubW_lt_m6
      hd (Nat.mod_lt z.val hW_pos) hW_le hw6_F hw6_H hw6_subW]
    rw [decide_eq_true hz_div_lt_H, Bool.true_and, hdiv_decomp_W]
    dsimp only [fNat]
    rw [dif_pos z.isLt]
  · intro i
    rw [buildTags_eval wireF resSubV.2 resH.2 V d j H (z.val / W) ((z.val / A) % V) tagsNat q m7 w7
      hw7_len hF_lt_m7 hH_lt_m7 hSubV_lt_m7
      hd (Nat.mod_lt _ hV_pos) hV_le hz_div_lt_H hw7_F hw7_H hw7_subV i.val i.isLt]
    rw [hdiv_decomp_V]
    dsimp only [tagsNat]
    rw [dif_pos i.isLt]


private lemma goodGates_of_fanInTwo_readsBack {n : ℕ} {C : Circuit}
    (hf : PEqualNP.MetaComplexity.FanInTwo C)
    (hr : PEqualNP.MetaComplexity.NestedCover.ReadsBack n C) :
    GoodGates n C.gates := by
  intro j hj
  have hget : C.gates.getD j ⟨GateOp.or, []⟩ = C.gates[j] := by
    simp [List.getD, List.getElem?_eq_getElem hj]
  have hmem : C.gates[j] ∈ C.gates := List.getElem_mem hj
  have hfj := hf _ hmem
  have hrj := hr j hj
  have hrj' : ∀ i ∈ C.gates[j].inputs, i < n + j := by
    rw [← hget]
    exact hrj
  rw [hget]
  exact ⟨hfj.1, hfj.2, hrj'⟩

private def xnorGates (a b m : ℕ) : List Gate :=
  [⟨GateOp.not, [a]⟩, ⟨GateOp.not, [b]⟩, ⟨GateOp.and, [a, b]⟩,
   ⟨GateOp.and, [m, m + 1]⟩, ⟨GateOp.or, [m + 2, m + 3]⟩]

private lemma xnorGates_len (a b m : ℕ) : (xnorGates a b m).length = 5 := rfl

private lemma xnorGates_good (a b m : ℕ) (ha : a < m) (hb : b < m) :
    GoodGates m (xnorGates a b m) := by
  intro j hj
  simp only [xnorGates_len] at hj
  interval_cases j <;> simp only [xnorGates, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, GoodGate, Set.mem_insert_iff,
    Set.mem_singleton_iff, List.length_cons, List.length_nil, List.mem_cons,
    List.not_mem_nil, or_false] <;>
    refine ⟨by simp, by omega, fun i hi => ?_⟩
  · subst hi; omega
  · subst hi; omega
  · rcases hi with rfl | rfl <;> omega
  · rcases hi with rfl | rfl <;> omega
  · rcases hi with rfl | rfl <;> omega

private lemma xnorGates_eval (a b m : ℕ) (w : List Bool)
    (hw : w.length = m) (ha : a < m) (hb : b < m) :
    (wiresFrom (xnorGates a b m) w).getD (m + 4) false =
      decide (w.getD a false = w.getD b false) := by
  set g0 : Gate := ⟨GateOp.not, [a]⟩
  set g1 : Gate := ⟨GateOp.not, [b]⟩
  set g2 : Gate := ⟨GateOp.and, [a, b]⟩
  set g3 : Gate := ⟨GateOp.and, [m, m + 1]⟩
  set g4 : Gate := ⟨GateOp.or, [m + 2, m + 3]⟩
  have hsplit : xnorGates a b m = [g0] ++ [g1] ++ [g2] ++ [g3] ++ [g4] := rfl
  rw [hsplit, wiresFrom_append, wiresFrom_append, wiresFrom_append, wiresFrom_append]
  set w1 := wiresFrom [g0] w
  set w2 := wiresFrom [g1] w1
  set w3 := wiresFrom [g2] w2
  set w4 := wiresFrom [g3] w3
  have l1 : w1.length = m + 1 := by rw [length_wiresFrom, hw]; rfl
  have l2 : w2.length = m + 2 := by rw [length_wiresFrom, l1]; rfl
  have l3 : w3.length = m + 3 := by rw [length_wiresFrom, l2]; rfl
  have l4 : w4.length = m + 4 := by rw [length_wiresFrom, l3]; rfl
  have v0 : w1.getD m false = !(w.getD a false) := by
    rw [← hw, getD_wiresFrom_single]; simp [g0, GateOp.eval]
  have v1 : w2.getD (m + 1) false = !(w.getD b false) := by
    rw [← l1, getD_wiresFrom_single]
    simp only [g1, GateOp.eval, List.map_cons, List.map_nil, List.headD_cons]
    rw [getD_wiresFrom_lt [g0] w b (by omega)]
  have v2 : w3.getD (m + 2) false = (w.getD a false && w.getD b false) := by
    rw [← l2, getD_wiresFrom_single]
    simp only [g2, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
      id_eq, Bool.and_true]
    rw [getD_wiresFrom_lt [g1] w1 a (by omega), getD_wiresFrom_lt [g0] w a (by omega),
      getD_wiresFrom_lt [g1] w1 b (by omega), getD_wiresFrom_lt [g0] w b (by omega)]
  have v3 : w4.getD (m + 3) false = (!(w.getD a false) && !(w.getD b false)) := by
    rw [← l3, getD_wiresFrom_single]
    simp only [g3, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
      id_eq, Bool.and_true]
    rw [getD_wiresFrom_lt [g2] w2 m (by omega), getD_wiresFrom_lt [g1] w1 m (by omega), v0,
      getD_wiresFrom_lt [g2] w2 (m + 1) (by omega), v1]
  rw [← l4, getD_wiresFrom_single]
  simp only [g4, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
    id_eq, Bool.or_false]
  rw [getD_wiresFrom_lt [g3] w3 (m + 2) (by omega), v2, v3]
  cases w.getD a false <;> cases w.getD b false <;> rfl

private def and4Gates (act e0 e1 e2 e3 m : ℕ) : List Gate :=
  [⟨GateOp.and, [act, e0]⟩, ⟨GateOp.and, [m, e1]⟩,
   ⟨GateOp.and, [m + 1, e2]⟩, ⟨GateOp.and, [m + 2, e3]⟩]

private lemma and4Gates_len (act e0 e1 e2 e3 m : ℕ) :
    (and4Gates act e0 e1 e2 e3 m).length = 4 := rfl

private lemma and4Gates_good (act e0 e1 e2 e3 m : ℕ)
    (ha : act < m) (h0 : e0 < m) (h1 : e1 < m) (h2 : e2 < m) (h3 : e3 < m) :
    GoodGates m (and4Gates act e0 e1 e2 e3 m) := by
  intro j hj
  simp only [and4Gates_len] at hj
  interval_cases j <;> simp only [and4Gates, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, GoodGate, Set.mem_insert_iff,
    Set.mem_singleton_iff, List.length_cons, List.length_nil, List.mem_cons,
    List.not_mem_nil, or_false] <;>
    refine ⟨by simp, by omega, fun i hi => ?_⟩ <;>
    (rcases hi with rfl | rfl <;> omega)

private lemma and4Gates_eval (act e0 e1 e2 e3 m : ℕ) (w : List Bool)
    (hw : w.length = m) (ha : act < m) (h0 : e0 < m) (h1 : e1 < m) (h2 : e2 < m) (h3 : e3 < m) :
    (wiresFrom (and4Gates act e0 e1 e2 e3 m) w).getD (m + 3) false =
      ((((w.getD act false && w.getD e0 false) && w.getD e1 false) && w.getD e2 false) &&
        w.getD e3 false) := by
  set g0 : Gate := ⟨GateOp.and, [act, e0]⟩
  set g1 : Gate := ⟨GateOp.and, [m, e1]⟩
  set g2 : Gate := ⟨GateOp.and, [m + 1, e2]⟩
  set g3 : Gate := ⟨GateOp.and, [m + 2, e3]⟩
  have hsplit : and4Gates act e0 e1 e2 e3 m = [g0] ++ [g1] ++ [g2] ++ [g3] := rfl
  rw [hsplit, wiresFrom_append, wiresFrom_append, wiresFrom_append]
  set w1 := wiresFrom [g0] w
  set w2 := wiresFrom [g1] w1
  set w3 := wiresFrom [g2] w2
  have l1 : w1.length = m + 1 := by rw [length_wiresFrom, hw]; rfl
  have l2 : w2.length = m + 2 := by rw [length_wiresFrom, l1]; rfl
  have l3 : w3.length = m + 3 := by rw [length_wiresFrom, l2]; rfl
  have v0 : w1.getD m false = (w.getD act false && w.getD e0 false) := by
    rw [← hw, getD_wiresFrom_single]; simp [g0, GateOp.eval]
  have v1 : w2.getD (m + 1) false = ((w.getD act false && w.getD e0 false) && w.getD e1 false) := by
    rw [← l1, getD_wiresFrom_single]
    simp only [g1, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
      id_eq, Bool.and_true]
    rw [v0, getD_wiresFrom_lt [g0] w e1 (by omega)]
  have v2 : w3.getD (m + 2) false =
      (((w.getD act false && w.getD e0 false) && w.getD e1 false) && w.getD e2 false) := by
    rw [← l2, getD_wiresFrom_single]
    simp only [g2, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
      id_eq, Bool.and_true]
    rw [v1, getD_wiresFrom_lt [g1] w1 e2 (by omega), getD_wiresFrom_lt [g0] w e2 (by omega)]
  rw [← l3, getD_wiresFrom_single]
  simp only [g3, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    id_eq, Bool.and_true]
  rw [v2, getD_wiresFrom_lt [g2] w2 e3 (by omega), getD_wiresFrom_lt [g1] w1 e3 (by omega),
    getD_wiresFrom_lt [g0] w e3 (by omega)]

private def xorGates (a b m : ℕ) : List Gate :=
  [⟨GateOp.or, [a, b]⟩, ⟨GateOp.and, [a, b]⟩, ⟨GateOp.not, [m + 1]⟩, ⟨GateOp.and, [m, m + 2]⟩]

private lemma xorGates_len (a b m : ℕ) : (xorGates a b m).length = 4 := rfl

private lemma xorGates_good (a b m : ℕ) (ha : a < m) (hb : b < m) :
    GoodGates m (xorGates a b m) := by
  intro j hj
  simp only [xorGates_len] at hj
  interval_cases j <;> simp only [xorGates, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, GoodGate, Set.mem_insert_iff,
    Set.mem_singleton_iff, List.length_cons, List.length_nil, List.mem_cons,
    List.not_mem_nil, or_false] <;>
    refine ⟨by simp, by omega, fun i hi => ?_⟩
  · rcases hi with rfl | rfl <;> omega
  · rcases hi with rfl | rfl <;> omega
  · subst hi; omega
  · rcases hi with rfl | rfl <;> omega

private lemma xorGates_eval (a b m : ℕ) (w : List Bool)
    (hw : w.length = m) (ha : a < m) (hb : b < m) :
    (wiresFrom (xorGates a b m) w).getD (m + 3) false =
      xor (w.getD a false) (w.getD b false) := by
  set g0 : Gate := ⟨GateOp.or, [a, b]⟩
  set g1 : Gate := ⟨GateOp.and, [a, b]⟩
  set g2 : Gate := ⟨GateOp.not, [m + 1]⟩
  set g3 : Gate := ⟨GateOp.and, [m, m + 2]⟩
  have hsplit : xorGates a b m = [g0] ++ [g1] ++ [g2] ++ [g3] := rfl
  rw [hsplit, wiresFrom_append, wiresFrom_append, wiresFrom_append]
  set w1 := wiresFrom [g0] w
  set w2 := wiresFrom [g1] w1
  set w3 := wiresFrom [g2] w2
  have l1 : w1.length = m + 1 := by rw [length_wiresFrom, hw]; rfl
  have l2 : w2.length = m + 2 := by rw [length_wiresFrom, l1]; rfl
  have l3 : w3.length = m + 3 := by rw [length_wiresFrom, l2]; rfl
  have v0 : w1.getD m false = (w.getD a false || w.getD b false) := by
    rw [← hw, getD_wiresFrom_single]; simp [g0, GateOp.eval]
  have v1 : w2.getD (m + 1) false = (w.getD a false && w.getD b false) := by
    rw [← l1, getD_wiresFrom_single]
    simp only [g1, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
      id_eq, Bool.and_true]
    rw [getD_wiresFrom_lt [g0] w a (by omega), getD_wiresFrom_lt [g0] w b (by omega)]
  have v2 : w3.getD (m + 2) false = !(w.getD a false && w.getD b false) := by
    rw [← l2, getD_wiresFrom_single]
    simp only [g2, GateOp.eval, List.map_cons, List.map_nil, List.headD_cons]
    rw [v1]
  rw [← l3, getD_wiresFrom_single]
  simp only [g3, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    id_eq, Bool.and_true]
  rw [getD_wiresFrom_lt [g2] w2 m (by omega), getD_wiresFrom_lt [g1] w1 m (by omega), v0, v2]
  cases w.getD a false <;> cases w.getD b false <;> rfl

private lemma mod16_eq_of_testBits (a b : ℕ)
    (h0 : a.testBit 0 = b.testBit 0) (h1 : a.testBit 1 = b.testBit 1)
    (h2 : a.testBit 2 = b.testBit 2) (h3 : a.testBit 3 = b.testBit 3) :
    a % 16 = b % 16 := by
  have a1 := div_mod_two_pow_succ a 0 0
  have a2 := div_mod_two_pow_succ a 0 1
  have a3 := div_mod_two_pow_succ a 0 2
  have a4 := div_mod_two_pow_succ a 0 3
  have b1 := div_mod_two_pow_succ b 0 0
  have b2 := div_mod_two_pow_succ b 0 1
  have b3 := div_mod_two_pow_succ b 0 2
  have b4 := div_mod_two_pow_succ b 0 3
  simp only [pow_zero, Nat.div_one, Nat.zero_add, Nat.mod_one] at a1 a2 a3 a4 b1 b2 b3 b4
  rw [h0] at a1
  rw [h1] at a2
  rw [h2] at a3
  rw [h3] at a4
  norm_num at a1 a2 a3 a4 b1 b2 b3 b4
  omega

private lemma pow_ge_128_mul : ∀ n : ℕ, 11 ≤ n → 128 * n ≤ 2 ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : 11 ≤ m
    · have h1 := ih hm
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega
    · have hmeq : m = 10 := by omega
      subst hmeq
      norm_num

private lemma le_of_two_pow_le {a b : ℕ} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b := by
  by_contra hlt
  have hlt' : b < a := Nat.lt_of_not_le hlt
  exact absurd h (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt'))

private lemma budget_le_target (k t : ℕ) (ht4096 : 4096 ≤ t) (hlow : 2 ^ (t - 1) < k) (hhi : k ≤ 2 ^ t) :
    let L := Nat.log 2 t
    let u := 2 * L + 6
    let d := t - (4 * L + 16)
    let W := 2 ^ u
    let V := 2 ^ (u - 4)
    let H := (k + W - 1) / W
    let g := (W + d - 1) / d
    let j := (V + d - 1) / d
    let price := t + 2 * (W + V + 2 ^ (t - u)) + (g + j) * 2 ^ d + H * (g + 5 * j + 6)
    4 ≤ u ∧ u ≤ t ∧ 0 < d ∧ price + 28 ≤ 3 * k / (2 * t) := by
  dsimp only
  set L := Nat.log 2 t
  set u := 2 * L + 6
  set d := t - (4 * L + 16)
  set W := 2 ^ u
  set V := 2 ^ (u - 4)
  set H := (k + W - 1) / W
  set g := (W + d - 1) / d
  set j := (V + d - 1) / d
  set price := t + 2 * (W + V + 2 ^ (t - u)) + (g + j) * 2 ^ d + H * (g + 5 * j + 6)
  have hL12 : 12 ≤ L := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hpowL_le : 2 ^ L ≤ t := Nat.pow_log_le_self 2 (by omega)
  have ht_lt_powL : t < 2 * 2 ^ L := by
    have h : t < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) t
    have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
    omega
  have h128L : 128 * L ≤ 2 ^ L := pow_ge_128_mul L (by omega)
  have h4u : 4 ≤ u := by omega
  have hut : u ≤ t := by omega
  have hd_bound : 15 * t ≤ 16 * d := by omega
  have hd_pos : 0 < d := by omega
  have hd_le_t : d ≤ t := by omega
  have hW_eq : W = 64 * (2 ^ L) ^ 2 := by
    simp only [W, u]; rw [pow_add, mul_comm 2 L, pow_mul]; norm_num; ring
  have hW_ge : 16 * t ^ 2 ≤ W := by nlinarith
  have hW_le : W ≤ 64 * t ^ 2 := by nlinarith
  have h16V : 16 * V = W := by
    simp only [V, W, u]
    have hsub : 2 * L + 6 - 4 = 2 * L + 2 := by omega
    rw [hsub, pow_add, pow_add]
    ring
  have hV_le_W : V ≤ W := by omega
  have h2t_lt : 2 ^ t < 2 * k := by
    have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    omega
  have hpow_d : 2 ^ d * 2 ^ (4 * L + 16) = 2 ^ t := by
    have h4L_le : 4 * L + 16 ≤ t := by omega
    simp only [d, ← pow_add, Nat.sub_add_cancel h4L_le]
  have hpow4L_ge : 4096 * t ^ 4 ≤ 2 ^ (4 * L + 16) := by
    have hpow : 2 ^ (4 * L + 16) = 4096 * (2 * 2 ^ L) ^ 4 := by
      rw [pow_add, mul_comm 4 L, pow_mul, mul_pow]; norm_num; ring
    have h4 : t ^ 4 ≤ (2 * 2 ^ L) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    rw [hpow]
    exact Nat.mul_le_mul_left 4096 h4
  have h2d_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hk_ge_t4 : 2048 * t ^ 4 ≤ k := by
    have h1 : 4096 * t ^ 4 ≤ 2 ^ t := by
      calc 4096 * t ^ 4 ≤ 1 * 2 ^ (4 * L + 16) := by omega
        _ ≤ 2 ^ d * 2 ^ (4 * L + 16) := Nat.mul_le_mul_right _ h2d_pos
        _ = 2 ^ t := hpow_d
    omega
  have h2d_bound : 2 ^ d * (2048 * t ^ 4) ≤ k := by
    have h1 : 2 ^ d * (4096 * t ^ 4) ≤ 2 ^ t := by
      calc 2 ^ d * (4096 * t ^ 4) ≤ 2 ^ d * 2 ^ (4 * L + 16) := Nat.mul_le_mul_left _ hpow4L_ge
        _ = 2 ^ t := hpow_d
    have h2 : 2 * (2 ^ d * (2048 * t ^ 4)) = 2 ^ d * (4096 * t ^ 4) := by ring
    omega
  have hpow_tu : 2 ^ (t - u) * W = 2 ^ t := by
    simp only [W, ← pow_add, Nat.sub_add_cancel hut]
  have h2tu_bound : 2 ^ (t - u) * (8 * t ^ 2) ≤ k := by
    have h1 : 2 ^ (t - u) * (16 * t ^ 2) ≤ 2 ^ t := by
      calc 2 ^ (t - u) * (16 * t ^ 2) ≤ 2 ^ (t - u) * W := Nat.mul_le_mul_left _ hW_ge
        _ = 2 ^ t := hpow_tu
    have h2 : 2 * (2 ^ (t - u) * (8 * t ^ 2)) = 2 ^ (t - u) * (16 * t ^ 2) := by ring
    omega
  have hHW_le : H * W ≤ k + W := by
    have h1 : H * W ≤ k + W - 1 := Nat.div_mul_le_self (k + W - 1) W
    have hWpos : 1 ≤ W := Nat.one_le_two_pow
    omega
  have hgd_le : g * d ≤ W + d := by
    have h1 : g * d ≤ W + d - 1 := Nat.div_mul_le_self (W + d - 1) d
    omega
  have hjd_le : j * d ≤ V + d := by
    have h1 : j * d ≤ V + d - 1 := Nat.div_mul_le_self (V + d - 1) d
    omega
  have hg_le_W : g ≤ W := ceil_div_le_of_mul W d W hd_pos (Nat.le_mul_of_pos_right W hd_pos)
  have hj_le_V : j ≤ V := ceil_div_le_of_mul V d V hd_pos (Nat.le_mul_of_pos_right V hd_pos)
  have ht2_ge : 4096 * t ≤ t ^ 2 := by
    calc 4096 * t ≤ t * t := Nat.mul_le_mul_right t ht4096
      _ = t ^ 2 := by ring
  have ht3_ge : 4096 * t ^ 2 ≤ t ^ 3 := by
    calc 4096 * t ^ 2 ≤ t * t ^ 2 := Nat.mul_le_mul_right (t ^ 2) ht4096
      _ = t ^ 3 := by ring
  have ht4_ge : 4096 * t ^ 3 ≤ t ^ 4 := by
    calc 4096 * t ^ 3 ≤ t * t ^ 3 := Nat.mul_le_mul_right (t ^ 3) ht4096
      _ = t ^ 4 := by ring
  have hA : 32 * (2 * t * (t + 28 + 2 * (W + V))) ≤ k := by
    have h1 : t + 28 + 2 * (W + V) ≤ 258 * t ^ 2 := by
      have : t + 28 ≤ 2 * t ^ 2 := by omega
      omega
    have h2 : 64 * t * (t + 28 + 2 * (W + V)) ≤ 64 * t * (258 * t ^ 2) := Nat.mul_le_mul_left _ h1
    have h3 : 64 * t * (258 * t ^ 2) = 16512 * t ^ 3 := by ring
    have h4 : 32 * (2 * t * (t + 28 + 2 * (W + V))) = 64 * t * (t + 28 + 2 * (W + V)) := by ring
    omega
  have hB : 32 * (2 * t * (2 * 2 ^ (t - u))) ≤ k := by
    have h1 : 128 * t ≤ 8 * t ^ 2 := by omega
    calc 32 * (2 * t * (2 * 2 ^ (t - u))) = 2 ^ (t - u) * (128 * t) := by ring
      _ ≤ 2 ^ (t - u) * (8 * t ^ 2) := Nat.mul_le_mul_left _ h1
      _ ≤ k := h2tu_bound
  have hC : 32 * (2 * t * ((g + j) * 2 ^ d)) ≤ k := by
    have hgj : g + j ≤ 128 * t ^ 2 := by omega
    have h1 : 64 * t * (g + j) ≤ 2048 * t ^ 4 := by
      have h2 : 64 * t * (g + j) ≤ 64 * t * (128 * t ^ 2) := Nat.mul_le_mul_left _ hgj
      have h3 : 64 * t * (128 * t ^ 2) = 8192 * t ^ 3 := by ring
      omega
    calc 32 * (2 * t * ((g + j) * 2 ^ d)) = 2 ^ d * (64 * t * (g + j)) := by ring
      _ ≤ 2 ^ d * (2048 * t ^ 4) := Nat.mul_le_mul_left _ h1
      _ ≤ k := h2d_bound
  have hD : 32 * (2 * t * (H * (g + 5 * j + 6))) ≤ 92 * k := by
    have hstep1 : 16 * d * (g + 5 * j + 6) ≤ 21 * W + 192 * d := by
      have heq1 : 16 * d * (g + 5 * j + 6) = 16 * (g * d) + 80 * (j * d) + 96 * d := by ring
      omega
    have hstep2 : 16 * d * (H * (g + 5 * j + 6)) ≤ 21 * (k + W) + 192 * d * H := by
      have hm := Nat.mul_le_mul_left H hstep1
      have heq1 : H * (16 * d * (g + 5 * j + 6)) = 16 * d * (H * (g + 5 * j + 6)) := by ring
      have heq2 : H * (21 * W + 192 * d) = 21 * (H * W) + 192 * d * H := by ring
      omega
    have hstep3 : 1344 * t * W ≤ t * k := by
      have h1 : 1344 * W ≤ k := by omega
      calc 1344 * t * W = t * (1344 * W) := by ring
        _ ≤ t * k := Nat.mul_le_mul_left t h1
    have hstep4 : 12288 * d * t * H ≤ t * k := by
      have hH_t2 : 16 * t ^ 2 * H ≤ k + W := by
        calc 16 * t ^ 2 * H = H * (16 * t ^ 2) := by ring
          _ ≤ H * W := Nat.mul_le_mul_left H hW_ge
          _ ≤ k + W := hHW_le
      have hW_le_k : W ≤ k := by omega
      have h1 : 12288 * d * t * H ≤ 12288 * t ^ 2 * H := by
        have hdt : d * t ≤ t ^ 2 := by
          calc d * t ≤ t * t := Nat.mul_le_mul_right t hd_le_t
            _ = t ^ 2 := by ring
        calc 12288 * d * t * H = 12288 * H * (d * t) := by ring
          _ ≤ 12288 * H * t ^ 2 := Nat.mul_le_mul_left _ hdt
          _ = 12288 * t ^ 2 * H := by ring
      have h2 : 12288 * t ^ 2 * H ≤ 768 * (k + W) := by
        calc 12288 * t ^ 2 * H = 768 * (16 * t ^ 2 * H) := by ring
          _ ≤ 768 * (k + W) := Nat.mul_le_mul_left 768 hH_t2
      have h3 : 768 * (k + W) ≤ 1536 * k := by omega
      have h4 : 1536 * k ≤ t * k := Nat.mul_le_mul_right k (by omega)
      omega
    have hstep5 : 16 * d * (32 * (2 * t * (H * (g + 5 * j + 6)))) ≤ 16 * d * (92 * k) := by
      have hm : 64 * t * (16 * d * (H * (g + 5 * j + 6))) ≤
          64 * t * (21 * (k + W) + 192 * d * H) := Nat.mul_le_mul_left (64 * t) hstep2
      have hrhs : 1346 * (t * k) ≤ 16 * d * (92 * k) := by
        calc 1346 * (t * k) ≤ 92 * (15 * t) * k := by
              have h1 : 1346 ≤ 92 * 15 := by norm_num
              calc 1346 * (t * k) = 1346 * (t * k) := rfl
                _ ≤ (92 * 15) * (t * k) := Nat.mul_le_mul_right (t * k) h1
                _ = 92 * (15 * t) * k := by ring
          _ ≤ 92 * (16 * d) * k := by
              have h2 := Nat.mul_le_mul_left 92 hd_bound
              exact Nat.mul_le_mul_right k h2
          _ = 16 * d * (92 * k) := by ring
      have hlhs : 16 * d * (32 * (2 * t * (H * (g + 5 * j + 6)))) =
          64 * t * (16 * d * (H * (g + 5 * j + 6))) := by ring
      have hexp : 64 * t * (21 * (k + W) + 192 * d * H) =
          1344 * (t * k) + 1344 * t * W + 12288 * d * t * H := by ring
      omega
    exact Nat.le_of_mul_le_mul_left hstep5 (by omega)
  have htotal : 2 * t * (price + 28) ≤ 3 * k := by
    have hsplit : price + 28 =
        (t + 28 + 2 * (W + V)) + 2 * 2 ^ (t - u) + (g + j) * 2 ^ d + H * (g + 5 * j + 6) := by
      simp only [price]; ring
    rw [hsplit]
    have h32 : 32 * (2 * t * ((t + 28 + 2 * (W + V)) + 2 * 2 ^ (t - u) + (g + j) * 2 ^ d +
        H * (g + 5 * j + 6))) ≤ 32 * (3 * k) := by
      have hexp : 32 * (2 * t * ((t + 28 + 2 * (W + V)) + 2 * 2 ^ (t - u) + (g + j) * 2 ^ d +
          H * (g + 5 * j + 6))) =
          32 * (2 * t * (t + 28 + 2 * (W + V))) +
          32 * (2 * t * (2 * 2 ^ (t - u))) +
          32 * (2 * t * ((g + j) * 2 ^ d)) +
          32 * (2 * t * (H * (g + 5 * j + 6))) := by ring
      rw [hexp]
      omega
    omega
  refine ⟨h4u, hut, hd_pos, ?_⟩
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact htotal)

private lemma L_lib_1728_core (k t : Nat) (ht4096 : 4096 ≤ t) (hlow : 2^(t-1) < k) (hhi : k ≤ 2^t)
    (x y : Fin k → Bool)
    (hnear : ∀ b : Nat, ((Finset.univ : Finset (Fin k)).filter
      (fun u => u.val / 16 = b ∧ x u ≠ y u)).card ≤ 1) :
    let s := 3*k/(2*t)
    let raw := fun a : Fin k => List.ofFn (fun j : Fin t => a.val.testBit j.val) ++ [false,true]
    let legal := fun C : PEqualNP.CircuitLowerBounds.Circuit =>
      PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C
    let atWire := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (i : Fin (t+2+C.size))
        (a : Fin k) => (C.wires (raw a)).getD i.val false
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, legal C ∧ C.size ≤ s ∧
      ∃ i j, atWire C i = x ∧ atWire C j = y := by
  dsimp only
  set L := Nat.log 2 t
  set u := 2 * L + 6
  set d := t - (4 * L + 16)
  have hbud := budget_le_target k t ht4096 hlow hhi
  rcases hbud with ⟨h4u, hut, hd_pos, hprice_le⟩
  have h4t : 4 ≤ t := le_trans h4u hut
  let tags : Fin 5 → ℕ → Bool := fun i b =>
    if h : ∃ v : Fin k, v.val / 16 = b ∧ x v ≠ y v then
      match i.val with
      | 0 => true
      | 1 => (Classical.choose h).val.testBit 0
      | 2 => (Classical.choose h).val.testBit 1
      | 3 => (Classical.choose h).val.testBit 2
      | _ => (Classical.choose h).val.testBit 3
    else false
  obtain ⟨C0, hF0, hR0, hS0, payload, out, hEv0⟩ :=
    block_budget t u 4 d k 5 h4u hut hd_pos hhi x tags
  let M := t + 2 + C0.size
  let p := payload.val
  let act := (out ⟨0, by decide⟩).val
  let t0 := (out ⟨1, by decide⟩).val
  let t1 := (out ⟨2, by decide⟩).val
  let t2 := (out ⟨3, by decide⟩).val
  let t3 := (out ⟨4, by decide⟩).val
  have hp_lt : p < M := payload.isLt
  have hact_lt : act < M := (out ⟨0, by decide⟩).isLt
  have ht0_lt : t0 < M := (out ⟨1, by decide⟩).isLt
  have ht1_lt : t1 < M := (out ⟨2, by decide⟩).isLt
  have ht2_lt : t2 < M := (out ⟨3, by decide⟩).isLt
  have ht3_lt : t3 < M := (out ⟨4, by decide⟩).isLt
  let g0 := xnorGates 0 t0 M
  let g1 := xnorGates 1 t1 (M + 5)
  let g2 := xnorGates 2 t2 (M + 10)
  let g3 := xnorGates 3 t3 (M + 15)
  let gA := and4Gates act (M + 4) (M + 9) (M + 14) (M + 19) (M + 20)
  let gX := xorGates p (M + 23) (M + 24)
  let gTail := g0 ++ g1 ++ g2 ++ g3 ++ gA ++ gX
  let C : Circuit := ⟨C0.gates ++ gTail, 0⟩
  have hTail_len : gTail.length = 28 := by
    simp [gTail, g0, g1, g2, g3, gA, gX, xnorGates_len, and4Gates_len, xorGates_len]
  have hC_size : C.size = C0.size + 28 := by
    simp [Circuit.size, C, List.length_append, hTail_len]
  have hC_le_s : C.size ≤ 3 * k / (2 * t) := by
    have hS0' : C0.size ≤
        t + 2 * (2 ^ u + 2 ^ (u - 4) + 2 ^ (t - u)) +
          ((2 ^ u + d - 1) / d + (2 ^ (u - 4) + d - 1) / d) * 2 ^ d +
          (k + 2 ^ u - 1) / 2 ^ u * ((2 ^ u + d - 1) / d + 5 * ((2 ^ (u - 4) + d - 1) / d) + 6) :=
      hS0
    have hpr' :
        t + 2 * (2 ^ u + 2 ^ (u - 4) + 2 ^ (t - u)) +
          ((2 ^ u + d - 1) / d + (2 ^ (u - 4) + d - 1) / d) * 2 ^ d +
          (k + 2 ^ u - 1) / 2 ^ u * ((2 ^ u + d - 1) / d + 5 * ((2 ^ (u - 4) + d - 1) / d) + 6) + 28 ≤
          3 * k / (2 * t) := hprice_le
    omega
  have hGoodC : GoodGates (t + 2) C.gates := by
    have hG0 : GoodGates (t + 2) C0.gates := goodGates_of_fanInTwo_readsBack hF0 hR0
    have hgt0 : GoodGates M g0 := xnorGates_good 0 t0 M (by omega) ht0_lt
    have hgt1 : GoodGates (M + 5) g1 := xnorGates_good 1 t1 (M + 5) (by omega) (by omega)
    have hgt2 : GoodGates (M + 10) g2 := xnorGates_good 2 t2 (M + 10) (by omega) (by omega)
    have hgt3 : GoodGates (M + 15) g3 := xnorGates_good 3 t3 (M + 15) (by omega) (by omega)
    have hgtA : GoodGates (M + 20) gA :=
      and4Gates_good act (M + 4) (M + 9) (M + 14) (M + 19) (M + 20)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    have hgtX : GoodGates (M + 24) gX := xorGates_good p (M + 23) (M + 24) (by omega) (by omega)
    have h01 := goodGates_append hgt0 (by simpa [g0, xnorGates_len] using hgt1)
    have h02 := goodGates_append h01 (by simpa [g0, g1, xnorGates_len, List.length_append] using hgt2)
    have h03 := goodGates_append h02 (by simpa [g0, g1, g2, xnorGates_len, List.length_append] using hgt3)
    have h04 := goodGates_append h03 (by simpa [g0, g1, g2, g3, xnorGates_len, List.length_append] using hgtA)
    have hTail_good : GoodGates M gTail :=
      goodGates_append h04 (by simpa [g0, g1, g2, g3, gA, xnorGates_len, and4Gates_len, List.length_append] using hgtX)
    exact goodGates_append hG0 (by simpa [M, Circuit.size] using hTail_good)
  refine ⟨C, ⟨fanInTwo_of_goodGates hGoodC, readsBack_of_goodGates hGoodC⟩,
    hC_le_s,
    ⟨p, by rw [hC_size]; omega⟩, ⟨M + 27, by rw [hC_size]; omega⟩, ?_, ?_⟩
  · funext a
    set rawA := List.ofFn (fun j : Fin t => a.val.testBit j.val) ++ [false, true]
    have hraw_len : rawA.length = t + 2 := by simp [rawA]
    have hw0_len : (C0.wires rawA).length = M := by
      change (wiresFrom C0.gates rawA).length = M
      rw [length_wiresFrom, hraw_len]; rfl
    have hCw : C.wires rawA = wiresFrom gTail (C0.wires rawA) := by
      change wiresFrom (C0.gates ++ gTail) rawA = wiresFrom gTail (wiresFrom C0.gates rawA)
      exact wiresFrom_append C0.gates gTail rawA
    rw [hCw, getD_wiresFrom_lt gTail (C0.wires rawA) p (by omega)]
    exact (hEv0 a).1
  · funext a
    set rawA := List.ofFn (fun j : Fin t => a.val.testBit j.val) ++ [false, true]
    have hraw_len : rawA.length = t + 2 := by simp [rawA]
    set w0 := C0.wires rawA
    have hw0_len : w0.length = M := by
      change (wiresFrom C0.gates rawA).length = M
      rw [length_wiresFrom, hraw_len]; rfl
    have hCw : C.wires rawA = wiresFrom gTail w0 := by
      change wiresFrom (C0.gates ++ gTail) rawA = wiresFrom gTail (wiresFrom C0.gates rawA)
      exact wiresFrom_append C0.gates gTail rawA
    have hw0_bit : ∀ r < 4, w0.getD r false = a.val.testBit r := by
      intro r hr
      change (wiresFrom C0.gates rawA).getD r false = a.val.testBit r
      rw [getD_wiresFrom_lt C0.gates rawA r (by omega),
        getD_append_left _ _ r false (by simp; omega), getD_ofFn _ r false (by omega)]
    have hw0_p : w0.getD p false = x a := (hEv0 a).1
    have h24 : (2 : ℕ) ^ 4 = 16 := by norm_num
    have hw0_act : w0.getD act false = tags ⟨0, by decide⟩ (a.val / 16) := by
      have h := (hEv0 a).2 ⟨0, by decide⟩; rw [h24] at h; exact h
    have hw0_t0 : w0.getD t0 false = tags ⟨1, by decide⟩ (a.val / 16) := by
      have h := (hEv0 a).2 ⟨1, by decide⟩; rw [h24] at h; exact h
    have hw0_t1 : w0.getD t1 false = tags ⟨2, by decide⟩ (a.val / 16) := by
      have h := (hEv0 a).2 ⟨2, by decide⟩; rw [h24] at h; exact h
    have hw0_t2 : w0.getD t2 false = tags ⟨3, by decide⟩ (a.val / 16) := by
      have h := (hEv0 a).2 ⟨3, by decide⟩; rw [h24] at h; exact h
    have hw0_t3 : w0.getD t3 false = tags ⟨4, by decide⟩ (a.val / 16) := by
      have h := (hEv0 a).2 ⟨4, by decide⟩; rw [h24] at h; exact h
    set w1 := wiresFrom g0 w0
    set w2 := wiresFrom g1 w1
    set w3 := wiresFrom g2 w2
    set w4 := wiresFrom g3 w3
    set w5 := wiresFrom gA w4
    have l1 : w1.length = M + 5 := by rw [length_wiresFrom, hw0_len]; rfl
    have l2 : w2.length = M + 10 := by rw [length_wiresFrom, l1]; rfl
    have l3 : w3.length = M + 15 := by rw [length_wiresFrom, l2]; rfl
    have l4 : w4.length = M + 20 := by rw [length_wiresFrom, l3]; rfl
    have l5 : w5.length = M + 24 := by rw [length_wiresFrom, l4]; rfl
    have he0 : w1.getD (M + 4) false = decide (a.val.testBit 0 = tags ⟨1, by decide⟩ (a.val / 16)) := by
      rw [xnorGates_eval 0 t0 M w0 hw0_len (by omega) ht0_lt, hw0_bit 0 (by omega), hw0_t0]
    have he1 : w2.getD (M + 9) false = decide (a.val.testBit 1 = tags ⟨2, by decide⟩ (a.val / 16)) := by
      have h := xnorGates_eval 1 t1 (M + 5) w1 l1 (by omega) (by omega)
      rw [getD_wiresFrom_lt g0 w0 1 (by omega), getD_wiresFrom_lt g0 w0 t1 (by omega),
        hw0_bit 1 (by omega), hw0_t1] at h
      simpa using h
    have he2 : w3.getD (M + 14) false = decide (a.val.testBit 2 = tags ⟨3, by decide⟩ (a.val / 16)) := by
      have h := xnorGates_eval 2 t2 (M + 10) w2 l2 (by omega) (by omega)
      rw [getD_wiresFrom_lt g1 w1 2 (by omega), getD_wiresFrom_lt g0 w0 2 (by omega),
        getD_wiresFrom_lt g1 w1 t2 (by omega), getD_wiresFrom_lt g0 w0 t2 (by omega),
        hw0_bit 2 (by omega), hw0_t2] at h
      simpa using h
    have he3 : w4.getD (M + 19) false = decide (a.val.testBit 3 = tags ⟨4, by decide⟩ (a.val / 16)) := by
      have h := xnorGates_eval 3 t3 (M + 15) w3 l3 (by omega) (by omega)
      rw [getD_wiresFrom_lt g2 w2 3 (by omega), getD_wiresFrom_lt g1 w1 3 (by omega),
        getD_wiresFrom_lt g0 w0 3 (by omega), getD_wiresFrom_lt g2 w2 t3 (by omega),
        getD_wiresFrom_lt g1 w1 t3 (by omega), getD_wiresFrom_lt g0 w0 t3 (by omega),
        hw0_bit 3 (by omega), hw0_t3] at h
      simpa using h
    have hflip : w5.getD (M + 23) false =
        ((((tags ⟨0, by decide⟩ (a.val / 16) &&
            decide (a.val.testBit 0 = tags ⟨1, by decide⟩ (a.val / 16))) &&
            decide (a.val.testBit 1 = tags ⟨2, by decide⟩ (a.val / 16))) &&
            decide (a.val.testBit 2 = tags ⟨3, by decide⟩ (a.val / 16))) &&
            decide (a.val.testBit 3 = tags ⟨4, by decide⟩ (a.val / 16))) := by
      have h := and4Gates_eval act (M + 4) (M + 9) (M + 14) (M + 19) (M + 20) w4 l4
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [getD_wiresFrom_lt g3 w3 act (by omega), getD_wiresFrom_lt g2 w2 act (by omega),
        getD_wiresFrom_lt g1 w1 act (by omega), getD_wiresFrom_lt g0 w0 act (by omega), hw0_act,
        getD_wiresFrom_lt g3 w3 (M + 4) (by omega), getD_wiresFrom_lt g2 w2 (M + 4) (by omega),
        getD_wiresFrom_lt g1 w1 (M + 4) (by omega), he0,
        getD_wiresFrom_lt g3 w3 (M + 9) (by omega), getD_wiresFrom_lt g2 w2 (M + 9) (by omega), he1,
        getD_wiresFrom_lt g3 w3 (M + 14) (by omega), he2, he3] at h
      simpa using h
    have hstep : (C.wires rawA).getD (M + 27) false = xor (x a) (w5.getD (M + 23) false) := by
      rw [hCw]
      simp only [gTail, wiresFrom_append]
      have h := xorGates_eval p (M + 23) (M + 24) w5 l5 (by omega) (by omega)
      rw [getD_wiresFrom_lt gA w4 p (by omega), getD_wiresFrom_lt g3 w3 p (by omega),
        getD_wiresFrom_lt g2 w2 p (by omega), getD_wiresFrom_lt g1 w1 p (by omega),
        getD_wiresFrom_lt g0 w0 p (by omega), hw0_p] at h
      simpa [w1, w2, w3, w4, w5] using h
    rw [hstep, hflip]
    by_cases hxy : x a = y a
    · by_cases hex : ∃ v : Fin k, v.val / 16 = a.val / 16 ∧ x v ≠ y v
      · let v0 := Classical.choose hex
        have hv0 : v0.val / 16 = a.val / 16 ∧ x v0 ≠ y v0 := Classical.choose_spec hex
        have hvne : v0 ≠ a := by intro heq; rw [heq] at hv0; exact hv0.2 hxy
        have hmodne : a.val % 16 ≠ v0.val % 16 := by
          intro hmod
          apply hvne
          apply Fin.ext
          have h1 := Nat.div_add_mod a.val 16
          have h2 := Nat.div_add_mod v0.val 16
          omega
        have hnotall : ¬ (a.val.testBit 0 = v0.val.testBit 0 ∧
            a.val.testBit 1 = v0.val.testBit 1 ∧
            a.val.testBit 2 = v0.val.testBit 2 ∧
            a.val.testBit 3 = v0.val.testBit 3) := by
          rintro ⟨b0, b1, b2, b3⟩
          exact hmodne (mod16_eq_of_testBits a.val v0.val b0 b1 b2 b3)
        have htags0 : tags ⟨0, by decide⟩ (a.val / 16) = true := by simp only [tags, dif_pos hex]
        have htags1 : tags ⟨1, by decide⟩ (a.val / 16) = v0.val.testBit 0 := by simp only [tags, dif_pos hex, v0]
        have htags2 : tags ⟨2, by decide⟩ (a.val / 16) = v0.val.testBit 1 := by simp only [tags, dif_pos hex, v0]
        have htags3 : tags ⟨3, by decide⟩ (a.val / 16) = v0.val.testBit 2 := by simp only [tags, dif_pos hex, v0]
        have htags4 : tags ⟨4, by decide⟩ (a.val / 16) = v0.val.testBit 3 := by simp only [tags, dif_pos hex, v0]
        rw [htags0, htags1, htags2, htags3, htags4]
        have hfl : ((((true && decide (a.val.testBit 0 = v0.val.testBit 0)) &&
            decide (a.val.testBit 1 = v0.val.testBit 1)) &&
            decide (a.val.testBit 2 = v0.val.testBit 2)) &&
            decide (a.val.testBit 3 = v0.val.testBit 3)) = false :=
          Bool.eq_false_iff.mpr (fun htr' => by
            simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at htr'
            exact hnotall ⟨htr'.1.1.1, htr'.1.1.2, htr'.1.2, htr'.2⟩)
        rw [hfl, Bool.xor_false, hxy]
      · have htags0 : tags ⟨0, by decide⟩ (a.val / 16) = false := by simp only [tags, dif_neg hex]
        rw [htags0]
        simp only [Bool.false_and, Bool.xor_false, hxy]
    · have hex : ∃ v : Fin k, v.val / 16 = a.val / 16 ∧ x v ≠ y v := ⟨a, rfl, hxy⟩
      let v0 := Classical.choose hex
      have hv0 : v0.val / 16 = a.val / 16 ∧ x v0 ≠ y v0 := Classical.choose_spec hex
      have hcard := hnear (a.val / 16)
      have hv0_eq : v0 = a := by
        by_contra hne
        have hgt : 1 < ((Finset.univ : Finset (Fin k)).filter
            (fun u => u.val / 16 = a.val / 16 ∧ x u ≠ y u)).card :=
          Finset.one_lt_card.mpr
            ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩,
              a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hxy⟩, hne⟩
        omega
      have htags0 : tags ⟨0, by decide⟩ (a.val / 16) = true := by simp only [tags, dif_pos hex]
      have htags1 : tags ⟨1, by decide⟩ (a.val / 16) = a.val.testBit 0 := by
        simp only [tags, dif_pos hex]; exact congrArg (fun u => u.val.testBit 0) hv0_eq
      have htags2 : tags ⟨2, by decide⟩ (a.val / 16) = a.val.testBit 1 := by
        simp only [tags, dif_pos hex]; exact congrArg (fun u => u.val.testBit 1) hv0_eq
      have htags3 : tags ⟨3, by decide⟩ (a.val / 16) = a.val.testBit 2 := by
        simp only [tags, dif_pos hex]; exact congrArg (fun u => u.val.testBit 2) hv0_eq
      have htags4 : tags ⟨4, by decide⟩ (a.val / 16) = a.val.testBit 3 := by
        simp only [tags, dif_pos hex]; exact congrArg (fun u => u.val.testBit 3) hv0_eq
      rw [htags0, htags1, htags2, htags3, htags4]
      simp only [decide_true, Bool.and_true]
      cases hx : x a <;> cases hy : y a
      · exact (hxy (hx.trans hy.symm)).elim
      · rfl
      · rfl
      · exact (hxy (hx.trans hy.symm)).elim

end PEqualNP.Outside.L_lib_1728_aux

open PEqualNP.Outside.L_lib_1728_aux in
theorem PEqualNP.Outside.L_lib_1728 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ K : Nat, ∀ k t : Nat, K ≤ k → 2^(t-1) < k → k ≤ 2^t →
  let s := 3*k/(2*t)
  let raw := fun a : Fin k => List.ofFn (fun j : Fin t => a.val.testBit j.val) ++ [false,true]
  let legal := fun C : PEqualNP.CircuitLowerBounds.Circuit =>
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C
  let atWire := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (i : Fin (t+2+C.size))
      (a : Fin k) => (C.wires (raw a)).getD i.val false
  let joined := fun (f g : Fin k → Bool) =>
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, legal C ∧ C.size ≤ s ∧
      ∃ i j, atWire C i = f ∧ atWire C j = g
  let near := fun x y : Fin k → Bool => ∀ b : Nat,
    ((Finset.univ : Finset (Fin k)).filter
      (fun u => u.val / 16 = b ∧ x u ≠ y u)).card ≤ 1
  ∀ x y, near x y → joined x y := by
  refine ⟨2 ^ 4096, fun k t hkK hlow hhi x y hnear => ?_⟩
  have ht4096 : 4096 ≤ t := le_of_two_pow_le (le_trans hkK hhi)
  refine L_lib_1728_core k t ht4096 hlow hhi x y (fun b => ?_)
  have hb := hnear b
  convert hb using 2
  ext u; simp
