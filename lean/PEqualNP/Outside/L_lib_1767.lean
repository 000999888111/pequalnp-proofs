import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1767

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

private def nearProp (k : Nat) (x y : Fin (2 ^ k)) : Prop :=
  ∀ b : Nat,
    ((Finset.univ : Finset (Fin k)).filter (fun i =>
      i.val / 16 = b ∧ x.val.testBit i.val ≠ y.val.testBit i.val)).card ≤ 1

private def nearBool (k : Nat) (x y : Fin (2 ^ k)) : Bool :=
  decide (∀ b : Fin k,
    ((Finset.univ : Finset (Fin k)).filter (fun i =>
      i.val / 16 = b.val ∧ x.val.testBit i.val ≠ y.val.testBit i.val)).card ≤ 1)

private lemma nearBool_eq_true_iff (k : Nat) (x y : Fin (2 ^ k)) :
    nearBool k x y = true ↔ nearProp k x y := by
  unfold nearBool nearProp
  simp only [decide_eq_true_eq]
  constructor
  · intro h b
    by_cases hb : b < k
    · exact h ⟨b, hb⟩
    · have hemp : ((Finset.univ : Finset (Fin k)).filter (fun i =>
          i.val / 16 = b ∧ x.val.testBit i.val ≠ y.val.testBit i.val)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ hi
        have hlt : i.val / 16 ≤ i.val := Nat.div_le_self i.val 16
        omega
      rw [hemp]
      simp
  · intro h b
    exact h b.val

private structure Builder where
  nIn : Nat
  gates : List Gate

private def Builder.ok (b : Builder) : Prop :=
  (∀ g ∈ b.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
  (∀ j < b.gates.length, ∀ i ∈ (b.gates.getD j ⟨GateOp.or, []⟩).inputs, i < b.nIn + j)

private def Builder.wires (b : Builder) (inp : List Bool) : List Bool :=
  Circuit.wires ⟨b.gates, 0⟩ inp

private lemma foldl_wires_length (gs : List Gate) (acc : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) acc).length =
    acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, List.length_append, List.length_singleton]
    omega

private lemma foldl_wires_getD_lt (gs : List Gate) (acc : List Bool) (w : Nat) (hw : w < acc.length) :
    (gs.foldl (fun ws g => ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]) acc).getD w false =
    acc.getD w false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hw' : w < (acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]).length := by
      rw [List.length_append, List.length_singleton]
      omega
    rw [ih _ hw']
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hw]

private lemma builder_wires_length (b : Builder) (inp : List Bool) (hin : inp.length = b.nIn) :
    (b.wires inp).length = b.nIn + b.gates.length := by
  unfold Builder.wires Circuit.wires
  rw [foldl_wires_length, hin]

private lemma builder_wires_input (b : Builder) (inp : List Bool) (w : Nat) (hw : w < inp.length) :
    (b.wires inp).getD w false = inp.getD w false := by
  unfold Builder.wires Circuit.wires
  exact foldl_wires_getD_lt b.gates inp w hw

private def Builder.push (b : Builder) (op : GateOp) (ins : List Nat) : Builder × Nat :=
  (⟨b.nIn, b.gates ++ [⟨op, ins⟩]⟩, b.nIn + b.gates.length)

private lemma builder_push_ok (b : Builder) (op : GateOp) (ins : List Nat)
    (hok : b.ok) (hop : op = GateOp.and ∨ op = GateOp.or) (hlen : ins.length ≤ 2)
    (hins : ∀ i ∈ ins, i < b.nIn + b.gates.length) :
    (b.push op ins).1.ok := by
  rcases hok with ⟨hm, hr⟩
  refine ⟨?_, ?_⟩
  · intro g hg
    simp only [Builder.push, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact hm g hg
    · exact ⟨hop, hlen⟩
  · intro j hj i hi
    simp only [Builder.push, List.length_append, List.length_singleton] at hj
    by_cases hlt : j < b.gates.length
    · have hget : (b.gates ++ [Gate.mk op ins]).getD j (Gate.mk GateOp.or []) =
          b.gates.getD j (Gate.mk GateOp.or []) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      dsimp only [Builder.push] at hi
      rw [hget] at hi
      exact hr j hlt i hi
    · have hjeq : j = b.gates.length := by omega
      subst hjeq
      have hget : (b.gates ++ [Gate.mk op ins]).getD b.gates.length (Gate.mk GateOp.or []) =
          Gate.mk op ins := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      dsimp only [Builder.push] at hi
      rw [hget] at hi
      exact hins i hi

private lemma builder_push_wires_old (b : Builder) (op : GateOp) (ins : List Nat)
    (inp : List Bool) (hin : inp.length = b.nIn) (w : Nat) (hw : w < b.nIn + b.gates.length) :
    ((b.push op ins).1.wires inp).getD w false = (b.wires inp).getD w false := by
  unfold Builder.wires Circuit.wires Builder.push
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (b.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) inp).length =
      b.nIn + b.gates.length := by
    rw [foldl_wires_length, hin]
  have hw' : w < (b.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) inp).length := by
    omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hw']

private lemma builder_push_wires_new (b : Builder) (op : GateOp) (ins : List Nat)
    (inp : List Bool) (hin : inp.length = b.nIn) :
    ((b.push op ins).1.wires inp).getD (b.push op ins).2 false =
    op.eval (ins.map fun i => (b.wires inp).getD i false) := by
  unfold Builder.wires Circuit.wires Builder.push
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (b.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) inp).length =
      b.nIn + b.gates.length := by
    rw [foldl_wires_length, hin]
  simp only [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private def Builder.extends (b₁ b₂ : Builder) : Prop :=
  b₁.nIn = b₂.nIn ∧ ∃ extra : List Gate, b₂.gates = b₁.gates ++ extra

private lemma builder_extends_refl (b : Builder) : b.extends b :=
  ⟨rfl, [], by simp⟩

private lemma builder_extends_trans {b₁ b₂ b₃ : Builder}
    (h12 : b₁.extends b₂) (h23 : b₂.extends b₃) : b₁.extends b₃ := by
  rcases h12 with ⟨hn12, e1, hg12⟩
  rcases h23 with ⟨hn23, e2, hg23⟩
  exact ⟨hn12.trans hn23, e1 ++ e2, by rw [hg23, hg12, List.append_assoc]⟩

private lemma builder_push_extends (b : Builder) (op : GateOp) (ins : List Nat) :
    b.extends (b.push op ins).1 :=
  ⟨rfl, [⟨op, ins⟩], rfl⟩

private lemma builder_extends_wires {b₁ b₂ : Builder} (hext : b₁.extends b₂)
    (inp : List Bool) (hin : inp.length = b₁.nIn) (w : Nat) (hw : w < b₁.nIn + b₁.gates.length) :
    (b₂.wires inp).getD w false = (b₁.wires inp).getD w false := by
  rcases hext with ⟨hn, extra, hg⟩
  unfold Builder.wires Circuit.wires
  rw [hg, List.foldl_append]
  have hlen : (b₁.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) inp).length =
      b₁.nIn + b₁.gates.length := by
    rw [foldl_wires_length, hin]
  exact foldl_wires_getD_lt extra _ w (by omega)

private lemma builder_extends_len_le {b₁ b₂ : Builder} (hext : b₁.extends b₂) :
    b₁.gates.length ≤ b₂.gates.length := by
  rcases hext with ⟨_, extra, hg⟩
  rw [hg, List.length_append]
  omega

private def orList (b : Builder) : List Nat → Builder × Nat
  | [] => (b, 0)
  | [w] => (b, w)
  | w :: w' :: ws =>
    let r := orList b (w' :: ws)
    r.1.push GateOp.or [w, r.2]

private lemma orList_spec (b : Builder) (ws : List Nat) (hne : ws ≠ [])
    (hok : b.ok) (hws : ∀ w ∈ ws, w < b.nIn + b.gates.length) :
    (orList b ws).1.ok ∧
    b.extends (orList b ws).1 ∧
    (orList b ws).1.gates.length = b.gates.length + (ws.length - 1) ∧
    (orList b ws).2 < (orList b ws).1.nIn + (orList b ws).1.gates.length ∧
    ∀ (inp : List Bool), inp.length = b.nIn →
      ((orList b ws).1.wires inp).getD (orList b ws).2 false =
      ws.any (fun w => (b.wires inp).getD w false) := by
  induction ws generalizing b with
  | nil => exact absurd rfl hne
  | cons w tail ih =>
    cases tail with
    | nil =>
      refine ⟨hok, builder_extends_refl b, by simp [orList], ?_, ?_⟩
      · simpa [orList] using hws w (List.mem_cons_self ..)
      · intro inp _
        simp [orList]
    | cons w' rest =>
      have hne' : w' :: rest ≠ [] := List.cons_ne_nil _ _
      have hws' : ∀ u ∈ w' :: rest, u < b.nIn + b.gates.length :=
        fun u hu => hws u (List.mem_cons_of_mem w hu)
      rcases ih b hne' hok hws' with ⟨hok1, hext1, hlen1, hlt1, heval1⟩
      have hn1 : (orList b (w' :: rest)).1.nIn = b.nIn := hext1.1.symm
      have hw_lt1 : w < (orList b (w' :: rest)).1.nIn + (orList b (w' :: rest)).1.gates.length := by
        have := builder_extends_len_le hext1
        have hw0 := hws w (List.mem_cons_self ..)
        omega
      have hok2 : (orList b (w :: w' :: rest)).1.ok := by
        unfold orList
        refine builder_push_ok _ GateOp.or _ hok1 (Or.inr rfl) (by simp) ?_
        intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · exact hw_lt1
        · exact hlt1
      have hext2 : b.extends (orList b (w :: w' :: rest)).1 :=
        builder_extends_trans hext1 (builder_push_extends _ _ _)
      have hlen2 : (orList b (w :: w' :: rest)).1.gates.length =
          b.gates.length + ((w :: w' :: rest).length - 1) := by
        dsimp only [orList, Builder.push]
        rw [List.length_append, List.length_singleton, hlen1]
        simp only [List.length_cons]
        omega
      have hlt2 : (orList b (w :: w' :: rest)).2 <
          (orList b (w :: w' :: rest)).1.nIn + (orList b (w :: w' :: rest)).1.gates.length := by
        dsimp only [orList, Builder.push]
        rw [List.length_append, List.length_singleton]
        omega
      refine ⟨hok2, hext2, hlen2, hlt2, ?_⟩
      intro inp hin
      dsimp only [orList]
      rw [builder_push_wires_new _ GateOp.or _ inp (by rw [hn1]; exact hin)]
      simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq,
        Bool.or_false]
      rw [builder_extends_wires hext1 inp hin w (hws w (List.mem_cons_self ..)),
        heval1 inp hin]
      rfl

private def andList (b : Builder) : List Nat → Builder × Nat
  | [] => (b, 0)
  | [w] => (b, w)
  | w :: w' :: ws =>
    let r := andList b (w' :: ws)
    r.1.push GateOp.and [w, r.2]

private lemma andList_spec (b : Builder) (ws : List Nat) (hne : ws ≠ [])
    (hok : b.ok) (hws : ∀ w ∈ ws, w < b.nIn + b.gates.length) :
    (andList b ws).1.ok ∧
    b.extends (andList b ws).1 ∧
    (andList b ws).1.gates.length = b.gates.length + (ws.length - 1) ∧
    (andList b ws).2 < (andList b ws).1.nIn + (andList b ws).1.gates.length ∧
    ∀ (inp : List Bool), inp.length = b.nIn →
      ((andList b ws).1.wires inp).getD (andList b ws).2 false =
      ws.all (fun w => (b.wires inp).getD w false) := by
  induction ws generalizing b with
  | nil => exact absurd rfl hne
  | cons w tail ih =>
    cases tail with
    | nil =>
      refine ⟨hok, builder_extends_refl b, by simp [andList], ?_, ?_⟩
      · simpa [andList] using hws w (List.mem_cons_self ..)
      · intro inp _
        simp [andList]
    | cons w' rest =>
      have hne' : w' :: rest ≠ [] := List.cons_ne_nil _ _
      have hws' : ∀ u ∈ w' :: rest, u < b.nIn + b.gates.length :=
        fun u hu => hws u (List.mem_cons_of_mem w hu)
      rcases ih b hne' hok hws' with ⟨hok1, hext1, hlen1, hlt1, heval1⟩
      have hn1 : (andList b (w' :: rest)).1.nIn = b.nIn := hext1.1.symm
      have hw_lt1 : w < (andList b (w' :: rest)).1.nIn + (andList b (w' :: rest)).1.gates.length := by
        have := builder_extends_len_le hext1
        have hw0 := hws w (List.mem_cons_self ..)
        omega
      have hok2 : (andList b (w :: w' :: rest)).1.ok := by
        unfold andList
        refine builder_push_ok _ GateOp.and _ hok1 (Or.inl rfl) (by simp) ?_
        intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · exact hw_lt1
        · exact hlt1
      have hext2 : b.extends (andList b (w :: w' :: rest)).1 :=
        builder_extends_trans hext1 (builder_push_extends _ _ _)
      have hlen2 : (andList b (w :: w' :: rest)).1.gates.length =
          b.gates.length + ((w :: w' :: rest).length - 1) := by
        dsimp only [andList, Builder.push]
        rw [List.length_append, List.length_singleton, hlen1]
        simp only [List.length_cons]
        omega
      have hlt2 : (andList b (w :: w' :: rest)).2 <
          (andList b (w :: w' :: rest)).1.nIn + (andList b (w :: w' :: rest)).1.gates.length := by
        dsimp only [andList, Builder.push]
        rw [List.length_append, List.length_singleton]
        omega
      refine ⟨hok2, hext2, hlen2, hlt2, ?_⟩
      intro inp hin
      dsimp only [andList]
      rw [builder_push_wires_new _ GateOp.and _ inp (by rw [hn1]; exact hin)]
      simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq,
        Bool.and_true]
      rw [builder_extends_wires hext1 inp hin w (hws w (List.mem_cons_self ..)),
        heval1 inp hin]
      rfl

private def zipOr (b : Builder) : List Nat → List Nat → Builder × List Nat
  | [], _ => (b, [])
  | _, [] => (b, [])
  | a :: as, c :: cs =>
    let r := b.push GateOp.or [a, c]
    let r2 := zipOr r.1 as cs
    (r2.1, r.2 :: r2.2)

private lemma zipOr_spec (b : Builder) (ls us : List Nat) (hEq : ls.length = us.length)
    (hok : b.ok) (hls : ∀ w ∈ ls, w < b.nIn + b.gates.length)
    (hus : ∀ w ∈ us, w < b.nIn + b.gates.length) :
    (zipOr b ls us).1.ok ∧
    b.extends (zipOr b ls us).1 ∧
    (zipOr b ls us).1.gates.length = b.gates.length + ls.length ∧
    (zipOr b ls us).2.length = ls.length ∧
    (∀ w ∈ (zipOr b ls us).2, w < (zipOr b ls us).1.nIn + (zipOr b ls us).1.gates.length) ∧
    ∀ (inp : List Bool), inp.length = b.nIn → ∀ j < ls.length,
      ((zipOr b ls us).1.wires inp).getD ((zipOr b ls us).2.getD j 0) false =
      ((b.wires inp).getD (ls.getD j 0) false || (b.wires inp).getD (us.getD j 0) false) := by
  induction ls generalizing b us with
  | nil =>
    cases us with
    | nil =>
      refine ⟨hok, builder_extends_refl b, by simp [zipOr], by simp [zipOr], ?_, ?_⟩
      · intro w hw; simp [zipOr] at hw
      · intro _ _ j hj; simp at hj
    | cons _ _ => simp at hEq
  | cons a as ih =>
    cases us with
    | nil => simp at hEq
    | cons c cs =>
      simp only [List.length_cons, Nat.succ.injEq] at hEq
      have hok1 : (b.push GateOp.or [a, c]).1.ok := by
        refine builder_push_ok b GateOp.or [a, c] hok (Or.inr rfl) (by simp) ?_
        intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with h1 | h2
        · rw [h1]; exact hls a (List.mem_cons_self ..)
        · rw [h2]; exact hus c (List.mem_cons_self ..)
      have hext1 : b.extends (b.push GateOp.or [a, c]).1 := builder_push_extends b GateOp.or [a, c]
      have hlen1 : (b.push GateOp.or [a, c]).1.gates.length = b.gates.length + 1 := by
        simp [Builder.push]
      have has1 : ∀ w ∈ as, w < (b.push GateOp.or [a, c]).1.nIn + (b.push GateOp.or [a, c]).1.gates.length := by
        intro w hw; have := hls w (List.mem_cons_of_mem a hw); rw [← hext1.1, hlen1]; omega
      have hcs1 : ∀ w ∈ cs, w < (b.push GateOp.or [a, c]).1.nIn + (b.push GateOp.or [a, c]).1.gates.length := by
        intro w hw; have := hus w (List.mem_cons_of_mem c hw); rw [← hext1.1, hlen1]; omega
      rcases ih (b.push GateOp.or [a, c]).1 cs hEq hok1 has1 hcs1 with
        ⟨hok2, hext2, hlen2, hlenOut2, hlt2, heval2⟩
      have hext12 : b.extends (zipOr b (a :: as) (c :: cs)).1 := by
        unfold zipOr
        exact builder_extends_trans hext1 hext2
      refine ⟨hok2, hext12, ?_, ?_, ?_, ?_⟩
      · simp only [zipOr, hlen2, hlen1, List.length_cons]; omega
      · simp only [zipOr, List.length_cons, hlenOut2]
      · intro w hw
        simp only [zipOr, List.mem_cons] at hw
        dsimp only [zipOr]
        rcases hw with rfl | hw
        · have h1 := builder_extends_len_le hext2
          have h2 : (b.push GateOp.or [a, c]).2 <
              (b.push GateOp.or [a, c]).1.nIn + (b.push GateOp.or [a, c]).1.gates.length := by
            simp [Builder.push]
          rw [← hext2.1]
          omega
        · exact hlt2 w hw
      · intro inp hin j hj
        cases j with
        | zero =>
          simp only [zipOr, List.getD_cons_zero]
          have hw_lt : (b.push GateOp.or [a, c]).2 <
              (b.push GateOp.or [a, c]).1.nIn + (b.push GateOp.or [a, c]).1.gates.length := by
            simp [Builder.push]
          rw [builder_extends_wires hext2 inp (by rw [← hext1.1]; exact hin) _ hw_lt]
          rw [builder_push_wires_new b GateOp.or [a, c] inp hin]
          simp [GateOp.eval]
        | succ j' =>
          simp only [zipOr, List.getD_cons_succ]
          have hj' : j' < as.length := by simp only [List.length_cons] at hj; omega
          rw [heval2 inp (by rw [← hext1.1]; exact hin) j' hj']
          have hmemA : as.getD j' 0 ∈ as := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
            exact List.getElem_mem hj'
          have hmemC : cs.getD j' 0 ∈ cs := by
            have hjc : j' < cs.length := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjc, Option.getD_some]
            exact List.getElem_mem hjc
          rw [builder_extends_wires hext1 inp hin _ (hls _ (List.mem_cons_of_mem a hmemA)),
            builder_extends_wires hext1 inp hin _ (hus _ (List.mem_cons_of_mem c hmemC))]

private def buildBitBank (b : Builder) : Nat → List Nat → Builder × List (Nat × Nat)
  | 0, _ => (b, [])
  | 1, ws => (b, [(ws.getD 0 0, ws.getD 1 0)])
  | m + 2, ws =>
    let half := 2 ^ (m + 1)
    let ls := ws.take half
    let us := ws.drop half
    let rFold := zipOr b ls us
    let rRec := buildBitBank rFold.1 (m + 1) rFold.2
    let r0 := orList rRec.1 ls
    let r1 := orList r0.1 us
    (r1.1, rRec.2 ++ [(r0.2, r1.2)])

private lemma testBit_mod_two_pow (z m i : Nat) (hi : i < m) :
    (z % 2 ^ m).testBit i = z.testBit i := by
  rw [Nat.testBit_mod_two_pow]
  simp [hi]

private lemma testBit_top_of_lt (z m : Nat) (hz : z < 2 ^ (m + 1)) :
    z.testBit m = decide (2 ^ m ≤ z) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hdiv : z / 2 ^ m < 2 := by
    have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [Nat.pow_succ]
    rw [hpow] at hz
    exact Nat.div_lt_of_lt_mul (by omega)
  by_cases hge : 2 ^ m ≤ z
  · have hq : z / 2 ^ m = 1 := by
      have h1 : 1 ≤ z / 2 ^ m := Nat.div_pos hge (Nat.two_pow_pos m)
      omega
    simp [hge, hq]
  · have hq : z / 2 ^ m = 0 := Nat.div_eq_of_lt (by omega)
    simp [hge, hq]

private lemma buildBitBank_spec (m : Nat) (hm : 1 ≤ m) (b : Builder) (ws : List Nat)
    (hlen : ws.length = 2 ^ m) (hok : b.ok)
    (hws : ∀ w ∈ ws, w < b.nIn + b.gates.length) :
    (buildBitBank b m ws).1.ok ∧
    b.extends (buildBitBank b m ws).1 ∧
    (buildBitBank b m ws).1.gates.length ≤ b.gates.length + 3 * 2 ^ m ∧
    (buildBitBank b m ws).2.length = m ∧
    (∀ p ∈ (buildBitBank b m ws).2,
      p.1 < (buildBitBank b m ws).1.nIn + (buildBitBank b m ws).1.gates.length ∧
      p.2 < (buildBitBank b m ws).1.nIn + (buildBitBank b m ws).1.gates.length) ∧
    ∀ (inp : List Bool), inp.length = b.nIn → ∀ z < 2 ^ m,
      (∀ u < 2 ^ m, (b.wires inp).getD (ws.getD u 0) false = decide (u = z)) →
      ∀ i < m,
        (((buildBitBank b m ws).1.wires inp).getD ((buildBitBank b m ws).2.getD i (0, 0)).1 false =
          !(z.testBit i)) ∧
        (((buildBitBank b m ws).1.wires inp).getD ((buildBitBank b m ws).2.getD i (0, 0)).2 false =
          z.testBit i) := by
  induction m generalizing b ws with
  | zero => omega
  | succ m' ih =>
    cases m' with
    | zero =>
      refine ⟨hok, builder_extends_refl b, by simp [buildBitBank], by simp [buildBitBank], ?_, ?_⟩
      · intro p hp
        simp only [buildBitBank, List.mem_singleton] at hp
        subst hp
        have h0 : ws.getD 0 0 ∈ ws := by
          have hlt : 0 < ws.length := by rw [hlen]; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact List.getElem_mem hlt
        have h1 : ws.getD 1 0 ∈ ws := by
          have hlt : 1 < ws.length := by rw [hlen]; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact List.getElem_mem hlt
        exact ⟨hws _ h0, hws _ h1⟩
      · intro inp _ z hz hbank i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [buildBitBank, List.getD_cons_zero]
        have h0 := hbank 0 (by omega)
        have h1 := hbank 1 (by omega)
        have hlt2 : z < 2 := by simpa using hz
        interval_cases z
        · exact ⟨by simpa using h0, by simpa using h1⟩
        · exact ⟨by simpa using h0, by simpa using h1⟩
    | succ m =>
      let half := 2 ^ (m + 1)
      let ls := ws.take half
      let us := ws.drop half
      have hpow : 2 ^ (m + 2) = half + half := by
        dsimp only [half]
        rw [Nat.pow_succ]
        omega
      have hls_len : ls.length = half := by
        dsimp only [ls]
        rw [List.length_take, hlen, hpow]
        dsimp only [half]
        omega
      have hus_len : us.length = half := by
        dsimp only [us]
        rw [List.length_drop, hlen, hpow]
        dsimp only [half]
        omega
      have hls_sub : ∀ w ∈ ls, w < b.nIn + b.gates.length :=
        fun w hw => hws w (List.mem_of_mem_take hw)
      have hus_sub : ∀ w ∈ us, w < b.nIn + b.gates.length :=
        fun w hw => hws w (List.mem_of_mem_drop hw)
      rcases zipOr_spec b ls us (hls_len.trans hus_len.symm) hok hls_sub hus_sub with
        ⟨hokF, hextF, hlenF, hlenOutF, hltF, hevalF⟩
      have hlenOutF' : (zipOr b ls us).2.length = 2 ^ (m + 1) := by rw [hlenOutF, hls_len]
      rcases ih (by omega) (zipOr b ls us).1 (zipOr b ls us).2 hlenOutF' hokF hltF with
        ⟨hokR, hextR, hlenR, hlenOutR, hltR, hevalR⟩
      have hextFR : b.extends (buildBitBank (zipOr b ls us).1 (m + 1) (zipOr b ls us).2).1 :=
        builder_extends_trans hextF hextR
      have hls_ne : ls ≠ [] := by
        intro h; have h1 := congrArg List.length h; rw [hls_len] at h1
        have h2 : 0 < half := Nat.two_pow_pos (m + 1)
        simp only [List.length_nil] at h1; omega
      have hus_ne : us ≠ [] := by
        intro h; have h1 := congrArg List.length h; rw [hus_len] at h1
        have h2 : 0 < half := Nat.two_pow_pos (m + 1)
        simp only [List.length_nil] at h1; omega
      have hls_R : ∀ w ∈ ls, w < (buildBitBank (zipOr b ls us).1 (m + 1) (zipOr b ls us).2).1.nIn +
          (buildBitBank (zipOr b ls us).1 (m + 1) (zipOr b ls us).2).1.gates.length := by
        intro w hw; have h1 := hls_sub w hw; have h2 := builder_extends_len_le hextFR; rw [← hextFR.1]; omega
      rcases orList_spec _ ls hls_ne hokR hls_R with ⟨hok0, hext0, hlen0, hlt0, heval0⟩
      have hextFR0 : b.extends (orList (buildBitBank (zipOr b ls us).1 (m + 1) (zipOr b ls us).2).1 ls).1 :=
        builder_extends_trans hextFR hext0
      have hus_0 : ∀ w ∈ us, w < (orList (buildBitBank (zipOr b ls us).1 (m + 1) (zipOr b ls us).2).1 ls).1.nIn +
          (orList (buildBitBank (zipOr b ls us).1 (m + 1) (zipOr b ls us).2).1 ls).1.gates.length := by
        intro w hw; have h1 := hus_sub w hw; have h2 := builder_extends_len_le hextFR0; rw [← hextFR0.1]; omega
      rcases orList_spec _ us hus_ne hok0 hus_0 with ⟨hok1, hext1, hlen1, hlt1, heval1⟩
      have hextAll : b.extends (buildBitBank b (m + 2) ws).1 := by
        unfold buildBitBank
        exact builder_extends_trans hextFR0 hext1
      refine ⟨hok1, hextAll, ?_, ?_, ?_, ?_⟩
      · dsimp only [buildBitBank]
        rw [hlen1, hlen0, hls_len, hus_len]
        have hlenF' : (zipOr b ls us).1.gates.length = b.gates.length + half := by
          rw [hlenF, hls_len]
        have hhalf_pos : 1 ≤ half := Nat.two_pow_pos (m + 1)
        dsimp only [half] at hlenR hlenF' hhalf_pos hpow ⊢
        omega
      · dsimp only [buildBitBank]
        rw [List.length_append, hlenOutR, List.length_singleton]
      · intro p hp
        dsimp only [buildBitBank] at hp ⊢
        rw [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · rcases hltR p hp with ⟨h1, h2⟩
          have he01 := builder_extends_trans hext0 hext1
          have hle := builder_extends_len_le he01
          have hnEq := he01.1
          dsimp only [ls, us, half] at h1 h2 hle hnEq ⊢
          omega
        · have hle := builder_extends_len_le hext1
          have hnEq := hext1.1
          dsimp only [ls, us, half] at hle hnEq hlt0 hlt1 ⊢
          exact ⟨by omega, hlt1⟩
      · intro inp hin z hz hbank i hi
        dsimp only [buildBitBank]
        have he01 := builder_extends_trans hext0 hext1
        by_cases hilt : i < m + 1
        · have hget_pair : ((buildBitBank (zipOr b ls us).1 (m + 1) (zipOr b ls us).2).2 ++
              [((orList (buildBitBank (zipOr b ls us).1 (m + 1) (zipOr b ls us).2).1 ls).2,
                (orList (orList (buildBitBank (zipOr b ls us).1 (m + 1) (zipOr b ls us).2).1 ls).1 us).2)]).getD
              i (0, 0) =
              (buildBitBank (zipOr b ls us).1 (m + 1) (zipOr b ls us).2).2.getD i (0, 0) := by
            have hltL : i < (buildBitBank (zipOr b ls us).1 (m + 1) (zipOr b ls us).2).2.length := by
              rw [hlenOutR]; exact hilt
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hltL]
          rw [hget_pair]
          have hmemP : (buildBitBank (zipOr b ls us).1 (m + 1) (zipOr b ls us).2).2.getD i (0, 0) ∈
              (buildBitBank (zipOr b ls us).1 (m + 1) (zipOr b ls us).2).2 := by
            have hltL : i < (buildBitBank (zipOr b ls us).1 (m + 1) (zipOr b ls us).2).2.length := by
              rw [hlenOutR]; exact hilt
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltL, Option.getD_some]
            exact List.getElem_mem hltL
          have hp_lt := hltR _ hmemP
          rw [builder_extends_wires he01 inp (by rw [← hextFR.1]; exact hin) _ hp_lt.1,
            builder_extends_wires he01 inp (by rw [← hextFR.1]; exact hin) _ hp_lt.2]
          have hzmod : z % 2 ^ (m + 1) < 2 ^ (m + 1) := Nat.mod_lt z (Nat.two_pow_pos (m + 1))
          have hfold_bank : ∀ u < 2 ^ (m + 1),
              ((zipOr b ls us).1.wires inp).getD ((zipOr b ls us).2.getD u 0) false =
              decide (u = z % 2 ^ (m + 1)) := by
            intro u hu
            have huH : u < half := hu
            have huL : u < ls.length := by rw [hls_len]; exact huH
            rw [hevalF inp hin u huL]
            have hgetL : ls.getD u 0 = ws.getD u 0 := by
              simp only [ls, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt huH]
            have hgetU : us.getD u 0 = ws.getD (half + u) 0 := by
              simp only [us, List.getD_eq_getElem?_getD, List.getElem?_drop]
            rw [hgetL, hgetU, hbank u (by omega), hbank (half + u) (by omega)]
            by_cases hge : half ≤ z
            · have hmod : z % half = z - half := by
                have hz2 : z < half + half := by rw [← hpow]; exact hz
                have : z = half + (z - half) := by omega
                conv_lhs => rw [this]
                rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              have hne1 : u ≠ z := by omega
              have heq2 : half + u = z ↔ u = z % half := by rw [hmod]; omega
              change (decide (u = z) || decide (half + u = z)) = decide (u = z % half)
              simp [hne1, heq2]
            · have hmod : z % half = z := Nat.mod_eq_of_lt (by omega)
              have hne2 : half + u ≠ z := by omega
              change (decide (u = z) || decide (half + u = z)) = decide (u = z % half)
              simp [hmod, hne2]
          have hres := hevalR inp (by rw [← hextF.1]; exact hin) (z % 2 ^ (m + 1)) hzmod hfold_bank i hilt
          rw [testBit_mod_two_pow z (m + 1) i hilt] at hres
          exact hres
        · have hieq : i = m + 1 := by omega
          subst hieq
          have hget_pair : ((buildBitBank (zipOr b ls us).1 (m + 1) (zipOr b ls us).2).2 ++
              [((orList (buildBitBank (zipOr b ls us).1 (m + 1) (zipOr b ls us).2).1 ls).2,
                (orList (orList (buildBitBank (zipOr b ls us).1 (m + 1) (zipOr b ls us).2).1 ls).1 us).2)]).getD
              (m + 1) (0, 0) =
              ((orList (buildBitBank (zipOr b ls us).1 (m + 1) (zipOr b ls us).2).1 ls).2,
               (orList (orList (buildBitBank (zipOr b ls us).1 (m + 1) (zipOr b ls us).2).1 ls).1 us).2) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlenOutR]),
              hlenOutR, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [hget_pair]
          rw [builder_extends_wires hext1 inp (by rw [← hextFR0.1]; exact hin) _ hlt0]
          rw [heval0 inp (by rw [← hextFR.1]; exact hin),
            heval1 inp (by rw [← hextFR0.1]; exact hin)]
          have htop : z.testBit (m + 1) = decide (half ≤ z) := testBit_top_of_lt z (m + 1) hz
          rw [htop]
          constructor
          · have hLany : ls.any (fun w =>
                ((buildBitBank (zipOr b ls us).1 (m + 1) (zipOr b ls us).2).1.wires inp).getD w false) =
                decide (z < half) := by
              rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
              constructor
              · rintro ⟨w, hwL, hval⟩
                rw [builder_extends_wires hextFR inp hin w (hls_sub w hwL)] at hval
                rcases List.mem_iff_getElem.mp hwL with ⟨u, hu, rfl⟩
                have huH : u < half := by rw [hls_len] at hu; exact hu
                have hget : ls[u] = ws.getD u 0 := by
                  simp only [ls, List.getD_eq_getElem?_getD, List.getElem_take]
                  have huW : u < ws.length := by rw [hlen, hpow]; omega
                  rw [List.getElem?_eq_getElem huW, Option.getD_some]
                rw [hget, hbank u (by omega)] at hval
                have : u = z := of_decide_eq_true hval
                omega
              · intro hzL
                have hu : z < ls.length := by rw [hls_len]; exact hzL
                refine ⟨ls[z], List.getElem_mem hu, ?_⟩
                rw [builder_extends_wires hextFR inp hin _ (hls_sub _ (List.getElem_mem hu))]
                have hget : ls[z] = ws.getD z 0 := by
                  simp only [ls, List.getD_eq_getElem?_getD, List.getElem_take]
                  have hzW : z < ws.length := by rw [hlen, hpow]; omega
                  rw [List.getElem?_eq_getElem hzW, Option.getD_some]
                rw [hget, hbank z (by omega)]
                simp
            rw [hLany]
            by_cases hge : half ≤ z
            · have hnl : ¬ (z < half) := Nat.not_lt.mpr hge
              simp [hge, hnl]
            · have hlt : z < half := Nat.lt_of_not_ge hge
              simp [hge, hlt]
          · have hUany : us.any (fun w =>
                ((orList (buildBitBank (zipOr b ls us).1 (m + 1) (zipOr b ls us).2).1 ls).1.wires inp).getD w false) =
                decide (half ≤ z) := by
              rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
              constructor
              · rintro ⟨w, hwU, hval⟩
                rw [builder_extends_wires hextFR0 inp hin w (hus_sub w hwU)] at hval
                rcases List.mem_iff_getElem.mp hwU with ⟨u, hu, rfl⟩
                have huH : u < half := by rw [hus_len] at hu; exact hu
                have hget : us[u] = ws.getD (half + u) 0 := by
                  simp only [us, List.getD_eq_getElem?_getD, List.getElem_drop]
                  have huW : half + u < ws.length := by rw [hlen, hpow]; omega
                  rw [List.getElem?_eq_getElem huW, Option.getD_some]
                rw [hget, hbank (half + u) (by omega)] at hval
                have : half + u = z := of_decide_eq_true hval
                omega
              · intro hzU
                have hu : z - half < us.length := by rw [hus_len]; omega
                refine ⟨us[z - half], List.getElem_mem hu, ?_⟩
                rw [builder_extends_wires hextFR0 inp hin _ (hus_sub _ (List.getElem_mem hu))]
                have hget : us[z - half] = ws.getD z 0 := by
                  have hzW : z < ws.length := by rw [hlen, hpow]; omega
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hzW, Option.getD_some]
                  dsimp only [us]
                  rw [List.getElem_drop]
                  congr 1
                  omega
                rw [hget, hbank z (by omega)]
                simp
            exact hUany

private def buildEqs (b : Builder) : List (Nat × Nat) → List (Nat × Nat) → Builder × List Nat
  | [], _ => (b, [])
  | _, [] => (b, [])
  | (x0, x1) :: xs, (y0, y1) :: ys =>
    let r0 := b.push GateOp.and [x0, y0]
    let r1 := r0.1.push GateOp.and [x1, y1]
    let r2 := r1.1.push GateOp.or [r0.2, r1.2]
    let rRec := buildEqs r2.1 xs ys
    (rRec.1, r2.2 :: rRec.2)

private lemma buildEqs_spec (b : Builder) (xs ys : List (Nat × Nat)) (hEq : xs.length = ys.length)
    (hok : b.ok)
    (hxs : ∀ p ∈ xs, p.1 < b.nIn + b.gates.length ∧ p.2 < b.nIn + b.gates.length)
    (hys : ∀ p ∈ ys, p.1 < b.nIn + b.gates.length ∧ p.2 < b.nIn + b.gates.length) :
    (buildEqs b xs ys).1.ok ∧
    b.extends (buildEqs b xs ys).1 ∧
    (buildEqs b xs ys).1.gates.length = b.gates.length + 3 * xs.length ∧
    (buildEqs b xs ys).2.length = xs.length ∧
    (∀ w ∈ (buildEqs b xs ys).2, w < (buildEqs b xs ys).1.nIn + (buildEqs b xs ys).1.gates.length) ∧
    ∀ (inp : List Bool), inp.length = b.nIn → ∀ i < xs.length,
      ((buildEqs b xs ys).1.wires inp).getD ((buildEqs b xs ys).2.getD i 0) false =
      (((b.wires inp).getD (xs.getD i (0, 0)).1 false && (b.wires inp).getD (ys.getD i (0, 0)).1 false) ||
       ((b.wires inp).getD (xs.getD i (0, 0)).2 false && (b.wires inp).getD (ys.getD i (0, 0)).2 false)) := by
  induction xs generalizing b ys with
  | nil =>
    cases ys with
    | nil =>
      refine ⟨hok, builder_extends_refl b, by simp [buildEqs], by simp [buildEqs], ?_, ?_⟩
      · intro w hw; simp [buildEqs] at hw
      · intro _ _ i hi; simp at hi
    | cons _ _ => simp at hEq
  | cons px xs ih =>
    cases ys with
    | nil => simp at hEq
    | cons py ys =>
      rcases px with ⟨x0, x1⟩
      rcases py with ⟨y0, y1⟩
      simp only [List.length_cons, Nat.succ.injEq] at hEq
      have hx0 := (hxs (x0, x1) (List.mem_cons_self ..)).1
      have hx1 := (hxs (x0, x1) (List.mem_cons_self ..)).2
      have hy0 := (hys (y0, y1) (List.mem_cons_self ..)).1
      have hy1 := (hys (y0, y1) (List.mem_cons_self ..)).2
      let r0 := b.push GateOp.and [x0, y0]
      let r1 := r0.1.push GateOp.and [x1, y1]
      let r2 := r1.1.push GateOp.or [r0.2, r1.2]
      have hok0 : r0.1.ok := builder_push_ok b GateOp.and [x0, y0] hok (Or.inl rfl) (by simp)
        (by intro i hi; simp at hi; rcases hi with h1 | h2; rw [h1]; exact hx0; rw [h2]; exact hy0)
      have hok1 : r1.1.ok := builder_push_ok r0.1 GateOp.and [x1, y1] hok0 (Or.inl rfl) (by simp)
        (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> (simp [r0, Builder.push]; omega))
      have hok2 : r2.1.ok := builder_push_ok r1.1 GateOp.or [r0.2, r1.2] hok1 (Or.inr rfl) (by simp)
        (by
          intro i hi; simp at hi
          rcases hi with rfl | rfl
          · dsimp only [r0, r1, Builder.push]; simp only [List.length_append, List.length_singleton]; omega
          · simp [r1, Builder.push])
      have hext02 : b.extends r2.1 :=
        builder_extends_trans (builder_push_extends _ _ _)
          (builder_extends_trans (builder_push_extends _ _ _) (builder_push_extends _ _ _))
      have hlen2 : r2.1.gates.length = b.gates.length + 3 := by
        simp [r0, r1, r2, Builder.push]
      have hxs2 : ∀ p ∈ xs, p.1 < r2.1.nIn + r2.1.gates.length ∧ p.2 < r2.1.nIn + r2.1.gates.length := by
        intro p hp; have := hxs p (List.mem_cons_of_mem _ hp); rw [← hext02.1, hlen2]; omega
      have hys2 : ∀ p ∈ ys, p.1 < r2.1.nIn + r2.1.gates.length ∧ p.2 < r2.1.nIn + r2.1.gates.length := by
        intro p hp; have := hys p (List.mem_cons_of_mem _ hp); rw [← hext02.1, hlen2]; omega
      rcases ih r2.1 ys hEq hok2 hxs2 hys2 with ⟨hokR, hextR, hlenR, hlenOutR, hltR, hevalR⟩
      have hextAll : b.extends (buildEqs b ((x0, x1) :: xs) ((y0, y1) :: ys)).1 :=
        builder_extends_trans hext02 hextR
      refine ⟨hokR, hextAll, ?_, ?_, ?_, ?_⟩
      · change (buildEqs r2.1 xs ys).1.gates.length = b.gates.length + 3 * ((x0, x1) :: xs).length
        rw [hlenR, hlen2, List.length_cons]; omega
      · change (r2.2 :: (buildEqs r2.1 xs ys).2).length = ((x0, x1) :: xs).length
        rw [List.length_cons, List.length_cons, hlenOutR]
      · intro w hw
        dsimp only [buildEqs] at hw ⊢
        rw [List.mem_cons] at hw
        rcases hw with rfl | hw
        · have hle := builder_extends_len_le hextR
          have h2 : r2.2 < r2.1.nIn + r2.1.gates.length := by simp [r2, Builder.push]
          change r2.2 < (buildEqs r2.1 xs ys).1.nIn + (buildEqs r2.1 xs ys).1.gates.length
          rw [← hextR.1]
          omega
        · exact hltR w hw
      · intro inp hin i hi
        cases i with
        | zero =>
          simp only [buildEqs, List.getD_cons_zero]
          have hr2_lt : r2.2 < r2.1.nIn + r2.1.gates.length := by
            simp [r0, r1, r2, Builder.push]
          rw [builder_extends_wires hextR inp (by rw [← hext02.1]; exact hin) _ hr2_lt]
          have hin0 : inp.length = r0.1.nIn := hin
          have hin1 : inp.length = r1.1.nIn := hin
          rw [builder_push_wires_new r1.1 GateOp.or [r0.2, r1.2] inp hin1]
          simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq,
            Bool.or_false]
          have hr0_lt : r0.2 < r0.1.nIn + r0.1.gates.length := by simp [r0, Builder.push]
          rw [builder_push_wires_old r0.1 GateOp.and [x1, y1] inp hin0 r0.2 hr0_lt]
          rw [builder_push_wires_new b GateOp.and [x0, y0] inp hin]
          rw [builder_push_wires_new r0.1 GateOp.and [x1, y1] inp hin0]
          dsimp only [r0]
          simp only [List.map_cons, List.map_nil]
          rw [builder_push_wires_old b GateOp.and [x0, y0] inp hin x1 hx1,
            builder_push_wires_old b GateOp.and [x0, y0] inp hin y1 hy1]
          simp [GateOp.eval]
        | succ i' =>
          simp only [buildEqs, List.getD_cons_succ]
          have hi' : i' < xs.length := by simp only [List.length_cons] at hi; omega
          rw [hevalR inp (by rw [← hext02.1]; exact hin) i' hi']
          have hmemX : xs.getD i' (0, 0) ∈ xs := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
            exact List.getElem_mem hi'
          have hmemY : ys.getD i' (0, 0) ∈ ys := by
            have hiy : i' < ys.length := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiy, Option.getD_some]
            exact List.getElem_mem hiy
          have h1 := hxs _ (List.mem_cons_of_mem _ hmemX)
          have h2 := hys _ (List.mem_cons_of_mem _ hmemY)
          rw [builder_extends_wires hext02 inp hin _ h1.1,
            builder_extends_wires hext02 inp hin _ h1.2,
            builder_extends_wires hext02 inp hin _ h2.1,
            builder_extends_wires hext02 inp hin _ h2.2]

private def atMostOneFalse (b : Builder) (cTrue : Nat) : List Nat → Builder × Nat × Nat
  | [] => (b, cTrue, cTrue)
  | e :: es =>
    let r := atMostOneFalse b cTrue es
    let zPrev := r.2.1
    let uPrev := r.2.2
    let rZ := r.1.push GateOp.and [zPrev, e]
    let rTmp := rZ.1.push GateOp.and [uPrev, e]
    let rU := rTmp.1.push GateOp.or [zPrev, rTmp.2]
    (rU.1, rZ.2, rU.2)

private lemma atMostOneFalse_spec (b : Builder) (cTrue : Nat) (es : List Nat)
    (hok : b.ok) (hcT : cTrue < b.nIn + b.gates.length)
    (hes : ∀ e ∈ es, e < b.nIn + b.gates.length) :
    (atMostOneFalse b cTrue es).1.ok ∧
    b.extends (atMostOneFalse b cTrue es).1 ∧
    (atMostOneFalse b cTrue es).1.gates.length = b.gates.length + 3 * es.length ∧
    (atMostOneFalse b cTrue es).2.1 < (atMostOneFalse b cTrue es).1.nIn + (atMostOneFalse b cTrue es).1.gates.length ∧
    (atMostOneFalse b cTrue es).2.2 < (atMostOneFalse b cTrue es).1.nIn + (atMostOneFalse b cTrue es).1.gates.length ∧
    ∀ (inp : List Bool), inp.length = b.nIn →
      (b.wires inp).getD cTrue false = true →
      (((atMostOneFalse b cTrue es).1.wires inp).getD (atMostOneFalse b cTrue es).2.1 false =
        decide ((es.map fun e => (b.wires inp).getD e false).count false = 0)) ∧
      (((atMostOneFalse b cTrue es).1.wires inp).getD (atMostOneFalse b cTrue es).2.2 false =
        decide ((es.map fun e => (b.wires inp).getD e false).count false ≤ 1)) := by
  induction es with
  | nil =>
    refine ⟨hok, builder_extends_refl b, by simp [atMostOneFalse], hcT, hcT, ?_⟩
    intro inp _ hct
    simp only [atMostOneFalse, List.map_nil, List.count_nil, decide_true]
    exact ⟨hct, hct⟩
  | cons e es ih =>
    have hes' : ∀ w ∈ es, w < b.nIn + b.gates.length := fun w hw => hes w (List.mem_cons_of_mem e hw)
    rcases ih hes' with ⟨hokR, hextR, hlenR, hzR, huR, hevalR⟩
    let r := atMostOneFalse b cTrue es
    let zPrev := r.2.1
    let uPrev := r.2.2
    let rZ := r.1.push GateOp.and [zPrev, e]
    let rTmp := rZ.1.push GateOp.and [uPrev, e]
    let rU := rTmp.1.push GateOp.or [zPrev, rTmp.2]
    have he_lt : e < r.1.nIn + r.1.gates.length := by
      have h1 := hes e (List.mem_cons_self ..)
      have h2 := builder_extends_len_le hextR
      dsimp only [r]
      rw [← hextR.1]
      omega
    have hokZ : rZ.1.ok := builder_push_ok r.1 GateOp.and [zPrev, e] hokR (Or.inl rfl) (by simp)
      (by intro i hi; simp at hi; rcases hi with rfl | rfl; exact hzR; exact he_lt)
    have hokT : rTmp.1.ok := builder_push_ok rZ.1 GateOp.and [uPrev, e] hokZ (Or.inl rfl) (by simp)
      (by
        intro i hi; simp at hi
        rcases hi with rfl | rfl
        · dsimp only [rZ, Builder.push, r, uPrev]; simp only [List.length_append, List.length_singleton]; omega
        · dsimp only [rZ, Builder.push, r] at he_lt ⊢; simp only [List.length_append, List.length_singleton]; omega)
    have hokU : rU.1.ok := builder_push_ok rTmp.1 GateOp.or [zPrev, rTmp.2] hokT (Or.inr rfl) (by simp)
      (by
        intro i hi; simp at hi
        rcases hi with rfl | rfl
        · dsimp only [rTmp, rZ, Builder.push, r, zPrev]; simp only [List.length_append, List.length_singleton]; omega
        · dsimp only [rTmp, rZ, Builder.push, r]; simp only [List.length_append, List.length_singleton]; omega)
    have hextRU : r.1.extends rU.1 :=
      builder_extends_trans (builder_push_extends _ _ _)
        (builder_extends_trans (builder_push_extends _ _ _) (builder_push_extends _ _ _))
    refine ⟨hokU, builder_extends_trans hextR hextRU, ?_, ?_, ?_, ?_⟩
    · simp only [atMostOneFalse, Builder.push, List.length_append, List.length_cons,
        List.length_nil, hlenR]
      omega
    · simp only [atMostOneFalse, Builder.push, List.length_append, List.length_singleton]
      omega
    · simp only [atMostOneFalse, Builder.push, List.length_append, List.length_singleton]
      omega
    · intro inp hin hct
      rcases hevalR inp hin hct with ⟨hZval, hUval⟩
      have hinR : inp.length = r.1.nIn := by rw [← hextR.1]; exact hin
      have hinZ : inp.length = rZ.1.nIn := hinR
      have hinT : inp.length = rTmp.1.nIn := hinR
      have heval_e : (r.1.wires inp).getD e false = (b.wires inp).getD e false :=
        builder_extends_wires hextR inp hin e (hes e (List.mem_cons_self ..))
      have hrZ_lt : rZ.2 < rZ.1.nIn + rZ.1.gates.length := by simp [rZ, Builder.push]
      have hrZ_val : (rU.1.wires inp).getD rZ.2 false =
          ((r.1.wires inp).getD zPrev false && (r.1.wires inp).getD e false) := by
        have hextZU : rZ.1.extends rU.1 :=
          builder_extends_trans (builder_push_extends _ _ _) (builder_push_extends _ _ _)
        rw [builder_extends_wires hextZU inp hinZ rZ.2 hrZ_lt]
        rw [builder_push_wires_new r.1 GateOp.and [zPrev, e] inp hinR]
        simp [GateOp.eval]
      have hrU_val : (rU.1.wires inp).getD rU.2 false =
          ((r.1.wires inp).getD zPrev false ||
           ((r.1.wires inp).getD uPrev false && (r.1.wires inp).getD e false)) := by
        rw [builder_push_wires_new rTmp.1 GateOp.or [zPrev, rTmp.2] inp hinT]
        simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq,
          Bool.or_false]
        have hextRT : r.1.extends rTmp.1 :=
          builder_extends_trans (builder_push_extends _ _ _) (builder_push_extends _ _ _)
        rw [builder_extends_wires hextRT inp hinR zPrev hzR]
        rw [builder_push_wires_new rZ.1 GateOp.and [uPrev, e] inp hinZ]
        dsimp only [rZ]
        simp only [List.map_cons, List.map_nil]
        rw [builder_push_wires_old r.1 GateOp.and [zPrev, e] inp hinR uPrev huR,
          builder_push_wires_old r.1 GateOp.and [zPrev, e] inp hinR e he_lt]
        simp [GateOp.eval]
      change (rU.1.wires inp).getD rZ.2 false = _ ∧ (rU.1.wires inp).getD rU.2 false = _
      rw [hrZ_val, hrU_val, heval_e]
      change ((r.1.wires inp).getD r.2.1 false && (b.wires inp).getD e false) = _ ∧
        ((r.1.wires inp).getD r.2.1 false ||
          ((r.1.wires inp).getD r.2.2 false && (b.wires inp).getD e false)) = _
      rw [hZval, hUval]
      simp only [List.map_cons, List.count_cons]
      cases hb : (b.wires inp).getD e false
      · simp only [Bool.and_false, beq_self_eq_true, ↓reduceIte, Bool.or_false]
        constructor
        · simp
        · rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; omega
      · simp only [Bool.and_true, beq_iff_eq, Bool.true_eq_false, ↓reduceIte, Nat.add_zero]
        constructor
        · trivial
        · rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
          constructor
          · rintro (h | h) <;> omega
          · exact Or.inr

private def buildBlocks (b : Builder) (cTrue : Nat) : List (List Nat) → Builder × List Nat
  | [] => (b, [])
  | blk :: blks =>
    let r := atMostOneFalse b cTrue blk
    let rRec := buildBlocks r.1 cTrue blks
    (rRec.1, r.2.2 :: rRec.2)

private lemma buildBlocks_spec (b : Builder) (cTrue : Nat) (blks : List (List Nat))
    (hok : b.ok) (hcT : cTrue < b.nIn + b.gates.length)
    (hblks : ∀ blk ∈ blks, ∀ e ∈ blk, e < b.nIn + b.gates.length) :
    (buildBlocks b cTrue blks).1.ok ∧
    b.extends (buildBlocks b cTrue blks).1 ∧
    (buildBlocks b cTrue blks).1.gates.length = b.gates.length + 3 * (blks.map List.length).sum ∧
    (buildBlocks b cTrue blks).2.length = blks.length ∧
    (∀ w ∈ (buildBlocks b cTrue blks).2,
      w < (buildBlocks b cTrue blks).1.nIn + (buildBlocks b cTrue blks).1.gates.length) ∧
    ∀ (inp : List Bool), inp.length = b.nIn →
      (b.wires inp).getD cTrue false = true →
      ∀ j < blks.length,
        ((buildBlocks b cTrue blks).1.wires inp).getD ((buildBlocks b cTrue blks).2.getD j 0) false =
        decide (((blks.getD j []).map fun e => (b.wires inp).getD e false).count false ≤ 1) := by
  induction blks generalizing b with
  | nil =>
    refine ⟨hok, builder_extends_refl b, by simp [buildBlocks], by simp [buildBlocks], ?_, ?_⟩
    · intro w hw; simp [buildBlocks] at hw
    · intro _ _ _ j hj; simp at hj
  | cons blk blks ih =>
    have hblk := hblks blk (List.mem_cons_self ..)
    rcases atMostOneFalse_spec b cTrue blk hok hcT hblk with
      ⟨hok1, hext1, hlen1, _, hu1, heval1⟩
    have hcT1 : cTrue < (atMostOneFalse b cTrue blk).1.nIn + (atMostOneFalse b cTrue blk).1.gates.length := by
      have := builder_extends_len_le hext1; rw [← hext1.1]; omega
    have hblks1 : ∀ blk' ∈ blks, ∀ e ∈ blk',
        e < (atMostOneFalse b cTrue blk).1.nIn + (atMostOneFalse b cTrue blk).1.gates.length := by
      intro blk' hblk' e he
      have h1 := hblks blk' (List.mem_cons_of_mem blk hblk') e he
      have h2 := builder_extends_len_le hext1
      rw [← hext1.1]
      omega
    rcases ih (atMostOneFalse b cTrue blk).1 hok1 hcT1 hblks1 with
      ⟨hok2, hext2, hlen2, hlenOut2, hlt2, heval2⟩
    refine ⟨hok2, builder_extends_trans hext1 hext2, ?_, ?_, ?_, ?_⟩
    · simp only [buildBlocks, hlen2, hlen1, List.map_cons, List.sum_cons]
      omega
    · simp only [buildBlocks, List.length_cons, hlenOut2]
    · intro w hw
      simp only [buildBlocks, List.mem_cons] at hw
      dsimp only [buildBlocks]
      rcases hw with rfl | hw
      · have hle := builder_extends_len_le hext2; rw [← hext2.1]; omega
      · exact hlt2 w hw
    · intro inp hin hct j hj
      cases j with
      | zero =>
        simp only [buildBlocks, List.getD_cons_zero]
        rw [builder_extends_wires hext2 inp (by rw [← hext1.1]; exact hin) _ hu1]
        exact (heval1 inp hin hct).2
      | succ j' =>
        simp only [buildBlocks, List.getD_cons_succ]
        have hj' : j' < blks.length := by simp only [List.length_cons] at hj; omega
        have hct1 : ((atMostOneFalse b cTrue blk).1.wires inp).getD cTrue false = true := by
          rw [builder_extends_wires hext1 inp hin cTrue hcT]; exact hct
        rw [heval2 inp (by rw [← hext1.1]; exact hin) hct1 j' hj']
        congr 3
        refine List.map_congr_left fun e he => ?_
        have hmemB : blks.getD j' [] ∈ blks := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
          exact List.getElem_mem hj'
        exact builder_extends_wires hext1 inp hin e (hblks _ (List.mem_cons_of_mem blk hmemB) e he)

private def addTaps (b : Builder) (nearW : Nat) : List Nat → Builder × List Nat
  | [] => (b, [])
  | v :: vs =>
    let r := b.push GateOp.and [v, nearW]
    let rRec := addTaps r.1 nearW vs
    (rRec.1, r.2 :: rRec.2)

private lemma addTaps_spec (b : Builder) (nearW : Nat) (vs : List Nat)
    (hok : b.ok) (hnW : nearW < b.nIn + b.gates.length)
    (hvs : ∀ v ∈ vs, v < b.nIn + b.gates.length) :
    (addTaps b nearW vs).1.ok ∧
    b.extends (addTaps b nearW vs).1 ∧
    (addTaps b nearW vs).1.gates.length = b.gates.length + vs.length ∧
    (addTaps b nearW vs).2.length = vs.length ∧
    (∀ w ∈ (addTaps b nearW vs).2, w < (addTaps b nearW vs).1.nIn + (addTaps b nearW vs).1.gates.length) ∧
    ∀ (inp : List Bool), inp.length = b.nIn → ∀ j < vs.length,
      ((addTaps b nearW vs).1.wires inp).getD ((addTaps b nearW vs).2.getD j 0) false =
      ((b.wires inp).getD (vs.getD j 0) false && (b.wires inp).getD nearW false) := by
  induction vs generalizing b with
  | nil =>
    refine ⟨hok, builder_extends_refl b, by simp [addTaps], by simp [addTaps], ?_, ?_⟩
    · intro w hw; simp [addTaps] at hw
    · intro _ _ j hj; simp at hj
  | cons v vs ih =>
    have hv := hvs v (List.mem_cons_self ..)
    have hok1 : (b.push GateOp.and [v, nearW]).1.ok :=
      builder_push_ok b GateOp.and [v, nearW] hok (Or.inl rfl) (by simp)
        (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> assumption)
    have hext1 := builder_push_extends b GateOp.and [v, nearW]
    have hlen1 : (b.push GateOp.and [v, nearW]).1.gates.length = b.gates.length + 1 := by
      simp [Builder.push]
    have hnW1 : nearW < (b.push GateOp.and [v, nearW]).1.nIn + (b.push GateOp.and [v, nearW]).1.gates.length := by
      rw [← hext1.1, hlen1]; omega
    have hvs1 : ∀ u ∈ vs, u < (b.push GateOp.and [v, nearW]).1.nIn + (b.push GateOp.and [v, nearW]).1.gates.length := by
      intro u hu; have := hvs u (List.mem_cons_of_mem v hu); rw [← hext1.1, hlen1]; omega
    rcases ih (b.push GateOp.and [v, nearW]).1 hok1 hnW1 hvs1 with
      ⟨hok2, hext2, hlen2, hlenOut2, hlt2, heval2⟩
    refine ⟨hok2, builder_extends_trans hext1 hext2, ?_, ?_, ?_, ?_⟩
    · simp only [addTaps, hlen2, hlen1, List.length_cons]; omega
    · simp only [addTaps, List.length_cons, hlenOut2]
    · intro w hw
      dsimp only [addTaps] at hw ⊢
      rw [List.mem_cons] at hw
      rcases hw with rfl | hw
      · have hle := builder_extends_len_le hext2
        have h2 : (b.push GateOp.and [v, nearW]).2 <
            (b.push GateOp.and [v, nearW]).1.nIn + (b.push GateOp.and [v, nearW]).1.gates.length := by
          simp [Builder.push]
        rw [← hext2.1]
        omega
      · exact hlt2 w hw
    · intro inp hin j hj
      cases j with
      | zero =>
        simp only [addTaps, List.getD_cons_zero]
        have hr_lt : (b.push GateOp.and [v, nearW]).2 <
            (b.push GateOp.and [v, nearW]).1.nIn + (b.push GateOp.and [v, nearW]).1.gates.length := by
          simp [Builder.push]
        rw [builder_extends_wires hext2 inp (by rw [← hext1.1]; exact hin) _ hr_lt]
        rw [builder_push_wires_new b GateOp.and [v, nearW] inp hin]
        simp [GateOp.eval]
      | succ j' =>
        simp only [addTaps, List.getD_cons_succ]
        have hj' : j' < vs.length := by simp only [List.length_cons] at hj; omega
        rw [heval2 inp (by rw [← hext1.1]; exact hin) j' hj']
        have hmemV : vs.getD j' 0 ∈ vs := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
          exact List.getElem_mem hj'
        rw [builder_extends_wires hext1 inp hin _ (hvs _ (List.mem_cons_of_mem v hmemV)),
          builder_extends_wires hext1 inp hin nearW hnW]

private lemma oneEach_length {n m : Nat} (x : Fin n) (y : Fin m) :
    (oneEach x y).length = n + m := by
  simp [oneEach]

private lemma oneEach_getD_left {n m : Nat} (x : Fin n) (y : Fin m) (u : Nat) (hu : u < n) :
    (oneEach x y).getD u false = decide (u = x.val) := by
  unfold oneEach
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; exact hu)]
  simp [List.getElem?_ofFn, hu, Fin.ext_iff]

private lemma oneEach_getD_right {n m : Nat} (x : Fin n) (y : Fin m) (u : Nat) (hu : u < m) :
    (oneEach x y).getD (n + u) false = decide (u = y.val) := by
  unfold oneEach
  have hlen : (List.ofFn fun i : Fin n => decide (i = x)).length = n := by simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
  simp [List.getElem?_ofFn, hu, Fin.ext_iff]

private lemma list_sum_map_range (m : Nat) (f : Nat → Nat) :
    ((List.range m).map f).sum = ∑ b ∈ Finset.range m, f b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private lemma part1_circuit (k : Nat) (hk : 1 ≤ k) :
    let n := 2 ^ k
    ∃ C : Circuit,
      Monotone2 C ∧
      ReadsBack (n + n) C ∧
      C.size ≤ 7 * n + 7 * k + 1 ∧
      Represents (fun x y : Fin n => nearBool k x y) C ∧
      ∃ taps : Fin n → Fin (n + n + C.size), ∀ v x y : Fin n,
        (C.wires (oneEach x y)).getD (taps v).val false = (decide (x = v) && nearBool k x y) := by
  let n := 2 ^ k
  let b0 : Builder := ⟨n + n, []⟩
  have hok0 : b0.ok := ⟨by intro _ hg; simp [b0] at hg, by intro _ hj; simp [b0] at hj⟩
  let xsIn : List Nat := List.range n
  let ysIn : List Nat := (List.range n).map (fun u => n + u)
  have hxs_lt : ∀ w ∈ xsIn, w < b0.nIn + b0.gates.length := by
    intro w hw; simp [xsIn, b0] at hw ⊢; omega
  have hys_lt : ∀ w ∈ ysIn, w < b0.nIn + b0.gates.length := by
    intro w hw; simp [ysIn, b0] at hw ⊢; rcases hw with ⟨u, hu, rfl⟩; omega
  let rX := buildBitBank b0 k xsIn
  rcases buildBitBank_spec k hk b0 xsIn (by simp [xsIn, n]) hok0 hxs_lt with
    ⟨hokX, hextX, hlenX, hlenOutX, hltX, hevalX⟩
  have hys_X : ∀ w ∈ ysIn, w < rX.1.nIn + rX.1.gates.length := by
    intro w hw; have h1 := hys_lt w hw; have h2 := builder_extends_len_le hextX; dsimp only [rX]; rw [← hextX.1]; omega
  let rY := buildBitBank rX.1 k ysIn
  rcases buildBitBank_spec k hk rX.1 ysIn (by simp [ysIn, n]) hokX hys_X with
    ⟨hokY, hextY, hlenY, hlenOutY, hltY, hevalY⟩
  have hltX_Y : ∀ p ∈ rX.2, p.1 < rY.1.nIn + rY.1.gates.length ∧ p.2 < rY.1.nIn + rY.1.gates.length := by
    intro p hp; have h1 := hltX p hp; have h2 := builder_extends_len_le hextY; have hn := hextY.1; dsimp only [rY, rX] at h1 h2 hn ⊢; omega
  let rEq := buildEqs rY.1 rX.2 rY.2
  rcases buildEqs_spec rY.1 rX.2 rY.2 (hlenOutX.trans hlenOutY.symm) hokY hltX_Y hltY with
    ⟨hokE, hextE, hlenE, hlenOutE, hltE, hevalE⟩
  have hlenOutE' : rEq.2.length = k := by rw [hlenOutE, hlenOutX]
  let rTrue := rEq.1.push GateOp.and []
  have hokT : rTrue.1.ok := builder_push_ok rEq.1 GateOp.and [] hokE (Or.inl rfl) (by simp)
    (by intro _ hi; simp at hi)
  have hextT := builder_push_extends rEq.1 GateOp.and []
  have hlenT : rTrue.1.gates.length = rEq.1.gates.length + 1 := by simp [rTrue, Builder.push]
  have hcT_lt : rTrue.2 < rTrue.1.nIn + rTrue.1.gates.length := by simp [rTrue, Builder.push]
  let numBlks := (k - 1) / 16 + 1
  let blks : List (List Nat) :=
    (List.range numBlks).map fun b =>
      ((List.range k).filter (fun i => i / 16 = b)).map (fun i => rEq.2.getD i 0)
  have hblks_lt : ∀ blk ∈ blks, ∀ e ∈ blk, e < rTrue.1.nIn + rTrue.1.gates.length := by
    intro blk hblk e he
    rcases List.mem_map.mp hblk with ⟨b, _, rfl⟩
    rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
    have hi' : i < rEq.2.length := by rw [hlenOutE']; exact hi.1
    have hmemE : rEq.2.getD i 0 ∈ rEq.2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
      exact List.getElem_mem hi'
    have hlti := hltE _ hmemE
    rw [← hextT.1, hlenT]
    dsimp only [rEq] at hlti ⊢
    omega
  let rBlks := buildBlocks rTrue.1 rTrue.2 blks
  rcases buildBlocks_spec rTrue.1 rTrue.2 blks hokT hcT_lt hblks_lt with
    ⟨hokB, hextB, hlenB, hlenOutB, hltB, hevalB⟩
  have hblks_ne : rBlks.2 ≠ [] := by
    intro h; have hl := congrArg List.length h
    rw [hlenOutB] at hl
    simp only [blks, List.length_map, List.length_range, List.length_nil] at hl
    dsimp only [numBlks] at hl
    omega
  let rNear := andList rBlks.1 rBlks.2
  rcases andList_spec rBlks.1 rBlks.2 hblks_ne hokB hltB with
    ⟨hokN, hextN, hlenN, hltN, hevalN⟩
  have hext0N : b0.extends rNear.1 :=
    builder_extends_trans hextX (builder_extends_trans hextY (builder_extends_trans hextE
      (builder_extends_trans hextT (builder_extends_trans hextB hextN))))
  have hxs_N : ∀ v ∈ xsIn, v < rNear.1.nIn + rNear.1.gates.length := by
    intro v hv; have h1 := hxs_lt v hv; have h2 := builder_extends_len_le hext0N; rw [← hext0N.1]; omega
  let rTap := addTaps rNear.1 rNear.2 xsIn
  rcases addTaps_spec rNear.1 rNear.2 xsIn hokN hltN hxs_N with
    ⟨hokTap, hextTap, hlenTap, hlenOutTap, hltTap, hevalTap⟩
  have hn_eq : rTap.1.nIn = n + n := (builder_extends_trans hext0N hextTap).1.symm
  have hblks_sum : (blks.map List.length).sum = k := by
    have hsum_eq : (blks.map List.length).sum =
        ∑ b ∈ Finset.range numBlks, ((Finset.range k).filter (fun i => i / 16 = b)).card := by
      dsimp only [blks]
      rw [List.map_map, list_sum_map_range]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Function.comp_apply, List.length_map]
      have hnd : (List.range k).Nodup := List.nodup_range
      rw [← List.toFinset_card_of_nodup (hnd.filter _)]
      congr 1
      ext i
      simp
    rw [hsum_eq]
    have hpart : ∑ b ∈ Finset.range numBlks, ((Finset.range k).filter (fun i => i / 16 = b)).card =
        (Finset.range k).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, hi, _⟩; exact hi
        · intro hi
          refine ⟨i / 16, ?_, hi, rfl⟩
          dsimp only [numBlks]
          have : i / 16 ≤ (k - 1) / 16 := Nat.div_le_div_right (by omega)
          omega
      · intro b₁ _ b₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro i h1 h2
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        exact hne (e1.symm.trans e2)
    rw [hpart, Finset.card_range]
  have hnumBlks_le : numBlks ≤ k := by
    dsimp only [numBlks]
    have : (k - 1) / 16 ≤ k - 1 := Nat.div_le_self (k - 1) 16
    omega
  let C : Circuit := ⟨rTap.1.gates, rNear.2⟩
  have hC_size : C.size ≤ 7 * n + 7 * k + 1 := by
    dsimp only [C, Circuit.size]
    have h1 : rTap.1.gates.length = rNear.1.gates.length + xsIn.length := hlenTap
    have h2 : rNear.1.gates.length = rBlks.1.gates.length + (rBlks.2.length - 1) := hlenN
    have h3 : rBlks.2.length = blks.length := hlenOutB
    have h4 : rBlks.1.gates.length = rTrue.1.gates.length + 3 * (blks.map List.length).sum := hlenB
    have h5 : rEq.1.gates.length = rY.1.gates.length + 3 * rX.2.length := hlenE
    have h6 : rX.2.length = k := hlenOutX
    have h7 : rY.1.gates.length ≤ rX.1.gates.length + 3 * 2 ^ k := hlenY
    have h8 : rX.1.gates.length ≤ b0.gates.length + 3 * 2 ^ k := hlenX
    have h9 : xsIn.length = n := by simp [xsIn]
    have h10 : blks.length = numBlks := by simp [blks]
    have hb0_len : b0.gates.length = 0 := rfl
    dsimp only [n] at h9 ⊢
    omega
  have hC_mono : Monotone2 C := by
    intro g hg
    rcases hokTap.1 g hg with ⟨hop, hlen⟩
    refine ⟨?_, hlen⟩
    rcases hop with h1 | h2
    · exact Set.mem_insert_iff.mpr (Or.inl h1)
    · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr h2))
  have hC_rb : ReadsBack (n + n) C := by
    intro j hj i hi
    have := hokTap.2 j hj i hi
    rw [hn_eq] at this
    exact this
  have heval_near : ∀ x y : Fin n,
      (rNear.1.wires (oneEach x y)).getD rNear.2 false = nearBool k x y := by
    intro x y
    have hin : (oneEach x y).length = b0.nIn := oneEach_length x y
    have hextXY := builder_extends_trans hextX hextY
    have hextXYE := builder_extends_trans hextXY hextE
    have hextXYET := builder_extends_trans hextXYE hextT
    have hextXYETB := builder_extends_trans hextXYET hextB
    have hbankX : ∀ u < 2 ^ k, (b0.wires (oneEach x y)).getD (xsIn.getD u 0) false = decide (u = x.val) := by
      intro u hu
      have hu' : u < n := hu
      have hget : xsIn.getD u 0 = u := by
        simp only [xsIn, List.getD_eq_getElem?_getD, List.getElem?_range hu', Option.getD_some]
      rw [hget, builder_wires_input b0 _ u (by rw [hin]; dsimp [b0, n]; omega)]
      exact oneEach_getD_left x y u hu'
    have hbankY : ∀ u < 2 ^ k, (rX.1.wires (oneEach x y)).getD (ysIn.getD u 0) false = decide (u = y.val) := by
      intro u hu
      have hu' : u < n := hu
      have hget : ysIn.getD u 0 = n + u := by
        simp only [ysIn, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu',
          Option.map_some, Option.getD_some]
      rw [hget]
      have hltU : n + u < b0.nIn + b0.gates.length := by dsimp [b0, n]; omega
      rw [builder_extends_wires hextX _ hin (n + u) hltU,
        builder_wires_input b0 _ (n + u) (by rw [hin]; dsimp [b0, n]; omega)]
      exact oneEach_getD_right x y u hu'
    have hXbits := hevalX (oneEach x y) hin x.val x.isLt hbankX
    have hYbits := hevalY (oneEach x y) (by rw [← hextX.1]; exact hin) y.val y.isLt hbankY
    have hEq_eval : ∀ i < k,
        (rTrue.1.wires (oneEach x y)).getD (rEq.2.getD i 0) false =
        decide (x.val.testBit i = y.val.testBit i) := by
      intro i hi
      have hi' : i < rEq.2.length := by rw [hlenOutE']; exact hi
      have hmemE : rEq.2.getD i 0 ∈ rEq.2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
        exact List.getElem_mem hi'
      rw [builder_extends_wires hextT _ (by rw [← hextXYE.1]; exact hin) _ (hltE _ hmemE)]
      have hiX : i < rX.2.length := by rw [hlenOutX]; exact hi
      rw [hevalE (oneEach x y) (by rw [← hextXY.1]; exact hin) i hiX]
      have hmemX : rX.2.getD i (0, 0) ∈ rX.2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiX, Option.getD_some]
        exact List.getElem_mem hiX
      have hltXi := hltX _ hmemX
      rw [builder_extends_wires hextY _ (by rw [← hextX.1]; exact hin) _ hltXi.1,
        builder_extends_wires hextY _ (by rw [← hextX.1]; exact hin) _ hltXi.2]
      rw [(hXbits i hi).1, (hXbits i hi).2, (hYbits i hi).1, (hYbits i hi).2]
      cases x.val.testBit i <;> cases y.val.testBit i <;> rfl
    have hcT_val : (rTrue.1.wires (oneEach x y)).getD rTrue.2 false = true := by
      rw [builder_push_wires_new rEq.1 GateOp.and [] _ (by rw [← hextXYE.1]; exact hin)]
      rfl
    rw [hevalN (oneEach x y) (by rw [← hextXYETB.1]; exact hin)]
    rw [Bool.eq_iff_iff, List.all_eq_true, nearBool_eq_true_iff]
    constructor
    · intro hall b
      by_cases hb : b < numBlks
      · have hmemB : rBlks.2.getD b 0 ∈ rBlks.2 := by
          have hb' : b < rBlks.2.length := by rw [hlenOutB]; simp [blks]; exact hb
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb', Option.getD_some]
          exact List.getElem_mem hb'
        have hval := hall _ hmemB
        have hbL : b < blks.length := by simp [blks]; exact hb
        rw [hevalB (oneEach x y) (by rw [← hextXYET.1]; exact hin) hcT_val b hbL] at hval
        have hcnt := of_decide_eq_true hval
        have hgetB : blks.getD b [] =
            ((List.range k).filter (fun i => i / 16 = b)).map (fun i => rEq.2.getD i 0) := by
          simp only [blks, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb,
            Option.map_some, Option.getD_some]
        rw [hgetB, List.map_map] at hcnt
        have hcnt_eq :
            (List.map ((fun e => (rTrue.1.wires (oneEach x y)).getD e false) ∘ fun i => rEq.2.getD i 0)
              ((List.range k).filter (fun i => i / 16 = b))).count false =
            ((Finset.univ : Finset (Fin k)).filter (fun i =>
              i.val / 16 = b ∧ x.val.testBit i.val ≠ y.val.testBit i.val)).card := by
          rw [List.count_eq_length_filter, List.filter_map, List.length_map, List.filter_filter]
          have hnd : (List.range k).Nodup := List.nodup_range
          rw [← List.toFinset_card_of_nodup (hnd.filter _)]
          refine Finset.card_bij (fun i hi => ⟨i, by simp at hi; exact hi.1⟩) ?_ ?_ ?_
          · intro i hi
            simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
              Function.comp_apply, beq_iff_eq, decide_eq_true_eq] at hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨hi.2.2, ?_⟩
            have h1 := hi.2.1
            rw [hEq_eval i hi.1] at h1
            exact of_decide_eq_false h1
          · intro i₁ _ i₂ _ h; exact congrArg Fin.val h
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            refine ⟨i.val, ?_, Fin.ext rfl⟩
            simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
              Function.comp_apply, beq_iff_eq, decide_eq_true_eq]
            refine ⟨i.isLt, ?_, hi.1⟩
            rw [hEq_eval i.val i.isLt]
            exact decide_eq_false hi.2
        omega
      · have hemp : ((Finset.univ : Finset (Fin k)).filter (fun i =>
            i.val / 16 = b ∧ x.val.testBit i.val ≠ y.val.testBit i.val)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i _ hi
          have hle : i.val / 16 ≤ (k - 1) / 16 := Nat.div_le_div_right (by omega)
          dsimp only [numBlks] at hb
          omega
        rw [hemp]; simp
    · intro hnear w hw
      rcases List.mem_iff_getElem.mp hw with ⟨b, hb, rfl⟩
      have hbL : b < blks.length := by rw [← hlenOutB]; exact hb
      have hbN : b < numBlks := by simp [blks] at hbL; exact hbL
      have hgetW : rBlks.2[b] = rBlks.2.getD b 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
      rw [hgetW, hevalB (oneEach x y) (by rw [← hextXYET.1]; exact hin) hcT_val b hbL]
      rw [decide_eq_true_eq]
      have hgetB : blks.getD b [] =
          ((List.range k).filter (fun i => i / 16 = b)).map (fun i => rEq.2.getD i 0) := by
        simp only [blks, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hbN,
          Option.map_some, Option.getD_some]
      rw [hgetB, List.map_map]
      have hcnt_eq :
          (List.map ((fun e => (rTrue.1.wires (oneEach x y)).getD e false) ∘ fun i => rEq.2.getD i 0)
            ((List.range k).filter (fun i => i / 16 = b))).count false =
          ((Finset.univ : Finset (Fin k)).filter (fun i =>
            i.val / 16 = b ∧ x.val.testBit i.val ≠ y.val.testBit i.val)).card := by
        rw [List.count_eq_length_filter, List.filter_map, List.length_map, List.filter_filter]
        have hnd : (List.range k).Nodup := List.nodup_range
        rw [← List.toFinset_card_of_nodup (hnd.filter _)]
        refine Finset.card_bij (fun i hi => ⟨i, by simp at hi; exact hi.1⟩) ?_ ?_ ?_
        · intro i hi
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
            Function.comp_apply, beq_iff_eq, decide_eq_true_eq] at hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hi.2.2, ?_⟩
          have h1 := hi.2.1
          rw [hEq_eval i hi.1] at h1
          exact of_decide_eq_false h1
        · intro i₁ _ i₂ _ h; exact congrArg Fin.val h
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine ⟨i.val, ?_, Fin.ext rfl⟩
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
            Function.comp_apply, beq_iff_eq, decide_eq_true_eq]
          refine ⟨i.isLt, ?_, hi.1⟩
          rw [hEq_eval i.val i.isLt]
          exact decide_eq_false hi.2
      rw [hcnt_eq]
      exact hnear b
  have hC_rep : Represents (fun x y : Fin n => nearBool k x y) C := by
    intro x y
    unfold Circuit.eval
    change (rTap.1.wires (oneEach x y)).getD rNear.2 false = nearBool k x y
    rw [builder_extends_wires hextTap _ (by rw [← hext0N.1]; exact oneEach_length x y) rNear.2 hltN]
    exact heval_near x y
  refine ⟨C, hC_mono, hC_rb, hC_size, hC_rep, ?_⟩
  let taps : Fin n → Fin (n + n + C.size) := fun v =>
    ⟨rTap.2.getD v.val 0, by
      have hv : v.val < rTap.2.length := by rw [hlenOutTap]; simp [xsIn]
      have hmem : rTap.2.getD v.val 0 ∈ rTap.2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
        exact List.getElem_mem hv
      have := hltTap _ hmem
      rw [hn_eq] at this
      exact this⟩
  refine ⟨taps, fun v x y => ?_⟩
  change (rTap.1.wires (oneEach x y)).getD (rTap.2.getD v.val 0) false = _
  have hvL : v.val < xsIn.length := by simp [xsIn]; exact v.isLt
  rw [hevalTap (oneEach x y) (by rw [← hext0N.1]; exact oneEach_length x y) v.val hvL]
  have hgetV : xsIn.getD v.val 0 = v.val := by
    have hvN : v.val < n := v.isLt
    simp only [xsIn, List.getD_eq_getElem?_getD, List.getElem?_range hvN, Option.getD_some]
  rw [hgetV, builder_extends_wires hext0N _ (oneEach_length x y) v.val (by dsimp [b0, n]; omega),
    builder_wires_input b0 _ v.val (by rw [oneEach_length]; omega),
    oneEach_getD_left x y v.val v.isLt, heval_near x y]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, Fin.ext_iff]
  exact eq_comm

private lemma card_weight_le_one {α : Type*} [Fintype α] [DecidableEq α] :
    ((Finset.univ : Finset (α → Bool)).filter (fun f =>
      (Finset.univ.filter (fun a : α => f a = true)).card ≤ 1)).card = Fintype.card α + 1 := by
  let S := (Finset.univ : Finset (α → Bool)).filter (fun f =>
    (Finset.univ.filter (fun a : α => f a = true)).card ≤ 1)
  have hcard : S.card = (Finset.univ : Finset (Option α)).card := by
    symm
    refine Finset.card_bij
      (fun o _ => fun a => match o with | none => false | some a0 => decide (a = a0)) ?_ ?_ ?_
    · intro o _
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      cases o with
      | none => simp
      | some a0 =>
        have : (Finset.univ.filter fun a : α => decide (a = a0) = true) = {a0} := by
          ext a; simp
        rw [this]; simp
    · intro o₁ _ o₂ _ h
      cases o₁ with
      | none =>
        cases o₂ with
        | none => rfl
        | some a₂ =>
          have := congrFun h a₂
          simp at this
      | some a₁ =>
        cases o₂ with
        | none =>
          have := congrFun h a₁
          simp at this
        | some a₂ =>
          have := congrFun h a₁
          simp at this
          rw [this]
    · intro f hf
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      by_cases h0 : (Finset.univ.filter (fun a : α => f a = true)).card = 0
      · refine ⟨none, Finset.mem_univ _, ?_⟩
        funext a
        have hemp := Finset.card_eq_zero.mp h0
        have : a ∉ Finset.univ.filter (fun a : α => f a = true) := by rw [hemp]; simp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact (Bool.eq_false_iff.mpr this).symm
      · have h1 : (Finset.univ.filter (fun a : α => f a = true)).card = 1 := by omega
        rcases Finset.card_eq_one.mp h1 with ⟨a0, ha0⟩
        refine ⟨some a0, Finset.mem_univ _, ?_⟩
        funext a
        have hm : a ∈ Finset.univ.filter (fun a : α => f a = true) ↔ a = a0 := by
          rw [ha0, Finset.mem_singleton]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        by_cases ha : a = a0
        · subst ha; simp [hm.mpr rfl]
        · simp [ha, Bool.eq_false_iff.mpr (fun ht => ha (hm.mp ht))]
  rw [hcard]
  simp

private def finToBits (k : Nat) (x : Fin (2 ^ k)) : Fin k → Bool :=
  fun i => x.val.testBit i.val

private lemma finToBits_bijective (k : Nat) : Function.Bijective (finToBits k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  intro x y h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · exact congrFun h ⟨i, hi⟩
  · have hx : x.val < 2 ^ i := lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have hy : y.val < 2 ^ i := lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hx, Nat.testBit_lt_two_pow hy]

open Classical in
private lemma card_near (k : Nat) (v : Fin (2 ^ k)) :
    ((Finset.univ : Finset (Fin (2 ^ k))).filter (fun y => nearBool k v y = true)).card =
    17 ^ (k / 16) * (k % 16 + 1) := by
  let eBits : Fin (2 ^ k) ≃ (Fin k → Bool) := Equiv.ofBijective (finToBits k) (finToBits_bijective k)
  let eNot : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  let eXor : Fin (2 ^ k) ≃ (Fin k → Bool) :=
    eBits.trans (Equiv.piCongrRight fun i =>
      if v.val.testBit i.val then eNot else Equiv.refl Bool)
  have heXor_apply : ∀ y i, eXor y i = decide (v.val.testBit i.val ≠ y.val.testBit i.val) := by
    intro y i
    dsimp only [eXor, eBits, eNot, Equiv.trans_apply, Equiv.ofBijective_apply,
      Equiv.piCongrRight_apply]
    cases hv : v.val.testBit i.val <;> cases hy : y.val.testBit i.val <;> simp [finToBits, hv, hy]
  let Good := (Finset.univ : Finset (Fin k → Bool)).filter (fun f =>
    ∀ b : Nat, ((Finset.univ : Finset (Fin k)).filter (fun i => i.val / 16 = b ∧ f i = true)).card ≤ 1)
  have hbij1 : ((Finset.univ : Finset (Fin (2 ^ k))).filter (fun y => nearBool k v y = true)).card =
      Good.card := by
    refine Finset.card_bij (fun y _ => eXor y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, nearBool_eq_true_iff] at hy
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
      intro b
      have hfilt : (Finset.univ.filter fun i : Fin k => i.val / 16 = b ∧ eXor y i = true) =
          Finset.univ.filter (fun i : Fin k => i.val / 16 = b ∧ v.val.testBit i.val ≠ y.val.testBit i.val) := by
        ext i; simp [heXor_apply]
      rw [hfilt]
      exact hy b
    · intro y₁ _ y₂ _ h; exact eXor.injective h
    · intro f hf
      refine ⟨eXor.symm f, ?_, eXor.apply_symm_apply f⟩
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, nearBool_eq_true_iff]
      intro b
      have hfilt : (Finset.univ.filter fun i : Fin k =>
            i.val / 16 = b ∧ v.val.testBit i.val ≠ (eXor.symm f).val.testBit i.val) =
          Finset.univ.filter (fun i : Fin k => i.val / 16 = b ∧ f i = true) := by
        ext i
        have hi := heXor_apply (eXor.symm f) i
        rw [eXor.apply_symm_apply] at hi
        simp [hi]
      rw [hfilt]
      exact hf b
  rw [hbij1]
  let q := k / 16
  let r := k % 16
  have hqr : 16 * q + r = k := Nat.div_add_mod k 16
  let eIdx : (Fin q × Fin 16) ⊕ Fin r ≃ Fin k := {
    toFun := fun x =>
      match x with
      | Sum.inl (b, j) => ⟨16 * b.val + j.val, by have := b.isLt; have := j.isLt; omega⟩
      | Sum.inr j => ⟨16 * q + j.val, by have := j.isLt; omega⟩
    invFun := fun i =>
      if h : i.val < 16 * q then
        Sum.inl (⟨i.val / 16, by omega⟩, ⟨i.val % 16, Nat.mod_lt _ (by omega)⟩)
      else
        Sum.inr ⟨i.val - 16 * q, by have := i.isLt; omega⟩
    left_inv := fun x => by
      rcases x with ⟨b, j⟩ | j
      · have hlt : 16 * b.val + j.val < 16 * q := by have := b.isLt; have := j.isLt; omega
        simp only [hlt, ↓reduceDIte]
        congr 1
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> (dsimp only; have := b.isLt; have := j.isLt; omega)
      · have hge : ¬ (16 * q + j.val < 16 * q) := by omega
        simp only [hge, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega
    right_inv := fun i => by
      by_cases h : i.val < 16 * q
      · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp only; omega
      · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp only; omega
  }
  let BGood := (Finset.univ : Finset (Fin 16 → Bool)).filter (fun g =>
    (Finset.univ.filter (fun j : Fin 16 => g j = true)).card ≤ 1)
  let RGood := (Finset.univ : Finset (Fin r → Bool)).filter (fun g =>
    (Finset.univ.filter (fun j : Fin r => g j = true)).card ≤ 1)
  let ProdSet : Finset ((Fin q → Fin 16 → Bool) × (Fin r → Bool)) :=
    (Fintype.piFinset fun _ : Fin q => BGood) ×ˢ RGood
  have hbij2 : Good.card = ProdSet.card := by
    refine Finset.card_bij
      (fun f _ => (fun b j => f (eIdx (Sum.inl (b, j))), fun j => f (eIdx (Sum.inr j))))
      ?_ ?_ ?_
    · intro f hf
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp only [ProdSet, Finset.mem_product, Fintype.mem_piFinset, BGood, RGood,
        Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun b => ?_, ?_⟩
      · have hcard : (Finset.univ.filter fun j : Fin 16 => f (eIdx (Sum.inl (b, j))) = true).card =
            (Finset.univ.filter fun i : Fin k => i.val / 16 = b.val ∧ f i = true).card := by
          refine Finset.card_bij (fun j _ => eIdx (Sum.inl (b, j))) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            exact ⟨by dsimp [eIdx]; omega, hj⟩
          · intro j₁ _ j₂ _ h
            have := eIdx.injective h
            cases this; rfl
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            refine ⟨⟨i.val % 16, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have heq : eIdx (Sum.inl (b, ⟨i.val % 16, Nat.mod_lt _ (by omega)⟩)) = i := by
                apply Fin.ext; dsimp [eIdx]; omega
              rw [heq]; exact hi.2
            · apply Fin.ext; dsimp [eIdx]; omega
        rw [hcard]
        exact hf b.val
      · have hcard : (Finset.univ.filter fun j : Fin r => f (eIdx (Sum.inr j)) = true).card =
            (Finset.univ.filter fun i : Fin k => i.val / 16 = q ∧ f i = true).card := by
          refine Finset.card_bij (fun j _ => eIdx (Sum.inr j)) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            exact ⟨by dsimp [eIdx]; omega, hj⟩
          · intro j₁ _ j₂ _ h
            have := eIdx.injective h
            cases this; rfl
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            refine ⟨⟨i.val - 16 * q, by omega⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have heq : eIdx (Sum.inr ⟨i.val - 16 * q, by omega⟩) = i := by
                apply Fin.ext; dsimp [eIdx]; omega
              rw [heq]; exact hi.2
            · apply Fin.ext; dsimp [eIdx]; omega
        rw [hcard]
        exact hf q
    · intro f₁ _ f₂ _ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      funext i
      rw [← eIdx.apply_symm_apply i]
      cases hidx : eIdx.symm i with
      | inl bj => exact congrFun (congrFun h1 bj.1) bj.2
      | inr j => exact congrFun h2 j
    · rintro ⟨fb, fr⟩ hmem
      simp only [ProdSet, Finset.mem_product, Fintype.mem_piFinset, BGood, RGood,
        Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      let f : Fin k → Bool := fun i =>
        match eIdx.symm i with
        | Sum.inl (b, j) => fb b j
        | Sum.inr j => fr j
      refine ⟨f, ?_, ?_⟩
      · simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
        intro b
        by_cases hbq : b < q
        · let b' : Fin q := ⟨b, hbq⟩
          have hcard : (Finset.univ.filter fun i : Fin k => i.val / 16 = b ∧ f i = true).card =
              (Finset.univ.filter fun j : Fin 16 => fb b' j = true).card := by
            symm
            refine Finset.card_bij (fun j _ => eIdx (Sum.inl (b', j))) ?_ ?_ ?_
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              refine ⟨by dsimp [eIdx, b']; omega, ?_⟩
              dsimp only [f]
              rw [eIdx.symm_apply_apply]
              exact hj
            · intro j₁ _ j₂ _ h
              have := eIdx.injective h; cases this; rfl
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              have heq : eIdx (Sum.inl (b', ⟨i.val % 16, Nat.mod_lt _ (by omega)⟩)) = i := by
                apply Fin.ext; dsimp [eIdx, b']; omega
              refine ⟨⟨i.val % 16, Nat.mod_lt _ (by omega)⟩, ?_, heq⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hf' := hi.2
              rw [← heq] at hf'
              dsimp only [f] at hf'
              rwa [eIdx.symm_apply_apply] at hf'
          rw [hcard]
          exact hmem.1 b'
        · by_cases hbe : b = q
          · subst hbe
            have hcard : (Finset.univ.filter fun i : Fin k => i.val / 16 = q ∧ f i = true).card =
                (Finset.univ.filter fun j : Fin r => fr j = true).card := by
              symm
              refine Finset.card_bij (fun j _ => eIdx (Sum.inr j)) ?_ ?_ ?_
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                refine ⟨by dsimp [eIdx]; omega, ?_⟩
                dsimp only [f]
                rw [eIdx.symm_apply_apply]
                exact hj
              · intro j₁ _ j₂ _ h
                have := eIdx.injective h; cases this; rfl
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                have heq : eIdx (Sum.inr ⟨i.val - 16 * q, by omega⟩) = i := by
                  apply Fin.ext; dsimp [eIdx]; omega
                refine ⟨⟨i.val - 16 * q, by omega⟩, ?_, heq⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                have hf' := hi.2
                rw [← heq] at hf'
                dsimp only [f] at hf'
                rwa [eIdx.symm_apply_apply] at hf'
            rw [hcard]
            exact hmem.2
          · have hemp : (Finset.univ.filter fun i : Fin k => i.val / 16 = b ∧ f i = true) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro i _ hi
              have : i.val / 16 ≤ q := by omega
              omega
            rw [hemp]; simp
      · refine Prod.ext ?_ ?_
        · funext b j; dsimp only [f]; rw [eIdx.symm_apply_apply]
        · funext j; dsimp only [f]; rw [eIdx.symm_apply_apply]
  rw [hbij2]
  dsimp only [ProdSet]
  rw [Finset.card_product, Fintype.card_piFinset]
  have hB : BGood.card = 17 := by simpa [BGood] using card_weight_le_one (α := Fin 16)
  have hR : RGood.card = r + 1 := by simpa [RGood] using card_weight_le_one (α := Fin r)
  simp [hB, hR, q, r]

private def coneAux (nIn : Nat) (gates : List Gate) : Nat → Finset Nat → Finset Nat
  | 0, S => S
  | j + 1, S =>
    let S' :=
      if nIn + j ∈ S then
        S ∪ ((gates.getD j ⟨GateOp.or, []⟩).inputs.filter (fun u => u < nIn + j)).toFinset
      else S
    coneAux nIn gates j S'

private lemma coneAux_subset (nIn : Nat) (gates : List Gate) (j : Nat) (S : Finset Nat) :
    S ⊆ coneAux nIn gates j S := by
  induction j generalizing S with
  | zero => exact Finset.Subset.refl S
  | succ j ih =>
    unfold coneAux
    refine Finset.Subset.trans ?_ (ih _)
    split_ifs
    · exact Finset.subset_union_left
    · exact Finset.Subset.refl S

private lemma coneAux_bound (nIn : Nat) (gates : List Gate)
    (hfan : ∀ g ∈ gates, g.inputs.length ≤ 2) :
    ∀ (j : Nat) (hj : j ≤ gates.length) (S : Finset Nat) (done : Nat),
      (S.filter (fun u => u < nIn + j)).card ≤ done + 1 →
      ((coneAux nIn gates j S).filter (fun u => u < nIn)).card ≤ done + j + 1 := by
  intro j
  induction j with
  | zero =>
    intro _ S done hle
    simpa [coneAux] using hle
  | succ j ih =>
    intro hj S done hle
    unfold coneAux
    by_cases hmem : nIn + j ∈ S
    · simp only [hmem, ↓reduceIte]
      let g := gates.getD j ⟨GateOp.or, []⟩
      have hg_len : g.inputs.length ≤ 2 := by
        have hlt : j < gates.length := by omega
        have hget : g = gates[j] := by
          simp only [g, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        rw [hget]
        exact hfan _ (List.getElem_mem hlt)
      let added := (g.inputs.filter (fun u => u < nIn + j)).toFinset
      have hadded_card : added.card ≤ 2 := by
        calc added.card ≤ (g.inputs.filter (fun u => u < nIn + j)).length := List.toFinset_card_le _
          _ ≤ g.inputs.length := List.length_filter_le _ _
          _ ≤ 2 := hg_len
      have hsub : ((S ∪ added).filter (fun u => u < nIn + j)) ⊆
          ((S.filter (fun u => u < nIn + (j + 1))).erase (nIn + j)) ∪ added := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_union] at hu
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter]
        rcases hu.1 with huS | huA
        · left; exact ⟨by omega, huS, by omega⟩
        · right; exact huA
      have hmem_filt : nIn + j ∈ S.filter (fun u => u < nIn + (j + 1)) :=
        Finset.mem_filter.mpr ⟨hmem, by omega⟩
      have hcard_next : ((S ∪ added).filter (fun u => u < nIn + j)).card ≤ (done + 1) + 1 := by
        calc ((S ∪ added).filter (fun u => u < nIn + j)).card
            ≤ (((S.filter (fun u => u < nIn + (j + 1))).erase (nIn + j)) ∪ added).card :=
              Finset.card_le_card hsub
          _ ≤ ((S.filter (fun u => u < nIn + (j + 1))).erase (nIn + j)).card + added.card :=
              Finset.card_union_le _ _
          _ = (S.filter (fun u => u < nIn + (j + 1))).card - 1 + added.card := by
              rw [Finset.card_erase_of_mem hmem_filt]
          _ ≤ (done + 1) + 1 := by
              have hpos : 1 ≤ (S.filter (fun u => u < nIn + (j + 1))).card :=
                Finset.card_pos.mpr ⟨nIn + j, hmem_filt⟩
              omega
      have hrec := ih (by omega) (S ∪ added) (done + 1) hcard_next
      dsimp only [added, g] at hrec
      omega
    · simp only [hmem, ↓reduceIte]
      have hsub : S.filter (fun u => u < nIn + j) ⊆ S.filter (fun u => u < nIn + (j + 1)) := by
        intro u hu
        simp only [Finset.mem_filter] at hu ⊢
        exact ⟨hu.1, by omega⟩
      have hcard_next : (S.filter (fun u => u < nIn + j)).card ≤ done + 1 :=
        le_trans (Finset.card_le_card hsub) hle
      have hrec := ih (by omega) S done hcard_next
      omega

private lemma coneAux_closed (nIn : Nat) (gates : List Gate) (j : Nat) (S : Finset Nat) :
    ∀ idx < j, nIn + idx ∈ coneAux nIn gates j S →
      ∀ u ∈ (gates.getD idx ⟨GateOp.or, []⟩).inputs, u < nIn + idx → u ∈ coneAux nIn gates j S := by
  induction j generalizing S with
  | zero => intro idx h; omega
  | succ j ih =>
    intro idx hidx hmem u hu hult
    unfold coneAux at hmem ⊢
    by_cases heq : idx = j
    · subst heq
      have hmemS : nIn + idx ∈ S := by
        by_contra hnot
        have : coneAux nIn gates idx S = S ∨ True := Or.inr trivial
        have hstep : ∀ (m : Nat) (T : Finset Nat), nIn + idx ∉ T → m ≤ idx →
            nIn + idx ∉ coneAux nIn gates m T := by
          intro m
          induction m with
          | zero => intro T hT _; simpa [coneAux] using hT
          | succ m ihm =>
            intro T hT hm
            unfold coneAux
            refine ihm _ ?_ (by omega)
            split_ifs
            · intro hU
              rcases Finset.mem_union.mp hU with h1 | h2
              · exact hT h1
              · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at h2
                omega
            · exact hT
        simp only [hnot, ↓reduceIte] at hmem
        exact hstep idx S hnot (Nat.le_refl _) hmem
      simp only [hmemS, ↓reduceIte]
      refine coneAux_subset nIn gates idx _ ?_
      refine Finset.mem_union_right S ?_
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨hu, hult⟩
    · exact ih _ idx (by omega) hmem u hu hult

private lemma circuit_cone_agree (nIn : Nat) (C : Circuit) (S : Finset Nat)
    (hclosed : ∀ j < C.gates.length, nIn + j ∈ S →
      ∀ u ∈ (C.gates.getD j ⟨GateOp.or, []⟩).inputs, u < nIn + j → u ∈ S)
    (inp₁ inp₂ : List Bool) (h1 : inp₁.length = nIn) (h2 : inp₂.length = nIn)
    (hagree : ∀ u < nIn, u ∈ S → inp₁.getD u false = inp₂.getD u false) :
    ∀ (m : Nat) (hm : m ≤ C.gates.length),
      let w1 := (C.gates.take m).foldl
        (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) inp₁
      let w2 := (C.gates.take m).foldl
        (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) inp₂
      ∀ u < nIn + m, u ∈ S → w1.getD u false = w2.getD u false := by
  intro m
  induction m with
  | zero =>
    intro _ w1 w2 u hu huS
    dsimp only [w1, w2]
    simp only [List.take_zero, List.foldl_nil]
    exact hagree u (by omega) huS
  | succ m ih =>
    intro hm w1 w2 u hu huS
    have hlt : m < C.gates.length := by omega
    have htake : C.gates.take (m + 1) = C.gates.take m ++ [C.gates[m]] := List.take_succ_eq_append_getElem hlt
    let prev1 := (C.gates.take m).foldl
      (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) inp₁
    let prev2 := (C.gates.take m).foldl
      (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) inp₂
    have hlen1 : prev1.length = nIn + m := by
      dsimp only [prev1]; rw [foldl_wires_length, h1, List.length_take]; omega
    have hlen2 : prev2.length = nIn + m := by
      dsimp only [prev2]; rw [foldl_wires_length, h2, List.length_take]; omega
    have hw1 : w1 = prev1 ++ [(C.gates[m]).op.eval ((C.gates[m]).inputs.map fun i => prev1.getD i false)] := by
      dsimp only [w1, prev1]; rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hw2 : w2 = prev2 ++ [(C.gates[m]).op.eval ((C.gates[m]).inputs.map fun i => prev2.getD i false)] := by
      dsimp only [w2, prev2]; rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hult : u < nIn + m
    · rw [hw1, hw2]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : u < prev1.length),
        List.getElem?_append_left (by omega : u < prev2.length)]
      exact ih (by omega) u hult huS
    · have hueq : u = nIn + m := by omega
      subst hueq
      rw [hw1, hw2]
      simp only [List.getD_eq_getElem?_getD, ← hlen1, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      rw [hlen1, ← hlen2, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      congr 1
      refine List.map_congr_left fun i hi => ?_
      by_cases hilt : i < nIn + m
      · have hget : C.gates.getD m ⟨GateOp.or, []⟩ = C.gates[m] := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        have hiS : i ∈ S := hclosed m hlt huS i (by rw [hget]; exact hi) hilt
        exact ih (by omega) i hilt hiS
      · simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega : prev1.length ≤ i),
          List.getElem?_eq_none (by omega : prev2.length ≤ i)]

private lemma part2_lower_bound (k : Nat) (v : Fin (2 ^ k)) (s : Nat)
    (hrep : RepSizeAtMost (fun x y : Fin (2 ^ k) => decide (x = v) && nearBool k x y) s) :
    min (17 ^ (k / 16) * (k % 16 + 1)) (2 ^ k - 17 ^ (k / 16) * (k % 16 + 1)) ≤ s + 1 := by
  let n := 2 ^ k
  rcases hrep with ⟨C, hmono, hsize, hrepr⟩
  have hfan : ∀ g ∈ C.gates, g.inputs.length ≤ 2 := fun g hg => (hmono g hg).2
  let S0 : Finset Nat := if C.output < n + n + C.gates.length then {C.output} else ∅
  let S := coneAux (n + n) C.gates C.gates.length S0
  let Rin := S.filter (fun u => u < n + n)
  have hS0_card : (S0.filter (fun u => u < n + n + C.gates.length)).card ≤ 0 + 1 := by
    dsimp only [S0]
    split_ifs
    · exact le_trans (Finset.card_filter_le _ _) (by simp)
    · simp
  have hRin_card : Rin.card ≤ s + 1 := by
    have h1 := coneAux_bound (n + n) C.gates hfan C.gates.length (Nat.le_refl _) S0 0 hS0_card
    dsimp only [Circuit.size] at hsize
    dsimp only [Rin, S]
    omega
  have hagree_eval : ∀ y₁ y₂ : Fin n,
      (n + y₁.val ∉ Rin) → (n + y₂.val ∉ Rin) →
      C.eval (oneEach v y₁) = C.eval (oneEach v y₂) := by
    intro y₁ y₂ hy₁ hy₂
    unfold Circuit.eval
    by_cases hout : C.output < n + n + C.gates.length
    · have houtS : C.output ∈ S :=
        coneAux_subset (n + n) C.gates C.gates.length S0 (by simp [S0, hout])
      have hclosed := coneAux_closed (n + n) C.gates C.gates.length S0
      have hag : ∀ u < n + n, u ∈ S → (oneEach v y₁).getD u false = (oneEach v y₂).getD u false := by
        intro u hu huS
        have huR : u ∈ Rin := Finset.mem_filter.mpr ⟨huS, hu⟩
        by_cases hlt : u < n
        · rw [oneEach_getD_left v y₁ u hlt, oneEach_getD_left v y₂ u hlt]
        · have hsub : u - n < n := by omega
          have heq : n + (u - n) = u := by omega
          rw [← heq, oneEach_getD_right v y₁ (u - n) hsub, oneEach_getD_right v y₂ (u - n) hsub]
          have hne1 : u - n ≠ y₁.val := fun h => hy₁ (by rw [← h, heq]; exact huR)
          have hne2 : u - n ≠ y₂.val := fun h => hy₂ (by rw [← h, heq]; exact huR)
          simp [hne1, hne2]
      have hres := circuit_cone_agree (n + n) C S hclosed (oneEach v y₁) (oneEach v y₂)
        (oneEach_length v y₁) (oneEach_length v y₂) hag C.gates.length (Nat.le_refl _)
        C.output hout houtS
      simpa only [Circuit.wires, List.take_length] using hres
    · have hlen1 : (C.wires (oneEach v y₁)).length = n + n + C.gates.length := by
        unfold Circuit.wires; rw [foldl_wires_length, oneEach_length]
      have hlen2 : (C.wires (oneEach v y₂)).length = n + n + C.gates.length := by
        unfold Circuit.wires; rw [foldl_wires_length, oneEach_length]
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega : (C.wires (oneEach v y₁)).length ≤ C.output),
        List.getElem?_eq_none (by omega : (C.wires (oneEach v y₂)).length ≤ C.output)]
  let Rright : Finset (Fin n) := Finset.univ.filter (fun y => n + y.val ∈ Rin)
  have hRr_le : Rright.card ≤ Rin.card := by
    have hsub : Rright.image (fun y : Fin n => n + y.val) ⊆ Rin := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
      exact (Finset.mem_filter.mp hy).2
    have hinj : Function.Injective (fun y : Fin n => n + y.val) := by
      intro y₁ y₂ h; apply Fin.ext; dsimp only at h; omega
    rw [← Finset.card_image_of_injective Rright hinj]
    exact Finset.card_le_card hsub
  let Av : Finset (Fin n) := Finset.univ.filter (fun y => nearBool k v y = true)
  let Rv : Finset (Fin n) := Finset.univ.filter (fun y => nearBool k v y ≠ true)
  have hAv_card : Av.card = 17 ^ (k / 16) * (k % 16 + 1) := card_near k v
  have hRv_card : Rv.card = n - 17 ^ (k / 16) * (k % 16 + 1) := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun y : Fin n => nearBool k v y = true)
    simp only [Finset.card_univ, Fintype.card_fin] at htot
    change Av.card + Rv.card = n at htot
    omega
  have hsub_or : Av ⊆ Rright ∨ Rv ⊆ Rright := by
    by_contra hboth
    rw [not_or] at hboth
    rcases Finset.not_subset.mp hboth.1 with ⟨y₁, hy₁A, hy₁R⟩
    rcases Finset.not_subset.mp hboth.2 with ⟨y₂, hy₂R0, hy₂R⟩
    have hy₁not : n + y₁.val ∉ Rin := fun hm => hy₁R (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    have hy₂not : n + y₂.val ∉ Rin := fun hm => hy₂R (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    have heq := hagree_eval y₁ y₂ hy₁not hy₂not
    rw [hrepr v y₁, hrepr v y₂] at heq
    have h1 : nearBool k v y₁ = true := (Finset.mem_filter.mp hy₁A).2
    have h2 : nearBool k v y₂ = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hy₂R0).2
    simp [h1, h2] at heq
  rcases hsub_or with hA | hR
  · have : 17 ^ (k / 16) * (k % 16 + 1) ≤ s + 1 := by
      rw [← hAv_card]
      exact le_trans (Finset.card_le_card hA) (le_trans hRr_le hRin_card)
    exact le_trans (Nat.min_le_left _ _) this
  · have : n - 17 ^ (k / 16) * (k % 16 + 1) ≤ s + 1 := by
      rw [← hRv_card]
      exact le_trans (Finset.card_le_card hR) (le_trans hRr_le hRin_card)
    exact le_trans (Nat.min_le_right _ _) this

end PEqualNP.Outside.L_lib_1767

theorem PEqualNP.Outside.L_lib_1767 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k : Nat, 1 ≤ k →
  let n := 2^k
  let near := fun x y : Fin n => ∀ b : Nat,
    ((Finset.univ : Finset (Fin k)).filter (fun i =>
      i.val / 16 = b ∧ x.val.testBit i.val ≠ y.val.testBit i.val)).card ≤ 1
  let star := fun (v x y : Fin n) => decide (x = v ∧ near x y)
  let d := 17^(k/16) * (k % 16 + 1)
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+n) C ∧
    C.size ≤ 7*n+7*k+1 ∧ PEqualNP.Represents.Represents (fun x y => decide (near x y)) C ∧
    ∃ taps : Fin n → Fin (n+n+C.size), ∀ v x y,
      (C.wires (PEqualNP.Represents.oneEach x y)).getD (taps v).val false = star v x y) ∧
  ∀ (v : Fin n) (s : Nat), PEqualNP.Represents.RepSizeAtMost (star v) s → min d (n-d) ≤ s+1) := by
  intro k hk
  dsimp only
  have hnear_eq : ∀ x y : Fin (2 ^ k),
      @decide (∀ b : Nat,
        (@Finset.filter (Fin k) (fun i => i.val / 16 = b ∧ x.val.testBit i.val ≠ y.val.testBit i.val)
          (fun i => Classical.propDecidable _) Finset.univ).card ≤ 1)
        (Classical.propDecidable _) = PEqualNP.Outside.L_lib_1767.nearBool k x y := by
    intro x y
    rw [Bool.eq_iff_iff, @decide_eq_true_eq _ (Classical.propDecidable _),
      PEqualNP.Outside.L_lib_1767.nearBool_eq_true_iff]
    unfold PEqualNP.Outside.L_lib_1767.nearProp
    constructor <;> intro h b <;>
    · convert h b using 2
      ext i
      simp [Finset.mem_filter]
  have hstar_eq : ∀ v x y : Fin (2 ^ k),
      @decide (x = v ∧ ∀ b : Nat,
        (@Finset.filter (Fin k) (fun i => i.val / 16 = b ∧ x.val.testBit i.val ≠ y.val.testBit i.val)
          (fun i => Classical.propDecidable _) Finset.univ).card ≤ 1)
        (Classical.propDecidable _) =
      (decide (x = v) && PEqualNP.Outside.L_lib_1767.nearBool k x y) := by
    intro v x y
    rw [Bool.eq_iff_iff, @decide_eq_true_eq _ (Classical.propDecidable _),
      Bool.and_eq_true, decide_eq_true_eq,
      PEqualNP.Outside.L_lib_1767.nearBool_eq_true_iff]
    unfold PEqualNP.Outside.L_lib_1767.nearProp
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun b => ?_⟩ <;>
    · convert h2 b using 2
      ext i
      simp [Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · rcases PEqualNP.Outside.L_lib_1767.part1_circuit k hk with ⟨C, h1, h2, h3, h4, taps, htaps⟩
    refine ⟨C, h1, h2, h3, ?_, taps, ?_⟩
    · intro x y
      dsimp only
      rw [h4 x y, hnear_eq x y]
    · intro v x y
      rw [htaps v x y, hstar_eq v x y]
  · intro v s hrep
    have hrep' : PEqualNP.Represents.RepSizeAtMost
        (fun x y : Fin (2 ^ k) => decide (x = v) && PEqualNP.Outside.L_lib_1767.nearBool k x y) s := by
      rcases hrep with ⟨C, h1, h2, h3⟩
      refine ⟨C, h1, h2, fun x y => ?_⟩
      have hx := h3 x y
      dsimp only at hx
      rw [hx, hstar_eq v x y]
    exact PEqualNP.Outside.L_lib_1767.part2_lower_bound k v s hrep'
