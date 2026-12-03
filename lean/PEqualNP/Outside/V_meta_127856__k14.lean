import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127856__k14

namespace SynthesisBounds
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def full64 : Nat := 18446744073709551615
def varTabs : List Nat :=
  [12297829382473034410, 14757395258967641292, 17361641481138401520,
   18374966859414961920, 18446462603027742720, 18446744069414584320]
def minComp (mask x : Nat) : Nat :=
  let nx := x ^^^ mask
  if x < nx then x else nx
def normZ (u : Bool) (Z w : Nat) : Nat :=
  let wz := w &&& Z
  if u then minComp Z wz else wz
def trivW (_u : Bool) (Z w : Nat) : Bool :=
  let wz := w &&& Z
  wz == 0 || wz == Z
def opsCount (u : Bool) : Nat :=
  if u then 4 else 2
def opU (u : Bool) (d a b : Nat) : Nat :=
  if d = 0 then a &&& b
  else if d = 1 then a ||| b
  else if !u then 0
  else if d = 2 then a &&& (b ^^^ full64)
  else (a ^^^ full64) &&& b
def flipOp (u : Bool) (d : Nat) : Nat :=
  if !u then d else if d = 2 then 3 else if d = 3 then 2 else d
def stepVal (u : Bool) (Z d a b : Nat) : Nat :=
  normZ u Z (opU u d a b)
def pairFail (u : Bool) (S : List Nat) (p q : Nat) : Bool :=
  if u then S.all (fun w => w.testBit p == w.testBit q)
  else S.all (fun w => !(w.testBit p) || w.testBit q)
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool :=
  T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def row6 (p : Nat) (i : Fin 6) : Bool :=
  (varTabs.getD i.val 0).testBit p
set_option maxHeartbeats 0 in
lemma row6_ti : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (row6 p) = p.val := by
  decide +kernel
lemma full64_tb (p : Nat) (hp : p < 64) : full64.testBit p = true := by
  have hf : ∀ q : Fin 64, full64.testBit q.val = true := by decide +kernel
  exact hf ⟨p, hp⟩
lemma full64_eq : full64 = 2 ^ 64 - 1 := rfl
lemma zero_lt64 : (0 : Nat) < 2 ^ 64 := by decide
lemma testBit_and_full {a p : Nat} (hp : p < 64) : (a &&& full64).testBit p = a.testBit p := by
  rw [Nat.testBit_and, full64_tb p hp, Bool.and_true]
lemma testBit_xor_full {a p : Nat} (hp : p < 64) : (a ^^^ full64).testBit p = !(a.testBit p) := by
  rw [Nat.testBit_xor, full64_tb p hp]
  cases a.testBit p <;> rfl
lemma getD_varTabs_lt (i : Nat) : varTabs.getD i 0 < 2 ^ 64 := by
  have : ∀ j : Fin 7, varTabs.getD j.val 0 < 2 ^ 64 := by decide +kernel
  rcases Nat.lt_or_ge i 7 with h | h
  · exact this ⟨i, h⟩
  · have : varTabs.getD i 0 = 0 := by
      simp [List.getD, List.getElem?_eq_none (by simp [varTabs]; omega : varTabs.length ≤ i)]
    rw [this]; exact zero_lt64
def evalGateNat (g : Gate) (ws : List Nat) : Nat :=
  match g.op with
  | GateOp.and => g.inputs.foldl (fun acc j => acc &&& ws.getD j 0) full64
  | GateOp.or => g.inputs.foldl (fun acc j => acc ||| ws.getD j 0) 0
  | GateOp.not =>
    match g.inputs with
    | [] => full64
    | j :: _ => (ws.getD j 0) ^^^ full64
  | _ => 0
def evalWiresNat (gs : List Gate) (init : List Nat) : List Nat :=
  gs.foldl (fun ws g => ws ++ [evalGateNat g ws]) init
lemma foldl_and_eq_all (l : List Bool) (b : Bool) :
    l.foldl (· && ·) b = (b && l.all id) := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.all_cons, id_eq, ih, Bool.and_assoc]
lemma foldl_or_eq_any (l : List Bool) (b : Bool) :
    l.foldl (· || ·) b = (b || l.any id) := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.any_cons, id_eq, ih, Bool.or_assoc]
lemma evalGateNat_bit (g : Gate) (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (ws : List Nat) (p : Nat) (hp : p < 64) :
    (evalGateNat g ws).testBit p = g.op.eval (g.inputs.map fun j => (ws.getD j 0).testBit p) := by
  rcases hg with h | h | h
  · unfold evalGateNat GateOp.eval; rw [h]
    suffices ∀ (xs : List Nat) (acc : Nat) (b : Bool), acc.testBit p = b →
        (xs.foldl (fun a j => a &&& ws.getD j 0) acc).testBit p =
          (xs.map (fun j => (ws.getD j 0).testBit p)).foldl (· && ·) b by
      have hfin := this g.inputs full64 true (full64_tb p hp)
      rw [hfin, foldl_and_eq_all, Bool.true_and]
    intro xs
    induction xs with
    | nil => intro acc b hb; exact hb
    | cons j js ih =>
      intro acc b hb
      simp only [List.foldl_cons, List.map_cons]
      apply ih
      rw [Nat.testBit_and, hb]
  · unfold evalGateNat GateOp.eval; rw [h]
    suffices ∀ (xs : List Nat) (acc : Nat) (b : Bool), acc.testBit p = b →
        (xs.foldl (fun a j => a ||| ws.getD j 0) acc).testBit p =
          (xs.map (fun j => (ws.getD j 0).testBit p)).foldl (· || ·) b by
      have hfin := this g.inputs 0 false (Nat.zero_testBit p)
      rw [hfin, foldl_or_eq_any, Bool.false_or]
    intro xs
    induction xs with
    | nil => intro acc b hb; exact hb
    | cons j js ih =>
      intro acc b hb
      simp only [List.foldl_cons, List.map_cons]
      apply ih
      rw [Nat.testBit_or, hb]
  · simp only [Set.mem_singleton_iff] at h
    unfold evalGateNat GateOp.eval; rw [h]
    cases g.inputs with
    | nil => simp [full64_tb p hp]
    | cons j _ => simp [testBit_xor_full hp]
lemma evalWiresNat_bit (gs : List Gate)
    (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (init : List Nat) (p : Nat) (hp : p < 64) :
    (evalWiresNat gs init).map (fun w => w.testBit p) =
      Circuit.wires ⟨gs, 0⟩ (init.map (fun w => w.testBit p)) := by
  unfold evalWiresNat Circuit.wires
  dsimp only
  suffices ∀ (initW : List Nat),
      (gs.foldl (fun ws g => ws ++ [evalGateNat g ws]) initW).map (fun w => w.testBit p) =
        gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
          (initW.map (fun w => w.testBit p)) from this init
  induction gs with
  | nil => intro initW; rfl
  | cons g rest ih =>
    intro initW
    have hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) := hgs g (by simp)
    have hrest : ∀ g' ∈ rest, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
      fun g' hg' => hgs g' (by simp [hg'])
    simp only [List.foldl_cons]
    have hstep : (initW ++ [evalGateNat g initW]).map (fun w => w.testBit p) =
        initW.map (fun w => w.testBit p) ++
          [g.op.eval (g.inputs.map fun i => (initW.map (fun w => w.testBit p)).getD i false)] := by
      simp only [List.map_append, List.map_singleton, evalGateNat_bit g hg initW p hp]
      congr 1; congr 1; congr 1
      apply List.map_congr_left
      intro i _
      cases hnone : initW[i]? with
      | none =>
        have hlen : initW.length ≤ i := List.getElem?_eq_none_iff.mp hnone
        have hlen2 : (initW.map (fun w => w.testBit p)).length ≤ i := by simpa using hlen
        simp [List.getD, hnone, Nat.zero_testBit, List.getElem?_eq_none_iff.mpr hlen2]
      | some w => simp [List.getD, hnone]
    rw [ih hrest (initW ++ [evalGateNat g initW]), hstep]
lemma evalWiresNat_getD_bit (C : Circuit) (hC : FanInTwo C) (init : List Nat) (i p : Nat) (hp : p < 64) :
    ((evalWiresNat C.gates init).getD i 0).testBit p =
      (C.wires (init.map (fun w => w.testBit p))).getD i false := by
  have hmap := evalWiresNat_bit C.gates (fun g hg => (hC g hg).1) init p hp
  have heq := congrArg (fun l => l.getD i false) hmap
  unfold Circuit.wires at heq ⊢
  rw [← heq]
  cases hget : (evalWiresNat C.gates init)[i]? with
  | none =>
    have hlen : (evalWiresNat C.gates init).length ≤ i := List.getElem?_eq_none_iff.mp hget
    simp [List.getD, hget, List.getElem?_eq_none_iff.mpr hlen, Nat.zero_testBit]
  | some w => simp [List.getD, hget]
def isNotG (g : Gate) : Bool :=
  match g.op with
  | GateOp.not => true
  | _ => false
lemma mono_ops (gs : List Gate) (hgs : FanInTwo ⟨gs, 0⟩) (hno : ∀ g ∈ gs, isNotG g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (hgs g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have hn := hno g hg
    simp [isNotG, h] at hn
lemma gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (_hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
      g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq, forall_exists_index, and_imp]
    intro ha _ j hj rfl
    exact hle j (ha _ j hj rfl)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
    rintro ⟨_, ⟨j, hj, rfl⟩, hb⟩
    exact ⟨b.getD j false, ⟨j, hj, rfl⟩, hle j hb⟩
lemma getD_append_last (xs : List Bool) (v : Bool) : (xs ++ [v]).getD xs.length false = v := by
  simp [List.getD]
lemma getD_append_gt (xs : List Bool) (v : Bool) {j : Nat} (hj : xs.length < j) :
    (xs ++ [v]).getD j false = false := by
  have hj2 : (xs ++ [v]).length ≤ j := by simp; omega
  simp [List.getD, List.getElem?_eq_none hj2]
lemma wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) (k : Nat) :
    ((⟨gs, k⟩ : Circuit).wires a).getD k false = true →
      ((⟨gs, k⟩ : Circuit).wires b).getD k false = true := by
  suffices ∀ (xs ys : List Bool), xs.length = ys.length →
      (∀ i, xs.getD i false = true → ys.getD i false = true) →
      ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) xs).getD i false = true →
        (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) ys).getD i false = true from
    this a b hlen hle k
  induction gs with
  | nil => intro xs ys _ hxy i hi; exact hxy i hi
  | cons g rest ih =>
    intro xs ys hxy hlxy i hi
    have hg : g.op = GateOp.and ∨ g.op = GateOp.or := hgs g (by simp)
    have hrest : ∀ g' ∈ rest, g'.op = GateOp.and ∨ g'.op = GateOp.or := fun g' hg' => hgs g' (by simp [hg'])
    simp only [List.foldl_cons] at hi ⊢
    apply ih hrest (xs ++ [g.op.eval (g.inputs.map fun j => xs.getD j false)])
      (ys ++ [g.op.eval (g.inputs.map fun j => ys.getD j false)])
    · simp [hxy]
    · intro j hj
      rcases Nat.lt_or_ge j xs.length with hlt | hge
      · have hy : j < ys.length := hxy ▸ hlt
        simp only [List.getD, List.getElem?_append_left hlt, List.getElem?_append_left hy] at hj ⊢
        exact hlxy j (by simpa [List.getD, List.getElem?_eq_getElem hlt] using hj)
      · rcases Nat.eq_or_lt_of_le hge with rfl | hgt
        · rw [getD_append_last] at hj
          rw [hxy, getD_append_last]
          exact gate_mono g hg xs ys hxy hlxy hj
        · rw [getD_append_gt _ _ hgt] at hj
          exact Bool.noConfusion hj
    · exact hi
lemma le_inputs {p q : Nat} (hq : q < 64) (hle : p &&& q = p) (i : Nat) :
    (List.ofFn (row6 p)).getD i false = true → (List.ofFn (row6 q)).getD i false = true := by
  intro hi
  rcases Nat.lt_or_ge i 6 with h | h
  · simp only [List.getD, List.getElem?_ofFn, h, ↓reduceDIte, Option.getD_some, row6] at hi ⊢
    have hp : (varTabs.getD i 0).testBit p = true := hi
    have : ∀ j : Fin 6, ∀ a b : Fin 64, a.val &&& b.val = a.val →
        (varTabs.getD j.val 0).testBit a.val = true → (varTabs.getD j.val 0).testBit b.val = true := by
      decide +kernel
    rcases Nat.lt_or_ge p 64 with hp64 | hp64
    · exact this ⟨i, h⟩ ⟨p, hp64⟩ ⟨q, hq⟩ hle hp
    · exfalso
      have hr : (varTabs.getD i 0).testBit p = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (getD_varTabs_lt i) (Nat.pow_le_pow_right (by decide) hp64))
      rw [hr] at hp; exact Bool.noConfusion hp
  · simp only [List.getD, List.getElem?_ofFn, not_lt.mpr h, ↓reduceDIte, Option.getD_none] at hi
    exact Bool.noConfusion hi
lemma markov1_of_pair {C : Circuit} {tab p q : Nat} (legal : FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf tab x)
    (hp : p < 64) (hq : q < 64) (hle : p &&& q = p)
    (htp : tab.testBit p = true) (htq : tab.testBit q = false) :
    1 ≤ C.gates.countP isNotG := by
  by_contra h0
  have hcnt : C.gates.countP isNotG = 0 := by omega
  have hno : ∀ g ∈ C.gates, isNotG g = false := by
    intro g hg
    by_contra hc
    have : isNotG g = true := by cases h : isNotG g <;> simp_all
    have hpos : 0 < C.gates.countP isNotG := List.countP_pos_iff.mpr ⟨g, hg, this⟩
    omega
  have hp_eval : C.eval (List.ofFn (row6 p)) = true := by
    rw [computes (row6 p)]; unfold fOf; rw [row6_ti ⟨p, hp⟩]; exact htp
  have hq_eval : C.eval (List.ofFn (row6 q)) = false := by
    rw [computes (row6 q)]; unfold fOf; rw [row6_ti ⟨q, hq⟩]; exact htq
  have hlen : (List.ofFn (row6 p)).length = (List.ofFn (row6 q)).length := by simp
  have hm := wires_mono C.gates (mono_ops C.gates legal hno) (List.ofFn (row6 p)) (List.ofFn (row6 q))
    hlen (le_inputs hq hle) C.output hp_eval
  simp only [Circuit.eval] at hq_eval
  rw [hm] at hq_eval
  exact Bool.noConfusion hq_eval
lemma foldl_split_not (gs : List Gate) (h : gs.countP isNotG = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNotG g = true ∧
      (∀ q ∈ pre, isNotG q = false) ∧ (∀ q ∈ post, isNotG q = false) := by
  induction gs with
  | nil => simp at h
  | cons x xs ih =>
    cases hx : isNotG x
    · rw [List.countP_cons, hx] at h; simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h
      obtain ⟨pre, g, post, heq, hgn, hp, hq⟩ := ih h
      refine ⟨x :: pre, g, post, by rw [heq]; rfl, hgn, ?_, hq⟩
      intro y hy; simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hx
      · exact hp y hy
    · rw [List.countP_cons, hx] at h; simp only [ite_true] at h
      have hz : xs.countP isNotG = 0 := by omega
      refine ⟨[], x, xs, rfl, hx, by simp, ?_⟩
      intro y hy
      by_contra hc
      have hy1 : isNotG y = true := by cases hn : isNotG y <;> simp_all
      have hpos : 0 < xs.countP isNotG := List.countP_pos_iff.mpr ⟨y, hy, hy1⟩
      omega
lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) a).length =
      a.length + gs.length := by
  induction gs generalizing a with
  | nil => simp
  | cons g rest ih => simp only [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons, List.length_nil]; omega
lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (heqv : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  rcases Nat.lt_or_ge i wa.length with hlt | hge
  · have hy : i < wb.length := hlen ▸ hlt
    simp only [List.getD, List.getElem?_append_left hlt, List.getElem?_append_left hy] at hi ⊢
    exact hle i (by simpa [List.getD, List.getElem?_eq_getElem hlt] using hi)
  · rcases Nat.eq_or_lt_of_le hge with rfl | hgt
    · rw [getD_append_last] at hi
      rw [hlen, getD_append_last]
      exact heqv ▸ hi
    · rw [getD_append_gt _ _ hgt] at hi
      exact Bool.noConfusion hi
lemma not_eval_anti (g : Gate) (hg : isNotG g = true) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true)
    (h1 : g.op.eval (g.inputs.map fun i => wb.getD i false) = true) :
    g.op.eval (g.inputs.map fun i => wa.getD i false) = true := by
  cases hgop : g.op <;> simp [isNotG, hgop] at hg
  cases hgi : g.inputs with
  | nil => simp [GateOp.eval, hgop, hgi]
  | cons j _ =>
    simp only [GateOp.eval, hgop, hgi, List.map_cons, List.headD_cons] at h1 ⊢
    cases hwa : wa.getD j false
    · rfl
    · have := hle j hwa
      rw [this] at h1
      exact Bool.noConfusion h1
lemma markov2_of_chain {C : Circuit} {tab p0 p1 p2 p3 : Nat} (legal : FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf tab x)
    (hp0 : p0 < 64) (hp1 : p1 < 64) (hp2 : p2 < 64) (hp3 : p3 < 64)
    (h01 : p0 &&& p1 = p0) (h12 : p1 &&& p2 = p1) (h23 : p2 &&& p3 = p2)
    (ht0 : tab.testBit p0 = true) (ht1 : tab.testBit p1 = false)
    (ht2 : tab.testBit p2 = true) (ht3 : tab.testBit p3 = false) :
    2 ≤ C.gates.countP isNotG := by
  by_contra hlt2
  rcases Nat.eq_or_lt_of_le (by omega : C.gates.countP isNotG ≤ 1) with h1 | h0
  · obtain ⟨pre, g, post, heq, hgn, hpre, hpost⟩ := foldl_split_not C.gates h1
    have hp_legal : FanInTwo ⟨pre, 0⟩ := fun q hq => legal q (by rw [heq]; simp [hq])
    have hq_legal : FanInTwo ⟨post, 0⟩ := fun q hq => legal q (by rw [heq]; simp [hq])
    let x := fun p => List.ofFn (row6 p)
    let preW := fun p => (⟨pre, 0⟩ : Circuit).wires (x p)
    let gval := fun p => g.op.eval (g.inputs.map fun i => (preW p).getD i false)
    have wsplit : ∀ p, C.wires (x p) =
        (⟨post, C.output⟩ : Circuit).wires (preW p ++ [gval p]) := by
      intro p
      simp only [Circuit.wires, heq, List.foldl_append, List.foldl_cons]
      rfl
    have eval_bit : ∀ (p : Nat), p < 64 → (C.wires (x p)).getD C.output false = tab.testBit p := by
      intro p hp
      have := computes (row6 p)
      unfold Circuit.eval fOf at this
      rw [row6_ti ⟨p, hp⟩] at this
      exact this
    have l01 : (preW p0).length = (preW p1).length := by dsimp only [preW, Circuit.wires]; rw [wires_len, wires_len]; simp [x]
    have l12 : (preW p1).length = (preW p2).length := by dsimp only [preW, Circuit.wires]; rw [wires_len, wires_len]; simp [x]
    have l23 : (preW p2).length = (preW p3).length := by dsimp only [preW, Circuit.wires]; rw [wires_len, wires_len]; simp [x]
    have mpre := mono_ops pre hp_legal hpre
    have mpost := mono_ops post hq_legal hpost
    have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
      fun i hi => wires_mono pre mpre (x p0) (x p1) (by simp [x]) (le_inputs hp1 h01) i hi
    have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
      fun i hi => wires_mono pre mpre (x p1) (x p2) (by simp [x]) (le_inputs hp2 h12) i hi
    have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
      fun i hi => wires_mono pre mpre (x p2) (x p3) (by simp [x]) (le_inputs hp3 h23) i hi
    cases hv1 : gval p1
    · have hv2 : gval p2 = false := by
        cases h2 : gval p2
        · rfl
        · have := not_eval_anti g hgn hpre12 h2
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
      have hv3 : gval p3 = false := by
        cases h3 : gval p3
        · rfl
        · have := not_eval_anti g hgn hpre23 h3
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
      have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
      have hw : (C.wires (x p3)).getD C.output false = true := by
        rw [wsplit p3]
        apply wires_mono post mpost (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3])
          (by simp [l23]) hstep23 C.output
        rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
      have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have hv0 : gval p0 = true := not_eval_anti g hgn hpre01 hv1
      have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
      have hw : (C.wires (x p1)).getD C.output false = true := by
        rw [wsplit p1]
        apply wires_mono post mpost (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1])
          (by simp [l01]) hstep01 C.output
        rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  · have h1 := markov1_of_pair legal computes hp0 hp1 h01 ht0 ht1
    omega
lemma countP_split (gs : List Gate) :
    gs.countP (fun q => !isNotG q) + gs.countP isNotG = gs.length := by
  induction gs with
  | nil => simp
  | cons g rest ih =>
    cases hn : isNotG g <;> simp [List.countP_cons, hn, List.length_cons] <;> omega
def ValidProg (u : Bool) (Z : Nat) : List Nat → List (Nat × Nat × Nat) → Nat → Prop
  | S, [], T => T ∈ S
  | S, (a, b, d) :: rest, T =>
    a ∈ S ∧ b ∈ S ∧ d < opsCount u ∧ ValidProg u Z (stepVal u Z d a b :: S) rest T
def varsOf (u : Bool) (Z : Nat) : List Nat :=
  (varTabs.map (normZ u Z)).filter (fun w => !trivW u Z w)
def LowU (u : Bool) (Z tab L : Nat) : Prop :=
  ∀ (P : List (Nat × Nat × Nat)),
    ValidProg u Z (varsOf u Z) P (normZ u Z tab) → L ≤ P.length
lemma minComp_eq_or {m x : Nat} (hx : x &&& m = x) :
    minComp m x = x ∨ minComp m x = x ^^^ m := by
  unfold minComp
  dsimp only
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
lemma minComp_xor_self {m x : Nat} (hm : m ≤ full64) (hx : x &&& m = x) :
    minComp m (x ^^^ m) = minComp m x := by
  have hlt : m < 2 ^ 64 := by rw [full64_eq] at hm; omega
  have hxlt : x < 2 ^ 64 := by
    have hxm : x ≤ m := hx ▸ Nat.and_le_right
    omega
  have hxx : (x ^^^ m) ^^^ m = x := by
    apply Nat.eq_of_testBit_eq; intro p
    simp only [Nat.testBit_xor]
    cases x.testBit p <;> cases m.testBit p <;> rfl
  unfold minComp
  dsimp only
  rw [hxx]
  split_ifs with h1 h2 h2
  · omega
  · rfl
  · rfl
  · have he : x = x ^^^ m := by omega
    rw [← he]
lemma normZ_xor_full {u : Bool} {Z w : Nat} (hZ : Z ≤ full64) (hu : u = true) :
    normZ u Z (w ^^^ full64) = normZ u Z w := by
  subst hu
  unfold normZ
  dsimp only [ite_true]
  have heq : (w ^^^ full64) &&& Z = (w &&& Z) ^^^ Z := by
    apply Nat.eq_of_testBit_eq; intro p
    rcases Nat.lt_or_ge p 64 with hp | hp
    · simp only [Nat.testBit_and, Nat.testBit_xor, testBit_xor_full hp]
      cases w.testBit p <;> cases Z.testBit p <;> rfl
    · have hZ64 : Z < 2 ^ 64 := by rw [full64_eq] at hZ; omega
      have hZp : Z.testBit p = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ64 (Nat.pow_le_pow_right (by decide) hp))
      simp [Nat.testBit_and, Nat.testBit_xor, hZp]
  rw [heq]
  exact minComp_xor_self hZ (by apply Nat.eq_of_testBit_eq; intro p; simp only [Nat.testBit_and]; cases w.testBit p <;> cases Z.testBit p <;> rfl)
lemma normZ_and_full {u : Bool} {Z w : Nat} (hZ : Z ≤ full64) :
    normZ u Z (w &&& full64) = normZ u Z w := by
  have heq : (w &&& full64) &&& Z = w &&& Z := by
    apply Nat.eq_of_testBit_eq; intro p
    rcases Nat.lt_or_ge p 64 with hp | hp
    · simp only [Nat.testBit_and, testBit_and_full hp]
    · have hZ64 : Z < 2 ^ 64 := by rw [full64_eq] at hZ; omega
      have hZp : Z.testBit p = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ64 (Nat.pow_le_pow_right (by decide) hp))
      simp [Nat.testBit_and, hZp]
  unfold normZ; rw [heq]
def eqZ (u : Bool) (Z a b : Nat) : Bool :=
  let az := a &&& Z
  let bz := b &&& Z
  az == bz || (u && az == (bz ^^^ Z))
lemma and_idem_r (a Z : Nat) : (a &&& Z) &&& Z = a &&& Z := by
  apply Nat.eq_of_testBit_eq; intro p
  simp only [Nat.testBit_and]; cases a.testBit p <;> cases Z.testBit p <;> rfl
lemma and_sub_mask {Z Z1 a : Nat} (hsub : Z &&& Z1 = Z) : (a &&& Z1) &&& Z = a &&& Z := by
  apply Nat.eq_of_testBit_eq; intro p
  have h1 := congrArg (fun n => n.testBit p) hsub
  simp only [Nat.testBit_and] at h1 ⊢
  cases hz : Z.testBit p <;> cases hz1 : Z1.testBit p <;> cases ha : a.testBit p <;> simp_all
lemma trivW_iff (u : Bool) (Z w : Nat) :
    trivW u Z w = true ↔ (w &&& Z = 0) ∨ (w &&& Z = Z) := by
  unfold trivW
  simp only [Bool.or_eq_true, beq_iff_eq]
lemma normZ_trivW (u : Bool) {Z w : Nat} (hZ : Z ≤ full64) :
    trivW u Z (normZ u Z w) = trivW u Z w := by
  cases u
  · simp [normZ, trivW, and_idem_r]
  · unfold normZ; simp only [ite_true]
    rcases minComp_eq_or (and_idem_r w Z) with hm | hm <;> rw [hm]
    · simp [trivW, and_idem_r]
    · apply Bool.eq_iff_iff.mpr
      rw [trivW_iff, trivW_iff]
      have hx : ((w &&& Z) ^^^ Z) &&& Z = (w &&& Z) ^^^ Z := by
        apply Nat.eq_of_testBit_eq; intro p
        simp only [Nat.testBit_and, Nat.testBit_xor]
        cases w.testBit p <;> cases Z.testBit p <;> rfl
      rw [hx]
      have hxx : ∀ a b : Nat, (a ^^^ Z = b ↔ a = b ^^^ Z) := by
        intro a b
        constructor
        · intro h; rw [← h]; apply Nat.eq_of_testBit_eq; intro p
          simp only [Nat.testBit_xor]; cases a.testBit p <;> cases Z.testBit p <;> rfl
        · intro h; rw [h]; apply Nat.eq_of_testBit_eq; intro p
          simp only [Nat.testBit_xor]; cases b.testBit p <;> cases Z.testBit p <;> rfl
      have hz0 : 0 ^^^ Z = Z := by
        apply Nat.eq_of_testBit_eq; intro p; simp only [Nat.testBit_xor, Nat.zero_testBit]; cases Z.testBit p <;> rfl
      have hzz : Z ^^^ Z = 0 := by
        apply Nat.eq_of_testBit_eq; intro p; simp only [Nat.testBit_xor, Nat.zero_testBit]; cases Z.testBit p <;> rfl
      rw [hxx (w &&& Z) 0, hz0, hxx (w &&& Z) Z, hzz, or_comm]
lemma eqZ_iff (u : Bool) {Z a b : Nat} (hZ : Z ≤ full64) :
    eqZ u Z a b = true ↔ normZ u Z a = normZ u Z b := by
  unfold eqZ normZ
  cases u
  · simp only [Bool.false_and, Bool.or_false, beq_iff_eq, Bool.false_eq_true, ite_false]
  · simp only [Bool.true_and, Bool.or_eq_true, beq_iff_eq, ite_true]
    constructor
    · rintro (h | h)
      · rw [h]
      · rw [h]; exact minComp_xor_self hZ (and_idem_r b Z)
    · intro h
      have ha := minComp_eq_or (and_idem_r a Z)
      have hb := minComp_eq_or (and_idem_r b Z)
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · left; exact ha.symm.trans (h.trans hb)
      · right; exact ha.symm.trans (h.trans hb)
      · right
        have h1 : (a &&& Z) ^^^ Z = b &&& Z := ha.symm.trans (h.trans hb)
        apply Nat.eq_of_testBit_eq; intro p
        have hp := congrArg (fun n => n.testBit p) h1
        simp only [Nat.testBit_and, Nat.testBit_xor] at hp ⊢
        cases hpa : a.testBit p <;> cases hpb : b.testBit p <;> cases hpz : Z.testBit p <;> simp_all
      · left
        have h1 : (a &&& Z) ^^^ Z = (b &&& Z) ^^^ Z := ha.symm.trans (h.trans hb)
        apply Nat.eq_of_testBit_eq; intro p
        have hp := congrArg (fun n => n.testBit p) h1
        simp only [Nat.testBit_and, Nat.testBit_xor] at hp ⊢
        cases hpa : a.testBit p <;> cases hpb : b.testBit p <;> cases hpz : Z.testBit p <;> simp_all
lemma normZ_idem (u : Bool) {Z Z1 w : Nat} (hZ : Z ≤ full64) (hsub : Z &&& Z1 = Z) :
    normZ u Z (normZ u Z1 w) = normZ u Z w := by
  cases u
  · unfold normZ; simp only [Bool.false_eq_true, ite_false]; exact and_sub_mask hsub
  · unfold normZ; simp only [ite_true]
    rcases minComp_eq_or (and_idem_r w Z1) with hm | hm
    · rw [hm, and_sub_mask hsub]
    · rw [hm]
      have heq : ((w &&& Z1) ^^^ Z1) &&& Z = (w &&& Z) ^^^ Z := by
        apply Nat.eq_of_testBit_eq; intro p
        have h1 := congrArg (fun n => n.testBit p) hsub
        simp only [Nat.testBit_and, Nat.testBit_xor] at h1 ⊢
        cases hw : w.testBit p <;> cases hz1 : Z1.testBit p <;> cases hz : Z.testBit p <;> simp_all
      rw [heq]
      exact minComp_xor_self hZ (and_idem_r w Z)
lemma normZ_stepVal {u : Bool} {Z d a b : Nat} (hZ : Z ≤ full64) :
    normZ u Z (stepVal u Z d a b) = stepVal u Z d a b :=
  normZ_idem u hZ (Nat.and_self Z)
lemma stepVal_flip {u : Bool} {Z d a b : Nat} (hZ : Z ≤ full64) (hd : d < opsCount u) :
    stepVal u Z d a b = stepVal u Z (flipOp u d) b a := by
  unfold stepVal normZ flipOp opU
  have heq : ∀ x y : Nat, (x &&& Z) = (y &&& Z) →
      (if u then minComp Z (x &&& Z) else x &&& Z) =
        (if u then minComp Z (y &&& Z) else y &&& Z) := fun _ _ h => by rw [h]
  apply heq
  apply Nat.eq_of_testBit_eq; intro p
  rcases Nat.lt_or_ge p 64 with hp | hp
  · cases hu : u <;> simp [opsCount, hu] at hd ⊢
    · rcases Nat.lt_or_ge d 1 with h0 | h0
      · have : d = 0 := by omega
        subst this; simp [Nat.testBit_and, Bool.and_comm]
      · have : d = 1 := by omega
        subst this; simp [Nat.testBit_and, Nat.testBit_or, Bool.or_comm]
    · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;>
        simp [Nat.testBit_and, Nat.testBit_or, testBit_xor_full hp, Bool.and_comm, Bool.or_comm, Bool.and_left_comm]
  · have hZ64 : Z < 2 ^ 64 := by rw [full64_eq] at hZ; omega
    have hZp : Z.testBit p = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ64 (Nat.pow_le_pow_right (by decide) hp))
    simp [Nat.testBit_and, hZp]
lemma flipOp_lt (u : Bool) {d : Nat} (hd : d < opsCount u) : flipOp u d < opsCount u := by
  cases u <;> simp only [flipOp, opsCount] at hd ⊢ <;> split_ifs at * <;> omega
def opB (u : Bool) (d : Nat) (a b : Bool) : Bool :=
  if d = 0 then a && b
  else if d = 1 then a || b
  else if !u then false
  else if d = 2 then a && !b
  else (!a) && b
def normD (fa fb : Bool) (d : Nat) : Nat :=
  if !fa && !fb then d
  else if !fa && fb then (if d = 0 then 2 else if d = 1 then 3 else if d = 2 then 0 else 1)
  else if fa && !fb then (if d = 0 then 3 else if d = 1 then 2 else if d = 2 then 1 else 0)
  else (if d = 0 then 1 else if d = 1 then 0 else if d = 2 then 3 else 2)
lemma normD_lt (fa fb : Bool) (d : Fin 4) : normD fa fb d.val < 4 := by
  revert fa fb d; decide
lemma normD_spec (d : Fin 4) (fa fb a b : Bool) :
    opB true d.val a b =
      (let v := opB true (normD fa fb d.val) (if fa then !a else a) (if fb then !b else b)
       if (!fa && fb && (d.val = 1 || d.val = 3)) || (fa && !fb && (d.val = 1 || d.val = 2)) ||
          (fa && fb && (d.val = 0 || d.val = 1)) then !v else v) := by
  revert d fa fb a b; decide
lemma trivL_spec (u : Bool) (d : Fin 4) (ta : Bool) :
    d.val < opsCount u →
      (∀ b, opB u d.val ta b = false) ∨
      (∀ b, opB u d.val ta b = true) ∨
      (∀ b, opB u d.val ta b = b) ∨
      (u = true ∧ ∀ b, opB u d.val ta b = !b) := by
  revert u d ta; decide
lemma testBit_opU (u : Bool) (d a b p : Nat) (hp : p < 64) :
    (opU u d a b).testBit p = opB u d (a.testBit p) (b.testBit p) := by
  unfold opU opB
  rcases Nat.lt_or_ge d 3 with hd3 | hd3
  · split_ifs with h0 h1 hu h2 <;> simp [Nat.testBit_and, Nat.testBit_or, testBit_xor_full hp, Nat.zero_testBit]
  · split_ifs with h0 h1 hu h2 <;> try omega
    · simp [Nat.zero_testBit]
    · simp [Nat.testBit_and, testBit_xor_full hp]
lemma stepVal_norm_inputs {u : Bool} {Z Z1 d a b : Nat} (hZ : Z ≤ full64) (hZ1 : Z1 ≤ full64)
    (hsub : Z &&& Z1 = Z) (hd : d < opsCount u) :
    ∃ d' < opsCount u, stepVal u Z d a b = stepVal u Z d' (normZ u Z1 a) (normZ u Z1 b) := by
  have hZ64 : Z < 2 ^ 64 := by rw [full64_eq] at hZ; omega
  have mask_bit : ∀ p, 64 ≤ p → Z.testBit p = false := fun p hp =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ64 (Nat.pow_le_pow_right (by decide) hp))
  cases u
  · refine ⟨d, hd, ?_⟩
    show normZ false Z (opU false d a b) = normZ false Z (opU false d (normZ false Z1 a) (normZ false Z1 b))
    unfold normZ; simp only [Bool.false_eq_true, ↓reduceIte]
    have h01 : d = 0 ∨ d = 1 := by unfold opsCount at hd; dsimp at hd; omega
    apply Nat.eq_of_testBit_eq; intro p
    rcases Nat.lt_or_ge p 64 with hp | hp
    · simp only [Nat.testBit_and, testBit_opU false d a b p hp,
        testBit_opU false d (a &&& Z1) (b &&& Z1) p hp]
      have hz := congrArg (fun n => n.testBit p) hsub
      simp only [Nat.testBit_and] at hz
      rcases h01 with rfl | rfl <;>
        (simp only [opB] at *; cases hpa : a.testBit p <;> cases hpb : b.testBit p <;>
          cases hpz : Z.testBit p <;> cases hpz1 : Z1.testBit p <;> simp_all)
    · simp [Nat.testBit_and, mask_bit p hp]
  · let a1 := normZ true Z1 a
    let b1 := normZ true Z1 b
    have ha : a1 &&& Z = a &&& Z ∨ a1 &&& Z = (a &&& Z) ^^^ Z := by
      rcases minComp_eq_or (and_idem_r a Z1) with hm | hm
      · left; simpa [a1, normZ, hm] using and_sub_mask hsub
      · right
        have ha1 : a1 = (a &&& Z1) ^^^ Z1 := by simp [a1, normZ, hm]
        apply Nat.eq_of_testBit_eq; intro p
        have hp1 := congrArg (fun n => n.testBit p) ha1
        have hs := congrArg (fun n => n.testBit p) hsub
        simp only [Nat.testBit_and, Nat.testBit_xor] at hp1 hs ⊢
        rw [hp1]
        cases hpa : a.testBit p <;> cases hpz1 : Z1.testBit p <;> cases hpz : Z.testBit p <;> simp_all
    have hb : b1 &&& Z = b &&& Z ∨ b1 &&& Z = (b &&& Z) ^^^ Z := by
      rcases minComp_eq_or (and_idem_r b Z1) with hm | hm
      · left; simpa [b1, normZ, hm] using and_sub_mask hsub
      · right
        have hb1 : b1 = (b &&& Z1) ^^^ Z1 := by simp [b1, normZ, hm]
        apply Nat.eq_of_testBit_eq; intro p
        have hp1 := congrArg (fun n => n.testBit p) hb1
        have hs := congrArg (fun n => n.testBit p) hsub
        simp only [Nat.testBit_and, Nat.testBit_xor] at hp1 hs ⊢
        rw [hp1]
        cases hpb : b.testBit p <;> cases hpz1 : Z1.testBit p <;> cases hpz : Z.testBit p <;> simp_all
    have hd4 : d < 4 := by simpa [opsCount] using hd
    let fa := !(a1 &&& Z == a &&& Z)
    let fb := !(b1 &&& Z == b &&& Z)
    have hfa : ∀ p, Z.testBit p = true → a1.testBit p = if fa then !(a.testBit p) else a.testBit p := by
      intro p hZp
      rcases ha with h | h
      · have he : fa = false := by simp [fa, h]
        have hp := congrArg (fun n => n.testBit p) h
        simp only [Nat.testBit_and, hZp, Bool.and_true] at hp
        simp [he, hp]
      · cases hfz : fa
        · have heq : a1 &&& Z = a &&& Z := by simpa [fa] using hfz
          have hp := congrArg (fun n => n.testBit p) heq
          simp only [Nat.testBit_and, hZp, Bool.and_true] at hp; simp [hp]
        · have hp := congrArg (fun n => n.testBit p) h
          simp only [Nat.testBit_and, Nat.testBit_xor, hZp, Bool.and_true] at hp; simp [hp]
    have hfb : ∀ p, Z.testBit p = true → b1.testBit p = if fb then !(b.testBit p) else b.testBit p := by
      intro p hZp
      rcases hb with h | h
      · have he : fb = false := by simp [fb, h]
        have hp := congrArg (fun n => n.testBit p) h
        simp only [Nat.testBit_and, hZp, Bool.and_true] at hp
        simp [he, hp]
      · cases hfz : fb
        · have heq : b1 &&& Z = b &&& Z := by simpa [fb] using hfz
          have hp := congrArg (fun n => n.testBit p) heq
          simp only [Nat.testBit_and, hZp, Bool.and_true] at hp; simp [hp]
        · have hp := congrArg (fun n => n.testBit p) h
          simp only [Nat.testBit_and, Nat.testBit_xor, hZp, Bool.and_true] at hp; simp [hp]
    let d' := normD fa fb d
    have hd' : d' < opsCount true := by simpa [opsCount] using normD_lt fa fb ⟨d, hd4⟩
    refine ⟨d', hd', ?_⟩
    show normZ true Z (opU true d a b) = normZ true Z (opU true d' a1 b1)
    unfold normZ; simp only [ite_true]
    let flipOut := (!fa && fb && (d = 1 || d = 3)) || (fa && !fb && (d = 1 || d = 2)) ||
      (fa && fb && (d = 0 || d = 1))
    have hraw : opU true d a b &&& Z =
        if flipOut then (opU true d' a1 b1 &&& Z) ^^^ Z else opU true d' a1 b1 &&& Z := by
      split_ifs with hf
      · apply Nat.eq_of_testBit_eq; intro p
        rcases Nat.lt_or_ge p 64 with hp | hp
        · cases hZp : Z.testBit p
          · simp [Nat.testBit_and, Nat.testBit_xor, hZp]
          · have hsp := normD_spec ⟨d, hd4⟩ fa fb (a.testBit p) (b.testBit p)
            have hfl : flipOut = true := hf
            dsimp only at hsp
            rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, hZp, Bool.and_true, Bool.and_true,
              testBit_opU true d a b p hp, testBit_opU true d' a1 b1 p hp, hfa p hZp, hfb p hZp]
            simpa [flipOut, d', hfl] using hsp
        · simp [Nat.testBit_and, Nat.testBit_xor, mask_bit p hp]
      · apply Nat.eq_of_testBit_eq; intro p
        rcases Nat.lt_or_ge p 64 with hp | hp
        · cases hZp : Z.testBit p
          · simp [Nat.testBit_and, hZp]
          · have hsp := normD_spec ⟨d, hd4⟩ fa fb (a.testBit p) (b.testBit p)
            have hfl : flipOut = false := by cases hc : flipOut <;> simp_all
            dsimp only at hsp
            rw [Nat.testBit_and, Nat.testBit_and, hZp, Bool.and_true, Bool.and_true,
              testBit_opU true d a b p hp, testBit_opU true d' a1 b1 p hp, hfa p hZp, hfb p hZp]
            simpa [flipOut, d', hfl] using hsp
        · simp [Nat.testBit_and, mask_bit p hp]
    rw [hraw]
    split_ifs
    · exact minComp_xor_self hZ (and_idem_r (opU true d' a1 b1) Z)
    · rfl
lemma stepVal_triv_left {u : Bool} {Z d a b : Nat} (hZ : Z ≤ full64) (hd : d < opsCount u)
    (ht : trivW u Z a = true) :
    trivW u Z (stepVal u Z d a b) = true ∨
      eqZ u Z (stepVal u Z d a b) a = true ∨
      eqZ u Z (stepVal u Z d a b) b = true := by
  have hZ64 : Z < 2 ^ 64 := by rw [full64_eq] at hZ; omega
  have mask_bit : ∀ p, 64 ≤ p → Z.testBit p = false := fun p hp =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ64 (Nat.pow_le_pow_right (by decide) hp))
  suffices hraw : trivW u Z (opU u d a b) = true ∨
      eqZ u Z (opU u d a b) a = true ∨ eqZ u Z (opU u d a b) b = true by
    rcases hraw with h | h | h
    · left; simpa [stepVal, normZ_trivW u hZ] using h
    · right; left; rw [eqZ_iff u hZ] at h ⊢; unfold stepVal; rwa [normZ_idem u hZ (Nat.and_self Z)]
    · right; right; rw [eqZ_iff u hZ] at h ⊢; unfold stepVal; rwa [normZ_idem u hZ (Nat.and_self Z)]
  have hd4 : d < 4 := by cases u <;> simp [opsCount] at hd <;> omega
  rw [trivW_iff] at ht
  rcases ht with ha0 | haZ
  · rcases trivL_spec u ⟨d, hd4⟩ false hd with h | h | h | ⟨hu, h⟩
    · left; rw [trivW_iff]; left; apply Nat.eq_of_testBit_eq; intro p
      rcases Nat.lt_or_ge p 64 with hp | hp
      · cases hZp : Z.testBit p
        · simp [Nat.testBit_and, hZp]
        · have h0 := congrArg (fun n => n.testBit p) ha0
          simp only [Nat.testBit_and, Nat.zero_testBit, hZp, Bool.and_true] at h0
          rw [Nat.testBit_and, testBit_opU u d a b p hp, h0, h (b.testBit p), Bool.false_and, Nat.zero_testBit]
      · simp [Nat.testBit_and, mask_bit p hp]
    · left; rw [trivW_iff]; right; apply Nat.eq_of_testBit_eq; intro p
      rcases Nat.lt_or_ge p 64 with hp | hp
      · cases hZp : Z.testBit p
        · simp [Nat.testBit_and, hZp]
        · have h0 := congrArg (fun n => n.testBit p) ha0
          simp only [Nat.testBit_and, Nat.zero_testBit, hZp, Bool.and_true] at h0
          rw [Nat.testBit_and, testBit_opU u d a b p hp, h0, h (b.testBit p), Bool.true_and, hZp]
      · simp [Nat.testBit_and, mask_bit p hp]
    · right; right; unfold eqZ; simp only [Bool.or_eq_true, beq_iff_eq]; left
      apply Nat.eq_of_testBit_eq; intro p
      rcases Nat.lt_or_ge p 64 with hp | hp
      · cases hZp : Z.testBit p
        · simp [Nat.testBit_and, hZp]
        · have h0 := congrArg (fun n => n.testBit p) ha0
          simp only [Nat.testBit_and, Nat.zero_testBit, hZp, Bool.and_true] at h0
          rw [Nat.testBit_and, Nat.testBit_and, testBit_opU u d a b p hp, h0, h (b.testBit p), hZp, Bool.and_true]
      · simp [Nat.testBit_and, mask_bit p hp]
    · subst hu; right; right; unfold eqZ; simp only [Bool.true_and, Bool.or_eq_true, beq_iff_eq]; right
      apply Nat.eq_of_testBit_eq; intro p
      rcases Nat.lt_or_ge p 64 with hp | hp
      · cases hZp : Z.testBit p
        · simp [Nat.testBit_and, Nat.testBit_xor, hZp]
        · have h0 := congrArg (fun n => n.testBit p) ha0
          simp only [Nat.testBit_and, Nat.zero_testBit, hZp, Bool.and_true] at h0
          rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, testBit_opU true d a b p hp, h0, h (b.testBit p), hZp, Bool.and_true, Bool.and_true]
          cases b.testBit p <;> rfl
      · simp [Nat.testBit_and, Nat.testBit_xor, mask_bit p hp]
  · rcases trivL_spec u ⟨d, hd4⟩ true hd with h | h | h | ⟨hu, h⟩
    · left; rw [trivW_iff]; left; apply Nat.eq_of_testBit_eq; intro p
      rcases Nat.lt_or_ge p 64 with hp | hp
      · cases hZp : Z.testBit p
        · simp [Nat.testBit_and, hZp]
        · have h0 := congrArg (fun n => n.testBit p) haZ
          simp only [Nat.testBit_and, hZp, Bool.and_true] at h0
          rw [Nat.testBit_and, testBit_opU u d a b p hp, h0, h (b.testBit p), Bool.false_and, Nat.zero_testBit]
      · simp [Nat.testBit_and, mask_bit p hp]
    · left; rw [trivW_iff]; right; apply Nat.eq_of_testBit_eq; intro p
      rcases Nat.lt_or_ge p 64 with hp | hp
      · cases hZp : Z.testBit p
        · simp [Nat.testBit_and, hZp]
        · have h0 := congrArg (fun n => n.testBit p) haZ
          simp only [Nat.testBit_and, hZp, Bool.and_true] at h0
          rw [Nat.testBit_and, testBit_opU u d a b p hp, h0, h (b.testBit p), Bool.true_and, hZp]
      · simp [Nat.testBit_and, mask_bit p hp]
    · right; right; unfold eqZ; simp only [Bool.or_eq_true, beq_iff_eq]; left
      apply Nat.eq_of_testBit_eq; intro p
      rcases Nat.lt_or_ge p 64 with hp | hp
      · cases hZp : Z.testBit p
        · simp [Nat.testBit_and, hZp]
        · have h0 := congrArg (fun n => n.testBit p) haZ
          simp only [Nat.testBit_and, hZp, Bool.and_true] at h0
          rw [Nat.testBit_and, Nat.testBit_and, testBit_opU u d a b p hp, h0, h (b.testBit p), hZp, Bool.and_true]
      · simp [Nat.testBit_and, mask_bit p hp]
    · subst hu; right; right; unfold eqZ; simp only [Bool.true_and, Bool.or_eq_true, beq_iff_eq]; right
      apply Nat.eq_of_testBit_eq; intro p
      rcases Nat.lt_or_ge p 64 with hp | hp
      · cases hZp : Z.testBit p
        · simp [Nat.testBit_and, Nat.testBit_xor, hZp]
        · have h0 := congrArg (fun n => n.testBit p) haZ
          simp only [Nat.testBit_and, hZp, Bool.and_true] at h0
          rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, testBit_opU true d a b p hp, h0, h (b.testBit p), hZp, Bool.and_true, Bool.and_true]
          cases b.testBit p <;> rfl
      · simp [Nat.testBit_and, Nat.testBit_xor, mask_bit p hp]
lemma stepVal_triv_in {u : Bool} {Z d a b : Nat} (hZ : Z ≤ full64) (hd : d < opsCount u)
    (ht : trivW u Z a = true ∨ trivW u Z b = true) :
    trivW u Z (stepVal u Z d a b) = true ∨
      eqZ u Z (stepVal u Z d a b) a = true ∨
      eqZ u Z (stepVal u Z d a b) b = true := by
  rcases ht with ha | hb
  · exact stepVal_triv_left hZ hd ha
  · rw [stepVal_flip hZ hd]
    rcases stepVal_triv_left hZ (flipOp_lt u hd) hb with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
lemma mem_varsOf_of_norm {u : Bool} {Z w : Nat} (hZ : Z ≤ full64)
    (hw : w ∈ varTabs) (hnt : !trivW u Z w = true) :
    normZ u Z w ∈ varsOf u Z := by
  unfold varsOf
  rw [List.mem_filter]
  refine ⟨List.mem_map.mpr ⟨w, hw, rfl⟩, ?_⟩
  rw [Bool.not_eq_true'] at hnt ⊢
  rw [normZ_trivW u hZ]
  exact hnt
lemma evalGateNat_step (u : Bool) (g : Gate) (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) (hno : u = false → isNotG g = false)
    (ws S : List Nat) (hws : ∀ j, trivW u full64 (ws.getD j 0) = true ∨ normZ u full64 (ws.getD j 0) ∈ S) :
    (trivW u full64 (evalGateNat g ws) = true) ∨
      (normZ u full64 (evalGateNat g ws) ∈ S) ∨
      (isNotG g = false ∧ ∃ a ∈ S, ∃ b ∈ S, ∃ d < opsCount u,
        normZ u full64 (evalGateNat g ws) = stepVal u full64 d a b) := by
  have hF : full64 ≤ full64 := Nat.le_refl _
  rcases hg with h | h | h
  · have hni : isNotG g = false := by simp [isNotG, h]
    cases hi0 : g.inputs with
    | nil =>
      left; simp [evalGateNat, h, hi0, trivW]
    | cons i rest =>
      cases hi1 : rest with
      | nil =>
        have hr : evalGateNat g ws = full64 &&& ws.getD i 0 := by simp [evalGateNat, h, hi0, hi1]
        have hn : normZ u full64 (evalGateNat g ws) = normZ u full64 (ws.getD i 0) := by
          rw [hr]; unfold normZ
          have ha : (full64 &&& ws.getD i 0) &&& full64 = ws.getD i 0 &&& full64 := by
            apply Nat.eq_of_testBit_eq; intro p
            rcases Nat.lt_or_ge p 64 with hp | hp
            · simp [Nat.testBit_and, full64_tb p hp]
            · have hf64 : full64 < 2 ^ 64 := by rw [full64_eq]; omega
              have hfp : full64.testBit p = false :=
                Nat.testBit_lt_two_pow (lt_of_lt_of_le hf64 (Nat.pow_le_pow_right (by decide) hp))
              simp [Nat.testBit_and, hfp]
          rw [ha]
        rcases hws i with ht | hm
        · left; rw [← normZ_trivW u hF, hn, normZ_trivW u hF]; exact ht
        · right; left; rw [hn]; exact hm
      | cons j rest2 =>
        have hlen2 : rest2 = [] := by rw [hi0, hi1] at hlen; simp only [List.length_cons] at hlen; exact List.length_eq_zero_iff.mp (by omega)
        subst hlen2
        have hr : evalGateNat g ws = (full64 &&& ws.getD i 0) &&& ws.getD j 0 := by
          simp [evalGateNat, h, hi0, hi1]
        have heq_raw : (evalGateNat g ws) &&& full64 = opU u 0 (ws.getD i 0) (ws.getD j 0) &&& full64 := by
          rw [hr]; unfold opU; simp only [ite_true]
          apply Nat.eq_of_testBit_eq; intro p
          rcases Nat.lt_or_ge p 64 with hp | hp
          · simp [Nat.testBit_and, full64_tb p hp]
          · have hf64 : full64 < 2 ^ 64 := by rw [full64_eq]; omega
            have hfp : full64.testBit p = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hf64 (Nat.pow_le_pow_right (by decide) hp))
            simp [Nat.testBit_and, hfp]
        have hn_raw : normZ u full64 (evalGateNat g ws) = stepVal u full64 0 (ws.getD i 0) (ws.getD j 0) := by
          unfold stepVal normZ; rw [heq_raw]
        rcases hws i with hti | hmi
        · rcases stepVal_triv_in hF (d := 0) (b := ws.getD j 0) (by cases u <;> decide) (Or.inl hti) with ht | he | he
          · left; rw [← normZ_trivW u hF, hn_raw]; exact ht
          · rw [eqZ_iff u hF, normZ_stepVal hF] at he; left; rw [← normZ_trivW u hF, hn_raw, he, normZ_trivW u hF]; exact hti
          · rw [eqZ_iff u hF, normZ_stepVal hF] at he
            rcases hws j with htj | hmj
            · left; rw [← normZ_trivW u hF, hn_raw, he, normZ_trivW u hF]; exact htj
            · right; left; rw [hn_raw, he]; exact hmj
        · rcases hws j with htj | hmj
          · rcases stepVal_triv_in hF (d := 0) (a := ws.getD i 0) (by cases u <;> decide) (Or.inr htj) with ht | he | he
            · left; rw [← normZ_trivW u hF, hn_raw]; exact ht
            · rw [eqZ_iff u hF, normZ_stepVal hF] at he; right; left; rw [hn_raw, he]; exact hmi
            · rw [eqZ_iff u hF, normZ_stepVal hF] at he; left; rw [← normZ_trivW u hF, hn_raw, he, normZ_trivW u hF]; exact htj
          · obtain ⟨d', hd', hstp⟩ := stepVal_norm_inputs (u := u) hF hF (Nat.and_self full64)
              (d := 0) (a := ws.getD i 0) (b := ws.getD j 0) (by cases u <;> decide)
            right; right; exact ⟨hni, _, hmi, _, hmj, d', hd', hn_raw.trans hstp⟩
  · have hni : isNotG g = false := by simp [isNotG, h]
    cases hi0 : g.inputs with
    | nil => left; simp [evalGateNat, h, hi0, trivW]
    | cons i rest =>
      cases hi1 : rest with
      | nil =>
        have hr : evalGateNat g ws = 0 ||| ws.getD i 0 := by simp [evalGateNat, h, hi0, hi1]
        have hn : normZ u full64 (evalGateNat g ws) = normZ u full64 (ws.getD i 0) := by
          rw [hr]; simp [Nat.zero_or]
        rcases hws i with ht | hm
        · left; rw [← normZ_trivW u hF, hn, normZ_trivW u hF]; exact ht
        · right; left; rw [hn]; exact hm
      | cons j rest2 =>
        have hlen2 : rest2 = [] := by rw [hi0, hi1] at hlen; simp only [List.length_cons] at hlen; exact List.length_eq_zero_iff.mp (by omega)
        subst hlen2
        have hr : evalGateNat g ws = (0 ||| ws.getD i 0) ||| ws.getD j 0 := by
          simp [evalGateNat, h, hi0, hi1]
        have heq_raw : (evalGateNat g ws) &&& full64 = opU u 1 (ws.getD i 0) (ws.getD j 0) &&& full64 := by
          rw [hr]; unfold opU; simp [Nat.zero_or]
        have hn_raw : normZ u full64 (evalGateNat g ws) = stepVal u full64 1 (ws.getD i 0) (ws.getD j 0) := by
          unfold stepVal normZ; rw [heq_raw]
        rcases hws i with hti | hmi
        · rcases stepVal_triv_in hF (d := 1) (b := ws.getD j 0) (by cases u <;> decide) (Or.inl hti) with ht | he | he
          · left; rw [← normZ_trivW u hF, hn_raw]; exact ht
          · rw [eqZ_iff u hF, normZ_stepVal hF] at he; left; rw [← normZ_trivW u hF, hn_raw, he, normZ_trivW u hF]; exact hti
          · rw [eqZ_iff u hF, normZ_stepVal hF] at he
            rcases hws j with htj | hmj
            · left; rw [← normZ_trivW u hF, hn_raw, he, normZ_trivW u hF]; exact htj
            · right; left; rw [hn_raw, he]; exact hmj
        · rcases hws j with htj | hmj
          · rcases stepVal_triv_in hF (d := 1) (a := ws.getD i 0) (by cases u <;> decide) (Or.inr htj) with ht | he | he
            · left; rw [← normZ_trivW u hF, hn_raw]; exact ht
            · rw [eqZ_iff u hF, normZ_stepVal hF] at he; right; left; rw [hn_raw, he]; exact hmi
            · rw [eqZ_iff u hF, normZ_stepVal hF] at he; left; rw [← normZ_trivW u hF, hn_raw, he, normZ_trivW u hF]; exact htj
          · obtain ⟨d', hd', hstp⟩ := stepVal_norm_inputs (u := u) hF hF (Nat.and_self full64)
              (d := 1) (a := ws.getD i 0) (b := ws.getD j 0) (by cases u <;> decide)
            right; right; exact ⟨hni, _, hmi, _, hmj, d', hd', hn_raw.trans hstp⟩
  · simp only [Set.mem_singleton_iff] at h
    have hu : u = true := by
      cases hu0 : u
      · have hn := hno hu0; simp [isNotG, h] at hn
      · rfl
    subst hu
    cases hi0 : g.inputs with
    | nil => left; simp [evalGateNat, h, hi0, trivW]
    | cons j _ =>
      have hr : evalGateNat g ws = (ws.getD j 0) ^^^ full64 := by simp [evalGateNat, h, hi0]
      have hn : normZ true full64 (evalGateNat g ws) = normZ true full64 (ws.getD j 0) := by
        rw [hr]; exact normZ_xor_full hF rfl
      rcases hws j with htj | hmj
      · left; rw [← normZ_trivW true hF, hn, normZ_trivW true hF]; exact htj
      · right; left; rw [hn]; exact hmj
def insSort (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insSort x ys
def dedupSort (l : List Nat) : List Nat :=
  l.foldr insSort []
lemma mem_insSort {x z : Nat} {l : List Nat} : z ∈ insSort x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insSort]
  | cons y ys ih =>
    unfold insSort
    split_ifs with h1 h2
    · simp
    · subst h2; simp
    · simp only [List.mem_cons, ih]; tauto
lemma pairwise_insSort {x : Nat} {l : List Nat} (hl : l.Pairwise (· < ·)) :
    (insSort x l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insSort]
  | cons y ys ih =>
    unfold insSort
    split_ifs with h1 h2
    · refine List.Pairwise.cons ?_ hl
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact h1
      · exact Nat.lt_trans h1 (List.rel_of_pairwise_cons hl hzy)
    · exact hl
    · have hy := ih (List.pairwise_cons.mp hl).2
      refine List.Pairwise.cons ?_ hy
      intro z hz
      rw [mem_insSort] at hz
      rcases hz with rfl | hzy
      · omega
      · exact List.rel_of_pairwise_cons hl hzy
lemma mem_dedupSort {l : List Nat} {x : Nat} : x ∈ dedupSort l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupSort]
  | cons y ys ih => simp only [dedupSort, List.foldr_cons] at ih ⊢; rw [mem_insSort, ih]; simp
lemma dedupSort_pairwise (l : List Nat) : (dedupSort l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [dedupSort]
  | cons y ys ih => exact pairwise_insSort ih
def varsSorted (u : Bool) (Z : Nat) : List Nat :=
  dedupSort (varsOf u Z)
def applyStep (S : List Nat) (a b c : Nat) (ka kb : Bool) : List Nat :=
  insSort c (S.filter (fun w => (w != a || ka) && (w != b || kb)))
lemma mem_applyStep {S : List Nat} {a b c x : Nat} {ka kb : Bool} :
    x ∈ applyStep S a b c ka kb ↔
      x = c ∨ (x ∈ S ∧ (x ≠ a ∨ ka = true) ∧ (x ≠ b ∨ kb = true)) := by
  unfold applyStep
  rw [mem_insSort, List.mem_filter]
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
lemma pairwise_applyStep {S : List Nat} {a b c : Nat} {ka kb : Bool}
    (hs : S.Pairwise (· < ·)) : (applyStep S a b c ka kb).Pairwise (· < ·) :=
  pairwise_insSort (hs.filter _)
def zCount (S : List Nat) (Z : Nat) : Nat :=
  (S.filter (fun w => trivW true Z w)).length
lemma length_insSort_fresh {x : Nat} {l : List Nat} (hx : x ∉ l) :
    (insSort x l).length = l.length + 1 := by
  induction l with
  | nil => simp [insSort]
  | cons y ys ih =>
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxys : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    unfold insSort
    by_cases h1 : x < y
    · simp [h1]
    · simp [h1, hxy, ih hxys]
lemma nodup_of_pairwise {l : List Nat} (hl : l.Pairwise (· < ·)) : l.Nodup :=
  List.Pairwise.imp (fun h => Nat.ne_of_lt h) hl
lemma length_filter_erase2 {S : List Nat} (hs : S.Nodup) {a b : Nat} (hab : a ≠ b)
    (ha : a ∈ S) (hb : b ∈ S) (ka kb : Bool) :
    (S.filter (fun w => (w != a || ka) && (w != b || kb))).length =
      S.length - (if !ka then 1 else 0) - (if !kb then 1 else 0) ∧
    (S.filter (fun w => (w != a || ka) && (w != b || kb))).length + 1 ≥ S.length - 1 := by
  suffices ∀ (l : List Nat), l.Nodup →
      let flt := l.filter (fun w => (w != a || ka) && (w != b || kb))
      flt.length + (if !ka && a ∈ l then 1 else 0) + (if !kb && b ∈ l then 1 else 0) = l.length by
    have he := this S hs
    simp only [ha, hb, decide_true, Bool.and_true] at he
    cases ka <;> cases kb <;> simp at he ⊢ <;> omega
  intro l hnd
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hxnd := List.nodup_cons.mp hnd
    have ihl := ih hxnd.2
    simp only [List.filter_cons, List.mem_cons]
    by_cases hxa : x = a
    · rcases hxa with rfl
      have hxb : x ≠ b := hab
      have hax : x ∉ xs := hxnd.1
      cases ka <;> simp [hxb, Ne.symm hxb, hax] at ihl ⊢ <;> omega
    · by_cases hxb : x = b
      · rcases hxb with rfl
        have hbx : x ∉ xs := hxnd.1
        cases kb <;> simp [hxa, Ne.symm hxa, hbx] at ihl ⊢ <;> omega
      · have hna : (x != a) = true := bne_iff_ne.mpr hxa
        have hnb : (x != b) = true := bne_iff_ne.mpr hxb
        simp only [hna, hnb, Bool.true_or, Bool.and_true, ↓reduceIte, List.length_cons]
        simp only [hxa, Ne.symm hxa, hxb, Ne.symm hxb, false_or] at ihl ⊢
        omega
lemma zCount_applyStep {S : List Nat} (hs : S.Pairwise (· < ·))
    {a b c Z : Nat} (hab : a < b) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∉ S) (ka kb : Bool) :
    zCount (applyStep S a b c ka kb) Z =
      zCount S Z - (if !ka && trivW true Z a then 1 else 0) -
        (if !kb && trivW true Z b then 1 else 0) + (if trivW true Z c then 1 else 0) := by
  have hnd := nodup_of_pairwise hs
  unfold zCount applyStep
  have hcflt : c ∉ S.filter (fun w => (w != a || ka) && (w != b || kb)) :=
    fun h => hc (List.mem_filter.mp h).1
  have hlen_ins : ∀ (l : List Nat), c ∉ l →
      ((insSort c l).filter (fun w => trivW true Z w)).length =
        (l.filter (fun w => trivW true Z w)).length + (if trivW true Z c then 1 else 0) := by
    intro l hcl
    induction l with
    | nil => by_cases hcZ : trivW true Z c = true <;> simp [insSort, hcZ]
    | cons y ys ih =>
      have hcy : c ≠ y := fun h => hcl (h ▸ List.mem_cons_self)
      have hcys : c ∉ ys := fun h => hcl (List.mem_cons_of_mem _ h)
      by_cases h1 : c < y
      · simp only [insSort, h1, ↓reduceIte, List.filter_cons]
        cases hcZ : trivW true Z c <;> cases hyZ : trivW true Z y <;> simp [hcZ, hyZ] <;> omega
      · simp only [insSort, h1, hcy, ↓reduceIte, List.filter_cons]
        have ihl := ih hcys
        cases hcZ : trivW true Z c <;> cases hyZ : trivW true Z y <;> simp [hcZ, hyZ] at ihl ⊢ <;> omega
  have hbase : ∀ (l : List Nat), l.Nodup →
      let p := fun w => trivW true Z w
      let l1 := (l.filter (fun w => (w != a || ka) && (w != b || kb))).filter p
      l1.length + (if !ka && p a && a ∈ l then 1 else 0) + (if !kb && p b && b ∈ l then 1 else 0) =
        (l.filter p).length := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      have hxnd := List.nodup_cons.mp hl
      have ihl := ih hxnd.2
      simp only [List.filter_cons, List.mem_cons]
      by_cases hxa : x = a
      · rcases hxa with rfl
        have hax : x ∉ xs := hxnd.1
        cases ka <;> cases hp : trivW true Z x <;> simp [Nat.ne_of_lt hab, (Nat.ne_of_lt hab).symm, hax, hp] at ihl ⊢ <;> omega
      · by_cases hxb : x = b
        · rcases hxb with rfl
          have hbx : x ∉ xs := hxnd.1
          cases kb <;> cases hp : trivW true Z x <;> simp [hxa, Ne.symm hxa, hbx, hp] at ihl ⊢ <;> omega
        · cases hp : trivW true Z x <;> simp [hxa, Ne.symm hxa, hxb, Ne.symm hxb, hp] at ihl ⊢ <;> omega
  have hbS := hbase S hnd
  simp only [ha, hb, decide_true, Bool.and_true] at hbS
  rw [hlen_ins _ hcflt]
  cases hc1 : (!ka && trivW true Z a) <;> cases hc2 : (!kb && trivW true Z b) <;> cases hc3 : trivW true Z c <;>
    simp [hc1, hc2, hc3] at hbS ⊢ <;> omega
def isTrivStep (u : Bool) (Z : Nat) (S : List Nat) (a b c : Nat) : Bool :=
  trivW u Z a || trivW u Z b || trivW u Z c ||
    eqZ u Z c a || eqZ u Z c b || S.any (fun w => eqZ u Z c w)
def PORSteps (u : Bool) (Z T : Nat) :
    Nat → Nat → Nat → Nat → List Nat → List (Nat × Nat × Nat × Bool × Bool) → Prop
  | _, _, _, _, S, [] => S = [T]
  | lkOut, lkA, lkB, lkOp, S, (a, b, d, ka, kb) :: rest =>
    S.Pairwise (· < ·) ∧
    a ∈ S ∧ b ∈ S ∧ a < b ∧ d < opsCount u ∧
    let c := stepVal u Z d a b
    !trivW u Z c = true ∧ c ∉ S ∧
    (lkOut = 0 ∨ a = lkOut ∨ b = lkOut ∨
      lkA < a ∨ (lkA = a ∧ (lkB < b ∨ (lkB = b ∧ lkOp < d)))) ∧
    PORSteps u Z T c a b d (applyStep S a b c ka kb) rest
lemma porSteps_len_bound {u : Bool} {Z T lkOut lkA lkB lkOp : Nat}
    {S : List Nat} {steps : List (Nat × Nat × Nat × Bool × Bool)}
    (h : PORSteps u Z T lkOut lkA lkB lkOp S steps) :
    S.length - 1 ≤ steps.length := by
  induction steps generalizing lkOut lkA lkB lkOp S with
  | nil => simp [PORSteps] at h; subst h; simp
  | cons st rest ih =>
    rcases st with ⟨a, b, d, ka, kb⟩
    rcases h with ⟨hs, ha, hb, hab, hd, hnt, hc, hpor, hrest⟩
    have ihr := ih hrest
    have hlf := (length_filter_erase2 (nodup_of_pairwise hs) (Nat.ne_of_lt hab) ha hb ka kb).2
    have hcf : stepVal u Z d a b ∉ S.filter (fun w => (w != a || ka) && (w != b || kb)) :=
      fun h => hc (List.mem_filter.mp h).1
    have hlen : (applyStep S a b (stepVal u Z d a b) ka kb).length =
        (S.filter (fun w => (w != a || ka) && (w != b || kb))).length + 1 :=
      length_insSort_fresh hcf
    simp only [List.length_cons] at ihr ⊢
    omega
lemma stepVal_pairFail_step {u : Bool} {Z a b d p q : Nat} (hZ : Z ≤ full64)
    (hZp : Z.testBit p = true) (hZq : Z.testBit q = true) (hd : d < opsCount u)
    (hpq : if u then (a.testBit p == a.testBit q) && (b.testBit p == b.testBit q)
           else (!(a.testBit p) || a.testBit q) && (!(b.testBit p) || b.testBit q)) :
    let c := stepVal u Z d a b
    if u then c.testBit p == c.testBit q else !(c.testBit p) || c.testBit q := by
  have hp64 : p < 64 := by
    by_contra hc; have hZ64 : Z < 2 ^ 64 := by rw [full64_eq] at hZ; omega
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ64 (Nat.pow_le_pow_right (by decide) (by omega : 64 ≤ p)))
    rw [this] at hZp; exact Bool.noConfusion hZp
  have hq64 : q < 64 := by
    by_contra hc; have hZ64 : Z < 2 ^ 64 := by rw [full64_eq] at hZ; omega
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ64 (Nat.pow_le_pow_right (by decide) (by omega : 64 ≤ q)))
    rw [this] at hZq; exact Bool.noConfusion hZq
  unfold stepVal normZ
  cases hu : u <;> simp only [hu] at hpq hd ⊢
  · simp only [Bool.false_eq_true, ite_false, Nat.testBit_and, hZp, hZq, Bool.and_true,
      testBit_opU false d a b p hp64, testBit_opU false d a b q hq64]
    have h01 : d = 0 ∨ d = 1 := by simp [opsCount, hu] at hd; omega
    rcases h01 with rfl | rfl <;> revert hpq <;> cases a.testBit p <;> cases a.testBit q <;>
      cases b.testBit p <;> cases b.testBit q <;> decide
  · simp only [ite_true]
    have h4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by simp [opsCount, hu] at hd; omega
    have hap : (opU true d a b).testBit p = (opU true d a b).testBit q := by
      rw [testBit_opU true d a b p hp64, testBit_opU true d a b q hq64]
      rcases h4 with rfl | rfl | rfl | rfl <;> revert hpq <;>
        cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> decide
    rcases minComp_eq_or (and_idem_r (opU true d a b) Z) with hm | hm <;> rw [hm]
    · simp [Nat.testBit_and, hZp, hZq, hap]
    · simp [Nat.testBit_xor, Nat.testBit_and, hZp, hZq, hap]
lemma porSteps_pairFail {u : Bool} {Z T tab p q lkOut lkA lkB lkOp : Nat}
    {S : List Nat} {steps : List (Nat × Nat × Nat × Bool × Bool)}
    (hZ : Z ≤ full64) (hT : T = normZ u Z tab)
    (hZp : Z.testBit p = true) (hZq : Z.testBit q = true)
    (htp : tab.testBit p = true) (htq : tab.testBit q = false)
    (hpf : pairFail u S p q = true) :
    ¬ PORSteps u Z T lkOut lkA lkB lkOp S steps := by
  intro hpor
  induction steps generalizing lkOut lkA lkB lkOp S with
  | nil =>
    simp [PORSteps] at hpor; subst hpor
    unfold pairFail at hpf
    cases hu : u
    · simp only [hu, List.all_cons, List.all_nil, Bool.and_true] at hpf
      have hb : T.testBit p = false ∨ T.testBit q = true := by
        cases h1 : T.testBit p <;> cases h2 : T.testBit q <;> simp_all
      unfold normZ at hT; simp only [hu, Bool.false_eq_true, ite_false] at hT
      rw [hT, Nat.testBit_and, Nat.testBit_and, hZp, hZq, htp, htq] at hb
      simp at hb
    · simp only [hu, List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq] at hpf
      unfold normZ at hT; simp only [hu, ite_true] at hT
      rcases minComp_eq_or (and_idem_r tab Z) with hm | hm <;> rw [hm] at hT
      · rw [hT, Nat.testBit_and, Nat.testBit_and, hZp, hZq, htp, htq] at hpf; simp at hpf
      · rw [hT, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, hZp, hZq, htp, htq] at hpf
        simp at hpf
  | cons st rest ih =>
    rcases st with ⟨a, b, d, ka, kb⟩
    rcases hpor with ⟨_, ha, hb, _, hd, _, _, _, hrest⟩
    apply ih _ hrest
    cases hu : u
    · simp only [pairFail, hu, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hpf ⊢
      intro x hx
      rw [mem_applyStep] at hx
      rcases hx with rfl | ⟨hxS, _⟩
      · have hstep := stepVal_pairFail_step hZ hZp hZq hd (by
          simp only [hu, Bool.false_eq_true, ite_false, Bool.and_eq_true]; exact ⟨hpf a ha, hpf b hb⟩)
        simpa [hu] using hstep
      · exact hpf x hxS
    · simp only [pairFail, hu, ↓reduceIte, List.all_eq_true] at hpf ⊢
      intro x hx
      rw [mem_applyStep] at hx
      rcases hx with rfl | ⟨hxS, _⟩
      · have hstep := stepVal_pairFail_step hZ hZp hZq hd (by
          simp only [hu, ite_true, Bool.and_eq_true]; exact ⟨hpf a ha, hpf b hb⟩)
        simpa [hu] using hstep
      · exact hpf x hxS
def countNZSteps (u : Bool) (Z Zr : Nat) :
    List Nat → List (Nat × Nat × Nat × Bool × Bool) → Nat
  | _, [] => 0
  | S, (a, b, d, ka, kb) :: rest =>
    let c := stepVal u Z d a b
    (if isTrivStep u Zr S a b c then 0 else 1) +
      countNZSteps u Z Zr (applyStep S a b c ka kb) rest
def countTrivSteps (u : Bool) (Z Zr : Nat) :
    List Nat → List (Nat × Nat × Nat × Bool × Bool) → Nat
  | _, [] => 0
  | S, (a, b, d, ka, kb) :: rest =>
    let c := stepVal u Z d a b
    (if isTrivStep u Zr S a b c then 1 else 0) +
      countTrivSteps u Z Zr (applyStep S a b c ka kb) rest
lemma count_split_steps (u : Bool) (Z Zr : Nat) (S : List Nat) (steps : List (Nat × Nat × Nat × Bool × Bool)) :
    countNZSteps u Z Zr S steps + countTrivSteps u Z Zr S steps = steps.length := by
  induction steps generalizing S with
  | nil => simp [countNZSteps, countTrivSteps]
  | cons st rest ih =>
    rcases st with ⟨a, b, d, ka, kb⟩
    simp only [countNZSteps, countTrivSteps, List.length_cons]
    have h := ih (applyStep S a b (stepVal u Z d a b) ka kb)
    cases isTrivStep u Zr S a b (stepVal u Z d a b) <;> simp <;> omega
lemma zCount_le_trivSteps {u : Bool} {Z Zr T lkOut lkA lkB lkOp : Nat}
    (hZr : Zr ≤ full64) (hsubZ : Zr &&& Z = Zr)
    (hnt : !trivW u Zr T = true)
    {S : List Nat} {steps : List (Nat × Nat × Nat × Bool × Bool)}
    (hpor : PORSteps u Z T lkOut lkA lkB lkOp S steps) :
    zCount S Zr ≤ countTrivSteps u Z Zr S steps := by
  induction steps generalizing lkOut lkA lkB lkOp S with
  | nil =>
    simp [PORSteps] at hpor; subst hpor
    have htr : trivW true Zr T = false := by
      change (!trivW true Zr T) = true at hnt
      cases h : trivW true Zr T <;> simp_all
    simp [zCount, countTrivSteps, htr]
  | cons st rest ih =>
    rcases st with ⟨a, b, d, ka, kb⟩
    rcases hpor with ⟨hs, ha, hb, hab, hd, _, hc, _, hrest⟩
    have ihr := ih hrest
    have hzc := zCount_applyStep hs (Z := Zr) hab ha hb hc ka kb
    simp only [countTrivSteps]
    cases htr : isTrivStep u Zr S a b (stepVal u Z d a b)
    · have hta : trivW u Zr a = false := by
        by_contra h
        have h1 : trivW u Zr a = true := Bool.eq_true_of_not_eq_false h
        have htr1 : isTrivStep u Zr S a b (stepVal u Z d a b) = true := by simp [isTrivStep, h1]
        rw [htr1] at htr; exact Bool.noConfusion htr
      have htb : trivW u Zr b = false := by
        by_contra h
        have h1 : trivW u Zr b = true := Bool.eq_true_of_not_eq_false h
        have htr1 : isTrivStep u Zr S a b (stepVal u Z d a b) = true := by simp [isTrivStep, h1]
        rw [htr1] at htr; exact Bool.noConfusion htr
      have htc : trivW u Zr (stepVal u Z d a b) = false := by
        by_contra h
        have h1 : trivW u Zr (stepVal u Z d a b) = true := Bool.eq_true_of_not_eq_false h
        have htr1 : isTrivStep u Zr S a b (stepVal u Z d a b) = true := by simp [isTrivStep, h1]
        rw [htr1] at htr; exact Bool.noConfusion htr
      have hta1 : trivW true Zr a = false := by simpa [trivW] using hta
      have htb1 : trivW true Zr b = false := by simpa [trivW] using htb
      have htc1 : trivW true Zr (stepVal u Z d a b) = false := by simpa [trivW] using htc
      simp only [hta1, htb1, htc1, Bool.and_false, ↓reduceIte, Nat.sub_zero, Nat.add_zero] at hzc
      omega
    · simp only [↓reduceIte]
      have hboth : trivW true Zr a = true → trivW true Zr b = true →
          trivW true Zr (stepVal u Z d a b) = true := by
        intro ha_tr hb_tr
        have ha_u : trivW u Zr a = true := by simpa [trivW] using ha_tr
        have hnorm : normZ u Zr (stepVal u Z d a b) = stepVal u Zr d a b := by
          unfold stepVal; exact normZ_idem u hZr hsubZ
        have heq_u : trivW true Zr (stepVal u Z d a b) = trivW u Zr (stepVal u Zr d a b) := by
          change trivW u Zr (stepVal u Z d a b) = trivW u Zr (stepVal u Zr d a b)
          rw [← normZ_trivW u hZr (w := stepVal u Z d a b), hnorm]
        rw [heq_u]
        rcases stepVal_triv_in hZr hd (Or.inl ha_u) (b := b) with ht | he | he
        · exact ht
        · rw [eqZ_iff u hZr, normZ_stepVal hZr] at he
          rw [he, normZ_trivW u hZr]; exact ha_u
        · rw [eqZ_iff u hZr, normZ_stepVal hZr] at he
          rw [he, normZ_trivW u hZr]; simpa [trivW] using hb_tr
      cases ha_t : trivW true Zr a <;> cases hb_t : trivW true Zr b <;>
        cases hc_t : trivW true Zr (stepVal u Z d a b)
      all_goals
        try (have hcc := hboth ha_t hb_t; rw [hcc] at hc_t; exact Bool.noConfusion hc_t)
      all_goals
        (cases ka <;> cases kb <;> simp [ha_t, hb_t, hc_t] at hzc <;> omega)
lemma validProg_proj_from_por {u : Bool} {Z Zr T lkOut lkA lkB lkOp : Nat}
    (hZr : Zr ≤ full64) (hZ : Z ≤ full64) (hsubZ : Zr &&& Z = Zr)
    {S S_pool : List Nat} (hsub : ∀ w ∈ S, !trivW u Zr w = true → normZ u Zr w ∈ S_pool)
    {steps : List (Nat × Nat × Nat × Bool × Bool)}
    (hpor : PORSteps u Z T lkOut lkA lkB lkOp S steps)
    (hntT : !trivW u Zr T = true) :
    ∃ P' : List (Nat × Nat × Nat),
      P'.length ≤ countNZSteps u Z Zr S steps ∧
      ValidProg u Zr S_pool P' (normZ u Zr T) := by
  induction steps generalizing lkOut lkA lkB lkOp S S_pool with
  | nil =>
    simp [PORSteps] at hpor; subst hpor
    exact ⟨[], by simp [countNZSteps], hsub T List.mem_cons_self hntT⟩
  | cons st rest ih =>
    rcases st with ⟨a, b, d, ka, kb⟩
    rcases hpor with ⟨_, ha, hb, _, hd, _, _, _, hrest⟩
    let c := stepVal u Z d a b
    have hc_norm : normZ u Zr c = stepVal u Zr d a b := by
      unfold c stepVal; exact normZ_idem u hZr hsubZ
    simp only [countNZSteps]
    cases htr : isTrivStep u Zr S a b c
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hta : !trivW u Zr a = true := by cases h : trivW u Zr a <;> simp_all [isTrivStep]
      have htb : !trivW u Zr b = true := by cases h : trivW u Zr b <;> simp_all [isTrivStep]
      obtain ⟨d', hd', hstp⟩ := stepVal_norm_inputs hZr hZr (Nat.and_self Zr) hd (a := a) (b := b)
      have hnc : normZ u Zr c = stepVal u Zr d' (normZ u Zr a) (normZ u Zr b) := hc_norm.trans hstp
      have haP : normZ u Zr a ∈ S_pool := hsub a ha hta
      have hbP : normZ u Zr b ∈ S_pool := hsub b hb htb
      obtain ⟨P', hPlen, hP⟩ := ih (S_pool := normZ u Zr c :: S_pool) (by
        intro w hw hwnt
        rw [mem_applyStep] at hw
        rcases hw with rfl | ⟨hwS, _⟩
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub w hwS hwnt)) hrest
      refine ⟨(normZ u Zr a, normZ u Zr b, d') :: P', by simp; omega, ⟨haP, hbP, hd', ?_⟩⟩
      simpa [← hnc] using hP
    · simp only [↓reduceIte, Nat.zero_add]
      have hsame : ∀ w ∈ applyStep S a b c ka kb, !trivW u Zr w = true → normZ u Zr w ∈ S_pool := by
        intro w hw hwnt
        rw [mem_applyStep] at hw
        rcases hw with rfl | ⟨hwS, _⟩
        · unfold isTrivStep at htr
          simp only [Bool.or_eq_true, List.any_eq_true] at htr
          rcases htr with (((((ht | ht) | ht) | heq) | heq) | ⟨u1, hu1, heq⟩)
          · rcases stepVal_triv_in hZr hd (Or.inl ht) with hc0 | heq | heq
            · rw [← hc_norm, normZ_trivW u hZr] at hc0; rw [hc0] at hwnt; exact absurd hwnt (by decide)
            · rw [eqZ_iff u hZr, normZ_stepVal hZr] at heq
              rw [← hc_norm] at heq; rw [heq]; apply hsub a ha
              rw [← normZ_trivW u hZr (w := a), ← heq, normZ_trivW u hZr]; exact hwnt
            · rw [eqZ_iff u hZr, normZ_stepVal hZr] at heq
              rw [← hc_norm] at heq; rw [heq]; apply hsub b hb
              rw [← normZ_trivW u hZr (w := b), ← heq, normZ_trivW u hZr]; exact hwnt
          · rcases stepVal_triv_in hZr hd (Or.inr ht) with hc0 | heq | heq
            · rw [← hc_norm, normZ_trivW u hZr] at hc0; rw [hc0] at hwnt; exact absurd hwnt (by decide)
            · rw [eqZ_iff u hZr, normZ_stepVal hZr] at heq
              rw [← hc_norm] at heq; rw [heq]; apply hsub a ha
              rw [← normZ_trivW u hZr (w := a), ← heq, normZ_trivW u hZr]; exact hwnt
            · rw [eqZ_iff u hZr, normZ_stepVal hZr] at heq
              rw [← hc_norm] at heq; rw [heq]; apply hsub b hb
              rw [← normZ_trivW u hZr (w := b), ← heq, normZ_trivW u hZr]; exact hwnt
          · rw [ht] at hwnt; exact absurd hwnt (by decide)
          · rw [eqZ_iff u hZr] at heq; rw [heq]; apply hsub a ha
            rw [← normZ_trivW u hZr, ← heq, normZ_trivW u hZr]; exact hwnt
          · rw [eqZ_iff u hZr] at heq; rw [heq]; apply hsub b hb
            rw [← normZ_trivW u hZr, ← heq, normZ_trivW u hZr]; exact hwnt
          · rw [eqZ_iff u hZr] at heq; rw [heq]; apply hsub u1 hu1
            rw [← normZ_trivW u hZr, ← heq, normZ_trivW u hZr]; exact hwnt
        · exact hsub w hwS hwnt
      obtain ⟨P', hPlen, hP⟩ := ih hsame hrest
      exact ⟨P', by simpa [c] using hPlen, hP⟩
def stepLess (g1 g2 : Nat × Nat × Nat) : Bool :=
  g1.1 < g2.1 || (g1.1 == g2.1 && (g1.2.1 < g2.2.1 || (g1.2.1 == g2.2.1 && g1.2.2 < g2.2.2)))
def CleanProg (u : Bool) (Z : Nat) : List Nat → List (Nat × Nat × Nat) → Nat → Prop
  | S, [], T => T ∈ S
  | S, (a, b, d) :: rest, T =>
    a ∈ S ∧ b ∈ S ∧ a < b ∧ d < opsCount u ∧
    let c := stepVal u Z d a b
    !trivW u Z c = true ∧ c ∉ S ∧ CleanProg u Z (c :: S) rest T
lemma validProg_to_clean {u : Bool} {Z : Nat} (hZ : Z ≤ full64) {S_orig S_clean : List Nat}
    (hS : ∀ w ∈ S_orig, trivW u Z w = true ∨ w ∈ S_clean)
    (hS_norm : ∀ w ∈ S_clean, normZ u Z w = w ∧ !trivW u Z w = true)
    {P : List (Nat × Nat × Nat)} {T : Nat} (hntT : !trivW u Z T = true) (hnT : normZ u Z T = T)
    (hv : ValidProg u Z S_orig P T) :
    ∃ P' : List (Nat × Nat × Nat), P'.length ≤ P.length ∧ CleanProg u Z S_clean P' T := by
  induction P generalizing S_orig S_clean with
  | nil =>
    simp [ValidProg] at hv
    rcases hS T hv with ht | hm
    · rw [ht] at hntT; exact absurd hntT (by decide)
    · exact ⟨[], Nat.le_refl _, hm⟩
  | cons st rest ih =>
    rcases st with ⟨a, b, d⟩
    rcases hv with ⟨ha, hb, hd, hrest⟩
    let c := stepVal u Z d a b
    have hnorm_c : normZ u Z c = c := normZ_stepVal hZ
    have skip_step : (trivW u Z c = true ∨ c ∈ S_clean) →
        ∃ P', P'.length ≤ rest.length + 1 ∧ CleanProg u Z S_clean P' T := by
      intro hc_skip
      have hS2 : ∀ w ∈ c :: S_orig, trivW u Z w = true ∨ w ∈ S_clean := by
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact hc_skip
        · exact hS w hw
      obtain ⟨P', hPlen, hP⟩ := ih hS2 hS_norm hrest
      exact ⟨P', Nat.le_succ_of_le hPlen, hP⟩
    rcases hS a ha with hta | haC
    · apply skip_step
      rcases stepVal_triv_in hZ hd (Or.inl hta) with htc | he | he
      · left; exact htc
      · rw [eqZ_iff u hZ, hnorm_c] at he
        rcases hS a ha with hta2 | haC2
        · left; rw [he, normZ_trivW u hZ]; exact hta2
        · right; rw [he, (hS_norm a haC2).1]; exact haC2
      · rw [eqZ_iff u hZ, hnorm_c] at he
        rcases hS b hb with htb2 | hbC2
        · left; rw [he, normZ_trivW u hZ]; exact htb2
        · right; rw [he, (hS_norm b hbC2).1]; exact hbC2
    · rcases hS b hb with htb | hbC
      · apply skip_step
        rcases stepVal_triv_in hZ hd (Or.inr htb) with htc | he | he
        · left; exact htc
        · right; rw [eqZ_iff u hZ, hnorm_c] at he; rw [he, (hS_norm a haC).1]; exact haC
        · rw [eqZ_iff u hZ, hnorm_c] at he
          rcases hS b hb with htb2 | hbC2
          · left; rw [he, normZ_trivW u hZ]; exact htb2
          · right; rw [he, (hS_norm b hbC2).1]; exact hbC2
      · by_cases hab_eq : a = b
        · subst hab_eq
          apply skip_step
          cases u
          · have h01 : d = 0 ∨ d = 1 := by unfold opsCount at hd; dsimp at hd; omega
            rcases h01 with rfl | rfl
            · right; have he : c = normZ false Z a := by
                unfold c stepVal normZ opU
                have haeq : (a &&& a) &&& Z = a &&& Z := by
                  apply Nat.eq_of_testBit_eq; intro p; simp [Nat.testBit_and]
                simp [haeq]
              rw [he, (hS_norm a haC).1]; exact haC
            · right; have he : c = normZ false Z a := by
                unfold c stepVal normZ opU
                have haeq : (a ||| a) &&& Z = a &&& Z := by
                  apply Nat.eq_of_testBit_eq; intro p; simp [Nat.testBit_and, Nat.testBit_or]
                simp [haeq]
              rw [he, (hS_norm a haC).1]; exact haC
          · have h4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by unfold opsCount at hd; dsimp at hd; omega
            rcases h4 with rfl | rfl | rfl | rfl
            · right; have he : c = normZ true Z a := by
                unfold c stepVal normZ opU
                have haeq : (a &&& a) &&& Z = a &&& Z := by
                  apply Nat.eq_of_testBit_eq; intro p; simp [Nat.testBit_and]
                simp [haeq]
              rw [he, (hS_norm a haC).1]; exact haC
            · right; have he : c = normZ true Z a := by
                unfold c stepVal normZ opU
                have haeq : (a ||| a) &&& Z = a &&& Z := by
                  apply Nat.eq_of_testBit_eq; intro p; simp [Nat.testBit_and, Nat.testBit_or]
                simp [haeq]
              rw [he, (hS_norm a haC).1]; exact haC
            · left
              have hz : opU true 2 a a &&& Z = 0 := by
                unfold opU; simp only [ite_true]
                apply Nat.eq_of_testBit_eq; intro p; rcases Nat.lt_or_ge p 64 with hp | hp
                · simp [Nat.testBit_and, testBit_xor_full hp]
                · have hZ64 : Z < 2 ^ 64 := by rw [full64_eq] at hZ; omega
                  have hZp := Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ64 (Nat.pow_le_pow_right (by decide) hp))
                  simp [Nat.testBit_and, hZp]
              have hm0 : minComp Z 0 = 0 := by unfold minComp; simp
              unfold c stepVal normZ trivW; simp [hz, hm0]
            · left
              have hz : opU true 3 a a &&& Z = 0 := by
                unfold opU
                apply Nat.eq_of_testBit_eq; intro p; rcases Nat.lt_or_ge p 64 with hp | hp
                · simp [Nat.testBit_and, testBit_xor_full hp]
                · have hZ64 : Z < 2 ^ 64 := by rw [full64_eq] at hZ; omega
                  have hZp := Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ64 (Nat.pow_le_pow_right (by decide) hp))
                  simp [Nat.testBit_and, hZp]
              have hm0 : minComp Z 0 = 0 := by unfold minComp; simp
              unfold c stepVal normZ trivW; simp [hz, hm0]
        · cases htc : trivW u Z c
          · by_cases hcm : c ∈ S_clean
            · exact skip_step (Or.inr hcm)
            · have hS2 : ∀ w ∈ c :: S_orig, trivW u Z w = true ∨ w ∈ c :: S_clean := by
                intro w hw; simp only [List.mem_cons] at hw
                rcases hw with rfl | hw
                · right; exact List.mem_cons_self
                · rcases hS w hw with ht | hm
                  · left; exact ht
                  · right; exact List.mem_cons_of_mem _ hm
              have hS2_norm : ∀ w ∈ c :: S_clean, normZ u Z w = w ∧ !trivW u Z w = true := by
                intro w hw; simp only [List.mem_cons] at hw
                rcases hw with rfl | hw
                · exact ⟨hnorm_c, by simp [htc]⟩
                · exact hS_norm w hw
              obtain ⟨P', hPlen, hP⟩ := ih hS2 hS2_norm hrest
              rcases Nat.lt_or_ge a b with hab_lt | hab_gt
              · refine ⟨(a, b, d) :: P', Nat.succ_le_succ hPlen, haC, hbC, hab_lt, hd, by show !trivW u Z c = true; simp [htc], hcm, hP⟩
              · have hba_lt : b < a := by omega
                have hfl : stepVal u Z (flipOp u d) b a = c := (stepVal_flip hZ hd).symm
                refine ⟨(b, a, flipOp u d) :: P', Nat.succ_le_succ hPlen,
                  hbC, haC, hba_lt, flipOp_lt u hd, by show !trivW u Z (stepVal u Z (flipOp u d) b a) = true; simp [hfl, htc], by simp [hfl, hcm], ?_⟩
                simpa [hfl] using hP
          · exact skip_step (Or.inl htc)
def isUsed (w T : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => w == T
  | (a, b, _) :: rest => a == w || b == w || isUsed w T rest
def dropUnused1 (u : Bool) (Z T : Nat) : List (Nat × Nat × Nat) → Option (List (Nat × Nat × Nat))
  | [] => none
  | (a, b, d) :: rest =>
    if rest.isEmpty then none
    else if !isUsed (stepVal u Z d a b) T rest then some rest
    else (dropUnused1 u Z T rest).map (fun r => (a, b, d) :: r)
def chopAtT (u : Bool) (Z T : Nat) : List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | [] => []
  | (a, b, d) :: rest =>
    if stepVal u Z d a b == T then [(a, b, d)] else (a, b, d) :: chopAtT u Z T rest
def lastIsT (u : Bool) (Z T : Nat) : List (Nat × Nat × Nat) → Prop
  | [] => False
  | [(a, b, d)] => stepVal u Z d a b = T
  | (a, b, d) :: rest => stepVal u Z d a b ≠ T ∧ lastIsT u Z T rest
lemma chopAtT_clean {u : Bool} {Z T : Nat} {S : List Nat} {P : List (Nat × Nat × Nat)}
    (hTS : T ∉ S) (hc : CleanProg u Z S P T) :
    let Pc := chopAtT u Z T P
    Pc.length ≤ P.length ∧ CleanProg u Z S Pc T ∧ lastIsT u Z T Pc := by
  induction P generalizing S with
  | nil => simp [CleanProg] at hc; exact absurd hc hTS
  | cons st rest ih =>
    rcases st with ⟨a, b, d⟩
    rcases hc with ⟨ha, hb, hab, hd, hnt, hcm, hrest⟩
    let c := stepVal u Z d a b
    simp only [chopAtT]
    by_cases hcT : (stepVal u Z d a b == T) = true
    · have hcTeq : c = T := Nat.eq_of_beq_eq_true hcT
      simp only [hcT, ↓reduceIte, List.length_singleton, lastIsT]
      exact ⟨by simp, ⟨ha, hb, hab, hd, hnt, hcm, hcTeq ▸ List.mem_cons_self⟩, hcTeq⟩
    · simp only [hcT, Bool.false_eq_true, ↓reduceIte]
      have hcNe : c ≠ T := fun h => hcT (by simp [c, h])
      have hTS2 : T ∉ c :: S := by
        intro h; rcases List.mem_cons.mp h with rfl | h
        · exact hcNe rfl
        · exact hTS h
      obtain ⟨hl, hcl, hlt⟩ := ih hTS2 hrest
      refine ⟨Nat.succ_le_succ hl, ⟨ha, hb, hab, hd, hnt, hcm, hcl⟩, ?_⟩
      cases hcp : chopAtT u Z T rest with
      | nil => simp [hcp, lastIsT] at hlt
      | cons _ _ => simp only [lastIsT]; rw [← hcp]; exact ⟨hcNe, hlt⟩
lemma dropUnused1_preserves {u : Bool} {Z T : Nat} {S : List Nat} {P P' : List (Nat × Nat × Nat)}
    (hc : CleanProg u Z S P T) (hl : lastIsT u Z T P) (hd1 : dropUnused1 u Z T P = some P') :
    P'.length + 1 = P.length ∧ CleanProg u Z S P' T ∧ lastIsT u Z T P' := by
  induction P generalizing S P' with
  | nil => simp [dropUnused1] at hd1
  | cons st rest ih =>
    rcases st with ⟨a, b, d⟩
    rcases hc with ⟨ha, hb, hab, hd, hnt, hcm, hrest⟩
    unfold dropUnused1 at hd1
    split_ifs at hd1 with h1 h2
    · injection hd1 with hP'
      subst hP'
      have hl_rest : lastIsT u Z T rest := by
        cases hrc : rest with
        | nil => simp [hrc] at h1
        | cons _ _ => rw [hrc] at hl; simp only [lastIsT] at hl; exact hl.2
      suffices ∀ (P0 : List (Nat × Nat × Nat)) (S0 : List Nat) (x : Nat),
          x ∉ S0 → !isUsed x T P0 = true → CleanProg u Z (x :: S0) P0 T →
          CleanProg u Z S0 P0 T by
        exact ⟨rfl, this rest S (stepVal u Z d a b) hcm h2 hrest, hl_rest⟩
      intro P0
      induction P0 with
      | nil =>
        intro S0 x hxs hnu hcl
        simp [isUsed] at hnu
        simp [CleanProg] at hcl ⊢
        rcases hcl with rfl | h
        · exact absurd rfl hnu
        · exact h
      | cons g rs ihr =>
        intro S0 x hxs hnu hcl
        rcases g with ⟨ga, gb, gd⟩
        simp only [isUsed, Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true, beq_iff_eq, not_or] at hnu
        rcases hcl with ⟨hga, hgb, hgab, hgd, hgnt, hgc, hgr⟩
        simp only [List.mem_cons] at hga hgb
        have hx_ne_a : ga ≠ x := hnu.1.1
        have hx_ne_b : gb ≠ x := hnu.1.2
        have hsw : ∀ w, w ∈ stepVal u Z gd ga gb :: x :: S0 ↔ w ∈ x :: stepVal u Z gd ga gb :: S0 := by
          intro w; simp [List.mem_cons]; tauto
        refine ⟨hga.resolve_left hx_ne_a, hgb.resolve_left hx_ne_b, hgab, hgd, hgnt,
          fun h => hgc (List.mem_cons_of_mem _ h), ihr (stepVal u Z gd ga gb :: S0) x
          (fun h => by rcases List.mem_cons.mp h with he | he; exact hgc (he ▸ List.mem_cons_self); exact hxs he)
          (by simp [Bool.eq_false_iff.mpr hnu.2]) (by
            suffices ∀ (Q : List (Nat × Nat × Nat)) (A B : List Nat), (∀ w, w ∈ A ↔ w ∈ B) →
                CleanProg u Z A Q T → CleanProg u Z B Q T from
              this rs _ _ hsw hgr
            intro Q
            induction Q with
            | nil => intro A B hAB hA; exact (hAB T).mp hA
            | cons q qs ihq =>
              rcases q with ⟨qa, qb, qd⟩
              intro A B hAB ⟨qaA, qbA, qab, qd', qnt, qcm, qr⟩
              exact ⟨(hAB qa).mp qaA, (hAB qb).mp qbA, qab, qd', qnt,
                fun h => qcm ((hAB _).mpr h),
                ihq _ _ (fun w => by simp [List.mem_cons, hAB w]) qr⟩)⟩
    · rcases hopt : dropUnused1 u Z T rest with _ | r'
      · rw [hopt] at hd1; simp at hd1
      · rw [hopt] at hd1; injection hd1 with hP'; subst hP'
        have hl_rest : lastIsT u Z T rest := by
          cases hrc : rest with
          | nil => simp [hrc] at h1
          | cons _ _ => rw [hrc] at hl; simp only [lastIsT] at hl; exact hl.2
        obtain ⟨hln, hrc, hrl⟩ := ih hrest hl_rest hopt
        have hr'_ne : r' ≠ [] := by
          intro he; subst he; simp [lastIsT] at hrl
        refine ⟨by simp; omega, ⟨ha, hb, hab, hd, hnt, hcm, hrc⟩, ?_⟩
        cases hrc2 : r' with
        | nil => exact absurd hrc2 hr'_ne
        | cons _ _ =>
          rw [← hrc2]; simp only [lastIsT]
          refine ⟨?_, hrl⟩
          cases hrest2 : rest with
          | nil => simp [hrest2] at h1
          | cons _ _ => rw [hrest2] at hl; simp only [lastIsT] at hl; exact hl.1
def pruneUnusedLoop (u : Bool) (Z T : Nat) : Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | 0, P => P
  | n + 1, P => match dropUnused1 u Z T P with | none => P | some P' => pruneUnusedLoop u Z T n P'
lemma pruneUnusedLoop_spec {u : Bool} {Z T : Nat} {S : List Nat} :
    ∀ (n : Nat) (P : List (Nat × Nat × Nat)),
      P.length ≤ n → CleanProg u Z S P T → lastIsT u Z T P →
      let P' := pruneUnusedLoop u Z T n P
      P'.length ≤ P.length ∧ CleanProg u Z S P' T ∧ lastIsT u Z T P' ∧ dropUnused1 u Z T P' = none := by
  intro n
  induction n with
  | zero =>
    intro P hlen hc hl
    have : P = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    subst this; simp [lastIsT] at hl
  | succ m ih =>
    intro P hlen hc hl
    simp only [pruneUnusedLoop]
    cases hopt : dropUnused1 u Z T P with
    | none => exact ⟨Nat.le_refl _, hc, hl, hopt⟩
    | some P1 =>
      dsimp only
      obtain ⟨hln, hc1, hl1⟩ := dropUnused1_preserves hc hl hopt
      obtain ⟨hl2, hc2, hl2', hd2⟩ := ih P1 (by omega) hc1 hl1
      exact ⟨by omega, hc2, hl2', hd2⟩
def AllUsed (u : Bool) (Z T : Nat) : List (Nat × Nat × Nat) → Prop
  | [] => True
  | (a, b, d) :: rest => (rest = [] ∨ isUsed (stepVal u Z d a b) T rest = true) ∧ AllUsed u Z T rest
lemma dropUnused1_none_allUsed {u : Bool} {Z T : Nat} (P : List (Nat × Nat × Nat))
    (h : dropUnused1 u Z T P = none) : AllUsed u Z T P := by
  induction P with
  | nil => simp [AllUsed]
  | cons st rest ih =>
    rcases st with ⟨a, b, d⟩
    unfold dropUnused1 at h
    split_ifs at h with h1 h2
    · exact ⟨Or.inl (List.isEmpty_iff.mp h1), ih (by simp [List.isEmpty_iff.mp h1, dropUnused1])⟩
    · have hrest_none : dropUnused1 u Z T rest = none := by
        cases hopt : dropUnused1 u Z T rest <;> simp_all
      exact ⟨Or.inr (by cases hv : isUsed (stepVal u Z d a b) T rest <;> simp_all), ih hrest_none⟩
def porSwap1 (u : Bool) (Z : Nat) : List (Nat × Nat × Nat) → Option (List (Nat × Nat × Nat))
  | [] => none
  | [_] => none
  | g1 :: g2 :: rest =>
    let c1 := stepVal u Z g1.2.2 g1.1 g1.2.1
    if g2.1 != c1 && g2.2.1 != c1 && stepLess g2 g1 then
      some (g2 :: g1 :: rest)
    else
      (porSwap1 u Z (g2 :: rest)).map (fun r => g1 :: r)
def invsAhead (g : Nat × Nat × Nat) : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | h :: hs => (if stepLess h g then 1 else 0) + invsAhead g hs
def invCount : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | g :: gs => invsAhead g gs + invCount gs
lemma invCount_le_sq (P : List (Nat × Nat × Nat)) : invCount P ≤ P.length * P.length := by
  have hi : ∀ g l, invsAhead g l ≤ l.length := by
    intro g l; induction l with
    | nil => simp [invsAhead]
    | cons x xs ih => simp [invsAhead]; split_ifs <;> omega
  induction P with
  | nil => simp [invCount]
  | cons x xs ih =>
    simp only [invCount, List.length_cons]
    have h1 := hi x xs
    nlinarith
lemma invsAhead_cons_comm (g x y : Nat × Nat × Nat) (l : List (Nat × Nat × Nat)) :
    invsAhead g (x :: y :: l) = invsAhead g (y :: x :: l) := by
  simp [invsAhead]; omega
lemma stepLess_asymm {g1 g2 : Nat × Nat × Nat} (h : stepLess g2 g1 = true) :
    stepLess g1 g2 = false := by
  unfold stepLess at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
    decide_eq_false_iff_not, not_lt]
  rcases h with h1 | ⟨heq1, h2 | ⟨heq2, h3⟩⟩
  · exact ⟨by omega, Or.inl (by omega)⟩
  · exact ⟨by omega, Or.inr ⟨by omega, Or.inl (by omega)⟩⟩
  · exact ⟨by omega, Or.inr ⟨by omega, Or.inr (by omega)⟩⟩
lemma invCount_porSwap1 {u : Bool} {Z : Nat} {P P' : List (Nat × Nat × Nat)}
    (h : porSwap1 u Z P = some P') : P'.length = P.length ∧ invCount P' + 1 ≤ invCount P := by
  induction P generalizing P' with
  | nil => simp [porSwap1] at h
  | cons g1 r1 ih =>
    cases r1 with
    | nil => simp [porSwap1] at h
    | cons g2 rest =>
      unfold porSwap1 at h
      dsimp only at h
      split_ifs at h with hcond
      · injection h with hP'; subst hP'
        simp only [Bool.and_eq_true] at hcond
        have hsl : stepLess g2 g1 = true := hcond.2
        have hn : stepLess g1 g2 = false := stepLess_asymm hsl
        simp only [invCount, invsAhead, List.length_cons, hsl, hn, invsAhead_cons_comm g1]
        have : ∀ l, invsAhead g1 (g2 :: l) = (if stepLess g2 g1 then 1 else 0) + invsAhead g1 l := fun _ => rfl
        simp [invsAhead, hsl, hn]
        omega
      · cases hopt : porSwap1 u Z (g2 :: rest) with
        | none => rw [hopt] at h; simp at h
        | some r2 =>
          rw [hopt] at h; injection h with hP'; subst hP'
          obtain ⟨hl, hi⟩ := ih hopt
          have hinvs_perm : ∀ (x : Nat × Nat × Nat) (A B : List (Nat × Nat × Nat)),
              porSwap1 u Z A = some B → invsAhead x B = invsAhead x A := by
            intro x A
            induction A with
            | nil => intro B hB; simp [porSwap1] at hB
            | cons a1 ar ihA =>
              intro B hB
              cases ar with
              | nil => simp [porSwap1] at hB
              | cons a2 as =>
                unfold porSwap1 at hB
                dsimp only at hB
                split_ifs at hB
                · injection hB with hB'; subst hB'; exact (invsAhead_cons_comm x a1 a2 as).symm
                · cases hopt2 : porSwap1 u Z (a2 :: as) with
                  | none => rw [hopt2] at hB; simp at hB
                  | some bs =>
                    rw [hopt2] at hB; injection hB with hB'; subst hB'
                    simp only [invsAhead, ihA bs hopt2]
          refine ⟨by simp [hl], ?_⟩
          change invsAhead g1 r2 + invCount r2 + 1 ≤ invsAhead g1 (g2 :: rest) + invCount (g2 :: rest)
          rw [hinvs_perm g1 (g2 :: rest) r2 hopt]
          omega
lemma porSwap1_preserves {u : Bool} {Z T : Nat} {S : List Nat} {P P' : List (Nat × Nat × Nat)}
    (hc : CleanProg u Z S P T) (hl : lastIsT u Z T P) (hau : AllUsed u Z T P)
    (hs : porSwap1 u Z P = some P') :
    CleanProg u Z S P' T ∧ lastIsT u Z T P' ∧ AllUsed u Z T P' := by
  induction P generalizing S P' with
  | nil => simp [porSwap1] at hs
  | cons g1 r1 ih =>
    cases r1 with
    | nil => simp [porSwap1] at hs
    | cons g2 rest =>
      rcases g1 with ⟨a1, b1, d1⟩
      rcases g2 with ⟨a2, b2, d2⟩
      rcases hc with ⟨ha1, hb1, hab1, hd1, hnt1, hc1, ha2, hb2, hab2, hd2, hnt2, hc2, hrest⟩
      unfold porSwap1 at hs
      dsimp only at hs
      split_ifs at hs with hcond
      · injection hs with hP'; subst hP'
        simp only [Bool.and_eq_true, bne_iff_ne] at hcond
        have ha2_ne : a2 ≠ stepVal u Z d1 a1 b1 := hcond.1.1
        have hb2_ne : b2 ≠ stepVal u Z d1 a1 b1 := hcond.1.2
        simp only [List.mem_cons] at ha2 hb2 hc2
        have ha2S : a2 ∈ S := ha2.resolve_left ha2_ne
        have hb2S : b2 ∈ S := hb2.resolve_left hb2_ne
        have hc2_ne : stepVal u Z d2 a2 b2 ≠ stepVal u Z d1 a1 b1 := fun h => hc2 (Or.inl h)
        have hc2S : stepVal u Z d2 a2 b2 ∉ S := fun h => hc2 (Or.inr h)
        have ha1_ne2 : a1 ≠ stepVal u Z d2 a2 b2 := fun h => hc2S (h ▸ ha1)
        have hb1_ne2 : b1 ≠ stepVal u Z d2 a2 b2 := fun h => hc2S (h ▸ hb1)
        have hc1_not : stepVal u Z d1 a1 b1 ∉ stepVal u Z d2 a2 b2 :: S := by
          intro h; rcases List.mem_cons.mp h with h | h
          · exact hc2_ne h.symm
          · exact hc1 h
        have hsw : ∀ w, w ∈ stepVal u Z d1 a1 b1 :: stepVal u Z d2 a2 b2 :: S ↔
            w ∈ stepVal u Z d2 a2 b2 :: stepVal u Z d1 a1 b1 :: S := by
          intro w; simp [List.mem_cons]; tauto
        have hrest' : CleanProg u Z (stepVal u Z d1 a1 b1 :: stepVal u Z d2 a2 b2 :: S) rest T := by
          suffices ∀ (Q : List (Nat × Nat × Nat)) (A B : List Nat), (∀ w, w ∈ A ↔ w ∈ B) →
              CleanProg u Z A Q T → CleanProg u Z B Q T from
            this rest _ _ (fun w => (hsw w).symm) hrest
          intro Q; induction Q with
          | nil => intro A B hAB hA; exact (hAB T).mp hA
          | cons q qs ihq =>
            rcases q with ⟨qa, qb, qd⟩
            intro A B hAB ⟨qaA, qbA, qab, qd', qnt, qcm, qr⟩
            exact ⟨(hAB qa).mp qaA, (hAB qb).mp qbA, qab, qd', qnt,
              fun h => qcm ((hAB _).mpr h),
              ihq _ _ (fun w => by simp [List.mem_cons, hAB w]) qr⟩
        have hrest_ne : rest ≠ [] := by
          intro hr_eq; subst hr_eq
          rcases hau.1 with he | hu
          · simp at he
          · simp [isUsed] at hu
            rcases hu with (h | h) | h
            · exact ha2_ne h
            · exact hb2_ne h
            · exact hl.1 h
        have hl1 : stepVal u Z d1 a1 b1 ≠ T := hl.1
        have hl2 : stepVal u Z d2 a2 b2 ≠ T := by
          cases hrc : rest with
          | nil => exact absurd hrc hrest_ne
          | cons _ _ => rw [hrc] at hl; exact hl.2.1
        have hlr : lastIsT u Z T rest := by
          cases hrc : rest with
          | nil => exact absurd hrc hrest_ne
          | cons _ _ => rw [hrc] at hl; exact hl.2.2
        have hlt_new : lastIsT u Z T ((a2, b2, d2) :: (a1, b1, d1) :: rest) := by
          cases hrc : rest with
          | nil => exact absurd hrc hrest_ne
          | cons _ _ => simp only [lastIsT]; rw [← hrc]; exact ⟨hl2, hl1, hlr⟩
        have hau1 : isUsed (stepVal u Z d1 a1 b1) T rest = true := by
          rcases hau.1 with he | hu
          · cases he
          · simp only [isUsed, Bool.or_eq_true, beq_iff_eq] at hu
            rcases hu with (h | h) | h
            · exact absurd h ha2_ne
            · exact absurd h hb2_ne
            · exact h
        have hau2 : isUsed (stepVal u Z d2 a2 b2) T ((a1, b1, d1) :: rest) = true := by
          rcases hau.2.1 with he | hu
          · exact absurd he hrest_ne
          · simp only [isUsed, Bool.or_eq_true, beq_iff_eq]
            exact Or.inr hu
        refine ⟨⟨ha2S, hb2S, hab2, hd2, hnt2, hc2S,
          List.mem_cons_of_mem _ ha1, List.mem_cons_of_mem _ hb1, hab1, hd1, hnt1, hc1_not, hrest'⟩,
          hlt_new, ⟨Or.inr hau2, ⟨Or.inr hau1, hau.2.2⟩⟩⟩
      · cases hopt : porSwap1 u Z ((a2, b2, d2) :: rest) with
        | none => rw [hopt] at hs; simp at hs
        | some r2 =>
          rw [hopt] at hs; injection hs with hP'; subst hP'
          have hl2 : lastIsT u Z T ((a2, b2, d2) :: rest) := hl.2
          obtain ⟨hc2', hl2', hau2'⟩ := ih ⟨ha2, hb2, hab2, hd2, hnt2, hc2, hrest⟩ hl2 hau.2 hopt
          have hc_eq_len := (invCount_porSwap1 hopt).1
          have hr2_ne : r2 ≠ [] := by intro he; rw [he] at hc_eq_len; simp at hc_eq_len
          have hau1_new : isUsed (stepVal u Z d1 a1 b1) T r2 = true := by
            suffices ∀ A B, porSwap1 u Z A = some B → ∀ x, isUsed x T A = isUsed x T B by
              rcases hau.1 with he | hu
              · cases he
              · rw [← this _ _ hopt]; exact hu
            intro A
            induction A with
            | nil => intro B hB; simp [porSwap1] at hB
            | cons u1 us ihA =>
              intro B hB x
              cases us with
              | nil => simp [porSwap1] at hB
              | cons u2 vs =>
                rcases u1 with ⟨u1a, u1b, u1d⟩
                rcases u2 with ⟨u2a, u2b, u2d⟩
                unfold porSwap1 at hB; dsimp only at hB
                split_ifs at hB
                · injection hB with hB'; subst hB'
                  apply Bool.eq_iff_iff.mpr; simp only [isUsed, Bool.or_eq_true]; tauto
                · cases ho : porSwap1 u Z ((u2a, u2b, u2d) :: vs) with
                  | none => rw [ho] at hB; simp at hB
                  | some bs =>
                    rw [ho] at hB; injection hB with hB'; subst hB'
                    change (u1a == x || u1b == x || isUsed x T ((u2a, u2b, u2d) :: vs)) =
                      (u1a == x || u1b == x || isUsed x T bs)
                    rw [ihA bs ho x]
          refine ⟨⟨ha1, hb1, hab1, hd1, hnt1, hc1, hc2'⟩, ?_, ⟨Or.inr hau1_new, hau2'⟩⟩
          cases hr2c : r2 with
          | nil => exact absurd hr2c hr2_ne
          | cons _ _ => rw [← hr2c]; simp only [lastIsT]; exact ⟨hl.1, hl2'⟩
def porSortLoop (u : Bool) (Z : Nat) : Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | 0, P => P
  | n + 1, P => match porSwap1 u Z P with | none => P | some P' => porSortLoop u Z n P'
lemma porSortLoop_spec {u : Bool} {Z T : Nat} {S : List Nat} :
    ∀ (n : Nat) (P : List (Nat × Nat × Nat)),
      invCount P ≤ n → CleanProg u Z S P T → lastIsT u Z T P → AllUsed u Z T P →
      let P' := porSortLoop u Z n P
      P'.length = P.length ∧ CleanProg u Z S P' T ∧ lastIsT u Z T P' ∧ AllUsed u Z T P' ∧ porSwap1 u Z P' = none := by
  intro n
  induction n with
  | zero =>
    intro P hi hc hl hau
    have h0 : invCount P = 0 := Nat.le_zero.mp hi
    have hn : porSwap1 u Z P = none := by
      cases hopt : porSwap1 u Z P with
      | none => rfl
      | some P1 =>
        have := (invCount_porSwap1 hopt).2
        omega
    exact ⟨rfl, hc, hl, hau, hn⟩
  | succ m ih =>
    intro P hi hc hl hau
    simp only [porSortLoop]
    cases hopt : porSwap1 u Z P with
    | none => exact ⟨rfl, hc, hl, hau, hopt⟩
    | some P1 =>
      obtain ⟨hln, hi1⟩ := invCount_porSwap1 hopt
      obtain ⟨hc1, hl1, hau1⟩ := porSwap1_preserves hc hl hau hopt
      obtain ⟨hl2, hc2, hl2', hau2, hn2⟩ := ih P1 (by omega) hc1 hl1 hau1
      exact ⟨hl2.trans hln, hc2, hl2', hau2, hn2⟩
lemma pairwise_eq_of_mem_iff {a b : List Nat} (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·))
    (h : ∀ x, x ∈ a ↔ x ∈ b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys => exact absurd ((h y).mpr List.mem_cons_self) (by simp)
  | cons x xs ih =>
    cases b with
    | nil => exact absurd ((h x).mp List.mem_cons_self) (by simp)
    | cons y ys =>
      have hx_ne : x ∉ xs := fun hm => Nat.lt_irrefl x (List.rel_of_pairwise_cons ha hm)
      have hy_ne : y ∉ ys := fun hm => Nat.lt_irrefl y (List.rel_of_pairwise_cons hb hm)
      have hxy : x = y := by
        rcases List.mem_cons.mp ((h x).mp List.mem_cons_self) with rfl | hxs
        · rfl
        · have hyx : y ∈ x :: xs := (h y).mpr List.mem_cons_self
          rcases List.mem_cons.mp hyx with h1 | h2
          · exact h1.symm
          · have hlt1 := List.rel_of_pairwise_cons hb hxs
            have hlt2 := List.rel_of_pairwise_cons ha h2
            omega
      subst hxy
      congr 1
      apply ih (List.pairwise_cons.mp ha).2 (List.pairwise_cons.mp hb).2
      intro z
      have hz := h z
      simp only [List.mem_cons] at hz
      constructor <;> intro hm
      · rcases hz.mp (Or.inr hm) with rfl | hy
        · exact absurd hm hx_ne
        · exact hy
      · rcases hz.mpr (Or.inr hm) with rfl | hx
        · exact absurd hm hy_ne
        · exact hx
lemma ne_of_stepLess_false {a1 b1 d1 a2 b2 d2 : Nat}
    (hne : ¬ (a1 = a2 ∧ b1 = b2 ∧ d1 = d2))
    (hns : stepLess (a2, b2, d2) (a1, b1, d1) = false) :
    stepLess (a1, b1, d1) (a2, b2, d2) = true := by
  unfold stepLess at hns ⊢
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
    decide_eq_false_iff_not, not_lt] at hns
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  rcases Nat.lt_or_eq_of_le hns.1 with h1 | h1
  · exact Or.inl h1
  · right; refine ⟨h1, ?_⟩
    have hns2 : a2 ≠ a1 ∨ b1 ≤ b2 ∧ (b2 ≠ b1 ∨ d1 ≤ d2) := by
      rcases hns.2 with hn | ⟨hbe, hn2⟩
      · exact Or.inl hn
      · exact Or.inr ⟨hbe, hn2⟩
    rcases hns2 with hn | ⟨hble, hrest⟩
    · exact absurd h1.symm hn
    · rcases Nat.lt_or_eq_of_le hble with hb | hb
      · exact Or.inl hb
      · right; refine ⟨hb, ?_⟩
        rcases hrest with hn | hdle
        · exact absurd hb.symm hn
        · omega
lemma porClean_to_PORSteps {u : Bool} {Z T : Nat} :
    ∀ {P : List (Nat × Nat × Nat)} {S_pool : List Nat} (lkOut lkA lkB lkOp : Nat),
      S_pool.Pairwise (· < ·) → T ∉ S_pool →
      CleanProg u Z S_pool P T → lastIsT u Z T P → AllUsed u Z T P →
      porSwap1 u Z P = none →
      (P = [] ∨ lkOut = 0 ∨
        match P with
        | [] => True
        | (a, b, d) :: _ => lkOut = 0 ∨ a = lkOut ∨ b = lkOut ∨
            lkA < a ∨ (lkA = a ∧ (lkB < b ∨ (lkB = b ∧ lkOp < d)))) →
      ∃ (S₀ : List Nat) (steps : List (Nat × Nat × Nat × Bool × Bool)),
        S₀ = S_pool.filter (fun w => isUsed w T P) ∧
        PORSteps u Z T lkOut lkA lkB lkOp S₀ steps ∧ steps.length = P.length := by
  intro P
  induction P with
  | nil =>
    intro S_pool _ _ _ _ _ _ hc hl _ _ _
    simp [lastIsT] at hl
  | cons st rest ih =>
    intro S_pool lkOut lkA lkB lkOp hSpw hTS hc hl hau hp hlk
    rcases st with ⟨a, b, d⟩
    rcases hc with ⟨ha, hb, hab, hd, hnt, hcm, hrest⟩
    let c := stepVal u Z d a b
    let S₀ := S_pool.filter (fun w => isUsed w T ((a, b, d) :: rest))
    have hS0_pw : S₀.Pairwise (· < ·) := hSpw.filter _
    have haS0 : a ∈ S₀ := List.mem_filter.mpr ⟨ha, by simp [isUsed]⟩
    have hbS0 : b ∈ S₀ := List.mem_filter.mpr ⟨hb, by simp [isUsed]⟩
    have hcS0 : c ∉ S₀ := fun h => hcm (List.mem_filter.mp h).1
    have hpor_now : lkOut = 0 ∨ a = lkOut ∨ b = lkOut ∨
        lkA < a ∨ (lkA = a ∧ (lkB < b ∨ (lkB = b ∧ lkOp < d))) := by
      rcases hlk with h | h | h
      · cases h
      · exact Or.inl h
      · exact h
    let ka := isUsed a T rest
    let kb := isUsed b T rest
    cases hrc : rest with
    | nil =>
      subst hrc
      have hcT : c = T := hl
      have hka_f : ka = false := by
        simp only [ka, isUsed, beq_eq_false_iff_ne]
        intro heq; subst heq; exact hTS ha
      have hkb_f : kb = false := by
        simp only [kb, isUsed, beq_eq_false_iff_ne]
        intro heq; subst heq; exact hTS hb
      have hnxt_eq : applyStep S₀ a b c ka kb = [T] := by
        apply pairwise_eq_of_mem_iff (pairwise_applyStep hS0_pw) (List.pairwise_singleton _ _)
        intro x
        rw [mem_applyStep, List.mem_singleton]
        constructor
        · rintro (rfl | ⟨hx, h1, h2⟩)
          · exact hcT
          · have hx_used := (List.mem_filter.mp hx).2
            simp only [isUsed, Bool.or_eq_true, beq_iff_eq] at hx_used
            rcases hx_used with (rfl | rfl) | rfl
            · rcases h1 with hne | hk
              · exact absurd rfl hne
              · rw [hk] at hka_f; cases hka_f
            · rcases h2 with hne | hk
              · exact absurd rfl hne
              · rw [hk] at hkb_f; cases hkb_f
            · exact rfl
        · intro rfl; left; exact hcT.symm
      refine ⟨S₀, [(a, b, d, ka, kb)], rfl, ?_, by simp⟩
      refine ⟨hS0_pw, haS0, hbS0, hab, hd, hnt, hcS0, hpor_now, ?_⟩
      simpa [PORSteps, c, hnxt_eq]
    | cons g2 rest2 =>
      subst hrc
      rcases g2 with ⟨a2, b2, d2⟩
      have hl_rest : lastIsT u Z T ((a2, b2, d2) :: rest2) := hl.2
      have hrest_por : porSwap1 u Z ((a2, b2, d2) :: rest2) = none := by
        unfold porSwap1 at hp; dsimp only at hp
        split_ifs at hp
        cases hopt : porSwap1 u Z ((a2, b2, d2) :: rest2) <;> simp_all
      have hcond2 : a2 = c ∨ b2 = c ∨
          (a < a2 ∨ (a = a2 ∧ (b < b2 ∨ (b = b2 ∧ d < d2)))) := by
        unfold porSwap1 at hp; dsimp only at hp
        split_ifs at hp with hcond
        have hnot : ¬ (a2 ≠ c ∧ b2 ≠ c ∧ stepLess (a2, b2, d2) (a, b, d) = true) := by
          intro hh
          have : (a2 != c && b2 != c && stepLess (a2, b2, d2) (a, b, d)) = true := by
            simp [hh.1, hh.2.1, hh.2.2]
          exact hcond this
        by_cases ha2c : a2 = c
        · exact Or.inl ha2c
        · by_cases hb2c : b2 = c
          · exact Or.inr (Or.inl hb2c)
          · right; right
            have hns : stepLess (a2, b2, d2) (a, b, d) = false := by
              cases hst : stepLess (a2, b2, d2) (a, b, d)
              · rfl
              · exact absurd ⟨ha2c, hb2c, hst⟩ hnot
            have hne : ¬ (a = a2 ∧ b = b2 ∧ d = d2) := by
              rintro ⟨rfl, rfl, rfl⟩
              exact hrest.2.2.2.2.2.1 List.mem_cons_self
            have hsl := ne_of_stepLess_false hne hns
            unfold stepLess at hsl
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsl
            exact hsl
      let S1 := insSort c S_pool
      have hS1_pw : S1.Pairwise (· < ·) := pairwise_insSort hSpw
      have hTS1 : T ∉ S1 := by
        intro hm; rw [mem_insSort] at hm
        rcases hm with rfl | h
        · exact hl.1 rfl
        · exact hTS h
      have hsw : ∀ w, w ∈ c :: S_pool ↔ w ∈ S1 := fun w => by rw [mem_insSort, List.mem_cons]
      have hrest_clean : CleanProg u Z S1 ((a2, b2, d2) :: rest2) T := by
        suffices ∀ (Q : List (Nat × Nat × Nat)) (A B : List Nat), (∀ w, w ∈ A ↔ w ∈ B) →
            CleanProg u Z A Q T → CleanProg u Z B Q T from
          this _ _ _ hsw hrest
        intro Q; induction Q with
        | nil => intro A B hAB hA; exact (hAB T).mp hA
        | cons q qs ihq =>
          rcases q with ⟨qa, qb, qd⟩
          intro A B hAB ⟨qaA, qbA, qab, qd', qnt, qcm, qr⟩
          exact ⟨(hAB qa).mp qaA, (hAB qb).mp qbA, qab, qd', qnt,
            fun h => qcm ((hAB _).mpr h),
            ihq _ _ (fun w => by simp [List.mem_cons, hAB w]) qr⟩
      obtain ⟨S1', steps', hS1'_eq, hpor', hslen'⟩ := ih c a b d hS1_pw hTS1 hrest_clean hl_rest hau.2 hrest_por
        (Or.inr (Or.inr (by dsimp only; exact Or.inr hcond2)))
      have hnxt_eq : applyStep S₀ a b c ka kb = S1' := by
        rw [hS1'_eq]
        apply pairwise_eq_of_mem_iff (pairwise_applyStep hS0_pw) (hS1_pw.filter _)
        intro x
        dsimp only [S1]
        rw [mem_applyStep]; rw [List.mem_filter]; rw [List.mem_filter, mem_insSort]
        simp only [isUsed, Bool.or_eq_true, beq_iff_eq]
        constructor
        · rintro (rfl | ⟨hx, h1, h2⟩)
          · refine ⟨Or.inl rfl, ?_⟩
            rcases hau.1 with he | hu
            · contradiction
            · simpa [isUsed] using hu
          · rcases hx with ⟨hxP, hxU⟩
            refine ⟨Or.inr hxP, ?_⟩
            rcases hxU with (rfl | rfl) | hrem
            · rcases h1 with hne | hk
              · exact absurd rfl hne
              · simpa [ka, isUsed] using hk
            · rcases h2 with hne | hk
              · exact absurd rfl hne
              · simpa [kb, isUsed] using hk
            · exact hrem
        · rintro ⟨rfl | hxP, hxU⟩
          · left; rfl
          · right
            have hxa : x ≠ a ∨ ka = true := by
              by_cases he : x = a
              · subst he; right; simpa [ka, isUsed] using hxU
              · left; exact he
            have hxb : x ≠ b ∨ kb = true := by
              by_cases he : x = b
              · subst he; right; simpa [kb, isUsed] using hxU
              · left; exact he
            exact ⟨⟨hxP, Or.inr hxU⟩, hxa, hxb⟩
      refine ⟨S₀, (a, b, d, ka, kb) :: steps', rfl, ?_, by simp [hslen']⟩
      refine ⟨hS0_pw, haS0, hbS0, hab, hd, hnt, hcS0, hpor_now, ?_⟩
      simpa [c, hnxt_eq] using hpor'
lemma validProg_to_PORSteps {u : Bool} {Z tab : Nat} (hZ : Z ≤ full64)
    (hnt : !trivW u Z tab = true) (hTnot : normZ u Z tab ∉ varsSorted u Z)
    {P : List (Nat × Nat × Nat)} (hv : ValidProg u Z (varsOf u Z) P (normZ u Z tab)) :
    ∃ (S₀ : List Nat) (steps : List (Nat × Nat × Nat × Bool × Bool)),
      (∀ w ∈ S₀, w ∈ varsSorted u Z) ∧ S₀.Pairwise (· < ·) ∧
      PORSteps u Z (normZ u Z tab) 0 0 0 0 S₀ steps ∧ steps.length ≤ P.length := by
  let ZV := varsSorted u Z
  let T := normZ u Z tab
  have hS : ∀ w ∈ varsOf u Z, trivW u Z w = true ∨ w ∈ ZV := fun w hw => Or.inr (mem_dedupSort.mpr hw)
  have hS_norm : ∀ w ∈ ZV, normZ u Z w = w ∧ !trivW u Z w = true := by
    intro w hw
    have hwv := mem_dedupSort.mp hw
    unfold varsOf at hwv
    rw [List.mem_filter, List.mem_map] at hwv
    rcases hwv with ⟨⟨x, _, rfl⟩, hntw⟩
    exact ⟨normZ_idem u hZ (Nat.and_self Z), hntw⟩
  have hnT : normZ u Z T = T := normZ_idem u hZ (Nat.and_self Z)
  have hntT : !trivW u Z T = true := by simpa [T, normZ_trivW u hZ] using hnt
  obtain ⟨P1, hPlen1, hc1⟩ := validProg_to_clean hZ hS hS_norm hntT hnT hv
  obtain ⟨hPlen2, hc2, hl2⟩ := chopAtT_clean hTnot hc1
  let P2 := chopAtT u Z T P1
  have hPr := pruneUnusedLoop_spec P2.length P2 (Nat.le_refl _) hc2 hl2
  let P3 := pruneUnusedLoop u Z T P2.length P2
  have hau3 := dropUnused1_none_allUsed P3 hPr.2.2.2
  have hPs := porSortLoop_spec (P3.length * P3.length) P3 (invCount_le_sq P3) hPr.2.1 hPr.2.2.1 hau3
  let P4 := porSortLoop u Z (P3.length * P3.length) P3
  obtain ⟨S₀, steps, hS0_eq, hpor, hslen⟩ := porClean_to_PORSteps 0 0 0 0
    (dedupSort_pairwise (varsOf u Z)) hTnot hPs.2.1 hPs.2.2.1 hPs.2.2.2.1 hPs.2.2.2.2 (Or.inr (Or.inl rfl))
  have hS0pw : S₀.Pairwise (· < ·) := by rw [hS0_eq]; exact (dedupSort_pairwise (varsOf u Z)).filter _
  have hS0mem : ∀ w ∈ S₀, w ∈ ZV := fun w hw => by rw [hS0_eq] at hw; exact (List.mem_filter.mp hw).1
  have hl1 : P4.length = P3.length := hPs.1
  have hl2_len : P3.length ≤ P2.length := hPr.1
  have hPlen2' : P2.length ≤ P1.length := hPlen2
  have hslen' : steps.length = P4.length := hslen
  exact ⟨S₀, steps, hS0mem, hS0pw, hpor, by omega⟩
def sepPairOK (Z p acc : Nat) : List Nat → Bool
  | [] => acc == 0
  | w :: ws =>
    let acc1 := acc &&& (if w.testBit p then w else w ^^^ Z)
    if acc1 == 0 then true else sepPairOK Z p acc1 ws
def sepOK (Z mask : Nat) (S : List Nat) : List Nat → Bool
  | [] => true
  | p :: ps => sepPairOK Z p mask S && sepOK Z mask S ps
def covPairOK (p zeros acc : Nat) : List Nat → Bool
  | [] => (acc &&& zeros) == 0
  | w :: ws =>
    let acc1 := if w.testBit p then acc &&& w else acc
    if (acc1 &&& zeros) == 0 then true else covPairOK p zeros acc1 ws
def covOK (Z zeros : Nat) (S : List Nat) : List Nat → Bool
  | [] => true
  | p :: ps => covPairOK p zeros Z S && covOK Z zeros S ps
def validOK (u : Bool) (Z mask : Nat) (S pts : List Nat) : Bool :=
  if u then sepOK Z mask S pts else covOK Z mask S pts
def ptsMaskOK (u flip : Bool) (Z tab mask : Nat) (pts : List Nat) : Bool :=
  (mask ≤ full64) &&
  if u && flip then
    (mask == tab &&& Z) && pts.all (fun p => p < 64 && Z.testBit p && !(tab.testBit p))
  else
    (mask == (tab ^^^ full64) &&& Z) && pts.all (fun p => p < 64 && Z.testBit p && tab.testBit p)
lemma exists_bit_lt64 {a : Nat} (ha0 : a ≠ 0) (ha64 : a ≤ full64) :
    ∃ q < 64, a.testBit q = true := by
  by_contra hnone
  push_neg at hnone
  have h64 : full64 < 2 ^ 64 := by decide
  have ha_lt : a < 2 ^ 64 := by omega
  have heq : a = 0 := Nat.eq_of_testBit_eq fun q => by
    rcases Nat.lt_or_ge q 64 with hq | hq
    · have := hnone q hq
      cases hb : a.testBit q <;> simp_all
    · have h0 : a < 2 ^ q := Nat.lt_of_lt_of_le ha_lt (Nat.pow_le_pow_right (by decide) hq)
      simp [Nat.testBit_lt_two_pow h0]
  exact ha0 heq
lemma sepPairOK_false {Z p : Nat} :
    ∀ (ws : List Nat) (acc : Nat), acc ≤ full64 → sepPairOK Z p acc ws = false →
      ∃ q < 64, acc.testBit q = true ∧ (Z.testBit q = true → ∀ w ∈ ws, w.testBit q = w.testBit p) := by
  intro ws
  induction ws with
  | nil =>
    intro acc ha hf
    simp only [sepPairOK, beq_eq_false_iff_ne] at hf
    obtain ⟨q, hq, hbq⟩ := exists_bit_lt64 hf ha
    exact ⟨q, hq, hbq, fun _ _ hw => by simp at hw⟩
  | cons w ws ih =>
    intro acc ha hf
    unfold sepPairOK at hf; dsimp only at hf
    let acc1 := acc &&& (if w.testBit p then w else w ^^^ Z)
    by_cases h0 : (acc1 == 0) = true
    · simp [acc1, h0] at hf
    · simp only [acc1, h0, ↓reduceIte] at hf
      have hle1 : acc1 ≤ full64 := Nat.le_trans Nat.and_le_left ha
      obtain ⟨q, hq, hbq, hrest⟩ := ih acc1 hle1 hf
      dsimp only [acc1] at hbq
      rw [Nat.testBit_and] at hbq
      simp only [Bool.and_eq_true] at hbq
      refine ⟨q, hq, hbq.1, fun hZq u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu_ws
      · have h2 := hbq.2
        by_cases hwp : u.testBit p = true
        · simp only [hwp, ↓reduceIte] at h2; rw [h2, hwp]
        · have hwpf : u.testBit p = false := Bool.eq_false_iff.mpr hwp
          simp only [hwpf, Bool.false_eq_true, ↓reduceIte, Nat.testBit_xor, hZq] at h2
          rw [hwpf]
          cases hq_b : u.testBit q <;> simp_all
      · exact hrest hZq u hu_ws
lemma sepOK_false {Z mask : Nat} {S : List Nat} (hm : mask ≤ full64) :
    ∀ pts : List Nat, sepOK Z mask S pts = false →
      ∃ p ∈ pts, ∃ q < 64, mask.testBit q = true ∧ (Z.testBit q = true → ∀ w ∈ S, w.testBit q = w.testBit p) := by
  intro pts hf
  induction pts with
  | nil => simp [sepOK] at hf
  | cons p ps ih =>
    unfold sepOK at hf
    rw [Bool.and_eq_false_iff] at hf
    rcases hf with h1 | h2
    · obtain ⟨q, hq, hmq, hw⟩ := sepPairOK_false S mask hm h1
      exact ⟨p, List.mem_cons_self, q, hq, hmq, hw⟩
    · obtain ⟨p', hp', q, hq, hmq, hw⟩ := ih h2
      exact ⟨p', List.mem_cons_of_mem _ hp', q, hq, hmq, hw⟩
lemma covPairOK_false {p zeros : Nat} (hz : zeros ≤ full64) :
    ∀ (ws : List Nat) (acc : Nat), covPairOK p zeros acc ws = false →
      ∃ q < 64, acc.testBit q = true ∧ zeros.testBit q = true ∧
        ∀ w ∈ ws, w.testBit p = true → w.testBit q = true := by
  intro ws
  induction ws with
  | nil =>
    intro acc hf
    simp only [covPairOK, beq_eq_false_iff_ne] at hf
    have hle : acc &&& zeros ≤ full64 := Nat.le_trans Nat.and_le_right hz
    obtain ⟨q, hq, hbq⟩ := exists_bit_lt64 hf hle
    rw [Nat.testBit_and] at hbq
    simp only [Bool.and_eq_true] at hbq
    exact ⟨q, hq, hbq.1, hbq.2, fun _ hw _ => by simp at hw⟩
  | cons w ws ih =>
    intro acc hf
    unfold covPairOK at hf; dsimp only at hf
    let acc1 := if w.testBit p then acc &&& w else acc
    by_cases h0 : (acc1 &&& zeros == 0) = true
    · simp [acc1, h0] at hf
    · simp only [acc1, h0, ↓reduceIte] at hf
      obtain ⟨q, hq, hacc1, hzq, hrest⟩ := ih acc1 hf
      dsimp only [acc1] at hacc1
      refine ⟨q, hq, ?_, hzq, fun u hu hup => ?_⟩
      · by_cases hwp : w.testBit p = true
        · simp only [hwp, ↓reduceIte, Nat.testBit_and, Bool.and_eq_true] at hacc1; exact hacc1.1
        · simp only [hwp, Bool.false_eq_true, ↓reduceIte] at hacc1; exact hacc1
      · rcases List.mem_cons.mp hu with rfl | hu_ws
        · simp only [hup, ↓reduceIte, Nat.testBit_and, Bool.and_eq_true] at hacc1; exact hacc1.2
        · exact hrest u hu_ws hup
lemma covOK_false {Z zeros : Nat} {S : List Nat} (hz : zeros ≤ full64) :
    ∀ pts : List Nat, covOK Z zeros S pts = false →
      ∃ p ∈ pts, ∃ q < 64, Z.testBit q = true ∧ zeros.testBit q = true ∧
        ∀ w ∈ S, w.testBit p = true → w.testBit q = true := by
  intro pts hf
  induction pts with
  | nil => simp [covOK] at hf
  | cons p ps ih =>
    unfold covOK at hf
    rw [Bool.and_eq_false_iff] at hf
    rcases hf with h1 | h2
    · obtain ⟨q, hq, hZq, hzq, hw⟩ := covPairOK_false hz S Z h1
      exact ⟨p, List.mem_cons_self, q, hq, hZq, hzq, hw⟩
    · obtain ⟨p', hp', q, hq, hZq, hzq, hw⟩ := ih h2
      exact ⟨p', List.mem_cons_of_mem _ hp', q, hq, hZq, hzq, hw⟩
lemma validOK_false_no_por {u flip : Bool} {Z tab mask : Nat} {pts S S_sup : List Nat}
    {lkOut lkA lkB lkOp : Nat} {steps : List (Nat × Nat × Nat × Bool × Bool)}
    (hZ : Z ≤ full64) (hPM : ptsMaskOK u flip Z tab mask pts = true)
    (hsub : ∀ w ∈ S, w ∈ S_sup)
    (hv : validOK u Z mask S_sup pts = false) :
    ¬ PORSteps u Z (normZ u Z tab) lkOut lkA lkB lkOp S steps := by
  intro hpor
  unfold ptsMaskOK at hPM
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hPM
  rcases hPM with ⟨hm64, hspec⟩
  unfold validOK at hv
  cases u with
  | true =>
    simp only [Bool.true_and, ↓reduceIte] at hspec hv
    obtain ⟨p, hp, q, hq, hmq, hws⟩ := sepOK_false hm64 pts hv
    cases flip with
    | false =>
      simp only [Bool.false_eq_true, true_and, false_and, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hspec
      have hpa := (List.all_eq_true.mp hspec.2) p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpa
      rw [hspec.1] at hmq
      simp only [Nat.testBit_and, Bool.and_eq_true, testBit_xor_full hq, Bool.not_eq_true'] at hmq
      have hpf : pairFail true S p q = true := by
        unfold pairFail; simp only [↓reduceIte, List.all_eq_true, beq_iff_eq]
        intro w hw; exact (hws hmq.2 w (hsub w hw)).symm
      exact porSteps_pairFail hZ rfl hpa.1.2 hmq.2 hpa.2 hmq.1 hpf hpor
    | true =>
      simp only [true_and, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hspec
      have hpa := (List.all_eq_true.mp hspec.2) p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hpa
      rw [hspec.1] at hmq
      simp only [Nat.testBit_and, Bool.and_eq_true] at hmq
      have hpf : pairFail true S q p = true := by
        unfold pairFail; simp only [↓reduceIte, List.all_eq_true, beq_iff_eq]
        intro w hw; exact hws hmq.2 w (hsub w hw)
      exact porSteps_pairFail hZ rfl hmq.2 hpa.1.2 hmq.1 hpa.2 hpf hpor
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hv
    simp only [Bool.false_and, Bool.false_eq_true, false_and, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hspec
    obtain ⟨p, hp, q, hq, hZq, hzq, hws⟩ := covOK_false hm64 pts hv
    have hpa := (List.all_eq_true.mp hspec.2) p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpa
    rw [hspec.1] at hzq
    simp only [Nat.testBit_and, Bool.and_eq_true, testBit_xor_full hq, Bool.not_eq_true'] at hzq
    have hpf : pairFail false S p q = true := by
      unfold pairFail; simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true']
      intro w hw
      by_cases hwp : w.testBit p = true
      · exact Or.inr (hws w (hsub w hw) hwp)
      · exact Or.inl (Bool.eq_false_iff.mpr hwp)
    exact porSteps_pairFail hZ rfl hpa.1.2 hZq hpa.2 hzq.1 hpf hpor
def updNz (u : Bool) (S : List Nat) (a b c : Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | Zr :: Zs, nz =>
    let triv := isTrivStep u Zr S a b c
    (nz.headD 0 + if triv then 0 else 1) :: updNz u S a b c Zs nz.tail
lemma updNz_spec (u : Bool) (S : List Nat) (a b c : Nat) :
    ∀ (rfZ nz : List Nat) (r : Nat), r < rfZ.length →
      (updNz u S a b c rfZ nz).getD r 0 =
        nz.getD r 0 + (if isTrivStep u (rfZ.getD r 0) S a b c then 0 else 1) := by
  intro rfZ
  induction rfZ with
  | nil => intro nz r hr; simp at hr
  | cons Zr Zs ih =>
    intro nz r hr
    cases r with
    | zero => cases nz <;> simp [updNz, List.getD, List.headD]
    | succ r' =>
      simp only [List.length_cons] at hr
      have ih' := ih nz.tail r' (by omega)
      cases nz with
      | nil => simp only [updNz, List.getD, List.getElem?_cons_succ]; exact ih'
      | cons n0 nzs => simp only [updNz, List.getD, List.getElem?_cons_succ]; exact ih'
def chk2Base (u : Bool) (Z target a b : Nat) : Nat → Bool
  | 0 => true
  | d + 1 => stepVal u Z d a b != target && chk2Base u Z target a b d
def chk3Pair (u : Bool) (Z target a b w : Nat) : Nat → Bool
  | 0 => true
  | d1 + 1 =>
    let c := stepVal u Z d1 a b
    c != target && chk2Base u Z target c w (opsCount u) && chk3Pair u Z target a b w d1
def chk3Base (u : Bool) (Z target x y z : Nat) : Bool :=
  chk3Pair u Z target x y z (opsCount u) &&
  chk3Pair u Z target x z y (opsCount u) &&
  chk3Pair u Z target y z x (opsCount u)
def kpList : List (Bool × Bool) := [(false, false), (true, false), (false, true), (true, true)]
def RInv (u : Bool) (Z : Nat) (rfZ rfL : List Nat)
    (S nz zc : List Nat) (steps : List (Nat × Nat × Nat × Bool × Bool)) : Prop :=
  ∀ r < rfZ.length,
    let Zr := rfZ.getD r 0
    let Lr := rfL.getD r 0
    zc.getD r 0 = zCount S Zr ∧
    Lr ≤ nz.getD r 0 + countNZSteps u Z Zr S steps
def RFSubOK (u : Bool) (Z tab : Nat) : List Nat → List Nat → Prop
  | [], [] => True
  | Zr :: Zs, Lr :: Ls =>
    (Zr ≤ full64 ∧ Zr &&& Z = Zr ∧ !trivW u Zr tab = true ∧ LowU u Zr tab Lr) ∧
      RFSubOK u Z tab Zs Ls
  | _, _ => False
lemma rfSubOK_getD {u : Bool} {Z tab : Nat} {rfZ rfL : List Nat} (hRF : RFSubOK u Z tab rfZ rfL) :
    rfZ.length = rfL.length ∧
    ∀ r < rfZ.length,
      let Zr := rfZ.getD r 0
      let Lr := rfL.getD r 0
      Zr ≤ full64 ∧ Zr &&& Z = Zr ∧ !trivW u Zr tab = true ∧ LowU u Zr tab Lr := by
  induction rfZ generalizing rfL with
  | nil => cases rfL with | nil => exact ⟨rfl, fun r hr => by simp at hr⟩ | cons => simp [RFSubOK] at hRF
  | cons Zr Zs ih =>
    cases rfL with
    | nil => simp [RFSubOK] at hRF
    | cons Lr Ls =>
      rcases hRF with ⟨h0, hr_rest⟩
      obtain ⟨hlen, hget⟩ := ih hr_rest
      refine ⟨by simp [hlen], fun r hr => ?_⟩
      cases r with
      | zero => exact h0
      | succ r' => exact hget r' (by simp at hr; omega)
def NoPathFrom (u : Bool) (Z tab : Nat) (rfZ rfL : List Nat)
    (S nz zc : List Nat) (lkOut lkA lkB lkOp rem_k : Nat) : Prop :=
  ∀ steps, steps.length ≤ rem_k →
    PORSteps u Z (normZ u Z tab) lkOut lkA lkB lkOp S steps →
    RInv u Z rfZ rfL S nz zc steps → False
lemma chk2Base_sound {u : Bool} {Z T a b : Nat} (h : chk2Base u Z T a b (opsCount u) = true)
    {d : Nat} (hd : d < opsCount u) : stepVal u Z d a b ≠ T := by
  suffices ∀ n, chk2Base u Z T a b n = true → ∀ d < n, stepVal u Z d a b ≠ T from this (opsCount u) h d hd
  intro n; induction n with
  | zero => intro _ _ hd0; omega
  | succ m ih =>
    intro hm d hdm
    simp only [chk2Base, Bool.and_eq_true, bne_iff_ne, ne_eq] at hm
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hdm) with hlt | rfl
    · exact ih hm.2 d hlt
    · exact hm.1
lemma chk3Pair_sound {u : Bool} {Z T a b w : Nat} (hZ : Z ≤ full64)
    (h : chk3Pair u Z T a b w (opsCount u) = true)
    {d1 d2 : Nat} (hd1 : d1 < opsCount u) (hd2 : d2 < opsCount u) :
    stepVal u Z d1 a b ≠ T ∧ stepVal u Z d2 (stepVal u Z d1 a b) w ≠ T ∧
      stepVal u Z d2 w (stepVal u Z d1 a b) ≠ T := by
  suffices ∀ (d2' : Nat), d2' < opsCount u → ∀ n, chk3Pair u Z T a b w n = true → ∀ d1 < n,
      stepVal u Z d1 a b ≠ T ∧ stepVal u Z d2' (stepVal u Z d1 a b) w ≠ T by
    have h1 := this d2 hd2 (opsCount u) h d1 hd1
    have h2 := this (flipOp u d2) (flipOp_lt u hd2) (opsCount u) h d1 hd1
    refine ⟨h1.1, h1.2, ?_⟩
    rw [stepVal_flip hZ hd2]
    exact h2.2
  intro d2' hd2' n
  induction n with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro hm d1 hdm
    simp only [chk3Pair, Bool.and_eq_true, bne_iff_ne, ne_eq] at hm
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hdm) with hlt | rfl
    · exact ih hm.2 d1 hlt
    · exact ⟨hm.1.1, chk2Base_sound hm.1.2 hd2'⟩
lemma applyStep_three_to_two {x y z a b c : Nat}
    (hpw : ([x, y, z] : List Nat).Pairwise (· < ·))
    (ha : a ∈ ([x, y, z] : List Nat)) (hb : b ∈ ([x, y, z] : List Nat)) (hab : a < b)
    (hc : c ∉ ([x, y, z] : List Nat)) (ka kb : Bool)
    (hlen : (applyStep [x, y, z] a b c ka kb).length ≤ 2) :
    ∃ w, ((a = x ∧ b = y ∧ w = z) ∨ (a = x ∧ b = z ∧ w = y) ∨ (a = y ∧ b = z ∧ w = x)) ∧
      (∀ u, u ∈ applyStep [x, y, z] a b c ka kb ↔ (u = c ∨ u = w)) := by
  have hnd : ([x, y, z] : List Nat).Nodup := nodup_of_pairwise hpw
  have hcf : c ∉ [x, y, z].filter (fun w => (w != a || ka) && (w != b || kb)) :=
    fun h => hc (List.mem_filter.mp h).1
  have hln := length_insSort_fresh hcf
  unfold applyStep at hlen
  rw [hln] at hlen
  have hlf := (length_filter_erase2 hnd (Nat.ne_of_lt hab) ha hb ka kb).1
  simp only [List.length_cons, List.length_nil] at hlf hlen
  have ⟨hka, hkb⟩ : ka = false ∧ kb = false := by
    cases ka <;> cases kb
    · exact ⟨rfl, rfl⟩
    · simp at hlf hlen; omega
    · simp at hlf hlen; omega
    · simp at hlf hlen
  subst hka hkb
  have hxy : x < y := List.rel_of_pairwise_cons hpw (by simp)
  have hxz : x < z := List.rel_of_pairwise_cons hpw (by simp)
  have hyz : y < z := List.rel_of_pairwise_cons (List.pairwise_cons.mp hpw).2 (by simp)
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> try omega
  · refine ⟨z, Or.inl ⟨rfl, rfl, rfl⟩, fun u => ?_⟩
    rw [mem_applyStep]
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Bool.false_eq_true]
    constructor
    · rintro (rfl | ⟨hm, h1, h2⟩)
      · left; rfl
      · right; rcases hm with rfl | rfl | rfl
        · exact absurd rfl h1
        · exact absurd rfl h2
        · rfl
    · rintro (rfl | rfl)
      · left; rfl
      · right; exact ⟨Or.inr (Or.inr rfl), (Nat.ne_of_lt hxz).symm, (Nat.ne_of_lt hyz).symm⟩
  · refine ⟨y, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), fun u => ?_⟩
    rw [mem_applyStep]
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Bool.false_eq_true]
    constructor
    · rintro (rfl | ⟨hm, h1, h2⟩)
      · left; rfl
      · right; rcases hm with rfl | rfl | rfl
        · exact absurd rfl h1
        · rfl
        · exact absurd rfl h2
    · rintro (rfl | rfl)
      · left; rfl
      · right; exact ⟨Or.inr (Or.inl rfl), (Nat.ne_of_lt hxy).symm, Nat.ne_of_lt hyz⟩
  · refine ⟨x, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), fun u => ?_⟩
    rw [mem_applyStep]
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Bool.false_eq_true]
    constructor
    · rintro (rfl | ⟨hm, h1, h2⟩)
      · left; rfl
      · right; rcases hm with rfl | rfl | rfl
        · rfl
        · exact absurd rfl h1
        · exact absurd rfl h2
    · rintro (rfl | rfl)
      · left; rfl
      · right; exact ⟨Or.inl rfl, Nat.ne_of_lt hxy, Nat.ne_of_lt hxz⟩
def rootFail (rfZ rfL cur : List Nat) (k : Nat) : Bool :=
  (List.zip rfZ rfL).any (fun r => k < r.2 + zCount cur r.1)
lemma rInv_init {u : Bool} {Z tab : Nat} (hZ : Z ≤ full64)
    {rfZ rfL : List Nat} (hRF : RFSubOK u Z tab rfZ rfL)
    {S₀ : List Nat} {steps : List (Nat × Nat × Nat × Bool × Bool)}
    (hS0_pw : S₀.Pairwise (· < ·)) (hS0_sub : ∀ w ∈ S₀, w ∈ varsSorted u Z)
    (hpor : PORSteps u Z (normZ u Z tab) 0 0 0 0 S₀ steps) :
    RInv u Z rfZ rfL S₀ (List.replicate rfZ.length 0) (rfZ.map (zCount S₀)) steps := by
  have ⟨hlen, hsub⟩ := rfSubOK_getD hRF
  intro r hr
  obtain ⟨hZr, hZb, hnt, hlow⟩ := hsub r hr
  have hrep : (List.replicate rfZ.length 0).getD r 0 = 0 := by
    rcases Nat.lt_or_ge r rfZ.length with h | h <;> simp [List.getD, List.getElem?_replicate, h]
  have hmap : (rfZ.map (zCount S₀)).getD r 0 = zCount S₀ (rfZ.getD r 0) := by
    simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hr]
  refine ⟨hmap, ?_⟩
  rw [hrep, Nat.zero_add]
  have hsub_pool : ∀ w ∈ S₀, !trivW u (rfZ.getD r 0) w = true → normZ u (rfZ.getD r 0) w ∈ varsOf u (rfZ.getD r 0) := by
    intro w hw hwnt
    have hwv := mem_dedupSort.mp (hS0_sub w hw)
    unfold varsOf at hwv
    rw [List.mem_filter, List.mem_map] at hwv
    rcases hwv with ⟨⟨x, hx, rfl⟩, _⟩
    rw [normZ_idem u hZr hZb]
    exact mem_varsOf_of_norm hZr hx (by
      rw [← normZ_trivW u hZr, normZ_idem u hZr hZb, normZ_trivW u hZr] at hwnt; exact hwnt)
  obtain ⟨P', hPlen, hP⟩ := validProg_proj_from_por hZr hZ hZb hsub_pool hpor (by
    rw [← normZ_trivW u hZr, normZ_idem u hZr hZb, normZ_trivW u hZr]; exact hnt)
  have hlow_P := hlow P' (by rwa [normZ_idem u hZr hZb] at hP)
  omega
lemma rootFail_impossible {u : Bool} {Z tab k : Nat} (hZ : Z ≤ full64)
    {rfZ rfL : List Nat} (hRF : RFSubOK u Z tab rfZ rfL)
    {S₀ : List Nat} {steps : List (Nat × Nat × Nat × Bool × Bool)}
    (hS0_pw : S₀.Pairwise (· < ·)) (hS0_sub : ∀ w ∈ S₀, w ∈ varsSorted u Z)
    (hlen : steps.length ≤ k)
    (hpor : PORSteps u Z (normZ u Z tab) 0 0 0 0 S₀ steps)
    (hrf : rootFail rfZ rfL S₀ k = true) : False := by
  have hr_init := rInv_init hZ hRF hS0_pw hS0_sub hpor
  have ⟨hzip, _⟩ := rfSubOK_getD hRF
  unfold rootFail at hrf
  rw [List.any_eq_true] at hrf
  rcases hrf with ⟨⟨Zr, Lr⟩, hm_zip, hlt⟩
  simp only [decide_eq_true_eq] at hlt
  obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hm_zip
  have hrl : r < rfZ.length := by simp at hr; omega
  have hZeq : rfZ.getD r 0 = Zr := by
    have := congrArg Prod.fst hget
    simp [List.getElem_zip] at this
    simpa [List.getD, List.getElem?_eq_getElem hrl] using this
  have hLeq : rfL.getD r 0 = Lr := by
    have := congrArg Prod.snd hget
    simp [List.getElem_zip] at this
    simpa [List.getD, List.getElem?_eq_getElem (by omega : r < rfL.length)] using this
  obtain ⟨hzc_eq, hnz_le⟩ := hr_init r hrl
  have ⟨_, hsub⟩ := rfSubOK_getD hRF
  obtain ⟨hZr, hZb, hnt, _⟩ := hsub r hrl
  rw [hZeq] at hnt hZb hZr
  have htriv := zCount_le_trivSteps (u := u) (Zr := Zr) hZr hZb (by
    rw [← normZ_trivW u hZr, normZ_idem u hZr hZb, normZ_trivW u hZr]; exact hnt) hpor
  have hsp := count_split_steps u Z Zr S₀ steps
  have hnz0 : (List.replicate rfZ.length 0).getD r 0 = 0 := by simp [List.getD, List.getElem?_replicate, hrl]
  rw [hnz0, Nat.zero_add, hZeq, hLeq] at hnz_le
  omega
def baseOK (u flip : Bool) (Z tab mask : Nat) (pts rfZ rfL : List Nat) : Bool :=
  !(full64 < Z) &&
  !trivW u Z tab &&
  !(varsSorted u Z).any (· == normZ u Z tab) &&
  (rfZ.length == rfL.length) &&
  rfZ.all (fun Zr => !(full64 < Zr) && (Zr &&& Z == Zr) && !trivW u Zr tab) &&
  ptsMaskOK u flip Z tab mask pts
lemma nbeq_false {a b : Nat} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]
lemma nblt_false {a b : Nat} : Nat.blt a b = false ↔ ¬ (a < b) := by
  rw [← Bool.not_eq_true, Nat.blt_eq]
def anyEq (c : Nat) : List Nat → Bool
  | [] => false
  | w :: ws => Nat.beq w c || anyEq c ws
def anyEqZ (u : Bool) (Zr cz czi : Nat) : List Nat → Bool
  | [] => false
  | w :: ws =>
    let wz := w &&& Zr
    Nat.beq wz cz || (u && Nat.beq wz czi) || anyEqZ u Zr cz czi ws
lemma eqZ_eq_fast (u : Bool) (Zr c w : Nat) :
    eqZ u Zr c w = (Nat.beq (w &&& Zr) (c &&& Zr) || (u && Nat.beq (w &&& Zr) ((c &&& Zr) ^^^ Zr))) := by
  unfold eqZ; dsimp only
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.beq_eq]
  have hxor : (c &&& Zr) = (w &&& Zr) ^^^ Zr ↔ (w &&& Zr) = (c &&& Zr) ^^^ Zr := by
    constructor <;> intro h <;> rw [h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [eq_comm (a := c &&& Zr) (b := w &&& Zr), hxor]
lemma anyEqZ_eq_any (u : Bool) (Zr c : Nat) :
    ∀ S : List Nat,
      anyEqZ u Zr (c &&& Zr) (if u then (c &&& Zr) ^^^ Zr else 0) S = S.any (fun w => eqZ u Zr c w)
  | [] => rfl
  | w :: ws => by
    unfold anyEqZ
    simp only [List.any_cons, anyEqZ_eq_any u Zr c ws]
    congr 1
    cases u with
    | false => simp [eqZ_eq_fast]
    | true => simp [eqZ_eq_fast]
def isTrivFast (u : Bool) (Zr : Nat) (S : List Nat) (a b c : Nat) : Bool :=
  let az := a &&& Zr
  if Nat.beq az 0 || Nat.beq az Zr then true
  else
    let bz := b &&& Zr
    if Nat.beq bz 0 || Nat.beq bz Zr then true
    else
      let cz := c &&& Zr
      if Nat.beq cz 0 || Nat.beq cz Zr then true
      else anyEqZ u Zr cz (if u then cz ^^^ Zr else 0) S
lemma isTrivFast_eq {u : Bool} {Zr a b c : Nat} {S : List Nat} (ha : a ∈ S) (hb : b ∈ S) :
    isTrivFast u Zr S a b c = isTrivStep u Zr S a b c := by
  unfold isTrivFast isTrivStep
  dsimp only
  have hta : (Nat.beq (a &&& Zr) 0 || Nat.beq (a &&& Zr) Zr) = trivW u Zr a := rfl
  have htb : (Nat.beq (b &&& Zr) 0 || Nat.beq (b &&& Zr) Zr) = trivW u Zr b := rfl
  have htc : (Nat.beq (c &&& Zr) 0 || Nat.beq (c &&& Zr) Zr) = trivW u Zr c := rfl
  rw [hta, htb, htc, anyEqZ_eq_any]
  cases trivW u Zr a <;> cases trivW u Zr b <;> cases trivW u Zr c <;>
    simp only [↓reduceIte, Bool.true_or, Bool.false_or, Bool.false_eq_true]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, List.any_eq_true]
  constructor
  · intro h; exact Or.inr h
  · rintro ((h | h) | h)
    · exact ⟨a, ha, h⟩
    · exact ⟨b, hb, h⟩
    · exact h
lemma testBit_eq_and_pow2 (w p : Nat) :
    w.testBit p = !(Nat.beq (w &&& 2 ^ p) 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', nbeq_false]
  constructor
  · intro h h0
    have := congrArg (fun x => x.testBit p) h0
    simp [Nat.testBit_and, Nat.testBit_two_pow_self, h] at this
  · intro hne
    by_contra hf
    have hwf : w.testBit p = false := Bool.eq_false_iff.mpr hf
    apply hne
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hip : p = i
    · subst hip; simp [hwf]
    · simp [hip]
def sepPairOKM (Z mp acc : Nat) : List Nat → Bool
  | [] => Nat.beq acc 0
  | w :: ws =>
    let acc1 := acc &&& (if Nat.beq (w &&& mp) 0 then w ^^^ Z else w)
    if Nat.beq acc1 0 then true else sepPairOKM Z mp acc1 ws
lemma sepPairOKM_eq (Z p : Nat) :
    ∀ (ws : List Nat) (acc : Nat), sepPairOKM Z (2 ^ p) acc ws = sepPairOK Z p acc ws
  | [], acc => rfl
  | w :: ws, acc => by
    unfold sepPairOKM sepPairOK
    dsimp only
    have htb := testBit_eq_and_pow2 w p
    have hite : (if Nat.beq (w &&& 2 ^ p) 0 = true then w ^^^ Z else w) = (if w.testBit p = true then w else w ^^^ Z) := by
      rw [htb]
      cases Nat.beq (w &&& 2 ^ p) 0 <;> simp
    rw [hite]
    change (if ((acc &&& if w.testBit p = true then w else w ^^^ Z) == 0) = true then true
      else sepPairOKM Z (2 ^ p) (acc &&& if w.testBit p = true then w else w ^^^ Z) ws) = _
    by_cases h0 : ((acc &&& if w.testBit p = true then w else w ^^^ Z) == 0) = true
    · simp only [h0, ↓reduceIte]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      exact sepPairOKM_eq Z p ws _
def covPairOKM (mp zeros acc : Nat) : List Nat → Bool
  | [] => Nat.beq (acc &&& zeros) 0
  | w :: ws =>
    let acc1 := if Nat.beq (w &&& mp) 0 then acc else acc &&& w
    if Nat.beq (acc1 &&& zeros) 0 then true else covPairOKM mp zeros acc1 ws
lemma covPairOKM_eq (p zeros : Nat) :
    ∀ (ws : List Nat) (acc : Nat), covPairOKM (2 ^ p) zeros acc ws = covPairOK p zeros acc ws
  | [], acc => rfl
  | w :: ws, acc => by
    unfold covPairOKM covPairOK
    dsimp only
    have htb := testBit_eq_and_pow2 w p
    have hite : (if Nat.beq (w &&& 2 ^ p) 0 = true then acc else acc &&& w) = (if w.testBit p = true then acc &&& w else acc) := by
      rw [htb]
      cases Nat.beq (w &&& 2 ^ p) 0 <;> simp
    rw [hite]
    change (if (((if w.testBit p = true then acc &&& w else acc) &&& zeros) == 0) = true then true
      else covPairOKM (2 ^ p) zeros (if w.testBit p = true then acc &&& w else acc) ws) = _
    by_cases h0 : (((if w.testBit p = true then acc &&& w else acc) &&& zeros) == 0) = true
    · simp only [h0, ↓reduceIte]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      exact covPairOKM_eq p zeros ws _
def validFailAt (u : Bool) (Z mask : Nat) (S mpts : List Nat) (idx : Nat) : Bool :=
  match mpts[idx]? with
  | none => false
  | some mp => if u then !(sepPairOKM Z mp mask S) else !(covPairOKM mp mask Z S)
lemma validFailAt_no_por {u flip : Bool} {Z tab mask idx : Nat} {pts mpts S : List Nat}
    {lkOut lkA lkB lkOp : Nat} {steps : List (Nat × Nat × Nat × Bool × Bool)}
    (hZ : Z ≤ full64) (hPM : ptsMaskOK u flip Z tab mask pts = true)
    (hmpts : mpts = pts.map (2 ^ ·))
    (hf : validFailAt u Z mask S mpts idx = true) :
    ¬ PORSteps u Z (normZ u Z tab) lkOut lkA lkB lkOp S steps := by
  unfold validFailAt at hf
  rw [hmpts, List.getElem?_map] at hf
  cases hp_opt : pts[idx]? with
  | none => rw [hp_opt] at hf; simp at hf
  | some p =>
    rw [hp_opt] at hf
    simp only [Option.map_some] at hf
    have hp : p ∈ pts := List.mem_of_getElem? hp_opt
    have hvalid : validOK u Z mask S pts = false := by
      unfold validOK
      cases u with
      | true =>
        simp only [↓reduceIte, Bool.not_eq_true'] at hf ⊢
        rw [sepPairOKM_eq] at hf
        suffices ∀ ps : List Nat, p ∈ ps → sepOK Z mask S ps = false from this pts hp
        intro ps; induction ps with
        | nil => intro h; simp at h
        | cons x xs ih =>
          intro hm; unfold sepOK
          rcases List.mem_cons.mp hm with rfl | hm'
          · simp [hf]
          · simp [ih hm']
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hf ⊢
        rw [covPairOKM_eq] at hf
        suffices ∀ ps : List Nat, p ∈ ps → covOK Z mask S ps = false from this pts hp
        intro ps; induction ps with
        | nil => intro h; simp at h
        | cons x xs ih =>
          intro hm; unfold covOK
          rcases List.mem_cons.mp hm with rfl | hm'
          · simp [hf]
          · simp [ih hm']
    exact validOK_false_no_por hZ hPM (fun _ h => h) hvalid
def chk1R (u : Bool) (rk a b c : Nat) (ka kb : Bool) (S : List Nat) :
    List Nat → List Nat → List Nat → List Nat → Nat → Bool
  | Zr :: _, Lr :: _, n0 :: _, z0 :: _, 0 =>
    let ta := trivW true Zr a
    let tb := trivW true Zr b
    let tc := trivW true Zr c
    let zcn := z0 - (if !ka && ta then 1 else 0) - (if !kb && tb then 1 else 0) + (if tc then 1 else 0)
    if Nat.blt rk ((Lr - (n0 + 1)) + zcn) then true
    else if Nat.blt rk ((Lr - n0) + zcn) then isTrivFast u Zr S a b c
    else false
  | _ :: Zs, _ :: Ls, _ :: ns, _ :: zs, r + 1 => chk1R u rk a b c ka kb S Zs Ls ns zs r
  | _, _, _, _, _ => false
lemma chk1R_spec (u : Bool) (rk a b c : Nat) (ka kb : Bool) (S : List Nat) :
    ∀ (Zs Ls ns zs : List Nat) (r : Nat),
      chk1R u rk a b c ka kb S Zs Ls ns zs r = true →
      r < Zs.length ∧
      let Zr := Zs.getD r 0
      let Lr := Ls.getD r 0
      let n0 := ns.getD r 0
      let z0 := zs.getD r 0
      let zcn := z0 - (if !ka && trivW true Zr a then 1 else 0) -
        (if !kb && trivW true Zr b then 1 else 0) + (if trivW true Zr c then 1 else 0)
      rk < (Lr - (n0 + 1)) + zcn ∨ (rk < (Lr - n0) + zcn ∧ isTrivFast u Zr S a b c = true)
  | [], _, _, _, _, h => by simp [chk1R] at h
  | _ :: _, [], _, _, _, h => by simp [chk1R] at h
  | _ :: _, _ :: _, [], _, _, h => by simp [chk1R] at h
  | _ :: _, _ :: _, _ :: _, [], _, h => by simp [chk1R] at h
  | Zr :: Zs, Lr :: Ls, n0 :: ns, z0 :: zs, 0, h => by
    unfold chk1R at h
    simp only [List.length_cons, Nat.zero_lt_succ, true_and, List.getD, List.getElem?_cons_zero, Option.getD_some]
    dsimp only at h
    by_cases h1 : Nat.blt rk ((Lr - (n0 + 1)) + (z0 - (if !ka && trivW true Zr a then 1 else 0) -
        (if !kb && trivW true Zr b then 1 else 0) + (if trivW true Zr c then 1 else 0))) = true
    · left; exact Nat.blt_eq.mp h1
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : Nat.blt rk ((Lr - n0) + (z0 - (if !ka && trivW true Zr a then 1 else 0) -
          (if !kb && trivW true Zr b then 1 else 0) + (if trivW true Zr c then 1 else 0))) = true
      · simp only [h2, ↓reduceIte] at h
        right; exact ⟨Nat.blt_eq.mp h2, h⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
  | _ :: Zs, _ :: Ls, _ :: ns, _ :: zs, r + 1, h => by
    unfold chk1R at h
    obtain ⟨hlt, hrest⟩ := chk1R_spec u rk a b c ka kb S Zs Ls ns zs r h
    refine ⟨Nat.succ_lt_succ hlt, ?_⟩
    simp only [List.getD, List.getElem?_cons_succ]
    exact hrest
lemma chk1R_no_por {u : Bool} {Z tab : Nat}
    {rfZ rfL : List Nat} (hRF : RFSubOK u Z tab rfZ rfL)
    {S nz zc : List Nat} {a b d rk r : Nat} {ka kb ka' kb' : Bool}
    (hs : S.Pairwise (· < ·)) (ha : a ∈ S) (hb : b ∈ S) (hab : a < b)
    (hc : stepVal u Z d a b ∉ S)
    (hka : ka = true → ka' = true) (hkb : kb = true → kb' = true)
    (rest : List (Nat × Nat × Nat × Bool × Bool))
    (hrest_len : rest.length ≤ rk)
    (hpor : PORSteps u Z (normZ u Z tab) (stepVal u Z d a b) a b d (applyStep S a b (stepVal u Z d a b) ka' kb') rest)
    (hr : RInv u Z rfZ rfL S nz zc ((a, b, d, ka', kb') :: rest))
    (h1r : chk1R u rk a b (stepVal u Z d a b) ka kb S rfZ rfL nz zc r = true) :
    False := by
  let c := stepVal u Z d a b
  obtain ⟨hr_lt, hcond⟩ := chk1R_spec u rk a b c ka kb S rfZ rfL nz zc r h1r
  obtain ⟨_, hsub⟩ := rfSubOK_getD hRF
  obtain ⟨hZr, hZb, hnt, _⟩ := hsub r hr_lt
  obtain ⟨hzc_eq, hnz_le⟩ := hr r hr_lt
  simp only [countNZSteps] at hnz_le
  have hzc_nxt := zCount_applyStep hs (Z := rfZ.getD r 0) hab ha hb hc ka' kb'
  have htriv_le := zCount_le_trivSteps (u := u) (Zr := rfZ.getD r 0) hZr hZb (by
    rw [← normZ_trivW u hZr, normZ_idem u hZr hZb, normZ_trivW u hZr]; exact hnt) hpor
  have hsplit := count_split_steps u Z (rfZ.getD r 0) (applyStep S a b c ka' kb') rest
  have hz_mono :
      zc.getD r 0 - (if !ka && trivW true (rfZ.getD r 0) a then 1 else 0) -
        (if !kb && trivW true (rfZ.getD r 0) b then 1 else 0) + (if trivW true (rfZ.getD r 0) c then 1 else 0) ≤
      zc.getD r 0 - (if !ka' && trivW true (rfZ.getD r 0) a then 1 else 0) -
        (if !kb' && trivW true (rfZ.getD r 0) b then 1 else 0) + (if trivW true (rfZ.getD r 0) c then 1 else 0) := by
    have h1 : (if !ka' && trivW true (rfZ.getD r 0) a then 1 else 0) ≤
        (if !ka && trivW true (rfZ.getD r 0) a then 1 else 0) := by
      cases ka <;> cases ka' <;> simp_all
    have h2 : (if !kb' && trivW true (rfZ.getD r 0) b then 1 else 0) ≤
        (if !kb && trivW true (rfZ.getD r 0) b then 1 else 0) := by
      cases kb <;> cases kb' <;> simp_all
    omega
  rcases hcond with hopt | ⟨htriv_lt, htf⟩
  · dsimp only [c] at *
    have hinc : (if isTrivStep u (rfZ.getD r 0) S a b (stepVal u Z d a b) = true then 0 else 1) ≤ 1 := by
      split_ifs <;> omega
    omega
  · rw [isTrivFast_eq ha hb] at htf
    dsimp only [c] at *
    rw [htf] at hnz_le
    simp only [↓reduceIte, Nat.add_zero] at hnz_le
    omega
def updNzFast (u : Bool) (S : List Nat) (a b c : Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | Zr :: Zs, nz =>
    (nz.headD 0 + if isTrivFast u Zr S a b c then 0 else 1) :: updNzFast u S a b c Zs nz.tail
lemma updNzFast_eq {u : Bool} {S : List Nat} {a b c : Nat} (ha : a ∈ S) (hb : b ∈ S) :
    ∀ (Zs nz : List Nat), updNzFast u S a b c Zs nz = updNz u S a b c Zs nz
  | [], _ => rfl
  | Zr :: Zs, nz => by
    unfold updNzFast updNz
    rw [isTrivFast_eq ha hb, updNzFast_eq ha hb Zs nz.tail]
def updZcFast (a b c : Nat) (ka kb : Bool) : List Nat → List Nat → List Nat
  | [], _ => []
  | Zr :: Zs, zc =>
    let ta := trivW true Zr a
    let tb := trivW true Zr b
    let tc := trivW true Zr c
    (zc.headD 0 - (if !ka && ta then 1 else 0) - (if !kb && tb then 1 else 0) + (if tc then 1 else 0)) ::
      updZcFast a b c ka kb Zs zc.tail
lemma updZcFast_getD (a b c : Nat) (ka kb : Bool) :
    ∀ (Zs zc : List Nat) (r : Nat), r < Zs.length →
      (updZcFast a b c ka kb Zs zc).getD r 0 =
        zc.getD r 0 - (if !ka && trivW true (Zs.getD r 0) a then 1 else 0) -
          (if !kb && trivW true (Zs.getD r 0) b then 1 else 0) +
          (if trivW true (Zs.getD r 0) c then 1 else 0)
  | [], _, _, hr => by simp at hr
  | Zr :: Zs, zc, 0, _ => by
    unfold updZcFast
    cases zc <;> simp [List.getD, List.headD]
  | Zr :: Zs, zc, r + 1, hr => by
    unfold updZcFast
    simp only [List.length_cons] at hr
    have ih := updZcFast_getD a b c ka kb Zs zc.tail r (by omega)
    have hzt : zc.tail.getD r 0 = zc.getD (r + 1) 0 := by cases zc <;> simp [List.getD]
    rw [hzt] at ih
    simp only [List.getD, List.getElem?_cons_succ]
    exact ih
lemma rInv_step_fast {u : Bool} {Z : Nat}
    {rfZ rfL S nz zc : List Nat} {a b d : Nat} {ka kb : Bool}
    (hs : S.Pairwise (· < ·)) (ha : a ∈ S) (hb : b ∈ S) (hab : a < b)
    (hc : stepVal u Z d a b ∉ S)
    (rest : List (Nat × Nat × Nat × Bool × Bool))
    (hr : RInv u Z rfZ rfL S nz zc ((a, b, d, ka, kb) :: rest)) :
    RInv u Z rfZ rfL (applyStep S a b (stepVal u Z d a b) ka kb)
      (updNzFast u S a b (stepVal u Z d a b) rfZ nz)
      (updZcFast a b (stepVal u Z d a b) ka kb rfZ zc) rest := by
  let c := stepVal u Z d a b
  rw [updNzFast_eq ha hb]
  intro r hr_lt
  obtain ⟨hzc_eq, hnz_le⟩ := hr r hr_lt
  have hnz := updNz_spec u S a b c rfZ nz r hr_lt
  have hzc_nxt := zCount_applyStep hs (Z := rfZ.getD r 0) hab ha hb hc ka kb
  have hzc_f := updZcFast_getD a b c ka kb rfZ zc r hr_lt
  simp only [countNZSteps] at hnz_le
  refine ⟨?_, ?_⟩
  · rw [hzc_f, hzc_eq, hzc_nxt]
  · rw [hnz]; dsimp only [c] at *; omega
def chkKpT (u : Bool) (Z mask : Nat) (mpts rfZ rfL : List Nat) (rk slack : Nat)
    (S : List Nat) (a b c : Nat) (nz zc : List Nat) (op : Nat)
    (rec : List Nat → List Nat → List Nat → Nat → Nat → Nat → Nat → List Nat → Option (List Nat))
    (ka kb : Bool) (cost : Nat) (tr : List Nat) : Option (List Nat) :=
  if Nat.blt slack cost then some tr
  else match tr with
    | [] => none
    | tag :: tr1 =>
      if Nat.beq tag 0 then
        let nxt := applyStep S a b c ka kb
        let nzN := updNzFast u S a b c rfZ nz
        let zcN := updZcFast a b c ka kb rfZ zc
        rec nxt nzN zcN c a b op tr1
      else if Nat.blt tag 32 then
        if chk1R u rk a b c ka kb S rfZ rfL nz zc (tag - 1) then some tr1 else none
      else
        if !(ka && kb) && validFailAt u Z mask (applyStep S a b c ka kb) mpts (tag - 32) then some tr1 else none
def chkOpsT (u : Bool) (Z target mask : Nat) (mpts rfZ rfL : List Nat) (rk slack : Nat)
    (S nz zc : List Nat) (lkOut lkA lkB lkOp a b : Nat)
    (rec : List Nat → List Nat → List Nat → Nat → Nat → Nat → Nat → List Nat → Option (List Nat))
    (op : Nat) : Nat → List Nat → Option (List Nat)
  | 0, tr => some tr
  | k + 1, tr =>
    let disj := !(Nat.beq lkOut 0) && !(Nat.beq a lkOut) && !(Nat.beq b lkOut)
    let skipPor := disj && !(Nat.blt lkA a || (Nat.beq lkA a && (Nat.blt lkB b || (Nat.beq lkB b && Nat.blt lkOp op))))
    let res :=
      if skipPor then some tr
      else
        let c := stepVal u Z op a b
        if Nat.beq c target then none
        else if trivW u Z c || anyEq c S then some tr
        else match tr with
          | [] => none
          | tag :: tr1 =>
            if !(Nat.beq tag 0) then
              if chk1R u rk a b c false false S rfZ rfL nz zc (tag - 1) then some tr1 else none
            else
              match chkKpT u Z mask mpts rfZ rfL rk slack S a b c nz zc op rec false false 0 tr1 with
              | none => none
              | some tr2 =>
                match chkKpT u Z mask mpts rfZ rfL rk slack S a b c nz zc op rec true false 1 tr2 with
                | none => none
                | some tr3 =>
                  match chkKpT u Z mask mpts rfZ rfL rk slack S a b c nz zc op rec false true 1 tr3 with
                  | none => none
                  | some tr4 => chkKpT u Z mask mpts rfZ rfL rk slack S a b c nz zc op rec true true 2 tr4
    match res with
    | none => none
    | some tr' => chkOpsT u Z target mask mpts rfZ rfL rk slack S nz zc lkOut lkA lkB lkOp a b rec (op + 1) k tr'
def chkPairsWithT (u : Bool) (Z target mask : Nat) (mpts rfZ rfL : List Nat) (rk slack : Nat)
    (S nz zc : List Nat) (lkOut lkA lkB lkOp a : Nat)
    (rec : List Nat → List Nat → List Nat → Nat → Nat → Nat → Nat → List Nat → Option (List Nat)) :
    List Nat → List Nat → Option (List Nat)
  | [], tr => some tr
  | b :: rest, tr =>
    match chkOpsT u Z target mask mpts rfZ rfL rk slack S nz zc lkOut lkA lkB lkOp a b rec 0 (opsCount u) tr with
    | none => none
    | some tr1 => chkPairsWithT u Z target mask mpts rfZ rfL rk slack S nz zc lkOut lkA lkB lkOp a rec rest tr1
def chkAllPairsT (u : Bool) (Z target mask : Nat) (mpts rfZ rfL : List Nat) (rk slack : Nat)
    (S nz zc : List Nat) (lkOut lkA lkB lkOp : Nat)
    (rec : List Nat → List Nat → List Nat → Nat → Nat → Nat → Nat → List Nat → Option (List Nat)) :
    List Nat → List Nat → Option (List Nat)
  | [], tr => some tr
  | a :: bs, tr =>
    match chkPairsWithT u Z target mask mpts rfZ rfL rk slack S nz zc lkOut lkA lkB lkOp a rec bs tr with
    | none => none
    | some tr1 => chkAllPairsT u Z target mask mpts rfZ rfL rk slack S nz zc lkOut lkA lkB lkOp rec bs tr1
def chkTreeT (u : Bool) (Z target mask : Nat) (mpts rfZ rfL : List Nat) (rem_k : Nat) :
    List Nat → List Nat → List Nat → Nat → Nat → Nat → Nat → List Nat → Option (List Nat) :=
  Nat.rec
    (fun S _ _ _ _ _ _ tr =>
      let m := S.length
      if Nat.beq m 0 then some tr
      else if Nat.beq m 1 then (if !(Nat.beq (S.headD 0) target) then some tr else none)
      else some tr)
    (fun rk rec S nz zc lkOut lkA lkB lkOp tr =>
      let m := S.length
      if Nat.beq m 0 then some tr
      else if Nat.beq m 1 then (if !(Nat.beq (S.headD 0) target) then some tr else none)
      else if Nat.blt (rk + 1) (m - 1) then some tr
      else if Nat.beq rk 0 && Nat.beq m 2 then
        (if chk2Base u Z target (S.getD 0 0) (S.getD 1 0) (opsCount u) then some tr else none)
      else if Nat.beq rk 1 && Nat.beq m 3 then
        (if chk3Base u Z target (S.getD 0 0) (S.getD 1 0) (S.getD 2 0) then some tr else none)
      else
        chkAllPairsT u Z target mask mpts rfZ rfL rk (rk + 1 - (m - 1)) S nz zc lkOut lkA lkB lkOp rec S tr)
    rem_k
lemma chkTreeT_sound {u flip : Bool} {Z tab mask : Nat} {pts mpts rfZ rfL : List Nat}
    (hZ : Z ≤ full64) (hPM : ptsMaskOK u flip Z tab mask pts = true)
    (hmpts : mpts = pts.map (2 ^ ·))
    (hRF : RFSubOK u Z tab rfZ rfL) :
    ∀ rem_k S nz zc lkOut lkA lkB lkOp tr,
      (chkTreeT u Z (normZ u Z tab) mask mpts rfZ rfL rem_k S nz zc lkOut lkA lkB lkOp tr).isSome = true →
      NoPathFrom u Z tab rfZ rfL S nz zc lkOut lkA lkB lkOp rem_k := by
  intro rem_k
  induction rem_k with
  | zero =>
    intro S nz zc lkOut lkA lkB lkOp tr hchk steps hlen hpor _
    have hnil : steps = [] := List.length_eq_zero_iff.mp (by omega)
    subst hnil
    simp only [PORSteps] at hpor
    subst hpor
    simp [chkTreeT, Nat.beq_eq] at hchk
  | succ rk ih =>
    intro S nz zc lkOut lkA lkB lkOp tr hchk steps hlen hpor hr
    have hbd := porSteps_len_bound hpor
    cases steps with
    | nil =>
      simp only [PORSteps] at hpor
      subst hpor
      simp [chkTreeT, Nat.beq_eq] at hchk
    | cons st rest =>
      rcases st with ⟨a, b, d, ka, kb⟩
      rcases hpor with ⟨hs, ha, hb, hab, hd, hntc, hcn, hpor_cond, hrest⟩
      have hm2 : 2 ≤ S.length := by
        cases S with
        | nil => simp at ha
        | cons x xs => cases xs with | nil => simp at ha hb; omega | cons _ _ => simp
      dsimp only [chkTreeT] at hchk
      have hm0 : Nat.beq S.length 0 = false := nbeq_false.mpr (by omega)
      have hm1 : Nat.beq S.length 1 = false := nbeq_false.mpr (by omega)
      have hmle : Nat.blt (rk + 1) (S.length - 1) = false := nblt_false.mpr (by omega)
      simp only [hm0, hm1, hmle, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hrk2 : (Nat.beq rk 0 && Nat.beq S.length 2) = true
      · simp only [hrk2, ↓reduceIte] at hchk
        simp only [Bool.and_eq_true, Nat.beq_eq] at hrk2
        obtain ⟨rfl, hlen2⟩ := hrk2
        cases S with
        | nil => simp at hlen2
        | cons x xs => cases xs with
          | nil => simp at hlen2
          | cons y ys => cases ys with
            | cons _ _ => simp at hlen2
            | nil =>
              have hch2 : chk2Base u Z (normZ u Z tab) x y (opsCount u) = true := by
                cases hcb : chk2Base u Z (normZ u Z tab) x y (opsCount u)
                · simp [hcb] at hchk
                · rfl
              have hxy : x < y := List.rel_of_pairwise_cons hs (by simp)
              have hax : a = x ∧ b = y := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
                rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
              rcases hax with ⟨rfl, rfl⟩
              simp at hlen
              subst hlen
              simp only [PORSteps] at hrest
              have hmem_t : normZ u Z tab ∈ applyStep [a, b] a b (stepVal u Z d a b) ka kb := by
                rw [hrest]; exact List.mem_cons_self
              rw [mem_applyStep] at hmem_t
              rcases hmem_t with hT | ⟨hm_ab, h1, h2⟩
              · exact chk2Base_sound hch2 hd hT.symm
              · exfalso
                have hln : (applyStep [a, b] a b (stepVal u Z d a b) ka kb).length = 1 := by rw [hrest]; simp
                have hcf : stepVal u Z d a b ∉ [a, b].filter (fun w => (w != a || ka) && (w != b || kb)) :=
                  fun h => hcn (List.mem_filter.mp h).1
                change (insSort (stepVal u Z d a b) ([a, b].filter (fun w => (w != a || ka) && (w != b || kb)))).length = 1 at hln
                rw [length_insSort_fresh hcf] at hln
                have hfl0 : [a, b].filter (fun w => (w != a || ka) && (w != b || kb)) = [] :=
                  List.length_eq_zero_iff.mp (by omega)
                have hin_f : normZ u Z tab ∈ [a, b].filter (fun w => (w != a || ka) && (w != b || kb)) := by
                  rw [List.mem_filter]; refine ⟨hm_ab, ?_⟩
                  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
                  exact ⟨h1, h2⟩
                rw [hfl0] at hin_f; simp at hin_f
      · simp only [hrk2, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases hrk3 : (Nat.beq rk 1 && Nat.beq S.length 3) = true
        · simp only [hrk3, ↓reduceIte] at hchk
          simp only [Bool.and_eq_true, Nat.beq_eq] at hrk3
          obtain ⟨rfl, hlen3⟩ := hrk3
          cases S with
          | nil => simp at hlen3
          | cons x xs => cases xs with
            | nil => simp at hlen3
            | cons y ys => cases ys with
              | nil => simp at hlen3
              | cons z zs => cases zs with
                | cons _ _ => simp at hlen3
                | nil =>
                  have hch3 : chk3Base u Z (normZ u Z tab) x y z = true := by
                    cases hcb : chk3Base u Z (normZ u Z tab) x y z
                    · simp [hcb] at hchk
                    · rfl
                  have hlen1 : rest.length ≤ 1 := by simp at hlen; omega
                  have hn_len : (applyStep [x, y, z] a b (stepVal u Z d a b) ka kb).length ≤ 2 := by
                    have := porSteps_len_bound hrest; omega
                  obtain ⟨w, hw_case, hmem2⟩ := applyStep_three_to_two hs ha hb hab hcn ka kb hn_len
                  have hlen_nxt : (applyStep [x, y, z] a b (stepVal u Z d a b) ka kb).length = 2 := by
                    cases rest with
                    | nil =>
                      simp [PORSteps] at hrest
                      have hmw : w ∈ [normZ u Z tab] := hrest ▸ (hmem2 w).mpr (Or.inr rfl)
                      have hmc : stepVal u Z d a b ∈ [normZ u Z tab] := hrest ▸ (hmem2 _).mpr (Or.inl rfl)
                      simp at hmw hmc
                      rcases hw_case with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
                        exact absurd (hmc.trans hmw.symm) (by intro h; rw [h] at hcn; exact hcn (by simp))
                    | cons g2 r2 =>
                      simp at hlen1; subst hlen1
                      rcases hrest with ⟨_, ha2, hb2, hab2, _⟩
                      cases hs' : applyStep [x, y, z] a b (stepVal u Z d a b) ka kb with
                      | nil => simp [hs'] at ha2
                      | cons _ xs => cases xs with
                        | nil => simp [hs'] at ha2 hb2; omega
                        | cons _ _ => rw [hs'] at hn_len; simp at hn_len ⊢; omega
                  have hr_cons : ∃ a2 b2 d2 ka2 kb2, rest = [(a2, b2, d2, ka2, kb2)] := by
                    cases rest with
                    | nil => simp [PORSteps] at hrest; rw [hrest] at hlen_nxt; simp at hlen_nxt
                    | cons g2 r2 =>
                      cases r2 with
                      | nil => rcases g2 with ⟨a2, b2, d2, ka2, kb2⟩; exact ⟨a2, b2, d2, ka2, kb2, rfl⟩
                      | cons _ _ => simp at hlen1
                  rcases hr_cons with ⟨a2, b2, d2, ka2, kb2, rfl⟩
                  rcases hrest with ⟨_, ha2, hb2, hab2, hd2, _, hc2, _, hrest2⟩
                  simp only [PORSteps] at hrest2
                  have hpair2 : (a2 = stepVal u Z d a b ∧ b2 = w) ∨ (a2 = w ∧ b2 = stepVal u Z d a b) := by
                    rw [hmem2 a2] at ha2; rw [hmem2 b2] at hb2
                    rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl <;> omega
                  have hT2 : stepVal u Z d2 a2 b2 = normZ u Z tab := by
                    have hmem_t : normZ u Z tab ∈ applyStep (applyStep [x, y, z] a b (stepVal u Z d a b) ka kb)
                        a2 b2 (stepVal u Z d2 a2 b2) ka2 kb2 := by rw [hrest2]; exact List.mem_cons_self
                    rw [mem_applyStep] at hmem_t
                    rcases hmem_t with hT | ⟨hm, h1, h2⟩
                    · exact hT.symm
                    · exfalso
                      have hln2 : (applyStep (applyStep [x, y, z] a b (stepVal u Z d a b) ka kb) a2 b2
                          (stepVal u Z d2 a2 b2) ka2 kb2).length = 1 := by rw [hrest2]; simp
                      have hcf2 : stepVal u Z d2 a2 b2 ∉ (applyStep [x, y, z] a b (stepVal u Z d a b) ka kb).filter
                          (fun u0 => (u0 != a2 || ka2) && (u0 != b2 || kb2)) :=
                        fun h => hc2 (List.mem_filter.mp h).1
                      change (insSort (stepVal u Z d2 a2 b2) ((applyStep [x, y, z] a b (stepVal u Z d a b) ka kb).filter
                        (fun u0 => (u0 != a2 || ka2) && (u0 != b2 || kb2)))).length = 1 at hln2
                      rw [length_insSort_fresh hcf2] at hln2
                      have hfl0 : (applyStep [x, y, z] a b (stepVal u Z d a b) ka kb).filter
                          (fun u0 => (u0 != a2 || ka2) && (u0 != b2 || kb2)) = [] :=
                        List.length_eq_zero_iff.mp (by omega)
                      have hin_f : normZ u Z tab ∈ (applyStep [x, y, z] a b (stepVal u Z d a b) ka kb).filter
                          (fun u0 => (u0 != a2 || ka2) && (u0 != b2 || kb2)) := by
                        rw [List.mem_filter]; refine ⟨hm, ?_⟩
                        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
                        exact ⟨h1, h2⟩
                      rw [hfl0] at hin_f; simp at hin_f
                  unfold chk3Base at hch3
                  simp only [Bool.and_eq_true] at hch3
                  rcases hw_case with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
                  · have hs3 := chk3Pair_sound hZ hch3.1.1 hd hd2
                    rcases hpair2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact absurd hT2 hs3.2.1
                    · exact absurd hT2 hs3.2.2
                  · have hs3 := chk3Pair_sound hZ hch3.1.2 hd hd2
                    rcases hpair2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact absurd hT2 hs3.2.1
                    · exact absurd hT2 hs3.2.2
                  · have hs3 := chk3Pair_sound hZ hch3.2 hd hd2
                    rcases hpair2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact absurd hT2 hs3.2.1
                    · exact absurd hT2 hs3.2.2
        · simp only [hrk3, Bool.false_eq_true, ↓reduceIte] at hchk
          have hkp_sound : ∀ (kpa kpb : Bool) (cost : Nat) (tr0 : List Nat),
              kpa = ka → kpb = kb → cost = (if ka then 1 else 0) + (if kb then 1 else 0) →
              (chkKpT u Z mask mpts rfZ rfL rk (rk + 1 - (S.length - 1)) S a b (stepVal u Z d a b) nz zc d
                (chkTreeT u Z (normZ u Z tab) mask mpts rfZ rfL rk) kpa kpb cost tr0).isSome = true →
              False := by
            intro kpa kpb cost tr0 hka_eq hkb_eq hcost_eq hkp
            subst kpa kpb cost
            unfold chkKpT at hkp
            have hbr := porSteps_len_bound hrest
            have hc_ins : stepVal u Z d a b ∉ S.filter (fun w => (w != a || ka) && (w != b || kb)) :=
              fun h => hcn (List.mem_filter.mp h).1
            have hln_nxt : (applyStep S a b (stepVal u Z d a b) ka kb).length =
                (S.filter (fun w => (w != a || ka) && (w != b || kb))).length + 1 :=
              length_insSort_fresh hc_ins
            have hlf := (length_filter_erase2 (nodup_of_pairwise hs) (Nat.ne_of_lt hab) ha hb ka kb).1
            have hsl : Nat.blt (rk + 1 - (S.length - 1)) ((if ka then 1 else 0) + (if kb then 1 else 0)) = false := by
              rw [Bool.eq_false_iff]; intro hlt
              have hlt' := Nat.blt_eq.mp hlt
              have hrle : rest.length ≤ rk := by simp only [List.length_cons] at hlen; omega
              rw [hln_nxt, hlf] at hbr
              cases ka <;> cases kb <;> simp at hbr hlt' ⊢ <;> omega
            simp only [hsl, Bool.false_eq_true, ↓reduceIte] at hkp
            cases tr0 with
            | nil => simp at hkp
            | cons tag tr1 =>
              dsimp only at hkp
              by_cases ht0 : Nat.beq tag 0 = true
              · simp only [ht0, ↓reduceIte] at hkp
                exact ih (applyStep S a b (stepVal u Z d a b) ka kb)
                  (updNzFast u S a b (stepVal u Z d a b) rfZ nz)
                  (updZcFast a b (stepVal u Z d a b) ka kb rfZ zc)
                  (stepVal u Z d a b) a b d tr1 hkp rest (by simp at hlen; omega) hrest
                  (rInv_step_fast hs ha hb hab hcn rest hr)
              · simp only [ht0, Bool.false_eq_true, ↓reduceIte] at hkp
                by_cases ht32 : Nat.blt tag 32 = true
                · simp only [ht32, ↓reduceIte] at hkp
                  cases h1r : chk1R u rk a b (stepVal u Z d a b) ka kb S rfZ rfL nz zc (tag - 1)
                  · simp [h1r] at hkp
                  · exact chk1R_no_por hRF hs ha hb hab hcn (fun h => h) (fun h => h) rest
                      (by simp at hlen; omega) hrest hr h1r
                · simp only [ht32, Bool.false_eq_true, ↓reduceIte] at hkp
                  by_cases hv : (!(ka && kb) && validFailAt u Z mask (applyStep S a b (stepVal u Z d a b) ka kb) mpts (tag - 32)) = true
                  · rw [Bool.and_eq_true] at hv
                    exact validFailAt_no_por hZ hPM hmpts hv.2 hrest
                  · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hkp
                    simp at hkp
          have hstep_ops : ∀ a0 b0 tr0, a0 = a → b0 = b →
              (chkOpsT u Z (normZ u Z tab) mask mpts rfZ rfL rk (rk + 1 - (S.length - 1)) S nz zc lkOut lkA lkB lkOp a0 b0
                (chkTreeT u Z (normZ u Z tab) mask mpts rfZ rfL rk) 0 (opsCount u) tr0).isSome = true → False := by
            intro a0 b0 tr0 ha0 hb0 hops; rw [ha0, hb0] at hops
            suffices ∀ op cur trc, d ≥ op → d < op + cur →
                (chkOpsT u Z (normZ u Z tab) mask mpts rfZ rfL rk (rk + 1 - (S.length - 1)) S nz zc lkOut lkA lkB lkOp a b
                  (chkTreeT u Z (normZ u Z tab) mask mpts rfZ rfL rk) op cur trc).isSome = true → False from
              this 0 (opsCount u) tr0 (Nat.zero_le _) (by omega) hops
            intro op cur
            induction cur generalizing op with
            | zero => intro _ _ _ _; omega
            | succ k ih_op =>
              intro trc hge hlt hops_c
              unfold chkOpsT at hops_c
              dsimp only at hops_c
              split at hops_c
              · exact Bool.noConfusion hops_c
              · rename_i tr' hres
                rcases Nat.eq_or_lt_of_le hge with hop | hgt
                · subst hop
                  have hsk : ((!(Nat.beq lkOut 0) && !(Nat.beq a lkOut) && !(Nat.beq b lkOut)) &&
                      !(Nat.blt lkA a || (Nat.beq lkA a && (Nat.blt lkB b || (Nat.beq lkB b && Nat.blt lkOp op))))) = false := by
                    rw [Bool.eq_false_iff]
                    intro hbad0
                    simp only [Bool.and_eq_true, Bool.not_eq_true', nbeq_false,
                      Bool.or_eq_false_iff, Bool.and_eq_false_iff, nblt_false, not_lt] at hbad0
                    rcases hbad0 with ⟨⟨⟨hlo, hna⟩, hnb⟩, hlt_a, hrest_a⟩
                    rcases hpor_cond with h | h | h | hlt' | ⟨rfl, hrc⟩
                    · exact hlo h
                    · exact hna h
                    · exact hnb h
                    · omega
                    · rcases hrest_a with hne1 | ⟨hlt_b, hrest_b⟩
                      · exact hne1 rfl
                      · rcases hrc with h1 | ⟨rfl, h2⟩
                        · omega
                        · rcases hrest_b with hne2 | hlt_op
                          · exact hne2 rfl
                          · omega
                  simp only [hsk, Bool.false_eq_true, ↓reduceIte] at hres
                  have hc_nt : trivW u Z (stepVal u Z op a b) = false := by
                    cases ht : trivW u Z (stepVal u Z op a b)
                    · rfl
                    · simp [ht] at hntc
                  have hc_ne : anyEq (stepVal u Z op a b) S = false := by
                    cases hae : anyEq (stepVal u Z op a b) S
                    · rfl
                    · exfalso
                      suffices ∀ xs, anyEq (stepVal u Z op a b) xs = true → stepVal u Z op a b ∈ xs from
                        hcn (this S hae)
                      intro xs; induction xs with
                      | nil => intro h; simp [anyEq] at h
                      | cons x xs ihx =>
                        intro h; unfold anyEq at h; rw [Bool.or_eq_true, Nat.beq_eq] at h
                        rcases h with rfl | h'
                        · exact List.mem_cons_self
                        · exact List.mem_cons_of_mem _ (ihx h')
                  by_cases hcT : Nat.beq (stepVal u Z op a b) (normZ u Z tab) = true
                  · simp only [hcT, ↓reduceIte] at hres; simp at hres
                  · simp only [hcT, Bool.false_eq_true, ↓reduceIte, hc_nt, hc_ne, Bool.or_self] at hres
                    cases trc with
                    | nil => simp at hres
                    | cons tag tr1 =>
                      dsimp only at hres
                      by_cases ht0 : Nat.beq tag 0 = true
                      · simp only [ht0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
                        cases hk00 : chkKpT u Z mask mpts rfZ rfL rk (rk + 1 - (S.length - 1)) S a b (stepVal u Z op a b) nz zc op
                            (chkTreeT u Z (normZ u Z tab) mask mpts rfZ rfL rk) false false 0 tr1 with
                        | none => rw [hk00] at hres; simp at hres
                        | some tr2 =>
                          rw [hk00] at hres; dsimp only at hres
                          cases hk10 : chkKpT u Z mask mpts rfZ rfL rk (rk + 1 - (S.length - 1)) S a b (stepVal u Z op a b) nz zc op
                              (chkTreeT u Z (normZ u Z tab) mask mpts rfZ rfL rk) true false 1 tr2 with
                          | none => rw [hk10] at hres; simp at hres
                          | some tr3 =>
                            rw [hk10] at hres; dsimp only at hres
                            cases hk01 : chkKpT u Z mask mpts rfZ rfL rk (rk + 1 - (S.length - 1)) S a b (stepVal u Z op a b) nz zc op
                                (chkTreeT u Z (normZ u Z tab) mask mpts rfZ rfL rk) false true 1 tr3 with
                            | none => rw [hk01] at hres; simp at hres
                            | some tr4 =>
                              rw [hk01] at hres; dsimp only at hres
                              cases ka <;> cases kb
                              · exact hkp_sound false false 0 tr1 rfl rfl rfl (by simp [hk00])
                              · exact hkp_sound false true 1 tr3 rfl rfl rfl (by simp [hk01])
                              · exact hkp_sound true false 1 tr2 rfl rfl rfl (by simp [hk10])
                              · exact hkp_sound true true 2 tr4 rfl rfl rfl (by simp [hres])
                      · have htf : Nat.beq tag 0 = false := Bool.eq_false_iff.mpr ht0
                        simp only [htf, Bool.not_false, ↓reduceIte] at hres
                        cases h1r : chk1R u rk a b (stepVal u Z op a b) false false S rfZ rfL nz zc (tag - 1)
                        · rw [h1r] at hres; simp at hres
                        · exact chk1R_no_por hRF hs ha hb hab hcn (fun h => by cases h) (fun h => by cases h) rest
                            (by simp at hlen; omega) hrest hr h1r
                · exact ih_op (op + 1) tr' (by omega) (by omega) hops_c
          have hwalk_all : ∀ xs : List Nat, xs.Pairwise (· < ·) → a ∈ xs → b ∈ xs → ∀ tr0,
              (chkAllPairsT u Z (normZ u Z tab) mask mpts rfZ rfL rk (rk + 1 - (S.length - 1)) S nz zc lkOut lkA lkB lkOp
                (chkTreeT u Z (normZ u Z tab) mask mpts rfZ rfL rk) xs tr0).isSome = true → False := by
            intro xs
            induction xs with
            | nil => intro _ hax _ _ _; simp at hax
            | cons x0 bs ih_xs =>
              intro hpw hax hbx tr0 hall
              unfold chkAllPairsT at hall
              have hx0_lt : ∀ y ∈ bs, x0 < y := fun y hy => List.rel_of_pairwise_cons hpw hy
              have hpw_bs := (List.pairwise_cons.mp hpw).2
              cases hpw1 : chkPairsWithT u Z (normZ u Z tab) mask mpts rfZ rfL rk (rk + 1 - (S.length - 1)) S nz zc lkOut lkA lkB lkOp x0
                  (chkTreeT u Z (normZ u Z tab) mask mpts rfZ rfL rk) bs tr0 with
              | none => rw [hpw1] at hall; simp at hall
              | some tr1 =>
                rw [hpw1] at hall
                simp only [List.mem_cons] at hax hbx
                rcases hax with rfl | ha_bs
                · rcases hbx with rfl | hb_bs
                  · omega
                  · suffices ∀ ys : List Nat, b ∈ ys → ∀ try0,
                        (chkPairsWithT u Z (normZ u Z tab) mask mpts rfZ rfL rk (rk + 1 - (S.length - 1)) S nz zc lkOut lkA lkB lkOp a
                          (chkTreeT u Z (normZ u Z tab) mask mpts rfZ rfL rk) ys try0).isSome = true → False from
                      this bs hb_bs tr0 (by simp [hpw1])
                    intro ys; induction ys with
                    | nil => intro hby _ _; simp at hby
                    | cons y0 ys' ih_ys =>
                      intro hby try0 hp_w
                      unfold chkPairsWithT at hp_w
                      cases hop1 : chkOpsT u Z (normZ u Z tab) mask mpts rfZ rfL rk (rk + 1 - (S.length - 1)) S nz zc lkOut lkA lkB lkOp a y0
                          (chkTreeT u Z (normZ u Z tab) mask mpts rfZ rfL rk) 0 (opsCount u) try0 with
                      | none => rw [hop1] at hp_w; simp at hp_w
                      | some try1 =>
                        rw [hop1] at hp_w
                        rcases List.mem_cons.mp hby with rfl | hy_ys
                        · exact hstep_ops a b try0 rfl rfl (by simp [hop1])
                        · exact ih_ys hy_ys try1 hp_w
                · rcases hbx with rfl | hb_bs
                  · exact absurd (hx0_lt a ha_bs) (by omega)
                  · exact ih_xs hpw_bs ha_bs hb_bs tr1 hall
          exact hwalk_all S hs ha hb tr hchk
def chkSubsT (u : Bool) (Z target mask : Nat) (pts mpts rfZ rfL : List Nat) (k : Nat) :
    List Nat → List Nat → List Nat → Option (List Nat)
  | rem, cur, tr =>
    if !validOK u Z mask (cur ++ rem) pts then some tr
    else match rem with
      | [] =>
        if cur.isEmpty || Nat.blt k (cur.length - 1) || rootFail rfZ rfL cur k then some tr
        else chkTreeT u Z target mask mpts rfZ rfL k cur
          (List.replicate rfZ.length 0) (rfZ.map (zCount cur)) 0 0 0 0 tr
      | v :: vs =>
        match chkSubsT u Z target mask pts mpts rfZ rfL k vs cur tr with
        | none => none
        | some tr1 => chkSubsT u Z target mask pts mpts rfZ rfL k vs (cur ++ [v]) tr1
lemma chkSubsT_sound {u flip : Bool} {Z tab mask : Nat} {pts mpts rfZ rfL : List Nat}
    (hZ : Z ≤ full64) (hPM : ptsMaskOK u flip Z tab mask pts = true)
    (hmpts : mpts = pts.map (2 ^ ·))
    (hRF : RFSubOK u Z tab rfZ rfL) (k : Nat) :
    ∀ (rem cur tr : List Nat),
      (cur ++ rem).Pairwise (· < ·) →
      (chkSubsT u Z (normZ u Z tab) mask pts mpts rfZ rfL k rem cur tr).isSome = true →
      ∀ (S₀ : List Nat) (steps : List (Nat × Nat × Nat × Bool × Bool)),
        S₀.Pairwise (· < ·) → (∀ w ∈ S₀, w ∈ varsSorted u Z) →
        (∀ w ∈ cur, w ∈ S₀) → (∀ w ∈ S₀, w ∈ cur ++ rem) →
        steps.length ≤ k →
        PORSteps u Z (normZ u Z tab) 0 0 0 0 S₀ steps → False := by
  intro rem
  induction rem with
  | nil =>
    intro cur tr hcpw hchk S₀ steps hS0pw hS0v hcurS hS0c hlen hpor
    have hEq : S₀ = cur := pairwise_eq_of_mem_iff hS0pw (by simpa using hcpw) (fun w => ⟨by simpa using hS0c w, hcurS w⟩)
    subst hEq
    unfold chkSubsT at hchk
    simp only [List.append_nil] at hchk
    by_cases hv : (!validOK u Z mask S₀ pts) = true
    · simp only [Bool.not_eq_true'] at hv
      exact validOK_false_no_por hZ hPM (fun _ h => h) hv hpor
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hskip : (S₀.isEmpty || Nat.blt k (S₀.length - 1) || rootFail rfZ rfL S₀ k) = true
      · simp only [Bool.or_eq_true, List.isEmpty_iff, Nat.blt_eq] at hskip
        rcases hskip with (h_em | h_gt) | h_rf
        · subst h_em
          cases steps with
          | nil => simp [PORSteps] at hpor
          | cons st _ => rcases st with ⟨a, _, _, _, _⟩; exact absurd hpor.2.1 (by simp)
        · have := porSteps_len_bound hpor; omega
        · exact rootFail_impossible hZ hRF hS0pw hS0v hlen hpor h_rf
      · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hchk
        exact chkTreeT_sound hZ hPM hmpts hRF k S₀ (List.replicate rfZ.length 0) (rfZ.map (zCount S₀)) 0 0 0 0 tr hchk
          steps hlen hpor (rInv_init hZ hRF hS0pw hS0v hpor)
  | cons v vs ih =>
    intro cur tr hcpw hchk S₀ steps hS0pw hS0v hcurS hS0c hlen hpor
    unfold chkSubsT at hchk
    by_cases hv : (!validOK u Z mask (cur ++ v :: vs) pts) = true
    · simp only [Bool.not_eq_true'] at hv
      exact validOK_false_no_por hZ hPM hS0c hv hpor
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hc1 : chkSubsT u Z (normZ u Z tab) mask pts mpts rfZ rfL k vs cur tr with
      | none => rw [hc1] at hchk; simp at hchk
      | some tr1 =>
        rw [hc1] at hchk
        have hpw_skip : (cur ++ vs).Pairwise (· < ·) := by
          refine List.pairwise_append.mpr ⟨(List.pairwise_append.mp hcpw).1,
            (List.pairwise_cons.mp (List.pairwise_append.mp hcpw).2.1).2, fun a ha b hb => ?_⟩
          exact (List.pairwise_append.mp hcpw).2.2 a ha b (List.mem_cons_of_mem _ hb)
        have hpw_keep : ((cur ++ [v]) ++ vs).Pairwise (· < ·) := by
          have heq : (cur ++ [v]) ++ vs = cur ++ v :: vs := by simp [List.append_assoc]
          rw [heq]; exact hcpw
        by_cases hvS : v ∈ S₀
        · exact ih (cur ++ [v]) tr1 hpw_keep hchk S₀ steps hS0pw hS0v
            (fun w hw => by simp at hw; rcases hw with hw | rfl; exact hcurS w hw; exact hvS)
            (fun w hw => by have hw1 := hS0c w hw; simp at hw1 ⊢; tauto) hlen hpor
        · exact ih cur tr hpw_skip (by simp [hc1]) S₀ steps hS0pw hS0v hcurS
            (fun w hw => by
              have hw1 := hS0c w hw; simp at hw1 ⊢
              rcases hw1 with hw_c | rfl | hw_vs
              · left; exact hw_c
              · exact absurd hw hvS
              · right; exact hw_vs) hlen hpor
end SynthesisBounds
namespace TableRestriction
open SynthesisBounds
abbrev GateList := List (Nat × Nat × Nat)
def prefixPool (Z : Nat) (pool : List Nat) : GateList → List Nat
  | [] => pool
  | (a,b,d)::ds => prefixPool Z (stepVal true Z d a b :: pool) ds
def prefixOK (Z : Nat) (pool : List Nat) : GateList → Bool
  | [] => true
  | (a,b,d)::ds => pool.contains a && pool.contains b && decide (d < 4) &&
      prefixOK Z (stepVal true Z d a b :: pool) ds
lemma usePrefix (Z : Nat) (head : GateList) (pool : List Nat) (tail : GateList) (target : Nat)
    (h : prefixOK Z pool head = true)
    (hv : ValidProg true Z (prefixPool Z pool head) tail target) :
    ValidProg true Z pool (head ++ tail) target := by
  induction head generalizing pool with
  | nil => exact hv
  | cons g gs ih =>
    rcases g with ⟨a,b,d⟩
    simp only [prefixOK, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
    exact ⟨h.1.1.1,h.1.1.2,h.1.2,ih _ h.2 hv⟩
def decodeSetup (Z : Nat) : List Nat → List Nat → GateList
  | _, [] => []
  | pool, code::codes =>
    let a := pool.getD (code % 32) 0
    let b := pool.getD (code / 32 % 32) 0
    let d := code / 1024
    (a,b,d)::decodeSetup Z (stepVal true Z d a b :: pool) codes
def ruler (stride : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2^stride * ruler stride n + 1
lemma testBit_repeat (stride x : Nat) (hx : x < 2^stride) (n i j : Nat) (hj : j < stride) :
    (x * ruler stride n).testBit (stride*i+j) = if i < n then x.testBit j else false := by
  induction n generalizing i with
  | zero => simp [ruler]
  | succ n ih =>
    have he : x * ruler stride (n+1) = 2^stride * (x * ruler stride n) + x := by
      rw [ruler, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
    rw [he, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp [hj]
    | succ i =>
      have hi : ¬ stride*(i+1)+j < stride := by rw [Nat.mul_succ]; omega
      have ht : stride*(i+1)+j-stride = stride*i+j := by rw [Nat.mul_succ]; omega
      simpa only [hi, ite_false, ht, Nat.succ_lt_succ_iff] using ih i
def column64 : Nat := 0x10000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001
def column65 : Nat := 0x8000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001
lemma column64_eq : column64 = ruler 64 65 := by decide +kernel
lemma column65_eq : column65 = ruler 65 64 := by decide +kernel
def leftRows (w : Nat) : Nat := (w % 2^64) * column64
def rightRows (w : Nat) : Nat := (w % 2^65) * column65
lemma tileAt (s n x i : Nat) (hs : 0 < s) :
    ((x % 2^s) * ruler s n).testBit i =
        if i/s < n then x.testBit (i % s) else false := by
  have e := testBit_repeat s (x % 2^s) (Nat.mod_lt _ (Nat.two_pow_pos _))
    n (i/s) (i % s) (Nat.mod_lt _ hs)
  rwa [Nat.div_add_mod, Nat.testBit_mod_two_pow, decide_eq_true (Nat.mod_lt _ hs),
    Bool.true_and] at e
lemma leftAt (w i : Nat) : (leftRows w).testBit i =
    if i/64 < 65 then w.testBit (i % 64) else false := by
  rw [leftRows, column64_eq, tileAt _ _ _ _ (by decide)]
lemma rightAt (w i : Nat) : (rightRows w).testBit i =
    if i/65 < 64 then w.testBit (i % 65) else false := by
  rw [rightRows, column65_eq, tileAt _ _ _ _ (by decide)]
def opposing (Z tab : Nat) : Nat :=
  leftRows (Z &&& tab) &&& rightRows (Z ^^^ (Z &&& tab))
def distinctPairs (w : Nat) : Nat := leftRows w ^^^ rightRows w
def coveredPairs : List Nat → Nat
  | [] => 0
  | w :: ws => distinctPairs w ||| coveredPairs ws
lemma memberPairs {w i : Nat} {ws : List Nat} (hw : w ∈ ws)
    (hd : (distinctPairs w).testBit i = true) : (coveredPairs ws).testBit i = true := by
  induction ws with
  | nil => simp at hw
  | cons a tl ih =>
    rw [coveredPairs, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hw with rfl | hm
    · exact Or.inl hd
    · exact Or.inr (ih hm)
abbrev Ticket := Nat × Nat × Nat × List Nat
abbrev Descriptor := Nat × Nat × List Nat
def ticket (v : Descriptor) : Ticket :=
  let base := varsOf true v.1
  let setup := decodeSetup v.1 base v.2.2
  (v.1, v.2.1, setup.length, prefixPool v.1 base setup)
def basicTicket (Z tab : Nat) (v : Descriptor) : Bool :=
  let base := varsOf true v.1
  let setup := decodeSetup v.1 base v.2.2
  decide (v.1 ≤ full64) && (v.1 &&& Z == v.1) && !trivW true v.1 tab && prefixOK v.1 base setup
def ValidTicket (Z tab : Nat) (v : Ticket) : Prop :=
  v.1 ≤ full64 ∧ v.1 &&& Z = v.1 ∧ !trivW true v.1 tab = true ∧ LowU true v.1 tab v.2.1 ∧
  ∃ setup, prefixOK v.1 (varsOf true v.1) setup = true ∧ setup.length = v.2.2.1 ∧
    prefixPool v.1 (varsOf true v.1) setup = v.2.2.2
lemma ticket_valid {Z tab : Nat} {v : Descriptor}
    (basic : basicTicket Z tab v = true) (floor : LowU true v.1 tab v.2.1) :
    ValidTicket Z tab (ticket v) := by
  simp only [basicTicket, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at basic
  exact ⟨basic.1.1.1,basic.1.1.2,basic.1.2,floor,_,basic.2,rfl,rfl⟩
def tally (small : Nat) (pool : List Nat) (charge lower : Nat) : List Nat → Nat → Bool
  | [], lost => Nat.blt charge (lower + lost)
  | w :: ws, lost =>
    if trivW true small w then tally small pool charge lower ws (lost+1)
    else pool.contains (normZ true small w) && tally small pool charge lower ws lost
lemma tally_sound {small : Nat} {pool : List Nat} {charge lower : Nat} {ws : List Nat} {lost : Nat}
    (ok : tally small pool charge lower ws lost = true) :
    ws.all (fun w => trivW true small w || pool.contains (normZ true small w)) = true ∧
    charge < lower + lost + zCount ws small := by
  induction ws generalizing lost with
  | nil => simpa [tally,zCount,Nat.blt_eq] using ok
  | cons w ws ih =>
    cases hc : trivW true small w <;> simp only [tally, hc, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true] at ok
    · obtain ⟨holds, size⟩ := ih ok.2
      exact ⟨by simpa [List.all_cons, hc] using And.intro ok.1 holds,
        by simpa [zCount, List.filter_cons, hc] using size⟩
    · obtain ⟨holds, size⟩ := ih ok
      exact ⟨by simpa [List.all_cons, hc] using holds,
        by simpa [zCount,List.filter_cons,hc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
          using size⟩
def lookupBlock {α : Type} (blocks : List (List α)) (i : Nat) : Option α := do
  let b ← blocks[i/16]?
  b[i % 16]?
lemma fromBlock {α : Type} {blocks : List (List α)} {i : Nat} {a : α}
    (h : lookupBlock blocks i = some a) : ∃ b ∈ blocks, a ∈ b := by
  unfold lookupBlock at h
  cases hb : blocks[i/16]? with
  | none => simp [hb] at h
  | some b =>
    simp only [hb] at h
    exact ⟨b,List.mem_of_getElem? hb,List.mem_of_getElem? h⟩
def digits (bits : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => (x % 2^bits) :: digits bits n (x >>> bits)
def expandSymbols (first : Nat) (rules : List (List (Nat × Nat))) : Nat → Nat → List Nat → List Nat
  | 0, sym, tail => sym :: tail
  | d+1, sym, tail =>
    if sym < first then sym :: tail else
      match lookupBlock rules (sym-first) with
      | some (a,b) => expandSymbols first rules d a (expandSymbols first rules d b tail)
      | none => sym :: tail
def decoded (first depth : Nat) (rules : List (List (Nat × Nat))) (words : List Nat) : List Nat :=
  words.foldr (expandSymbols first rules depth) []
abbrev Codebook := Nat × Nat × Nat × List (List (Nat × Nat))
def unpack (bits : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, v => if v ≤ 1 then [] else (v % 2^bits) :: unpack bits n (v >>> bits)
def SectionOK (f : Nat → Bool) (i : Nat) : Nat → Prop
  | 0 => True
  | k+1 => f i = true ∧ SectionOK f (i+1) k
lemma sectionResult {f : Nat → Bool} {k i : Nat} (h : SectionOK f i k) :
    ∀ j, i ≤ j → j < i+k → f j = true := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    intro j lo hi
    by_cases eq : j = i
    · subst j
      exact h.1
    · exact ih h.2 j (by omega) (by omega)
lemma sectionAppend {f : Nat → Bool} {i a b : Nat} (h : SectionOK f i a)
    (rest : SectionOK f (i+a) b) : SectionOK f i (a+b) := by
  induction a generalizing i with
  | zero => simpa using rest
  | succ a ih =>
    rw [Nat.succ_add]
    exact ⟨h.1,ih h.2 (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using rest)⟩
def codesDescriptor (prices : List (Nat × Nat)) (code : Nat) : Descriptor :=
  let p := prices.getD (code % 1024) (0,0)
  (p.1,p.2,unpack 12 12 ((code >>> 10)+1))
def ruleBlock (bits n word : Nat) : List (Nat × Nat) :=
  (digits (bits+bits) n word).map fun v => (v % 2^bits, v >>> bits)
def verifiedPrices (tab : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | p::ps => LowU true p.1 tab p.2 ∧ verifiedPrices tab ps
lemma price_member {tab : Nat} {ps : List (Nat × Nat)} (h : verifiedPrices tab ps) :
    ∀ p ∈ ps, LowU true p.1 tab p.2 := by
  induction ps with
  | nil => simp
  | cons q qs ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hm
    · exact h.1
    · exact ih h.2 p hm
def pricedRestrictions (Z tab : Nat) (ps : List (Nat × Nat)) : Bool :=
  ps.all (fun p => decide (p.1 ≤ full64) && (p.1 &&& Z == p.1) && !trivW true p.1 tab)
lemma restrictedBound {Z tab : Nat} {ps : List (Nat × Nat)} (base : verifiedPrices tab ps)
    (ok : pricedRestrictions Z tab ps = true) : RFSubOK true Z tab (ps.map Prod.fst) (ps.map Prod.snd) := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    simp only [pricedRestrictions, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    exact ⟨⟨ok.1.1.1,ok.1.1.2,ok.1.2,base.1⟩, ih base.2 ok.2⟩
end TableRestriction
namespace PaidCircuit
open SynthesisBounds PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev wire (v : Nat) := normZ false full64 v
abbrev inv (v : Nat) := v ^^^ full64
abbrev gate (d a b : Nat) := stepVal false full64 d a b
inductive Live (t : Nat) : Finset Nat → Nat → Nat → Prop where
  | done : Live t {t} 0 0
  | binary {D : Finset Nat} {k n : Nat} (a b d : Nat) (op : d < 2) (diff : a ≠ b)
      (used : gate d a b ∈ D) (freshA : gate d a b ≠ a) (freshB : gate d a b ≠ b)
      (proper : trivW false full64 (gate d a b) = false) (rest : Live t D k n) :
      Live t (insert a (insert b (D.erase (gate d a b)))) (k+1) n
  | invert {D : Finset Nat} {k n : Nat} (a : Nat) (used : inv a ∈ D)
      (fresh : inv a ≠ a) (proper : trivW false full64 (inv a) = false)
      (rest : Live t D k n) : Live t (insert a (D.erase (inv a))) k (n+1)
def Can (t : Nat) (pool : List Nat) (bins negs : Nat) : Prop :=
  ∃ (S : Finset Nat) (k n : Nat), S ⊆ pool.toFinset ∧ k ≤ bins ∧ n ≤ negs ∧ Live t S k n
lemma can_mono {t k n B N pool} (h : Can t pool k n) (hk : k ≤ B) (hn : n ≤ N) :
    Can t pool B N := by
  obtain ⟨S,x,y,hs,hx,hy,r⟩ := h
  exact ⟨S,x,y,hs,hx.trans hk,hy.trans hn,r⟩
lemma erase_in_pool {D : Finset Nat} {c : Nat} {pool : List Nat} (h : D ⊆ (c::pool).toFinset) :
    D.erase c ⊆ pool.toFinset := by
  intro x hx
  have m := h (Finset.mem_of_mem_erase hx)
  simp only [List.toFinset_cons,Finset.mem_insert] at m
  exact m.resolve_left (Finset.ne_of_mem_erase hx)
lemma can_prior {t k n pool c} (h : Can t (c :: pool) k n) (hc : c ∈ pool) : Can t pool k n := by
  simpa only [Can,List.toFinset_cons,Finset.insert_eq_of_mem (List.mem_toFinset.mpr hc)] using h
lemma same_input {d a : Nat} (hd : d < 2) (fixed : wire a = a) : gate d a a = a := by
  rcases Nat.lt_succ_iff.mp hd |> Nat.le_one_iff_eq_zero_or_eq_one.mp with h | h
  · simpa [h,stepVal,opU] using fixed
  · simpa [h,stepVal,opU] using fixed
lemma can_binary {t k n pool a b d} (ha : a ∈ pool) (hb : b ∈ pool) (hd : d < 2)
    (fixed : wire a = a) (fresh : gate d a b ∉ pool) (proper : trivW false full64 (gate d a b) = false)
    (h : Can t (gate d a b :: pool) k n) : Can t pool (k+1) n := by
  obtain ⟨S,x,y,hs,hx,hy,run⟩ := h
  by_cases used : gate d a b ∈ S
  · have da : gate d a b ≠ a := fun h => fresh (h.symm ▸ ha)
    have db : gate d a b ≠ b := fun h => fresh (h.symm ▸ hb)
    have ab : a ≠ b := by
      rintro rfl
      exact da (same_input hd fixed)
    exact ⟨_,x+1,y,Finset.insert_subset (List.mem_toFinset.mpr ha)
      (Finset.insert_subset (List.mem_toFinset.mpr hb) (erase_in_pool hs)),
      by omega,hy,.binary _ _ _ hd ab used da db proper run⟩
  · have he := erase_in_pool hs
    rw [Finset.erase_eq_of_notMem used] at he
    exact ⟨S,x,y,he,by omega,hy,run⟩
lemma can_invert {t k n pool a} (ha : a ∈ pool) (fresh : inv a ∉ pool)
    (proper : trivW false full64 (inv a) = false) (h : Can t (inv a :: pool) k n) :
    Can t pool k (n+1) := by
  obtain ⟨S,x,y,hs,hx,hy,run⟩ := h
  by_cases used : inv a ∈ S
  · have da : inv a ≠ a := fun h => fresh (h.symm ▸ ha)
    exact ⟨_,x,y+1,Finset.insert_subset (List.mem_toFinset.mpr ha) (erase_in_pool hs),
      hx,by omega,.invert _ used da proper run⟩
  · have he := erase_in_pool hs
    rw [Finset.erase_eq_of_notMem used] at he
    exact ⟨S,x,y,he,hx,by omega,run⟩
lemma wire_idem (w : Nat) : wire (wire w) = wire w := normZ_idem false (Nat.le_refl _) (Nat.and_self _)
lemma neg_wire (w : Nat) : wire (inv w) = inv (wire w) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [wire,inv,normZ,Bool.false_eq_true,↓reduceIte,Nat.testBit_xor,Nat.testBit_and]
  cases full64.testBit i <;> cases w.testBit i <;> rfl
lemma neg_triv (w : Nat) : trivW false full64 (inv w) = trivW false full64 w := by
  have h := normZ_xor_full (w := w) (u := true) (Z := full64) (Nat.le_refl _) rfl
  have ht := congrArg (trivW true full64) h
  change trivW true full64 (w ^^^ full64) = trivW true full64 w
  simpa only [normZ_trivW true (Nat.le_refl full64)] using ht
lemma forced_table {C : Circuit} {tab : Nat} (legal : FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf tab x) :
    wire ((evalWiresNat C.gates varTabs).getD C.output 0) = wire tab := by
  have hbit : ((evalWiresNat C.gates varTabs).getD C.output 0) &&& full64 = tab &&& full64 := by
    apply Nat.eq_of_testBit_eq; intro p
    rcases Nat.lt_or_ge p 64 with hp | hp
    · rw [testBit_and_full hp, testBit_and_full hp]
      have hev := evalWiresNat_getD_bit C legal varTabs C.output p hp
      have hcmp := computes (row6 p)
      unfold Circuit.eval fOf at hcmp
      rw [row6_ti ⟨p, hp⟩] at hcmp
      have hrm : varTabs.map (fun w => w.testBit p) = List.ofFn (row6 p) := by
        have hvl : varTabs.length = 6 := by decide
        apply List.ext_getElem
        · simp [hvl]
        · intro j hj1 hj2
          have hjv : j < varTabs.length := by simp at hj1; exact hj1
          simp only [List.getElem_map, List.getElem_ofFn, row6]
          have hge : varTabs[j] = varTabs.getD j 0 := by simp [List.getD, hjv]
          rw [hge]
      rw [hrm] at hev
      exact hev.trans hcmp
    · have hf64 : full64 < 2 ^ 64 := by rw [full64_eq]; omega
      have hfp : full64.testBit p = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hf64 (Nat.pow_le_pow_right (by decide) hp))
      simp [Nat.testBit_and, hfp]
  exact hbit
def Available (pool : List Nat) (v : Nat) : Prop := trivW false full64 v = true ∨ wire v ∈ pool
lemma available_at {ws pool : List Nat} (h : ∀ w ∈ ws, Available pool w) (i : Nat) :
    Available pool (ws.getD i 0) := by
  cases e : ws[i]? with
  | none => left; simp [List.getD,e,trivW]
  | some w => simpa only [List.getD,e,Option.getD_some] using h w (List.mem_of_getElem? e)
lemma available_cons {pool w a} (h : Available pool w) : Available (a::pool) w :=
  h.imp_right (List.mem_cons_of_mem _)
lemma compile_fold (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (ws pool : List Nat), (∀ w ∈ ws, Available pool w) → (∀ w ∈ pool, wire w = w) →
      ∀ i t, wire ((evalWiresNat gs ws).getD i 0) = t → trivW false full64 t = false →
        Can t pool (gs.countP (fun g => !isNotG g)) (gs.countP isNotG) := by
  induction gs with
  | nil =>
    intro ws pool avail _ i t eq proper
    change wire (ws.getD i 0) = t at eq
    rcases available_at avail i with ht | hm
    · have fixed := normZ_trivW false (w := ws.getD i 0) (Nat.le_refl full64)
      rw [← eq] at proper
      exact Bool.noConfusion (ht.symm.trans (fixed.symm.trans proper))
    · exact ⟨{t},0,0,Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr (eq ▸ hm)),by simp,by simp,.done⟩
  | cons g rest ih =>
    intro ws pool avail fixed i t eq proper
    have hg := legal g (by simp)
    have hr : ∀ q ∈ rest, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
      fun q h => legal q (List.mem_cons_of_mem _ h)
    let v := evalGateNat g ws
    have next (P : List Nat) (old : ∀ w ∈ ws, Available P w)
        (new : Available P v) (fix : ∀ w ∈ P, wire w = w) :
        Can t P (rest.countP (fun q => !isNotG q)) (rest.countP isNotG) := by
      apply ih hr (ws ++ [v]) P _ fix i t eq proper
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact old w hw
      · simpa only [List.mem_singleton.mp hw] using new
    have skip (ok : Available pool v) : Can t pool
        ((g :: rest).countP fun q => !isNotG q) ((g :: rest).countP isNotG) := by
      apply can_mono (next pool avail ok fixed) <;> simp only [List.countP_cons] <;> split <;> omega
    by_cases ht : trivW false full64 v = true
    · exact skip (Or.inl ht)
    by_cases hm : wire v ∈ pool
    · exact skip (Or.inr hm)
    have fv : trivW false full64 (wire v) = false := by
      rw [normZ_trivW false (Nat.le_refl full64)]
      exact Bool.eq_false_iff.mpr ht
    have expand := next (wire v :: pool) (fun w h => available_cons (avail w h))
      (Or.inr List.mem_cons_self) (fun w h => (List.mem_cons.mp h).elim
        (fun e => e ▸ wire_idem v) (fixed w))
    cases hn : isNotG g with
    | false =>
      obtain h | h | ⟨_,a,ha,b,hb,d,hd,eqv⟩ := evalGateNat_step false g hg.1 hg.2 (fun _ => hn) ws pool
        (available_at avail)
      · exact (ht h).elim
      · exact (hm h).elim
      · change wire v = gate d a b at eqv
        rw [eqv] at expand hm fv
        have ok := can_binary ha hb hd (fixed a ha) hm fv expand
        simpa only [List.countP_cons,hn,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,Nat.add_zero] using ok
    | true =>
      have go : g.op = .not := by cases z : g.op <;> simp_all [isNotG]
      cases es : g.inputs with
      | nil =>
        exact (ht (by simp [v,evalGateNat,go,es,trivW])).elim
      | cons j restInputs =>
        have ev : v = inv (ws.getD j 0) := by simp [v,inv,evalGateNat,go,es]
        have eqv : wire v = inv (wire (ws.getD j 0)) := ev ▸ neg_wire _
        rcases available_at avail j with h | h
        · exact (ht (ev ▸ (neg_triv _).trans h)).elim
        · rw [eqv] at expand hm fv
          have ok := can_invert h hm fv expand
          simpa only [List.countP_cons,hn,Bool.not_true,ite_true,Bool.false_eq_true,ite_false,Nat.add_zero] using ok
lemma circuit_live {C : Circuit} {t : Nat} (legal : FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf t x)
    (fixed : wire t = t) (proper : trivW false full64 t = false) :
    Can t varTabs (C.gates.countP (fun g => !isNotG g)) (C.gates.countP isNotG) := by
  apply compile_fold C.gates legal varTabs varTabs _ _ C.output t ((forced_table legal computes).trans fixed) proper
  · intro w hw
    right
    have : ∀ a ∈ varTabs, wire a = a := by decide +kernel
    rwa [this w hw]
  · decide +kernel
end PaidCircuit
namespace PaidCircuit
open SynthesisBounds
abbrev Tags (u v : Nat) (w : Nat) : Prop := w.testBit u = true → w.testBit v = true
def Ordered (S : Finset Nat) (u v : Nat) : Prop := ∀ w ∈ S, Tags u v w
lemma Live.card_bound {t S k n} (r : Live t S k n) : S.card ≤ k + 1 := by
  induction r with
  | done => simp
  | @binary D k n a b d _ _ used _ _ _ _ ih =>
    have e := Finset.card_erase_add_one used
    have h := Finset.card_insert_le a (insert b (D.erase (gate d a b)))
    have j := Finset.card_insert_le b (D.erase (gate d a b))
    omega
  | @invert D k n a used _ _ _ ih =>
    have e := Finset.card_erase_add_one used
    have h := Finset.card_insert_le a (D.erase (inv a))
    omega
lemma gate_tag {u v a b d : Nat} (hu : u < 64) (hv : v < 64) (hd : d < 2)
    (ha : Tags u v a) (hb : Tags u v b) : Tags u v (gate d a b) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hd) with rfl | rfl
  · simpa only [Tags,gate,stepVal,normZ,Bool.false_eq_true,ite_false,opU,ite_true,decide_true,
      Nat.testBit_and,full64_tb u hu,full64_tb v hv,Bool.and_true,Bool.and_eq_true] using
      (fun h : a.testBit u = true ∧ b.testBit u = true => And.intro (ha h.1) (hb h.2))
  · simpa only [Tags,gate,stepVal,normZ,Bool.false_eq_true,ite_false,opU,one_ne_zero,ite_true,
      Nat.testBit_and,Nat.testBit_or,full64_tb u hu,full64_tb v hv,Bool.and_true,Bool.or_eq_true] using
      (fun h : a.testBit u = true ∨ b.testBit u = true => h.imp ha hb)
lemma neg_tag {u v a : Nat} (hu : u < 64) (hv : v < 64) (h : Tags v u a) : Tags u v (inv a) := by
  simp only [Tags,inv,testBit_xor_full hu,testBit_xor_full hv,Bool.not_eq_true'] at *
  cases eu : a.testBit u <;> cases ev : a.testBit v <;> simp_all
lemma binary_order {u v a b d} {D : Finset Nat} (hu : u < 64) (hv : v < 64) (hd : d<2)
    (o : Ordered (insert a (insert b (D.erase (gate d a b)))) u v) : Ordered D u v := by
  intro w hw
  by_cases same : w = gate d a b
  · rw [same]
    exact gate_tag hu hv hd (o a (by simp)) (o b (by simp))
  · exact o w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨same,hw⟩)))
lemma invert_order {u v a} {D : Finset Nat} (hu : u < 64) (hv : v < 64)
    (o : Ordered (insert a (D.erase (inv a))) u v) (back : Tags v u a) : Ordered D u v := by
  intro w hw
  by_cases same : w = inv a
  · exact same ▸ neg_tag hu hv back
  · exact o w (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨same,hw⟩))
lemma Live.equal_rows {t S k n} (r : Live t S k n) {u v : Nat} (hu : u < 64) (hv : v < 64)
    (o : Ordered S u v) (o' : Ordered S v u) : Tags u v t ∧ Tags v u t := by
  induction r with
  | done => exact ⟨o t (by simp),o' t (by simp)⟩
  | binary a b d hd _ _ _ _ _ _ ih => exact ih (binary_order hu hv hd o) (binary_order hv hu hd o')
  | invert a _ _ _ _ ih =>
    exact ih (invert_order hu hv o (o' a (by simp))) (invert_order hv hu o' (o a (by simp)))
lemma Live.mono_rows {t S k n} (r : Live t S k n) {u v : Nat} (hu : u < 64) (hv : v < 64)
    (zero : n = 0) (o : Ordered S u v) : Tags u v t := by
  induction r with
  | done => exact o t (by simp)
  | binary a b d hd _ _ _ _ _ _ ih => exact ih zero (binary_order hu hv hd o)
  | invert => omega
lemma Live.one_inversion {t S k n} (r : Live t S k n) {p q u v : Nat}
    (hp : p < 64) (hq : q < 64) (hu : u < 64) (hv : v < 64)
    (bound : n ≤ 1) (o₁ : Ordered S p q) (o₂ : Ordered S q u) (o₃ : Ordered S u v) :
    Tags p q t ∨ Tags u v t := by
  induction r with
  | done => exact Or.inl (o₁ t (by simp))
  | binary a b d hd _ _ _ _ _ _ ih =>
    exact ih bound (binary_order hp hq hd o₁) (binary_order hq hu hd o₂) (binary_order hu hv hd o₃)
  | invert a _ _ _ rest _ =>
    by_cases m : a.testBit q = true
    · have up := o₂ a (by simp) m
      exact Or.inr (rest.mono_rows hu hv (by omega) (invert_order hu hv o₃ (fun _ => up)))
    · exact Or.inl (rest.mono_rows hp hq (by omega) (invert_order hp hq o₁ (fun h => (m h).elim)))
end PaidCircuit
namespace PaidCircuit
open SynthesisBounds
abbrev norm (R w : Nat) := normZ true R w
abbrev constant (R w : Nat) := trivW true R w
def charge (R w : Nat) : Nat := if constant R w then 1 else 0
def zeros (R : Nat) (S : Finset Nat) : Nat := ∑ w ∈ S, charge R w
lemma restricted_gate {R a b d : Nat} (hR : R ≤ full64) (hd : d < 2) :
    norm R (gate d a b) = stepVal true R d a b := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hd) with rfl | rfl
  · exact normZ_and_full hR
  · exact normZ_and_full hR
lemma same_const {R a b : Nat} (hR : R ≤ full64) (h : norm R a = norm R b) :
    constant R a = constant R b := by
  exact (normZ_trivW true hR (w := a)).symm.trans ((congrArg (constant R) h).trans (normZ_trivW true hR (w := b)))
lemma zero_insert (R w : Nat) (D : Finset Nat) :
    zeros R (insert w D) ≤ zeros R D + charge R w := by
  by_cases hw : w ∈ D
  · rw [Finset.insert_eq_of_mem hw]
    omega
  · simp only [zeros,Finset.sum_insert hw,Nat.add_comm,Nat.le_refl]
lemma zero_erase {R w : Nat} {D : Finset Nat} (used : w ∈ D) :
    zeros R (D.erase w) + charge R w = zeros R D := by
  exact Finset.sum_erase_add _ _ used
lemma zero_pair {R c a b : Nat} {D : Finset Nat} (used : c ∈ D) :
    zeros R (insert a (insert b (D.erase c))) + charge R c ≤ zeros R D + charge R a + charge R b := by
  have h₁ := zero_insert R a (insert b (D.erase c))
  have h₂ := zero_insert R b (D.erase c)
  have h₃ := zero_erase (R := R) used
  omega
lemma projection {t k n R : Nat} (hR : R ≤ full64) (ht : constant R t = false)
    {live : Finset Nat} (run : Live t live k n) (pool : List Nat)
    (covers : ∀ w ∈ live, constant R w = false → norm R w ∈ pool) :
    ∃ p, p.length + zeros R live ≤ k ∧ ValidProg true R pool p (norm R t) := by
  induction run generalizing pool with
  | done =>
    exact ⟨[],by simp [zeros,charge,ht],covers t (by simp) ht⟩
  | @invert D k n a used _ _ _ ih =>
    have eq := normZ_xor_full (u := true) (Z := R) (w := a) hR rfl
    have ec := same_const hR eq
    have priced : charge R (inv a) = charge R a := by simp only [charge,ec]
    have z₁ := zero_insert R a (D.erase (inv a))
    have z₂ := zero_erase (R := R) used
    obtain ⟨p,plen,prog⟩ := ih pool (by
      intro w hw wn
      by_cases same : w = inv a
      · subst w
        rw [show norm R (inv a) = norm R a from eq]
        exact covers a (by simp) (ec.symm.trans wn)
      · exact covers w (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨same,hw⟩)) wn)
    exact ⟨p,by omega,prog⟩
  | @binary D k n a b d op _ used _ _ _ _ ih =>
    let c := gate d a b
    have projected : norm R c = stepVal true R d a b := restricted_gate hR op
    have opr : d < opsCount true := by change d < 4; omega
    have old (w : Nat) (hw : w ∈ D) (fresh : w ≠ c) (hwnt : constant R w = false) : norm R w ∈ pool :=
      covers w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fresh,hw⟩))) hwnt
    have z := zero_pair (R := R) (a := a) (b := b) used
    change _ + charge R c ≤ _ at z
    by_cases frozen : constant R a = true ∨ constant R b = true
    · have tri := stepVal_triv_in hR opr frozen
      have choice : constant R c = true ∨ norm R c = norm R a ∨ norm R c = norm R b := by
        rcases tri with tc | ca | cb
        · left
          exact (normZ_trivW true hR (w := c)).symm.trans ((congrArg (constant R) projected).trans tc)
        · right; left
          exact projected.trans ((normZ_stepVal hR).symm.trans ((eqZ_iff true hR).mp ca))
        · right; right
          exact projected.trans ((normZ_stepVal hR).symm.trans ((eqZ_iff true hR).mp cb))
      have cz : charge R a + charge R b ≤ charge R c + 1 := by
        rcases choice with sc | sa | sb
        · unfold charge
          rw [sc]
          cases constant R a <;> cases constant R b <;> decide
        · have ca := same_const hR sa
          unfold charge
          rw [ca]
          cases constant R a <;> cases constant R b <;> decide
        · have cb := same_const hR sb
          unfold charge
          rw [cb]
          cases constant R a <;> cases constant R b <;> decide
      obtain ⟨p,plen,prog⟩ := ih pool (by
        intro w hw wn
        by_cases same : w = c
        · subst w
          rcases choice with q | q | q
          · exact Bool.noConfusion (q.symm.trans wn)
          · rw [q]
            exact covers a (by simp) ((same_const hR q).symm.trans wn)
          · rw [q]
            exact covers b (by simp) ((same_const hR q).symm.trans wn)
        · exact old w hw same wn)
      exact ⟨p,by omega,prog⟩
    · have az : constant R a = false := Bool.eq_false_iff.mpr (fun h => frozen (Or.inl h))
      have bz : constant R b = false := Bool.eq_false_iff.mpr (fun h => frozen (Or.inr h))
      have za : charge R a = 0 := by simp [charge,az]
      have zb : charge R b = 0 := by simp [charge,bz]
      obtain ⟨e,he,heq⟩ := stepVal_norm_inputs hR hR (Nat.and_self R) opr (a := a) (b := b)
      let x := norm R a
      let y := norm R b
      have normC : norm R c = stepVal true R e x y := projected.trans heq
      obtain ⟨p,plen,prog⟩ := ih (norm R c :: pool) (by
        intro w hw wn
        by_cases same : w = c
        · rw [same]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (old w hw same wn))
      refine ⟨(x,y,e) :: p, by simp only [List.length_cons]; omega, ?_⟩
      exact ⟨covers a (by simp) az,covers b (by simp) bz,he,normC ▸ prog⟩
end PaidCircuit
namespace PaidCircuit
open SynthesisBounds TableRestriction
lemma rows_covered {t : Nat} {state : List Nat} {k n : Nat} (hp : Live t state.toFinset k n) :
    opposing full64 t &&& coveredPairs state = opposing full64 t := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases row : (opposing full64 t).testBit i with
  | false => simp
  | true =>
    simp only [Bool.true_and]
    simp only [opposing,Nat.testBit_and,leftAt,rightAt,Bool.and_eq_true] at row
    by_cases hi : i/64 < 65
    · by_cases hj : i/65 < 64
      · simp only [hi,hj,ite_true,Nat.testBit_and,Nat.testBit_xor,Bool.and_eq_true] at row
        have hq : full64.testBit (i % 65) = true ∧ t.testBit (i % 65) = false := by
          cases a : full64.testBit (i % 65) <;> cases b : t.testBit (i % 65) <;> simp_all
        have psmall : i % 64 < 64 := Nat.mod_lt _ (by decide)
        have qsmall : i % 65 < 64 := by
          by_contra! tooBig
          have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : full64 < 2^64)
            (Nat.pow_le_pow_right (by decide) tooBig))
          exact Bool.noConfusion (hq.1.symm.trans z)
        by_contra hn
        have same (w : Nat) (hw : w ∈ state) : w.testBit (i % 64) = w.testBit (i % 65) := by
          by_contra ne
          apply hn
          apply memberPairs hw
          simp only [distinctPairs,Nat.testBit_xor,leftAt,rightAt,hi,hj,ite_true]
          cases x : w.testBit (i % 64) <;> cases y : w.testBit (i % 65) <;> simp_all
        have go := hp.equal_rows psmall qsmall
          (fun w hw hv => (same w (List.mem_toFinset.mp hw)) ▸ hv)
          (fun w hw hv => (same w (List.mem_toFinset.mp hw)).symm ▸ hv)
        exact Bool.noConfusion ((go.1 row.1.2).symm.trans hq.2)
      · simp [hj] at row
    · simp [hi] at row
lemma gate_comm {d a b : Nat} (hd : d < 2) : gate d a b = gate d b a := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hd) with rfl | rfl
  · change wire (a &&& b) = wire (b &&& a)
    rw [Nat.and_comm a b]
  · change wire (a ||| b) = wire (b ||| a)
    rw [Nat.or_comm a b]
lemma next_set {xs : List Nat} {D : Finset Nat} {a b c : Nat}
    (before : xs.toFinset = insert a (insert b (D.erase c))) (used : c ∈ D) :
    (applyStep xs a b c (decide (a ∈ D)) (decide (b ∈ D))).toFinset = D := by
  ext w
  have index : w ∈ xs ↔ w = a ∨ w = b ∨ (w ≠ c ∧ w ∈ D) := by
    rw [← List.mem_toFinset,before]
    simp
  simp only [List.mem_toFinset,mem_applyStep,decide_eq_true_eq,index]
  by_cases ha : w = a <;> by_cases hb : w = b <;> by_cases hc : w = c <;> simp_all
abbrev BudgetState := Nat × Nat × List Nat
def within (t bins : Nat) (xs : List Nat) : Bool :=
  decide (xs.length ≤ bins+1) && (opposing full64 t &&& coveredPairs xs == opposing full64 t)
lemma within_live {t bins n k : Nat} {xs : List Nat} (nodup : xs.Nodup) (live : Live t xs.toFinset k n)
    (budget : k ≤ bins) : within t bins xs = true := by
  have card := live.card_bound
  rw [List.toFinset_card_of_nodup nodup] at card
  simp only [within,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨by omega,rows_covered live⟩
def Excludes (t : Nat) (p : BudgetState) : Prop :=
  ∀ k n, k ≤ p.1 → n ≤ p.2.1 → ¬ Live t p.2.2.toFinset k n
lemma zeros_list {R : Nat} {xs : List Nat} (distinct : xs.Nodup) :
    zeros R xs.toFinset = zCount xs R := by
  induction xs with
  | nil => simp [zeros,zCount]
  | cons w ws ih =>
    obtain ⟨nw,nd⟩ := List.nodup_cons.mp distinct
    rw [List.toFinset_cons]
    have hsum : zeros R (insert w ws.toFinset) = charge R w + zeros R ws.toFinset :=
      Finset.sum_insert (by simpa using nw : w ∉ ws.toFinset)
    rw [hsum,ih nd]
    cases oh : trivW true R w <;> simp only [zCount,charge,constant,oh,List.filter_cons_of_neg,
      List.filter_cons_of_pos,Bool.false_eq_true,not_false_eq_true,ite_false,ite_true,List.length_cons,
      Nat.zero_add,Nat.add_comm]
lemma excludes_ticket {t : Nat} {p : BudgetState} {v : Ticket}
    (distinct : p.2.2.Nodup) (valid : ValidTicket full64 t v)
    (ok : tally v.1 v.2.2.2 (p.1 + v.2.2.1) v.2.1 p.2.2 0 = true) : Excludes t p := by
  rcases v with ⟨r,l,price,pool⟩
  rcases valid with ⟨zr,_,proper,floor,setup,setupOK,plen,produces⟩
  obtain ⟨cover,budget⟩ := tally_sound ok
  intro k n hk hn run
  have targetFree : constant r t = false := by
    change (!trivW true r t) = true at proper
    cases z : trivW true r t <;> simp_all [constant]
  obtain ⟨path,short,good⟩ := projection zr targetFree run pool (by
    intro w hw h
    have covered := List.all_eq_true.mp cover w (List.mem_toFinset.mp hw)
    simpa only [h,Bool.false_or,List.contains_iff_mem] using covered)
  have belongs := usePrefix r setup (varsOf true r) path (norm r t) setupOK (produces.symm ▸ good)
  have low := floor (setup ++ path) belongs
  rw [List.length_append,plen] at low
  rw [zeros_list distinct] at short
  change p.1 + price < l + 0 + zCount p.2.2 r at budget
  change l ≤ price + path.length at low
  change path.length + zCount p.2.2 r ≤ k at short
  omega
def relates (s : List Nat) (a b : Nat) : Bool :=
  s.all fun w => !(w.testBit a) || w.testBit b
lemma relates_ok {xs : List Nat} {a b : Nat} (h : relates xs a b = true) : Ordered xs.toFinset a b := by
  intro w hw ha
  have m := List.all_eq_true.mp h w (List.mem_toFinset.mp hw)
  simpa only [ha,Bool.not_true,Bool.false_or] using m
def dropCheck (t : Nat) (p : BudgetState) (code : Nat) : Bool :=
  let a := code % 64
  let b := code/64 % 64
  let c := code/4096 % 64
  let d := code/262144 % 64
  t.testBit a && !t.testBit b && relates p.2.2 a b &&
    (p.2.1 == 0 || (p.2.1 == 1 && t.testBit c && !t.testBit d &&
      relates p.2.2 b c && relates p.2.2 c d))
lemma drop_sound {t code : Nat} {p : BudgetState} (h : dropCheck t p code = true) : Excludes t p := by
  simp only [dropCheck,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at h
  obtain ⟨⟨⟨pa,pb⟩,ab⟩,h⟩ := h
  have small (v : Nat) : v % 64 < 64 := Nat.mod_lt _ (by decide)
  intro k n hk hn run
  rcases h with z | ⟨⟨⟨⟨one,pc⟩,pd⟩,bc⟩,cd⟩
  · have m := run.mono_rows (small _) (small _) (by omega) (relates_ok ab)
    exact Bool.noConfusion ((m pa).symm.trans pb)
  · rcases run.one_inversion (small _) (small _) (small _) (small _) (by omega)
        (relates_ok ab) (relates_ok bc) (relates_ok cd) with m | m
    · exact Bool.noConfusion ((m pa).symm.trans pb)
    · exact Bool.noConfusion ((m pc).symm.trans pd)
end PaidCircuit
namespace PaidCircuit
open SynthesisBounds TableRestriction
abbrev Blocks (α : Type) := List (List α)
def valuesOf (symbols : Blocks Nat) (width word : Nat) : BudgetState :=
  (word % 16,word / 16 % 16,(digits width (word / 256 % 16) (word / 4096)).map
    (fun i => (lookupBlock symbols i).getD 0))
def dualAll {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [],[] => true
  | a::as,b::bs => f a b && dualAll f as bs
  | _,_ => false
lemma dualAll_mem {α β : Type} {f : α → β → Bool} {as : List α} {bs : List β}
    (ok : dualAll f as bs = true) {b : β} (hb : b ∈ bs) : ∃ a, f a b = true := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [dualAll]
  | cons a as ih =>
    cases bs with
    | nil => simp at hb
    | cons b' bs =>
      simp only [dualAll,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp hb with rfl | tail
      · exact ⟨a,ok.1⟩
      · exact ih ok.2 tail
end PaidCircuit
namespace PaidCircuit
open SynthesisBounds TableRestriction
lemma proveTrace (u flip : Bool) (Z tab mask : Nat) (pts mpts rfZ rfL : List Nat) (k : Nat) (trP : List Nat)
    (hB : baseOK u flip Z tab mask pts rfZ rfL = true)
    (hmpts : mpts = pts.map (2 ^ ·))
    (hSub : RFSubOK u Z tab rfZ rfL)
    (hChk : (chkSubsT u Z (normZ u Z tab) mask pts mpts rfZ rfL k (varsSorted u Z) [] trP).isSome = true) :
    LowU u Z tab (k + 1) := by
  intro P hP
  by_contra hlt
  have hle : P.length ≤ k := by omega
  unfold baseOK at hB
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hB
  have hZ : Z ≤ full64 := by omega
  have hnt : !trivW u Z tab = true := by
    have : trivW u Z tab = false := hB.1.1.1.1.2
    simp [this]
  have hTnot : normZ u Z tab ∉ varsSorted u Z := by
    intro hm
    have ha : (varsSorted u Z).any (· == normZ u Z tab) = true := List.any_eq_true.mpr ⟨_, hm, by simp⟩
    rw [ha] at hB; simp at hB
  have hPM : ptsMaskOK u flip Z tab mask pts = true := hB.2
  obtain ⟨S₀, steps, hS0, hS0pw, hpor, hslen⟩ := validProg_to_PORSteps hZ hnt hTnot hP
  exact chkSubsT_sound hZ hPM hmpts hSub k (varsSorted u Z) [] trP
    (dedupSort_pairwise (varsOf u Z)) hChk S₀ steps hS0pw hS0 (fun _ h => by simp at h)
    (fun w hw => by simpa using hS0 w hw) (by omega) hpor
def groundCheck (t z h : Nat) (cuts : List (Nat × Nat)) (trace : List Nat) : Bool :=
  let pos := t &&& z
  let neg := z ^^^ pos
  let p := (List.range 64).filter (fun i => pos.testBit i)
  let n := (List.range 64).filter (fun i => neg.testBit i)
  let flip := decide (n.length < p.length)
  let pts := if flip then n else p
  let mask := if flip then pos else neg
  let rz := cuts.map Prod.fst
  let rl := cuts.map Prod.snd
  pricedRestrictions z t cuts && baseOK true flip z t mask pts rz rl &&
    (chkSubsT true z (normZ true z t) mask pts (pts.map (2 ^ ·)) rz rl h
      (varsSorted true z) [] trace).isSome
lemma ground_sound {t z h : Nat} {rs : List (Nat × Nat)} {tr : List Nat}
    (prices : verifiedPrices t rs) (ok : groundCheck t z h rs tr = true) :
    LowU true z t (h+1) := by
  simp only [groundCheck,Bool.and_eq_true] at ok
  exact proveTrace true _ z t _ _ _ _ _ h tr ok.1.2 rfl (restrictedBound prices ok.1.1) ok.2
end PaidCircuit
namespace PaidCircuit
open SynthesisBounds TableRestriction PEqualNP.MetaComplexity
def allInputs (t : Nat) : Bool :=
  varTabs.sublists.all fun s => s == varTabs ||
    (opposing full64 t &&& coveredPairs s != opposing full64 t)
lemma uniqueStart {t S k n} (all : allInputs t = true) (live : Live t S k n)
    (sub : S ⊆ varTabs.toFinset) : S = varTabs.toFinset := by
  let xs := varTabs.filter (fun v => v ∈ S)
  have same : xs.toFinset = S := by
    ext i
    simp only [xs,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (sub h),h⟩⟩
  have available : xs ∈ varTabs.sublists := List.mem_sublists.mpr List.filter_sublist
  have choice := List.all_eq_true.mp all xs available
  have separated := rows_covered (same.symm ▸ live : Live t xs.toFinset k n)
  change (xs == varTabs || (opposing full64 t &&& coveredPairs xs != opposing full64 t)) = true at choice
  rw [separated] at choice
  have eq : xs = varTabs := by simpa using choice
  exact same.symm.trans (congrArg List.toFinset eq)
lemma binaryFloor {r t price k n : Nat} {S : Finset Nat} (rz : r ≤ full64)
    (useful : constant r t = false) (value : LowU true r t price)
    (sub : S ⊆ varTabs.toFinset) (live : Live t S k n) : price ≤ k := by
  obtain ⟨p,plen,prog⟩ := projection rz useful live (varsOf true r) (by
    intro w hw proper
    exact mem_varsOf_of_norm rz (List.mem_toFinset.mp (sub hw)) (by simp [proper]))
  have floor := value p prog
  omega
end PaidCircuit
namespace PaidCircuit
open SynthesisBounds TableRestriction
def prepare (prices : List (Nat × Nat)) (codes : Blocks Nat) : Blocks Ticket :=
  codes.map (List.map fun i => ticket (codesDescriptor prices i))
def entryOK (t : Nat) (prices : List (Nat × Nat)) (i : Nat) : Bool :=
  decide (i % 1024 < prices.length) && basicTicket full64 t (codesDescriptor prices i)
lemma ready_prices {prices : List (Nat × Nat)} {codes : Blocks Nat} {t : Nat}
    (floors : verifiedPrices t prices) (ok : codes.all (fun bs => bs.all (entryOK t prices)) = true) :
    ∀ b ∈ prepare prices codes, ∀ v ∈ b, ValidTicket full64 t v := by
  intro b hb v hv
  obtain ⟨bs,hbs,rfl⟩ := List.mem_map.mp hb
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok bs hbs) i hi
  simp only [entryOK,Bool.and_eq_true,decide_eq_true_eq] at h
  apply ticket_valid h.2
  have m : prices.getD (i % 1024) (0,0) ∈ prices := by
    simp only [List.getD,List.getElem?_eq_getElem h.1,Option.getD_some,List.getElem_mem]
  exact price_member floors _ m
def decodeTape (g : Codebook) (code : Nat) : List Nat :=
  decoded g.1 g.2.1 g.2.2.2 (unpack g.2.2.1 20000 code)
def tapeAt (g : Codebook) (bl : Blocks Nat) (i : Nat) : List Nat :=
  decodeTape g ((lookupBlock bl i).getD 1)
end PaidCircuit
namespace PaidCircuit
open SynthesisBounds TableRestriction
inductive BitTree where
  | leaf (value : Nat)
  | fork (zero one : BitTree)
def BitTree.read : BitTree → Nat → Nat × Nat
  | .leaf v, bits => (v,bits)
  | .fork l r, bits =>
    if bits % 2 = 0 then l.read (bits >>> 1) else r.read (bits >>> 1)
def lengthClass (c : Nat) : Nat × Nat :=
  if c < 8 then (c+3,0) else if c = 28 then (258,0) else
    let bits := c/4-1
    (3 + ((4+c % 4) <<< bits),bits)
def distanceClass (c : Nat) : Nat × Nat :=
  if c < 4 then (c+1,0) else
    let bits := c/2-1
    (1 + ((2+c % 2) <<< bits),bits)
def copyHistory (history length distance : Nat) : Nat :=
  if length ≤ distance then
    let width := 6*length
    let slice := (history >>> (6*(distance-length))) % (1 <<< width)
    (history <<< width) ||| slice
  else
    let width := 6*distance
    let cycle := history % (1 <<< width)
    let repeats := length/distance
    let rest := length % distance
    let total := width*repeats
    let copies := cycle * (((1 <<< total)-1) / ((1 <<< width)-1))
    let tailBits := cycle >>> (6*(distance-rest))
    (((history <<< total) ||| copies) <<< (6*rest)) ||| tailBits
def readHistory (symbol distance : BitTree) : Nat → Nat → Nat → Nat
  | 0,_,history => history
  | fuel+1,word,history =>
    if word ≤ 1 then history else
      let (tag,next) := symbol.read word
      if tag < 64 then readHistory symbol distance fuel next ((history <<< 6) ||| tag) else
        let len := lengthClass (tag-64)
        let n := len.1 + next % (1 <<< len.2)
        let (key,remBits) := distance.read (next >>> len.2)
        let dist := distanceClass key
        let d := dist.1 + remBits % (1 <<< dist.2)
        readHistory symbol distance fuel (remBits >>> dist.2) (copyHistory history n d)
def readTrace (symbol distance : BitTree) (word : Nat) : List Nat :=
  (unpack 6 20000 (readHistory symbol distance 12000 word 1)).reverse
def rangeTest (f : Nat → Bool) : Nat → Nat → Bool
  | _,0 => true
  | i,n+1 => f i && rangeTest f (i+1) n
lemma rangeSound {f : Nat → Bool} {i n : Nat} (h : rangeTest f i n = true) : SectionOK f i n := by
  induction n generalizing i with
  | zero => trivial
  | succ k ih =>
    simp only [rangeTest,Bool.and_eq_true] at h
    exact ⟨h.1,ih h.2⟩
def floorTest (t : Nat) (domain : Nat → Nat × Nat) (cuts : Nat → List Nat)
    (trace : Nat → List Nat) (i : Nat) : Bool :=
  let v := domain i
  decide (0 < v.2) && (cuts i).all (fun j => j < i) &&
    groundCheck t v.1 (v.2-1) ((cuts i).map domain) (trace i)
lemma pricesFromIndices {t : Nat} {domain : Nat → Nat × Nat} {xs : List Nat}
    (floor : ∀ j ∈ xs, LowU true (domain j).1 t (domain j).2) :
    verifiedPrices t (xs.map domain) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨floor _ (List.mem_cons_self ..),ih (fun j hj => floor j (List.mem_cons_of_mem _ hj))⟩
lemma floorTableSound {t count : Nat} {domain : Nat → Nat × Nat} {cuts trace : Nat → List Nat}
    (checked : SectionOK (floorTest t domain cuts trace) 0 count) :
    ∀ i < count, LowU true (domain i).1 t (domain i).2 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro less
    have good := sectionResult checked i (Nat.zero_le _) (by simpa using less)
    simp only [floorTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at good
    have m := ground_sound (pricesFromIndices (fun j hj => ih j (good.1.2 j hj) ((good.1.2 j hj).trans less))) good.2
    rwa [Nat.sub_add_cancel good.1.1] at m
end PaidCircuit
namespace PaidCircuit
open SynthesisBounds TableRestriction PEqualNP.MetaComplexity
lemma assembleLower2 {t r k : Nat} (hk : 3 ≤ k) (mask : wire t = t) (proper : trivW false full64 t = false)
    (start : allInputs t = true) (rz : r ≤ full64) (useful : constant r t = false)
    (floor : LowU true r t (k - 3))
    (drop : ∀ (C : PEqualNP.CircuitLowerBounds.Circuit),
      FanInTwo C → (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf t x) → 2 ≤ C.gates.countP isNotG)
    (two : Excludes t (k - 3, 2, varTabs))
    (s : Nat) (hs : HasCircuitSize 6 (fOf t) s) : k ≤ s := by
  obtain ⟨C, legal, size, computes⟩ := hs
  obtain ⟨S, b, n, sub, hb, hn, live⟩ := circuit_live legal computes mask proper
  have essential := uniqueStart start live sub
  have binaries := binaryFloor rz useful floor sub live
  have negs := drop C legal computes
  have parts := countP_split C.gates
  change C.gates.length ≤ s at size
  rw [essential] at live
  by_contra! tooSmall
  have h2 : C.gates.countP isNotG ≤ 2 := by omega
  exact two b n (show b ≤ k - 3 by omega) (show n ≤ 2 by omega) live
lemma assembleLower3 {t r k : Nat} (hk : 4 ≤ k) (mask : wire t = t) (proper : trivW false full64 t = false)
    (start : allInputs t = true) (rz : r ≤ full64) (useful : constant r t = false)
    (floor : LowU true r t (k - 4))
    (drop : ∀ (C : PEqualNP.CircuitLowerBounds.Circuit),
      FanInTwo C → (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf t x) → 2 ≤ C.gates.countP isNotG)
    (two : Excludes t (k - 3, 2, varTabs)) (three : Excludes t (k - 4, 3, varTabs))
    (s : Nat) (hs : HasCircuitSize 6 (fOf t) s) : k ≤ s := by
  obtain ⟨C, legal, size, computes⟩ := hs
  obtain ⟨S, b, n, sub, hb, hn, live⟩ := circuit_live legal computes mask proper
  have essential := uniqueStart start live sub
  have binaries := binaryFloor rz useful floor sub live
  have negs := drop C legal computes
  have parts := countP_split C.gates
  change C.gates.length ≤ s at size
  rw [essential] at live
  by_contra! tooSmall
  by_cases h2 : C.gates.countP isNotG ≤ 2
  · exact two b n (show b ≤ k - 3 by omega) (show n ≤ 2 by omega) live
  · exact three b n (show b ≤ k - 4 by omega) (show n ≤ 3 by omega) live
def dpFast (w : Nat) : Nat := (w * column64) ^^^ (w * column65)
private lemma dpFast_eq {w : Nat} (hw : w ≤ full64) : dpFast w = distinctPairs w := by
  have h64 : w < 2 ^ 64 := by rw [full64_eq] at hw; omega
  have h65 : w < 2 ^ 65 := by omega
  unfold dpFast distinctPairs leftRows rightRows
  rw [Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt h65]
private lemma lor_left_comm (a b c : Nat) : a ||| (b ||| c) = b ||| (a ||| c) := by
  rw [← Nat.lor_assoc, Nat.lor_comm a b, Nat.lor_assoc]
private lemma zero_lor (a : Nat) : 0 ||| a = a := by
  apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_or]
private lemma lor_self_eq (a : Nat) : a ||| a = a := by
  apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_or]
private lemma coveredPairs_insSort (c : Nat) (l : List Nat) :
    coveredPairs (insSort c l) = distinctPairs c ||| coveredPairs l := by
  induction l with
  | nil => simp [insSort, coveredPairs]
  | cons x xs ih =>
    unfold insSort
    split_ifs with h1 h2
    · rfl
    · subst h2; simp only [coveredPairs]; rw [← Nat.lor_assoc, lor_self_eq]
    · simp only [coveredPairs, ih]; rw [lor_left_comm]
def covRestOf (dps : List (Nat × Nat)) (a b : Nat) : Nat :=
  dps.foldl (fun acc p => if Nat.beq p.1 a || Nat.beq p.1 b then acc else acc ||| p.2) 0
private lemma covRestOf_fold (xs : List Nat) (a b acc : Nat) (hle : ∀ w ∈ xs, w ≤ full64) :
    (xs.map (fun w => (w, dpFast w))).foldl
      (fun ac p => if Nat.beq p.1 a || Nat.beq p.1 b then ac else ac ||| p.2) acc =
      acc ||| coveredPairs (xs.filter (fun w => (w != a) && (w != b))) := by
  induction xs generalizing acc with
  | nil => simp [coveredPairs]
  | cons w ws ih =>
    have hw := hle w (List.mem_cons_self ..)
    have hws : ∀ x ∈ ws, x ≤ full64 := fun x hx => hle x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.foldl_cons, List.filter_cons]
    have hcond : (Nat.beq w a || Nat.beq w b) = !((w != a) && (w != b)) := by
      have ha_eq : (w != a) = !(Nat.beq w a) := rfl
      have hb_eq : (w != b) = !(Nat.beq w b) := rfl
      rw [ha_eq, hb_eq]
      cases Nat.beq w a <;> cases Nat.beq w b <;> rfl
    rw [hcond]
    cases hk : ((w != a) && (w != b))
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      exact ih acc hws
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, coveredPairs, dpFast_eq hw]
      rw [ih (acc ||| distinctPairs w) hws, Nat.lor_assoc]
private lemma covRestOf_eq (xs : List Nat) (a b : Nat) (hle : ∀ w ∈ xs, w ≤ full64) :
    covRestOf (xs.map (fun w => (w, dpFast w))) a b =
      coveredPairs (xs.filter (fun w => (w != a) && (w != b))) := by
  unfold covRestOf
  rw [covRestOf_fold xs a b 0 hle, zero_lor]
private lemma coveredPairs_filter_or_one (xs : List Nat) (a b : Nat) (ha : a ∈ xs) (hab : a ≠ b) :
    coveredPairs (xs.filter (fun w => w != b)) =
      distinctPairs a ||| coveredPairs (xs.filter (fun w => (w != a) && (w != b))) := by
  induction xs with
  | nil => simp at ha
  | cons w ws ih =>
    simp only [List.filter_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hwb : (a != b) = true := bne_iff_ne.mpr hab
      simp only [hwb, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, coveredPairs]
      clear ih ha hab hwb
      induction ws with
      | nil => simp [coveredPairs]
      | cons y ys ihy =>
        simp only [List.filter_cons]
        cases hyb : (y != b)
        · simp only [Bool.false_eq_true, Bool.and_false, ↓reduceIte]; exact ihy
        · by_cases hya : y = a
          · subst hya
            simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, coveredPairs]
            rw [← Nat.lor_assoc, lor_self_eq]; exact ihy
          · have hne : (y != a) = true := bne_iff_ne.mpr hya
            simp only [hne, Bool.true_and, ↓reduceIte, coveredPairs]
            rw [lor_left_comm, ihy, lor_left_comm]
    · cases hwb : (w != b)
      · simp only [Bool.false_eq_true, Bool.and_false, ↓reduceIte]; exact ih ha'
      · by_cases hwa : w = a
        · subst hwa
          simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, coveredPairs]
          rw [ih ha', ← Nat.lor_assoc, lor_self_eq]
        · have hne : (w != a) = true := bne_iff_ne.mpr hwa
          simp only [hne, Bool.true_and, ↓reduceIte, coveredPairs]
          rw [ih ha', lor_left_comm]
private lemma mem_ite_cons_tail {α : Type} {c : Bool} {x y : α} {xs : List α} (h : y ∈ xs) :
    y ∈ (if c = true then x :: xs else xs) := by
  cases c <;> simp [h]
def pushGate (opp bins negs nxs : Nat) (xs : List Nat) (a b dpa dpb covRest c : Nat) (tail : List BudgetState) : List BudgetState :=
  if !trivW false full64 c && !anyEq c xs then
    let dpc := dpFast c
    let k11 := if Nat.blt nxs (bins + 1) then (bins, negs, applyStep xs a b c true true) :: tail else tail
    let c00 := covRest ||| dpc
    let ok00 := Nat.beq (opp &&& c00) opp
    let k01 :=
      if Nat.ble nxs (bins + 1) && (ok00 || Nat.beq (opp &&& (c00 ||| dpb)) opp) then
        (bins, negs, applyStep xs a b c false true) :: k11
      else k11
    let k10 :=
      if Nat.ble nxs (bins + 1) && (ok00 || Nat.beq (opp &&& (c00 ||| dpa)) opp) then
        (bins, negs, applyStep xs a b c true false) :: k01
      else k01
    if Nat.ble nxs (bins + 2) && ok00 then
      (bins, negs, applyStep xs a b c false false) :: k10
    else k10
  else tail
private lemma pushGate_mem_tail {opp bins negs nxs a b dpa dpb covRest c : Nat} {xs : List Nat}
    {tail : List BudgetState} {q : BudgetState} (hq : q ∈ tail) :
    q ∈ pushGate opp bins negs nxs xs a b dpa dpb covRest c tail := by
  unfold pushGate
  cases (!trivW false full64 c && !anyEq c xs)
  · simpa using hq
  · simp only [↓reduceIte]
    exact mem_ite_cons_tail (mem_ite_cons_tail (mem_ite_cons_tail (mem_ite_cons_tail hq)))
def pairsUltra (opp bins negs nxs : Nat) (xs : List Nat) (dps : List (Nat × Nat)) :
    List (Nat × Nat) → List BudgetState
  | [] => []
  | (a, dpa) :: rest =>
    let rec inner : List (Nat × Nat) → List BudgetState
      | [] => []
      | (b, dpb) :: bs =>
        let covRest := covRestOf dps a b
        let t0 := inner bs
        let t1 := pushGate opp bins negs nxs xs a b dpa dpb covRest (a ||| b) t0
        pushGate opp bins negs nxs xs a b dpa dpb covRest (a &&& b) t1
    inner rest ++ pairsUltra opp bins negs nxs xs dps rest
def invUltra (opp bins negs nxs : Nat) (xs : List Nat) (dps : List (Nat × Nat)) :
    List (Nat × Nat) → List BudgetState
  | [] => []
  | (a, _) :: rest =>
    let t0 := invUltra opp bins negs nxs xs dps rest
    let c := a ^^^ full64
    if !trivW false full64 c && !anyEq c xs then
      let dpc := dpFast c
      let k1 := if Nat.blt nxs (bins + 1) then (bins, negs, applyStep xs a a c true true) :: t0 else t0
      if Nat.ble nxs (bins + 1) && Nat.beq (opp &&& (covRestOf dps a a ||| dpc)) opp then
        (bins, negs, applyStep xs a a c false false) :: k1
      else k1
    else t0
def succUltra (opp : Nat) (p : BudgetState) : List BudgetState :=
  let xs := p.2.2
  let nxs := xs.length
  let dps := xs.map (fun w => (w, dpFast w))
  (match p.1 with | 0 => [] | b+1 => pairsUltra opp b p.2.1 nxs xs dps dps) ++
  (match p.2.1 with | 0 => [] | n+1 => invUltra opp p.1 n nxs xs dps dps)
private lemma mem_pairsUltra_inner {opp bins negs nxs a dpa b dpb : Nat} {xs : List Nat}
    {dps bs : List (Nat × Nat)} {q : BudgetState}
    (hb : (b, dpb) ∈ bs)
    (hq : ∀ t0, q ∈ pushGate opp bins negs nxs xs a b dpa dpb (covRestOf dps a b) (a &&& b)
                    (pushGate opp bins negs nxs xs a b dpa dpb (covRestOf dps a b) (a ||| b) t0)) :
    q ∈ pairsUltra.inner opp bins negs nxs xs dps a dpa bs := by
  induction bs with
  | nil => simp at hb
  | cons y ys ih =>
    rcases y with ⟨by_, dpy⟩
    unfold pairsUltra.inner
    rcases List.mem_cons.mp hb with heq | hy
    · cases heq; exact hq _
    · exact pushGate_mem_tail (pushGate_mem_tail (ih hy))
private lemma mem_pairsUltra {opp bins negs nxs a b : Nat} {xs l : List Nat} {dps : List (Nat × Nat)}
    {q : BudgetState} (hl : l.Pairwise (· < ·)) (ha : a ∈ l) (hb : b ∈ l) (hab : a < b)
    (hq : ∀ t0, q ∈ pushGate opp bins negs nxs xs a b (dpFast a) (dpFast b) (covRestOf dps a b) (a &&& b)
                    (pushGate opp bins negs nxs xs a b (dpFast a) (dpFast b) (covRestOf dps a b) (a ||| b) t0)) :
    q ∈ pairsUltra opp bins negs nxs xs dps (l.map (fun w => (w, dpFast w))) := by
  induction l with
  | nil => simp at ha
  | cons x rest ih =>
    obtain ⟨hx_lt, hpw⟩ := List.pairwise_cons.mp hl
    simp only [List.map_cons]
    unfold pairsUltra
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ rest := by
        rcases List.mem_cons.mp hb with rfl | hb'
        · omega
        · exact hb'
      exact List.mem_append_left _ (mem_pairsUltra_inner (List.mem_map.mpr ⟨b, hb', rfl⟩) hq)
    · have hb' : b ∈ rest := by
        rcases List.mem_cons.mp hb with rfl | hb'
        · have := hx_lt a ha'; omega
        · exact hb'
      exact List.mem_append_right _ (ih hpw ha' hb')
private lemma mem_invUltra {opp bins negs nxs a : Nat} {xs l : List Nat} {dps : List (Nat × Nat)}
    {q : BudgetState} (ha : a ∈ l)
    (hq : ∀ t0, let c := a ^^^ full64;
      q ∈ (if !trivW false full64 c && !anyEq c xs then
        let dpc := dpFast c
        let k1 := if Nat.blt nxs (bins + 1) then (bins, negs, applyStep xs a a c true true) :: t0 else t0
        if Nat.ble nxs (bins + 1) && Nat.beq (opp &&& (covRestOf dps a a ||| dpc)) opp then
          (bins, negs, applyStep xs a a c false false) :: k1
        else k1
      else t0)) :
    q ∈ invUltra opp bins negs nxs xs dps (l.map (fun w => (w, dpFast w))) := by
  induction l with
  | nil => simp at ha
  | cons x rest ih =>
    simp only [List.map_cons]
    unfold invUltra
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact hq _
    · have hrest := ih ha'
      dsimp only
      cases (!trivW false full64 (x ^^^ full64) && !anyEq (x ^^^ full64) xs)
      · simpa using hrest
      · simp only [↓reduceIte]
        exact mem_ite_cons_tail (mem_ite_cons_tail hrest)
private lemma applyStep_len_eq {xs : List Nat} {a b c : Nat} {ka kb : Bool}
    (hpw : xs.Pairwise (· < ·)) (hab : a < b) (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∉ xs) :
    (applyStep xs a b c ka kb).length = xs.length - (if !ka then 1 else 0) - (if !kb then 1 else 0) + 1 := by
  have hcf : c ∉ xs.filter (fun w => (w != a || ka) && (w != b || kb)) :=
    fun h => hc (List.mem_filter.mp h).1
  have h1 := length_insSort_fresh hcf
  have h2 := (length_filter_erase2 (nodup_of_pairwise hpw) (Nat.ne_of_lt hab) ha hb ka kb).1
  unfold applyStep; rw [h1, h2]
private lemma filter_ne_len (l : List Nat) (a : Nat) (hnd : l.Nodup) (ha : a ∈ l) :
    (l.filter (fun w => w != a)).length + 1 = l.length := by
  induction l with
  | nil => simp at ha
  | cons x rest ih =>
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.filter_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      rw [List.filter_eq_self.mpr (fun y hy => by simp only [bne_iff_ne, ne_eq]; exact fun h => hx (h ▸ hy))]
    · have hxa : x ≠ a := fun h => hx (h ▸ ha')
      simp only [bne_iff_ne, ne_eq, hxa, not_false_eq_true, ↓reduceIte, List.length_cons]
      have := ih hnd' ha'; omega
private lemma applyStep_len_same {xs : List Nat} {a c : Nat} {keep : Bool}
    (hpw : xs.Pairwise (· < ·)) (ha : a ∈ xs) (hc : c ∉ xs) :
    (applyStep xs a a c keep keep).length = xs.length - (if !keep then 1 else 0) + 1 := by
  have hcf : c ∉ xs.filter (fun w => (w != a || keep) && (w != a || keep)) :=
    fun h => hc (List.mem_filter.mp h).1
  have h1 := length_insSort_fresh hcf
  have hfilt : (xs.filter (fun w => (w != a || keep) && (w != a || keep))).length =
      xs.length - (if !keep then 1 else 0) := by
    cases keep
    · simp only [Bool.or_false, Bool.and_self, Bool.not_false, ↓reduceIte]
      have := filter_ne_len xs a (nodup_of_pairwise hpw) ha; omega
    · simp
  unfold applyStep; rw [h1, hfilt]
private lemma anyEq_false_of_notMem {c : Nat} {xs : List Nat} (h : c ∉ xs) : anyEq c xs = false := by
  induction xs with
  | nil => rfl
  | cons w ws ih =>
    unfold anyEq
    have hne : Nat.beq w c = false := by
      rw [Bool.eq_false_iff]; intro heq; exact h (Nat.eq_of_beq_eq_true heq ▸ List.mem_cons_self ..)
    rw [hne, Bool.false_or]
    exact ih (fun hm => h (List.mem_cons_of_mem _ hm))
private lemma and_le_full64 {a b : Nat} (ha : a ≤ full64) : a &&& b ≤ full64 := by
  have h1 : a &&& b ≤ a := Nat.and_le_left
  omega
private lemma or_le_full64 {a b : Nat} (ha : a ≤ full64) (hb : b ≤ full64) : a ||| b ≤ full64 := by
  have h64 : a < 2 ^ 64 := by rw [full64_eq] at ha; omega
  have hb64 : b < 2 ^ 64 := by rw [full64_eq] at hb; omega
  have hor : a ||| b < 2 ^ 64 := Nat.or_lt_two_pow h64 hb64
  rw [full64_eq]; omega
private lemma xor_full64_le {a : Nat} (ha : a ≤ full64) : a ^^^ full64 ≤ full64 := by
  have h64 : a < 2 ^ 64 := by rw [full64_eq] at ha; omega
  have hf64 : full64 < 2 ^ 64 := by rw [full64_eq]; omega
  have hxor : a ^^^ full64 < 2 ^ 64 := Nat.xor_lt_two_pow h64 hf64
  rw [full64_eq] at hxor ⊢; omega
private lemma gate_eq_raw {a b : Nat} (ha : a ≤ full64) (hb : b ≤ full64) :
    gate 0 a b = a &&& b ∧ gate 1 a b = a ||| b := by
  constructor
  · change (a &&& b) &&& full64 = a &&& b
    have hle := and_le_full64 (b := b) ha
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    rcases Nat.lt_or_ge i 64 with hi | hi
    · rw [full64_tb i hi, Bool.and_true]
    · have hlt : a &&& b < 2 ^ 64 := by rw [full64_eq] at hle; omega
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hi)), Bool.false_and]
  · change (a ||| b) &&& full64 = a ||| b
    have hle := or_le_full64 ha hb
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    rcases Nat.lt_or_ge i 64 with hi | hi
    · rw [full64_tb i hi, Bool.and_true]
    · have hlt : a ||| b < 2 ^ 64 := by rw [full64_eq] at hle; omega
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hi)), Bool.false_and]
private lemma pushGate_hit {opp bins negs a b c : Nat} {xs : List Nat} {ka kb : Bool} {tail : List BudgetState}
    (hpw : xs.Pairwise (· < ·)) (hle : ∀ w ∈ xs, w ≤ full64) (hc64 : c ≤ full64)
    (hab : a < b) (ha : a ∈ xs) (hb : b ∈ xs) (hfr : c ∉ xs) (hpr : trivW false full64 c = false)
    (hlen : (applyStep xs a b c ka kb).length ≤ bins + 1)
    (hcov : opp &&& coveredPairs (applyStep xs a b c ka kb) = opp) :
    (bins, negs, applyStep xs a b c ka kb) ∈
      pushGate opp bins negs xs.length xs a b (dpFast a) (dpFast b) (covRestOf (xs.map (fun w => (w, dpFast w))) a b) c tail := by
  have hok : (!trivW false full64 c && !anyEq c xs) = true := by
    simp only [hpr, anyEq_false_of_notMem hfr, Bool.not_false, Bool.and_self]
  have hlenE := applyStep_len_eq hpw hab ha hb hfr (ka := ka) (kb := kb)
  rw [hlenE] at hlen
  have hrest := covRestOf_eq xs a b hle
  have hdp_a := dpFast_eq (hle a ha)
  have hdp_b := dpFast_eq (hle b hb)
  have hdp_c := dpFast_eq hc64
  unfold pushGate
  simp only [hok, ↓reduceIte]
  cases ka <;> cases kb
  · simp only [Bool.not_false, ↓reduceIte] at hlen
    have h00_eq : covRestOf (xs.map fun w => (w, dpFast w)) a b ||| dpFast c = coveredPairs (applyStep xs a b c false false) := by
      unfold applyStep; rw [coveredPairs_insSort, hrest, hdp_c, Nat.lor_comm]
      have hff : xs.filter (fun w => (w != a || false) && (w != b || false)) = xs.filter (fun w => (w != a) && (w != b)) := by
        congr 1; funext w; simp
      rw [hff]
    have hok00 : Nat.beq (opp &&& (covRestOf (xs.map fun w => (w, dpFast w)) a b ||| dpFast c)) opp = true := by
      rw [h00_eq, hcov]; exact Nat.beq_refl opp
    have hble : Nat.ble xs.length (bins + 2) = true := Nat.ble_eq.mpr (by omega)
    simp only [hble, hok00, Bool.and_self, ↓reduceIte]; exact List.mem_cons_self ..
  · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlen
    have h01_eq : (covRestOf (xs.map fun w => (w, dpFast w)) a b ||| dpFast c) ||| dpFast b = coveredPairs (applyStep xs a b c false true) := by
      unfold applyStep; rw [coveredPairs_insSort, hrest, hdp_c, hdp_b]
      have hfb : xs.filter (fun w => (w != a || false) && (w != b || true)) = xs.filter (fun w => w != a) := by
        congr 1; funext w; simp
      rw [hfb, coveredPairs_filter_or_one xs b a hb (Nat.ne_of_gt hab)]
      have hcomm : xs.filter (fun w => (w != b) && (w != a)) = xs.filter (fun w => (w != a) && (w != b)) := by
        congr 1; funext w; exact Bool.and_comm _ _
      rw [hcomm]
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_or]; cases (coveredPairs (xs.filter (fun w => (w != a) && (w != b)))).testBit i <;>
        cases (distinctPairs c).testBit i <;> cases (distinctPairs b).testBit i <;> rfl
    have hok01 : Nat.beq (opp &&& ((covRestOf (xs.map fun w => (w, dpFast w)) a b ||| dpFast c) ||| dpFast b)) opp = true := by
      rw [h01_eq, hcov]; exact Nat.beq_refl opp
    have hble : Nat.ble xs.length (bins + 1) = true := Nat.ble_eq.mpr (by omega)
    apply mem_ite_cons_tail; apply mem_ite_cons_tail
    simp only [hble, hok01, Bool.or_true, Bool.and_self, ↓reduceIte]; exact List.mem_cons_self ..
  · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlen
    have h10_eq : (covRestOf (xs.map fun w => (w, dpFast w)) a b ||| dpFast c) ||| dpFast a = coveredPairs (applyStep xs a b c true false) := by
      unfold applyStep; rw [coveredPairs_insSort, hrest, hdp_c, hdp_a]
      have hfa : xs.filter (fun w => (w != a || true) && (w != b || false)) = xs.filter (fun w => w != b) := by
        congr 1; funext w; simp
      rw [hfa, coveredPairs_filter_or_one xs a b ha (Nat.ne_of_lt hab)]
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_or]; cases (coveredPairs (xs.filter (fun w => (w != a) && (w != b)))).testBit i <;>
        cases (distinctPairs c).testBit i <;> cases (distinctPairs a).testBit i <;> rfl
    have hok10 : Nat.beq (opp &&& ((covRestOf (xs.map fun w => (w, dpFast w)) a b ||| dpFast c) ||| dpFast a)) opp = true := by
      rw [h10_eq, hcov]; exact Nat.beq_refl opp
    have hble : Nat.ble xs.length (bins + 1) = true := Nat.ble_eq.mpr (by omega)
    apply mem_ite_cons_tail
    simp only [hble, hok10, Bool.or_true, Bool.and_self, ↓reduceIte]; exact List.mem_cons_self ..
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlen
    have hblt : Nat.blt xs.length (bins + 1) = true := Nat.blt_eq.mpr (by omega)
    apply mem_ite_cons_tail; apply mem_ite_cons_tail; apply mem_ite_cons_tail
    simp only [hblt, ↓reduceIte]; exact List.mem_cons_self ..
lemma completeUltra {t : Nat} {p : BudgetState} (sorted : p.2.2.Pairwise (· < ·))
    (hle : ∀ w ∈ p.2.2, w ≤ full64) (missing : t ∉ p.2.2)
    (allNext : ∀ q ∈ succUltra (opposing full64 t) p, q.2.2.Nodup → Excludes t q) : Excludes t p := by
  rcases p with ⟨bins, ns, xs⟩
  intro k n hk hn run
  change k ≤ bins at hk
  change n ≤ ns at hn
  change t ∉ xs at missing
  change xs.Pairwise (· < ·) at sorted
  change ∀ w ∈ xs, w ≤ full64 at hle
  generalize before : xs.toFinset = S at run
  cases run with
  | done =>
    apply missing; rw [← List.mem_toFinset, before]; simp
  | @binary D j i a b d op ab used fa fb prop rest =>
    cases bins with
    | zero => omega
    | succ budget =>
      have cap : j ≤ budget := by omega
      suffices ∀ (a' b' : Nat), a' < b' →
          xs.toFinset = insert a' (insert b' (D.erase (gate d a' b'))) →
          gate d a' b' ∈ D → gate d a' b' ≠ a' → gate d a' b' ≠ b' →
          trivW false full64 (gate d a' b') = false → False by
        rcases Nat.lt_or_gt_of_ne ab with lt | gt
        · exact this a b lt before used fa fb prop
        · have comm := gate_comm (a := a) (b := b) op
          have rev : xs.toFinset = insert b (insert a (D.erase (gate d b a))) := by
            rw [← comm, Finset.insert_comm b a, before]
          exact this b a gt rev (comm ▸ used) (comm ▸ fb) (comm ▸ fa) (comm ▸ prop)
      intro a' b' hab bef hus hfa hfb hpr
      have ha : a' ∈ xs := by rw [← List.mem_toFinset, bef]; simp
      have hb : b' ∈ xs := by rw [← List.mem_toFinset, bef]; simp
      have hfr : gate d a' b' ∉ xs := by rw [← List.mem_toFinset, bef]; simp [hfa, hfb]
      let ka := decide (a' ∈ D)
      let kb := decide (b' ∈ D)
      let c := gate d a' b'
      let s := applyStep xs a' b' c ka kb
      have hs : s.toFinset = D := next_set bef hus
      have ssort : s.Pairwise (· < ·) := pairwise_applyStep sorted
      have yes := within_live (nodup_of_pairwise ssort) (hs.symm ▸ rest) cap
      simp only [within, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at yes
      have hraw := gate_eq_raw (hle a' ha) (hle b' hb)
      have hmem : (budget, ns, s) ∈ pairsUltra (opposing full64 t) budget ns xs.length xs (xs.map (fun w => (w, dpFast w))) (xs.map (fun w => (w, dpFast w))) := by
        apply mem_pairsUltra sorted ha hb hab
        intro t0
        have h01 : d = 0 ∨ d = 1 := by omega
        rcases h01 with rfl | rfl
        · have hc_eq : gate 0 a' b' = a' &&& b' := hraw.1
          have hc64 : a' &&& b' ≤ full64 := and_le_full64 (hle a' ha)
          have hfr' : a' &&& b' ∉ xs := hc_eq ▸ hfr
          have hpr' : trivW false full64 (a' &&& b') = false := hc_eq ▸ hpr
          have hlen' : (applyStep xs a' b' (a' &&& b') ka kb).length ≤ budget + 1 := hc_eq ▸ yes.1
          have hcov' : opposing full64 t &&& coveredPairs (applyStep xs a' b' (a' &&& b') ka kb) = opposing full64 t := hc_eq ▸ yes.2
          change (budget, ns, applyStep xs a' b' (gate 0 a' b') ka kb) ∈ _
          rw [hc_eq]
          exact pushGate_hit sorted hle hc64 hab ha hb hfr' hpr' hlen' hcov'
        · have hc_eq : gate 1 a' b' = a' ||| b' := hraw.2
          have hc64 : a' ||| b' ≤ full64 := or_le_full64 (hle a' ha) (hle b' hb)
          have hfr' : a' ||| b' ∉ xs := hc_eq ▸ hfr
          have hpr' : trivW false full64 (a' ||| b') = false := hc_eq ▸ hpr
          have hlen' : (applyStep xs a' b' (a' ||| b') ka kb).length ≤ budget + 1 := hc_eq ▸ yes.1
          have hcov' : opposing full64 t &&& coveredPairs (applyStep xs a' b' (a' ||| b') ka kb) = opposing full64 t := hc_eq ▸ yes.2
          apply pushGate_mem_tail
          change (budget, ns, applyStep xs a' b' (gate 1 a' b') ka kb) ∈ _
          rw [hc_eq]
          exact pushGate_hit sorted hle hc64 hab ha hb hfr' hpr' hlen' hcov'
      exact allNext _ (List.mem_append_left _ hmem) (nodup_of_pairwise ssort) _ _ cap hn (hs.symm ▸ rest)
  | @invert D j i a used fa prop rest =>
    cases ns with
    | zero => omega
    | succ negs =>
      have ha : a ∈ xs := by rw [← List.mem_toFinset, before]; simp
      have hfr : inv a ∉ xs := by rw [← List.mem_toFinset, before]; simp [fa]
      let keep := decide (a ∈ D)
      let c := inv a
      let s := applyStep xs a a c keep keep
      have b' : xs.toFinset = insert a (insert a (D.erase c)) := by simpa only [Finset.insert_idem] using before
      have hs : s.toFinset = D := next_set b' used
      have ssort : s.Pairwise (· < ·) := pairwise_applyStep sorted
      have yes := within_live (nodup_of_pairwise ssort) (hs.symm ▸ rest) hk
      simp only [within, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at yes
      have hlenE := applyStep_len_same sorted ha hfr (keep := keep)
      have hlen1 := yes.1; rw [hlenE] at hlen1
      have hok : (!trivW false full64 (a ^^^ full64) && !anyEq (a ^^^ full64) xs) = true := by
        simp only [prop, anyEq_false_of_notMem hfr, Bool.not_false, Bool.and_self]
      have hmem : (bins, negs, s) ∈ invUltra (opposing full64 t) bins negs xs.length xs (xs.map (fun w => (w, dpFast w))) (xs.map (fun w => (w, dpFast w))) := by
        apply mem_invUltra ha
        intro t0
        simp only [hok, ↓reduceIte]
        change (bins, negs, applyStep xs a a (a ^^^ full64) keep keep) ∈ _
        cases hkp : keep
        · simp only [s, c, hkp, Bool.not_false, ↓reduceIte] at hlen1 yes
          have hble : Nat.ble xs.length (bins + 1) = true := Nat.ble_eq.mpr (by omega)
          have h0_eq : covRestOf (xs.map fun w => (w, dpFast w)) a a ||| dpFast (a ^^^ full64) =
              coveredPairs (applyStep xs a a (a ^^^ full64) false false) := by
            unfold applyStep
            rw [coveredPairs_insSort, covRestOf_eq xs a a hle, dpFast_eq (xor_full64_le (hle a ha)), Nat.lor_comm]
            have hff : xs.filter (fun w => (w != a || false) && (w != a || false)) = xs.filter (fun w => (w != a) && (w != a)) := by
              congr 1; funext w; simp
            rw [hff]
          have hok0 : Nat.beq (opposing full64 t &&& (covRestOf (xs.map fun w => (w, dpFast w)) a a ||| dpFast (a ^^^ full64))) (opposing full64 t) = true := by
            rw [h0_eq, yes.2]; exact Nat.beq_refl _
          simp only [hble, hok0, Bool.and_self, ↓reduceIte]; exact List.mem_cons_self ..
        · simp only [s, c, hkp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlen1
          have hblt : Nat.blt xs.length (bins + 1) = true := Nat.blt_eq.mpr (by omega)
          apply mem_ite_cons_tail
          simp only [hblt, ↓reduceIte]; exact List.mem_cons_self ..
      exact allNext _ (List.mem_append_right _ hmem) (nodup_of_pairwise ssort) _ _ hk (show i ≤ negs by omega) (hs.symm ▸ rest)
def payLeafFast (t : Nat) (symbols headers drops : Blocks Nat) (width : Nat)
    (tickets : Blocks Ticket) (index code : Nat) (p : BudgetState) : Bool :=
  let i := code / 3
  if code % 3 = 0 then
    match lookupBlock tickets i with
    | some v => tally v.1 v.2.2.2 (p.1 + v.2.2.1) v.2.1 p.2.2 0
    | none => false
  else if code % 3 = 1 then
    match lookupBlock drops i with
    | some rows => dropCheck t p rows
    | none => false
  else
    match lookupBlock headers i with
    | some word => decide (i < index) && (valuesOf symbols width word == p)
    | none => false
def nodeCheckUltra (t opp : Nat) (symbols headers drops : Blocks Nat) (width : Nat)
    (tickets : Blocks Ticket) (index header : Nat) (tags : List Nat) : Bool :=
  let p := valuesOf symbols width header
  decide (p.2.2.Pairwise (· < ·)) && p.2.2.all (fun w => Nat.ble w full64) && !anyEq t p.2.2 &&
    dualAll (payLeafFast t symbols headers drops width tickets index) tags (succUltra opp p)
lemma node_sound_ultra {t opp width index head : Nat} {symbols headers drops : Blocks Nat} {tickets : Blocks Ticket}
    {tags : List Nat} (hopp : opp = opposing full64 t)
    (ready : ∀ b ∈ tickets, ∀ v ∈ b, ValidTicket full64 t v)
    (previous : ∀ j < index, ∀ h, lookupBlock headers j = some h → Excludes t (valuesOf symbols width h))
    (ok : nodeCheckUltra t opp symbols headers drops width tickets index head tags = true) :
    Excludes t (valuesOf symbols width head) := by
  simp only [nodeCheckUltra, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true, Nat.ble_eq] at ok
  have hmiss : t ∉ (valuesOf symbols width head).2.2 := by
    intro hm
    have ha : anyEq t (valuesOf symbols width head).2.2 = true := by
      generalize (valuesOf symbols width head).2.2 = xs at hm
      induction xs with
      | nil => simp at hm
      | cons w ws ih =>
        unfold anyEq; rcases List.mem_cons.mp hm with rfl | hm'
        · simp [Nat.beq_refl]
        · simp [ih hm']
    rw [ha] at ok; exact Bool.noConfusion ok.1.2
  apply completeUltra ok.1.1.1 ok.1.1.2 hmiss
  intro p hp hnd
  rw [← hopp] at hp
  obtain ⟨code, h⟩ := dualAll_mem ok.2 hp
  unfold payLeafFast at h
  dsimp only at h
  split at h
  · cases hi : lookupBlock tickets (code / 3) with
    | none => simp [hi] at h
    | some v =>
      rw [hi] at h
      obtain ⟨b, hb, hv⟩ := fromBlock hi
      exact excludes_ticket hnd (ready _ hb _ hv) h
  · split at h
    · cases hi : lookupBlock drops (code / 3) with
      | none => simp [hi] at h
      | some w => exact drop_sound (by simpa [hi] using h)
    · cases hi : lookupBlock headers (code / 3) with
      | none => simp [hi] at h
      | some w =>
        simp only [hi, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        exact h.2 ▸ previous _ h.1 _ hi
def tableTestUltra (t opp : Nat) (symbols headers drops : Blocks Nat) (width : Nat)
    (tickets : Blocks Ticket) (getTags : Nat → List Nat) (i : Nat) : Bool :=
  match lookupBlock headers i with
  | none => false
  | some head => nodeCheckUltra t opp symbols headers drops width tickets i head (getTags i)
lemma table_sound_ultra {t opp width size : Nat} {symbols headers drops : Blocks Nat} {tickets : Blocks Ticket}
    {getTags : Nat → List Nat} (hopp : opp = opposing full64 t)
    (ready : ∀ b ∈ tickets, ∀ v ∈ b, ValidTicket full64 t v)
    (checked : ∀ i < size, tableTestUltra t opp symbols headers drops width tickets getTags i = true) :
    ∀ i < size, ∀ h, lookupBlock headers i = some h → Excludes t (valuesOf symbols width h) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi h hx
    have ok := checked i hi
    rw [tableTestUltra, hx] at ok
    exact node_sound_ultra hopp ready (fun j hj => ih j hj (hj.trans hi)) ok
end PaidCircuit


namespace CircuitTable127856
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target (x : Fin 6 → Bool) : Bool :=
  (9478814428991271680 : ℕ).testBit (tableIndex x)

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.or, [16, 11]⟩,
    ⟨.or, [15, 6]⟩,
    ⟨.and, [17, 18]⟩], 19⟩

set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
lemma upper : HasCircuitSize 6 target 14 := by
  refine ⟨witness, by simp [FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end CircuitTable127856


namespace Desk127856
open SynthesisBounds TableRestriction PaidCircuit

def target : Nat := 9478814428991271680
def oppT : Nat := 0x20a0200921022008309030093083300838a8380818411008383038092c20000838383809341020081818180919003008088808092d8010082080000134c2000830a020013961000038b010013db0000038b828083cd00008383830083d602008383838083db21000389818091dd30000388808090de1000818a0000105f2000808b0200121f3200020b8300131f1300030b8380838f2100018b838003c73200008b838083c333000203818091d131008303808080d8320001898200105c330000888300121e330000020380111f130000030380828f0300800983808347030082088380838323000102038091d131008083038090c83000800181801054300000008080121a320082000200931d130083080300838e03008180018083c703008282008093c323008301020091d111008180830090d8200082880180925c300003080080931e320003820000139f1100038b000013cf02008389800093c703008382820083d32300838b010003d931008189808013dc3000808a800091de3000000b000080df3200020b8200025f1300030b8300131f0300838b8180119f23000383828000cf33008383830002473100818181808313300080888280019932000008030000cc3300020a038010463300010b038000133300828b83808019130083038380820c03008383838001062300818181809083330080888080904111000000000000000000
lemma oppT_eq : oppT = opposing full64 target := by decide +kernel
def traceSymbols : BitTree := (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 72) (.leaf 12)) (.fork (.fork (.fork (.leaf 76) (.fork (.fork (.fork (.fork (.leaf 82) (.fork (.leaf 92) (.fork (.leaf 86) (.leaf 87)))) (.leaf 41)) (.leaf 46)) (.leaf 22))) (.leaf 16)) (.leaf 37))) (.leaf 1)) (.fork (.fork (.leaf 3) (.fork (.leaf 14) (.leaf 70))) (.fork (.fork (.leaf 13) (.fork (.fork (.leaf 75) (.fork (.leaf 78) (.leaf 77))) (.leaf 15))) (.leaf 68)))) (.fork (.leaf 65) (.fork (.fork (.fork (.leaf 8) (.leaf 7)) (.leaf 34)) (.fork (.fork (.leaf 9) (.leaf 4)) (.leaf 2))))) (.fork (.fork (.fork (.leaf 66) (.fork (.fork (.fork (.leaf 39) (.fork (.fork (.fork (.leaf 24) (.fork (.leaf 43) (.leaf 81))) (.leaf 21)) (.leaf 40))) (.fork (.leaf 73) (.fork (.leaf 20) (.fork (.fork (.leaf 80) (.leaf 42)) (.fork (.fork (.fork (.leaf 84) (.fork (.leaf 85) (.fork (.leaf 89) (.leaf 83)))) (.leaf 79)) (.leaf 23)))))) (.leaf 33))) (.fork (.fork (.fork (.leaf 6) (.leaf 5)) (.fork (.leaf 69) (.fork (.leaf 38) (.fork (.leaf 74) (.leaf 19))))) (.fork (.leaf 67) (.leaf 32)))) (.fork (.leaf 64) (.fork (.fork (.fork (.fork (.leaf 71) (.fork (.leaf 17) (.leaf 18))) (.leaf 36)) (.fork (.fork (.leaf 11) (.leaf 10)) (.leaf 35))) (.leaf 0)))))
def traceDistances : BitTree := (.fork (.fork (.fork (.leaf 12) (.fork (.fork (.leaf 21) (.leaf 3)) (.leaf 17))) (.fork (.fork (.leaf 8) (.fork (.leaf 7) (.fork (.fork (.leaf 2) (.fork (.fork (.leaf 24) (.leaf 0)) (.leaf 23))) (.leaf 22)))) (.fork (.leaf 18) (.leaf 15)))) (.fork (.fork (.fork (.fork (.leaf 4) (.leaf 6)) (.leaf 11)) (.fork (.leaf 13) (.fork (.leaf 19) (.leaf 20)))) (.fork (.fork (.leaf 16) (.leaf 10)) (.fork (.leaf 14) (.fork (.fork (.leaf 5) (.leaf 1)) (.leaf 9))))))
def domains : Blocks Nat := [
[0x30000a0000000a000,0x300000000a000a000,0x3aa00000000000000,0x30000aa0000000000,0x300000000aa000000,0x300000000f0000000,0x30000000022222222,0x4a000a000a000a000,0x40000a0a00000a0a0,0x30a0a0a0a00000000,0x400000000a0a0a0a0,0x30000000050505050,0x3000000000a0a0a0a,0x30000000005050505,0x40000aa000000aa00,0x300aa00aa00000000],
[0x400000000aa00aa00,0x4aaaa000000000000,0x40000aaaa00000000,0x400000000aaaa0000,0x300c000c000c000c0,0x30000000030303030,0x4f0000000f0000000,0x300f0000000f00000,0x40000f0000000f000,0x400000000f000f000,0x400000000f0f00000,0x4ff00000000000000,0x300ff000000000000,0x40000ff0000000000,0x400000000ff000000,0x48808880888088808],
[0x48888888880808080,0x48888008888880088,0x40088008888888888,0x48888888888008800,0x40000888888888888,0x42202220222022202,0x42022202220222022,0x42020202022222222,0x42222222220202020,0x40022222200222222,0x42200220022222222,0x42222222222002200,0x40000222222222222,0x420a020a020a020a0,0x5a020a020a020a020,0x52020a0a02020a0a0],
[0x58080a0a08080a0a0,0x520202020a0a0a0a0,0x580808080a0a0a0a0,0x500a0a0a000a0a0a0,0x5a000a0a0a000a0a0,0x500a000a0a0a0a0a0,0x5a000a000a0a0a0a0,0x50000a0a0a0a0a0a0,0x45050101050501010,0x44040505040405050,0x41010101050505050,0x44040404050505050,0x40050005050505050,0x45000500050505050,0x40000505050505050,0x45050000050505050],
[0x40505010105050101,0x40404050504040505,0x40404040405050505,0x40505050504040404,0x40005050500050505,0x40005000505050505,0x40505000005050505,0x40505050505050000,0x5a200a200a200a200,0x5a800a800a800a800,0x52200aa002200aa00,0x5aa002200aa002200,0x58800aa008800aa00,0x5aa008800aa008800,0x522002200aa00aa00,0x5aa00aa0022002200],
[0x588008800aa00aa00,0x5aa00aa0088008800,0x5a000aa00a000aa00,0x5aa00a000aa00a000,0x5a000a000aa00aa00,0x5aa00aa00a000a000,0x50000aa00aa00aa00,0x400a200a200a200a2,0x4002200aa002200aa,0x400aa008800aa0088,0x40088008800aa00aa,0x400aa00aa00880088,0x400aa00aa00a000a0,0x4000000aa00aa00aa,0x400aa00aa000000aa,0x4aa880000aa880000],
[0x4aa0a0000aa0a0000,0x50000a2a20000a2a2,0x50000a8a80000a8a8,0x4000022aa000022aa,0x50000aa220000aa22,0x50000aaaa00002222,0x50000aaaa00008888,0x50000aa0a0000aa0a,0x50000a0aa0000a0aa,0x50000aaaa0000a0a0,0x50000aaaa000000aa,0x50000aa000000aaaa,0x50000aaaa0000aa00,0x41515000015150000,0x45544000055440000,0x45505000055050000],
[0x45055000050550000,0x45555000050500000,0x40055000055550000,0x5aa22aa2200000000,0x5aa88aa8800000000,0x52222aaaa00000000,0x6aaaa222200000000,0x68888aaaa00000000,0x5aaaa888800000000,0x50aaa0aaa00000000,0x6aa0aaa0a00000000,0x60a0aaaaa00000000,0x6aaaa0a0a00000000,0x500aaaaaa00000000,0x5aaaa00aa00000000,0x5000000002a2a2a2a],
[0x500000000a2a2a2a2,0x4000000008a8a8a8a,0x600000000a8a8a8a8,0x40000000022aa22aa,0x600000000aa22aa22,0x40000000088aa88aa,0x500000000aa88aa88,0x4000000002222aaaa,0x600000000aaaa2222,0x500000000aaaa8888,0x5000000000aaa0aaa,0x600000000aa0aaa0a,0x500000000a0aaa0aa,0x600000000aaaa0a0a,0x600000000aaaaa0a0,0x40000000000aaaaaa],
[0x500000000aaaa00aa,0x500000000aa00aaaa,0x500000000aaaaaa00,0x440c040c040c040c0,0x4c040c040c040c040,0x44040c0c04040c0c0,0x4c0c08080c0c08080,0x4c0c000c0c0c000c0,0x4c0c0c000c0c0c000,0x400c000c0c0c0c0c0,0x40000c0c0c0c0c0c0,0x43010301030103010,0x42030203020302030,0x41010101030303030,0x42020202030303030,0x40030003030303030],
[0x43000300030303030,0x40000303030303030,0x43030000030303030,0x4008c008c008c008c,0x400c800c800c800c8,0x4004400cc004400cc,0x400cc008800cc0088,0x400cc00cc00440044,0x4000c00cc000c00cc,0x400c000cc00c000cc,0x400cc00cc00c000c0,0x4c8c80000c8c80000,0x4cccc000044440000,0x4cc0c0000cc0c0000,0x40c0c0000cccc0000,0x4cccc0000c0c00000],
[0x400cc0000cccc0000,0x40000000032323232,0x4d000d000d000d000,0x5b000b000b000b000,0x5e000e000e000e000,0x6f000a000f000a000,0x5f000f000a000a000,0x63000f0003000f000,0x5c000f000c000f000,0x6f000c000f000c000,0x60000f000f000f000,0x400b000b000b000b0,0x400e000e000e000e0,0x4005000f0005000f0,0x400f0005000f00050,0x500f000a000f000a0],
[0x5003000f0003000f0,0x400c000f000c000f0,0x500f000c000f000c0,0x400f000f000300030,0x500c000c000f000f0,0x400f000f000c000c0,0x4000000f000f000f0,0x400f0000000f000f0,0x550f0000050f00000,0x5f0500000f0500000,0x550500000f0f00000,0x4c0f00000c0f00000,0x5f0c00000f0c00000,0x530300000f0f00000,0x5c0c00000f0f00000,0x500f00000f0f00000],
[0x5f0000000f0f00000,0x40000d0d00000d0d0,0x50000e0e00000e0e0,0x5000050f0000050f0,0x50000f0500000f050,0x50000a0f00000a0f0,0x50000f0f00000a0a0,0x4000030f0000030f0,0x50000f0300000f030,0x50000f0000000f0f0,0x50000000070707070,0x500000000b0b0b0b0,0x600000000e0e0e0e0,0x50000000050f050f0,0x600000000f050f050,0x500000000a0f0a0f0],
[0x600000000f0f05050,0x600000000f0f0a0a0,0x40000000030f030f0,0x600000000f030f030,0x400000000c0f0c0f0,0x500000000f0c0f0c0,0x600000000f0f03030,0x400000000c0c0f0f0,0x500000000f0f0c0c0,0x40000000000f0f0f0,0x500000000f0f000f0,0x500000000f000f0f0,0x500000000f0f0f000,0x40d0d0d0d00000000,0x40f0f050500000000,0x40f0f0a0a00000000],
[0x40f0f030300000000,0x40c0c0f0f00000000,0x4000f0f0f00000000,0x4dd000000dd000000,0x5bb000000bb000000,0x4ee000000ee000000,0x5f5000000f5000000,0x6fa000000fa000000,0x655000000ff000000,0x5ff00000055000000,0x5f3000000f3000000,0x5fc000000fc000000,0x6ff00000033000000,0x6ff000000f0000000,0x40000dd000000dd00,0x50000ee000000ee00],
[0x50000f5000000f500,0x50000ff0000005500,0x50000f3000000f300,0x50000fc000000fc00,0x50000ff0000003300,0x50000ff000000cc00,0x50000ff000000f000,0x500f5000000f50000,0x400af000000af0000,0x400fa000000fa0000,0x40055000000ff0000,0x400ff000000550000,0x4003f0000003f0000,0x400f3000000f30000,0x500ff000000330000,0x400cc000000ff0000],
[0x400ff000000cc0000,0x5000f000000ff0000,0x500ff000000f00000,0x500000000ff003300,0x400dd00dd00000000,0x400ee00ee00000000,0x400f500f500000000,0x500af00af00000000,0x400fa00fa00000000,0x5005500ff00000000,0x400ff005500000000,0x500ff00aa00000000,0x4003300ff00000000,0x400ff003300000000,0x500ff00cc00000000,0x4000f00ff00000000],
[0x400ff000f00000000,0x4dddd000000000000,0x5eeee000000000000,0x5afaf000000000000,0x5fafa000000000000,0x5aaff000000000000,0x5ffaa000000000000,0x5ccff000000000000,0x5ffcc000000000000,0x40fff000000000000,0x5ff0f000000000000,0x500000000bbbb0000,0x500000000eeee0000,0x500000000fafa0000,0x500000000ff550000,0x500000000f3f30000],
[0x500000000fcfc0000,0x500000000ffcc0000,0x500000000ff0f0000,0x40000dddd00000000,0x50000eeee00000000,0x50000fafa00000000,0x5000055ff00000000,0x50000ff5500000000,0x50000ff3300000000,0x50000ff0f00000000,0x700000000aaaaaaaa,0x700000000f0f0f0f0,0x62a2a2a2a2a2a2a2a,0x8a8a8a8a8a8a8a8a8,0x622aa22aa22aa22aa,0x7aa22aa22aa22aa22],
[0x7aa88aa88aa88aa88,0x72222aaaa2222aaaa,0x7aaaa8888aaaa8888,0x8aa0aaa0aaa0aaa0a,0x70a0aaaaa0a0aaaaa,0x8aaaaa0a0aaaaa0a0,0x700aaaaaa00aaaaaa,0x7aaaa00aaaaaa00aa,0x8aaaaaaaaaa00aa00,0x61515151515151515,0x65555111155551111,0x64444555544445555,0x65505550555055505,0x65055505550555055,0x60505555505055555,0x65555050555550505],
[0x65555505055555050,0x65555555550505050,0x60055005555555555,0x65555000055555555,0x65555555555550000,0x7cccc8888cccc8888,0x6cccccc00cccccc00,0x67070707070707070,0x7b0b0b0b0b0b0b0b0,0x8e0e0e0e0e0e0e0e0,0x8f050f050f050f050,0x7a0f0a0f0a0f0a0f0,0x7f0a0f0a0f0a0f0a0,0x75050f0f05050f0f0,0x8f0f0a0a0f0f0a0a0,0x850505050f0f0f0f0],
[0x8a0a0a0a0f0f0f0f0,0x730f030f030f030f0,0x8f030f030f030f030,0x7f0c0f0c0f0c0f0c0,0x73030f0f03030f0f0,0x7f0f03030f0f03030,0x7c0c0f0f0c0c0f0f0,0x7f0f0c0c0f0f0c0c0,0x830303030f0f0f0f0,0x8c0c0c0c0f0f0f0f0,0x700f0f0f000f0f0f0,0x7f0f000f0f0f000f0,0x800f000f0f0f0f0f0,0x8f000f000f0f0f0f0,0x80000f0f0f0f0f0f0,0x8f0f00000f0f0f0f0],
[0x6dd00dd00dd00dd00,0x73300ff003300ff00,0x7ff00ff0033003300,0x600dd00dd00dd00dd,0x600bb00bb00bb00bb,0x700f500f500f500f5,0x700af00af00af00af,0x700fa00fa00fa00fa,0x6005500ff005500ff,0x600ff005500ff0055,0x700ff00aa00ff00aa,0x700ff00ff00550055,0x600ff00ff00aa00aa,0x700f300f300f300f3,0x6003300ff003300ff,0x600ff003300ff0033],
[0x700ff00cc00ff00cc,0x700ff00ff00330033,0x700cc00cc00ff00ff,0x700ff00ff00cc00cc,0x600ff000f00ff000f,0x600f000ff00f000ff,0x700ff00f000ff00f0,0x6000f000f00ff00ff,0x600ff00ff000f000f,0x700ff00ff00f000f0,0x700ff00ff00ff0000,0x7dddd0000dddd0000,0x7eeee0000eeee0000,0x7f5f50000f5f50000,0x8ff550000ff550000,0x63f3f00003f3f0000],
[0x7fcfc0000fcfc0000,0x8ffcc0000ffcc0000,0x7ffff0000cccc0000,0x8ff0f0000ff0f0000,0x70f0f0000ffff0000,0x60000eeee0000eeee,0x60000f5f50000f5f5,0x6000055ff000055ff,0x60000ff550000ff55,0x60000ffff00005555,0x60000f3f30000f3f3,0x60000fcfc0000fcfc,0x60000ff330000ff33,0x60000ffff00003333,0x60000ffff0000cccc,0x60000ff0f0000ff0f],
[0x60000f0ff0000f0ff,0x60000ffff0000f0f0,0x60000ffff000000ff,0x7eeeeeeee00000000,0x7afafafaf00000000,0x7fafafafa00000000,0x7aaffaaff00000000,0x7ffaaffaa00000000,0x7ffff555500000000,0x7aaaaffff00000000,0x7ffffaaaa00000000,0x6ffccffcc00000000,0x63333ffff00000000,0x7ffff333300000000,0x7ccccffff00000000,0x70fff0fff00000000],
[0x7ff0fff0f00000000,0x70f0fffff00000000,0x7ffff0f0f00000000,0x700ffffff00000000,0x7ffff00ff00000000,0x60000000077777777,0x700000000ffff5555,0x6000000003f3f3f3f,0x800ff00ff00ff00ff,0x9f0f0f0f0f0f0f0f0,0x8ffffffff00000000,0x76666666666666666,0x73c3c3c3c3c3c3c3c,0x87777777777777777,0xaf5f5f5f5f5f5f5f5,0x83f3f3f3f3f3f3f3f],
[0x93333ffff3333ffff]
]
def domain (i : Nat) : Nat × Nat :=
  let w := (lookupBlock domains i).getD 0
  (w % (2^64), w >>> 64)
def dependencies : Blocks Nat := [
[1,1,1,1,1,1,1,0x100400,0x400,1,0x401,1,1,1,0x100c00,1],
[0x101001,0x402,0x403,0x404,1,1,0x405,1,0x400,0x101401,0x405,0x402,1,0x403,0x101404,1],
[1,1,1,1,1,1,1,0x406,1,1,0x406,1,0x406,1,0x407,0x408],
[0x408,0x40a,0x40a,0x408,0x102007,0x40a,0x102807,0x102808,1,1,0x40b,0x40b,0x40b,0x40b,0x40b,0x40b],
[1,1,0x40d,1,1,0x40d,0x40d,1,0x407,0x407,0x40e,0x402,0x40e,0x402,0x410,0x402],
[0x410,0x402,0x103807,0x100807,0x104007,0x100807,0x10400e,1,1,1,1,0x40f,0x40f,1,0x40f,0x402],
[0x402,0x408,0x408,1,0x40e,0x412,0x412,0x40e,0x408,0x104808,0x412,0x40e,0x10480e,1,1,1],
[1,1,1,0x402,0x402,0x412,0x100811,0x100c12,0x411,0x103c09,0x40900c02,0x40900c12,0x40900811,0x412,0x411,0x103006],
[0x40a,0x40c,0x10040a,0x406,0x10180101010,1,0x410,0x406,0x40601013,0x413,0x40c,0x40101010,0x40a,0x40c01013,0x10100104c0a,1],
[0x413,0x410,0x104c10,0x414,1,1,1,0x414,1,0x414,1,1,1,0x415,0x415,0x415],
[0x415,0x415,0x415,1,0x414,1,1,1,1,0x414,0x414,1,1,1,1,1],
[1,0x105406,1,0x407,0x407,0x10000505807,0x407,0x100018,0x418,0x101416,0x10000506418,1,0x414,1,0x417,0x417],
[1,0x414,0x105c14,1,0x414,0x414,1,0x417,0x417,0x416,0x41a,0x417,0x416,0x41a,0x41a,0x41a],
[0x106816,1,0x408,1,0x418,0x408,0x408,1,0x418,0x418,0x10540b,0x40a,0x10040a,0x40b,0x40101419,0x40a],
[0x40b0141a,0x1014010680a,0x415,0x10540101419,1,0x419,0x4150141a,1,0x41a,1,0x41a,0x419,0x106819,1,1,0x409],
[1,1,1,1,0x402,0x402,0x416,0x10080501016,0x4040141e,0x41b,0x416,0x416,0x10081b,0x10140206c16,1,0x40e],
[0x418,0x41d,0x418,0x418,0x41d,0x41d,0x107418,0x417,1,0x417,1,0x41c,1,0x417,0x41c,1],
[0x41c,1,0x107017,0x41e,1,0x40f,1,0x40f,0x40f,1,0x41c,0x10700f,1,0x41c,0x41c,1],
[0x41c,1,0x411,0x411,0x411,0x411,0x106c11,0x41c,0x41b,0x41c,0x41b,0x413,0x413,0x106813,0x41e,0x41a],
[0x41a,0x41e,0x41e,1,0x412,0x412,1,0x41d,0x41d,0x41d,0x48121c8f20c850281304092244901fc8623080228892388d22c8821082,0x1388e9390e70281a064ec3acea3a0df394db374da398e3384e0378dc,0x47f,0x10042408c220842007c2d01c0a0202e188490dc360d4340cc320c4300bc82,0x4631785a1645815c2d0b02b0a8290a02709825,0x484],
[0x10840e01c861d0561545414c5213c4e12c4a12448,0x10942a038751a86919c6619464188611282f,0x4020845907c2204c891e04d,0x11801f0940e01c491206714c521344c12c4a22c7a,0x47b,0x1008000b46017c0801c110b8530dc360d4340cc320c4300bc8e,0x4590387d1ac6a1a467198651906218433,0x40415c211805f160112407e,0x44a1e449120741cc6c1585414c521445013c4e1347c1ec7a1dc76,0x10346d11c461144410c4210440,0x4721b86d10038,0x110439,0x10346f11c461144410c4210440,0x102c700fc3e0f43c0ec3a0e438,0x40d11c461144410c4210440,0x1034711c06f1b86d11c461144410c4210440],
[0x102c721c46f1b86d0fc3e0f43c0ec3a0e438,0x102c710fc3e0f43c0ec3a0e438,0x1034721143c,0x102c721b86d1183f,0x4721c4701bc6e1b447,0x12c0af2b8ad2b0ab2989609023088210801f,0x12c0ae2b4ac2ac98,0x4da,0x12eca02700836cb30dc360d4340cc320c4300bc2e,0x12f02d26899260972589501c080b8d22d0340cc320c4300bcdc,0x4940fc07350c92ccb42d8de2e8b92dcb5,0x1270df354bf0dc360d4340cc320c4300bc2e,0x4b5,0x10fc3e0f03b0e838344bd25418020d9360d6354d434cd2,0x10202f330ca320bf0b8370cc320c430384b5,0x53b],
[0x53b,0x4d731cc63149d30c9b0b4be2f4bc2eca2284a027c9e310c2300bf,0x126cb2058180b8d82d0b32d8e32e8b92dcb5,0x4b5,0x4b7,0x4e6,0x1264972589524cc10e4d9360d634cd22e030,0x4b9,0x53b,0x53b,0x4d131cd9360d6350d3348c4308c02fc33,0x12ec973a8d033ccd330ca324c8310c2300bf,0x53b,0x53b,0x53b,0x53b],
[0x4fe3ccb2,0x4b7,0x4fc,0x1051142a8a92a0a7298a5290a3,0x103cbb1785d1705b1685916057,0x1051162ecc630cbd2f107310c2300bf,0x103c57420a31745c1685916117,0x50931c5a30c59160572f4bc2eca41785d1705b310c2300bf,0x519,0x507,0x45a43c594310a4205815ca61751b4450e41cbf,0x10700f4811f4551d4711442d1829d164791b46517,0x517,0x105c14434c7318c52f4c32f0bb15cbe310c2300bf,0x4c0,0x507],
[0x4a62950f4310a28c592a11e4450e41cc2,0x103d1f4591c4551430d1e46d1945d0e,0x10510f168aa2a0a7298a528cc4,0x4a5470a428c5b4591545110314aa2a4a829ca64791b46517,0x507,0x4bf,0x50f2f10c42d0a420bb318c530cbd4491143907310c2300bf,0x511,0x517,0x117114318bc2ed1945d12310c2300bf,0x51c4350c459154510a4250f4791b465174491143907,0x1484f32c0af2b8ad2b0ab1c8711c06f1b86d,0x10105f3d4ad2ac114b122,0x11b4711c01a41cf6340cf338cd330ca324c8,0x4711c06f3d46e3cc6d1c81e06d2e324f63ecfa3e4f43f4fc3e0f7,0x14306d],
[0x417014ad2b0ab2b8cb068164c0fb340cf338cd330ca324c8,0x46e3cc5f2c0af2b8ad4c528330f63ecfa3e4f43f4fc3e0f7,0x12c0af2b8ad2b0ab06c114a92849d264952448d22,0x101404008ad1bcf5180f3059324a8f63d0fb3e8f93f4fc3e0f7,0x12b813069324c5304bd2e4b52c4ad11,0x14d0ff34861,0x1400d2,0x14d8d3,0x5373fcd4,0x14d101,0x50234861,0x50334862,0x14e0ff36064,0x53441065,0x53441466,0x5393fc67],
[0x134868,0x14d10634869,0x14d06a,0x476,0x476,0x476,0x476,0x476,0x51a3b92106c114a92849d264952448d22,0x476,0x476,0x14a074,0x14d075,0x476,0x477,0x5294811f3b91c3b516450f23c4f03bd1e46d1945c79],
[0x47a,0x47b,0x47c,0x13c93348116075394e1374d9354d11e46d1945c7d,0x51c4592147c1b4a92849d26491224791945c7e,0x4da,0x4e0,0x47f,0x1621875f185611745cd795e17f5f98a6258660d82605805f57b5e9775d975,0x15ad6a5755c59d665956458d5b5853b5bd6e5b56c5a5685896057d5e56959,0x5ac6ac761f07b1e8776d1b36c9b16c1af6b9ad6a9a96a1a7699a5691a3,0x4060b02b0a8290a02709825,0x415288a12809f2789d2709b,0x44410d496d55755153549515414f5394d5314b529bb,0x5b9,0x126c2511043104400ad3c6dd8f525bc],
[0x1689a16819f6799d6719b6699966197659955f97159141]
]
def childrenAt (i : Nat) : List Nat := unpack 10 64 ((lookupBlock dependencies i).getD 1)
def traces : Blocks Nat := [
[0x73da3cf7fbdefe739f,0x73da3cf7fbdefe739f,0x73da3cf7fbdefe739f,0x73da3cf7fbdefe739f,0x73da3cf7fbdefe739f,0x73da3cf7fbdefe739f,1,1,1,1,1,1,1,1,1,1],
[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0x1b4f6aa0f476bde6f54e5af7df],
[0x369e3bdfa7f7d63a4f3f99bc7bf6f,0x1def47eaaa5a86d0abde7ed78f7f7f,0xf27a951727bf1d33fd623da3b7f7f7f,0x1ccf6aa5690ef0ab479a3b7f7f7f,0x3bf26d06d4d379fccdea8edfdf,0xc3cd4ac23bdef33d5bc7bf6f,0x678ea3aff1d337f3bf9f,1,0x67f090e616ea6d1e6fd3bf6f,0x1def47eaaa5a86d0abde7ed78f7f7f,1,0xcff69eeda877a5cde7a85da8fb78e7e7f,1,0x678ea3ad98b6f79bf9dfff,1,1],
[1,1,1,1,1,1,1,1,0x125c7f6cf4c796e2afd3bf9f,0x1a718ab0c09edbc7bf9f,1,1,1,1,1,1],
[0xc22496a6c23bdef33d5bc7bf6f,0x34e316b255573ef79bc7bf9f,1,0x678aae667d4b11cd1daf7df,0xd04fd554eda95a39ef79bc7bf6f,1,1,0x3c9f1546aa7b9253df553b5fccfeffdf,1,1,1,1,1,1,1,1],
[1,1,1,1,1,1,1,0x1b4f6aa0f476bde6f54e5af7df,0xe7540bd5a7337beffde39f,0x77fb6a1ef2e661769fa5bf378f7f7f,0x36bdb4567aaa95399bdf7f7f,1,1,0x3bf26d06d4d379fccdea8edfdf,1,1],
[1,1,1,0x39bd321dfeca9711ffcd1daf7dfcdeedf9f,1,1,1,1,1,1,1,1,1,0x185b156f54872c5daf54e67fbf6f,0xd8921b73ea0f7bb7f67f3378f7f7f,0x37b24f76233aa57bed06d3db78e7f7f],
[0x6df6a3de8381279d43654399ee7bdf7f3f6f,0x1a39eeda877d4af7bb156f79bc7bf6f,0x13b7c9bc79bdea836bf4efe7f7f,1,1,1,0xfced2387bbcd1c841ab9d13713b6a9502920695ca5e77556838f2f0597d0d117d56fcdb7b3470ba85cdee584028ddaf38882e2a539b3ed0516c1df660d551ee9a5af7cbabf5d9aeed4081712e016cf86846e149e12eac6701ee0827f749c530f9d26e575ef526f25ef6099759b701c45d5e2a7d5bc3f6c13d1c5206015135877b8bb7b44f3df21e65322e3772bbc1c7976842c9a7eb8b0ad7ac2cc3a9c8c18f8ed5b81c56cb639727a95e952bc70769b8fd215af01ee6ed0dfd04adcc7d2523abb72692b73b4beb0f831d4da58817b9b685b48a3bafbd06b1cde83bf9fbbda43b795bf6b6b6965cf3fe793cea7fbf173dbfbbf7fb3f7edbc27111e0f3beeffadecffbe11cc21e3d1df8,0x54e6171693486c3df08588c8ef9196a2b36c7c0e66ee73b60636973d0739865725903566c3750862d839b330b0eef70d7291164c0c0463d192467a71ce615c2d296c58fc5329edc4d770fe46099353b975a93f953f875539570639bb8a7b70e45103aead0d5146320d55c6b8000dccaaa91f28c7ba86c7716291342e184e6d5d8efb9f4f2dbe11f1006f51e635e2ff25777bab9080a91773eaf5466e54a597aa2f215634a37fee58fca343cb9056cf170672fa038d1f25d29d12efb50ba65436c81dfc59596d7b6ffb46ddcacfc47cf7be653a97e69b260aa95fe0a291a40ef8da88f7d273cf799ef229cfdeffbdbeffece7fd1f9f,1,0xfb3e6b7bfb3fd055a1edfa38b9eed3e7ed89ef3f7fd9cffbdedf7f88b5be3bdf8,0x126792c4faf6d7db32c17d1ed2d1065fc7427996b5be4b3963224b02c99267f7ed1e7bfdef7f7ce7d88fc67ef6fa18ab60577e2237f,0xfa7f5d565e047715b9c234863c899025a96aac101abfeedac933e49dc766926ea0a2cbdc2c7d1d594348938f6fdcf79e2ba2b62b37ee37db776a902128f725d3b44904d6e81c3531bfc4ffebe3fd69713fbb76fc36ec0adc9dfbdf8949cf3def3dee29cfdeffbd3effece7fd1f6f,0x24c09d9f787ffad8773b9f79dfade76d9aec856ed508ed5c37b3cfc1dd3c2ccda27481fadf19f87f615747befbed43dd93491267c96a21ed93bd77f704e407ca578832a2d08e40049d277c9b937fb4f9fccf799fbf6effba4b8a056ffe27bbeeffadecffbc170b63d1df8,1,1,0x1f125654c5305843611b4db44a1244e10f1739111efb09fea7efeffbdeb67e227b7c02e333ddb7b7dbbdfcef9f],
[1,1,0x9a4a967c573637461d56c66c6200602a9b16e08daa65bb56e544e7bf6ecac7c838d0082e6a2e0d32b681a1cdd7c6101eca240da3678612b87251c6a729f46d02b7a1505a5b6c7d365bf3684005a6d496bda1dc425d87e5bfc48e02de7bfc1f812b88ee9a754951e285668710c4237950384bed46f02adb83bc4e7b2dd4faf91e1da0b04b71a8b26b2b3e92ed6bf7d0db792eb7b1c39a8a4727abc4406927fe6793c059e05103ea247b363096d87055bfc45dfbb116f6a23bfdf8dfe16e616ff87dfb279b51fe7e3def673fef77bfe,1,0x124f0a25ca94402fc9712c0adc9df258159a4be2df0bc85b247fbf4f0af5cc99a7e20f7e805dbe23ddf8,0x3c79a9ac86dab9bcf57bcde3df,1,1,0xe2696f7db2e86d6fc55ac3d5bf739650f2b519e8a3fbd817bfad0bcb1986bd8c5b2746584bcfef3dda7cfdbb36e7dfc83d12adbe87957b63c2128b3fdfdffc1590577ddff7d153c4f0bec21e3d1df8,1,0x1d87c5629ee3027ed8b4676b822bd0c1102cb57e2d0956f7abf6b03f6b7efdb64f740770aec2a37ca4cfdddb9ead9fcf593f9e1fb7f7f6da43296e52ed6f88ce7e337b67f27a3cf154e6f476bdf7e3f7f8,0x24c21449c9df246f0b6bb1dff648cffb7857b2c99a7e20f7e805dbe23ddf8,1,0x24c09d9f787ffad8773b9f79dfade76d9aec856ed508ed5c37b3cfc1dd3c2ccda27481fadf19f87f615747befbed43dd93491267c96a21ed93bd77f704e407ca578832a2d08e40049d277c9b937fb4f9fccf799fbf6effba4b8a056ffe27bbeeffadecffbc170b63d1df8,0xc6113fc4661932589fec9d277c91744133f1ede15ee8a511ecf93de27bbfe,0x3feaf78aa39ef1b4fe4f78f6f79f],
[1,1,1,1,0x1b6a567a84066f54e5af7df,0x3faaebc559eaf1edef3fdf,0x1dfedaaeb7bb7f67f3378f7f7f,1,0x6724dbddb972d08e6f5450bdfedfdf,1,0x3bf26d06d4d379fccdea8edfdf,0x391b6ea6cf5c799e2afd3bf6f,0xea3acf6f1d337f3bf9f,1,1,1],
[1,1,1,0x1dfedcb99bd126f14c799a3def7df,1,0x1cbfe9fc9bc7999eaf1edeedfdf,0xd8921b7de5ccc2f79fa6ff9bc7bf6f,0x1856f7bb31e667f2dfd6239a3def7df,0x397fd37e498e999eaf1edeedfdf,1,1,0xd95367a54dbc73c5b4e5af7df,0xdbf7bc6c7ed63a4f3f99bc7bf6f,0x1b51efc5316aad330f2d78f7f7f,0x3d9fc9e11c926d070bdcff6bc7bf6f,0x1a0927bea6d21de8ed08e6fe77f7f],
[0x79362a836a358bde7f3378f7edf9f,1,0x692b1fbb72561e5a7f37bc7bf9f,1,1,0x345d8159cfb17edfeef5de888267c9042749df213725bfd75de,1,0x30aeadc519c5c39da89d0eda7723e83bb511b8f2f2dd8ed91d38e9698db2c580b40806e7b7446d6c645307380d275586951479294d479aaed6db2e6931dec14a6b0c9e2726bce71fe08ca1f7a73e4d178ade37bf69771d58f5769036fad643cdb78236ddab63b7246ae688c501e77c8ec718f8ff2b1235f3481b50c73cbaa0cca6a98c5c7581e07fb4412d8eff91ea4af07a98b4a53ab3cda5c781957452f18af7dd8ad84b57643888e3ef2b55176f824ddb5b7a5562b210e8ad14a6c78b4b6948d15c95bbf7a56d3f7d2b738685948a7009e47bbf4b6c10adf0fd7c2d7d7bd6fb51105f67bf444588a05c02ff7ffeefdf,1,0x1d98320310ec70e022e3f2d015284d0861a8002b60eec0276cfd0ee360c388eb7fe6311ce4635a5e085090944271a2aec2279bbec8078e1b96cbc8318eff99399d35aba4a8aced786b62be927815e75a98710d575f3cc1d5a2b6c70ea5e74ea65515daa958a178ce9175132b04ad9f25d04bccfe22f0047e2dbf5db257a65c3d56ea4ba9dd67a30977e515f80a2d85a22b30e59a405b389c0368e7891e34a94fdadad8fb55d73da3cf7fbdefe734985bfff8ef1810befbbfef5a8a05dbe23d9f8,0xdd75db82eeb77e7bba7abbdeefbbfef4fe9fef69223d16f,0x1b6a567a84066f54e5af7df,1,0x1cbfe9fc9bc7999eaf1edeedfdf,1,0xd9ea99711712953cff3bae9e744bf3fa16e7f87e5162a6f96c43e36c4ae2dff2e7049e1bb0925f58fc383dfb473f17de4e7b7e6d47b9dbb717be7e227b73fde2a8de2af1ec23bdee7bfdfe2d6f8],
[0xf60e01538a6e349c2ad94382ed280e33b465a36ffd529e05c1c6dbd56800c5005093c1c37bab033959ba9ed1eba0b63c58ba9db6a1f48bdbe7fabc57cd4858ea1d9baad870522134f237ce30192a00cde3dffcff73df,1,0x1b474a5dbdfdca7d501f83b5eb2c3f2838f717da3dfbfdef27befb89e8edd3b7e343145de4e3722dcf823dfb7c7bf7ff673fe,0x1a36295079eac239847ef7df,0x1b6ea0fad6f76b7defdb77ccf6ef63b669f0680b87a81c4f7e9a760c2dbd7a42c0fcb291840e4f5d2d9ed7854a4eb00867f94bed28452dc4db7e47da16a22ddaf0f4e6fc74fbd51e7fbf1f1df,1,0xcf7fede2a8d62f79fcb5ea8f3fdf,1,0x1824e1341da6519ab63263b087be5b67df7f8a96256b957e5418df32d5827489da2dcf919640a3e38b7c9ffb0a7b1b7f8c7ee80fa77cb2ca3947f53c5fcf6f814e7b54a78c46ff9fe2ff7bddbffbdfecfdf,1,1,1,1,1,1,1],
[1,0x7507f541f8ab4e66f7df,1,0xf60e01538a6e349c2ad94382ed280e33b465a36ffd529e05c1c6dbd56800c5005093c1c37bab033959ba9ed1eba0b63c58ba9db6a1f48bdbe7fabc57cd4858ea1d9baad870522134f237ce30192a00cde3dffcff73df,1,1,1,0x1cbfe9fc9bc7999eaf1edeedfdf,1,1,0x1f467fdbee77f4d3c7b154d939fbfa87dd54c53b7c45b3f0c9b654e168273dfbd3fc7f7e333ddb7b7dbbdfcef9f,1,0x1834952adf989d2eab7a94a6d9b1fdc01dcabc69ff2a915203102f92f226c5685575546ea959ce688e95621f7be266cc01d37be6b773f8671b49afefb479ebb36e7e7598db3518a8cd8d58d9c2763c9bc35e1f14853d18a338c57e17aaadcd2bc016754657db5af1be01615c78e142ab44754f7ccab653faaa1736b5f600d31397b5bb0761919eeaa034342b81c5c1c2728ee3ee438c0af8254dc1583ef416ff0352b6f85a0bcfc426dbffc10fc22d6c9389ee2f70b862df0567d13effe6d0af673fef77bfe,0x1d87c5629ee3027ed8b4676b822bd0c1102cb57e2d0956f7abf6b03f6b7efdb64f740770aec2a37ca4cfdddb9ead9fcf593f9e1fb7f7f6da43296e52ed6f88ce7e337b67f27a3cf154e6f476bdf7e3f7f8,0x24213005927ef920919f8de02d763fd93de27ad0bde15ecf17e805dbe23ddf8,1],
[0x387912d6558fcc6d3d8e1d1eae5bfbcfffb02a3fe6f859c167215490bc96e32b2edfbf7a11fbeffb687b51f7a32b2ed0f337b797fbfc80ff11271452d7b6c413b49909beffd9ee7b67e7cf7fb6ef93dbff892903cb7b3feefbbfef055a11cc21e3d1df8,0x622309c1799ee2e8885c12c4cf909d277c911ecffb7857bb3d9a7e27bbfe,1,0xefb9fbe899fb85e6151db96425d6fb88425a8f7ef922c0ac925f16f27bc4f5a173c2bd7717e805dbe23ddf8,0x3c79a9ac86dab9bcf57bcde3df,1,0x1258fd527fecfdffbde7dcf3ce0b25be8c849ff20b8ee038fda704fa476542e7f5bfcd2981ef1bc2fbc024eb48a4bdecd2e70b76efef3eff19042088f44f77ddbf64873e4ef933c5c466f7df9ffd1feeffbc170b63d1df8,0x39a5cdef546f1019a3b5e3df,1,0xf2567bd534b4fe66f1efcff9f,1,1,1,0x185b156f54872c5daf54e67fbf6f,0x33926c2fa7e399fcb5ea9ccff7f7f,1],
[0x19ef5a83c3cb316def378f7e7f,0x39bd31547f46f1019a3b5e3df,0xf2577bd51ba94fe66f1efdbe7f,0x4edd1efab4cb21caa7d8477bdf7edf9f,1,1,1,0x13b59f1f79ff47a37f8b42a3b1df88567c9ef7adfebbd745de8,0x7dbc2893efa83b558efedf8bf5171ef6f56f39ff12d49afbb7fc4f08f7e23d1685da16426e4effbde24fe4f44137f,1,1,1,0x345d271f1b03173308f32c37166570dc9ecf1883337788e636f473ba8756a2c77c1db44ca6c457e47cdc1b41a1c22f9ab32d9335bef803d6dfdc4cade5dab5429f2e1f4ae01b465b28471952361e5f83ecc61b45458d5c784ae412c0109ab93b426f8a8f1aba73df364e06170dcb6fc8e152988ddcd131f7b0ac15eb762a79489d036aa146d2dd195ded263f78a6e7694c61562d2bd4d2ed82abbc4344625740f3935357f7f4aba0500cae496f2a5a9226a0e12abe859fdca1ef45fc8f6e235492dcded52fff1ddbad82ad010bde2ab10111d90ead556bfb413b9d74a5e0298aeb015d549db49d5b9aa401b957e9a15bed927f8320f09e136e0a5d1e1dbb6f0b020430aede1e16aff91f6b0f88eedb9ef3867f3defc2d047d7a94fc3dffbbfdffc2df1f19f8,0x2421320aef7c848824233c2a2d16f8bdb77a23d9f,0x1efef7bb6a5611c927bff611b5efbfff9f,1],
[1,1,1,1,1,1,1,0xf5eb027ec8f03fed52d9fe50fa4fb7006f76d4f7c6c7ea75af06e01ad2ed3ca9f2f6e78aa550d9b6acf2322033cff9ed1e7fdf78bc82e2d16f954cf476a3de7abd507b45f9f8,0xe7540bd5a7337beffde39f,1,0x1a5ca409ed62da3b5efbf9f,1,0xea1650066f7dfb5e39f,1,0xefdea4b22be9dbce7edd1f5e5ffae9d8ff94ee76ae78bde8f21529cb6a8245d6fb8cf1abcc882b93cb55802288c870b43e92144e97ab8b9f129eda3f0f6a39e7f37fed399bc417f1df8,0x61e5010ccfe7de3df],
[1,0x3d3b559e10a87a5a7c2a361e6e00daa9554de0e556ac07381cdca7edbd0dcb793dd57f6deb603dae1cf71babd552b62c28d0678552951d5790e43d4cf59a3efd8a143deac07569fedce6add644b7ad0a54fc78ab7ab08fd399a3059a7fdf,0xf7bc9e7e5f565e7bfb85e9454fdb45a4aff25b1f7fede5b153d5ef37b85111b7c67e3bf1ec749c15605fa3ddf,1,0xf550724dd4d62ed7aa73bf9f,1,0x3d621e153d584737beffde39f,0x7b9a3e94bcea6b0afd3ee1e78d553fb7ab206a0e03c4bc7b1581fb59fb5f2f37ba2bb0acfe1f8dda9eac16fa31a424fe3bbc87cfe4a5dadf11be5bedfe93cf016a00cdefbf1f9f8,1,0x65e6556fd4610f4b4d981f0aaae1f64a76c560a6e067a685f5572038e3549756a131695745829e8d121d25b100ab00a20742b60e8f203cd5b78e622a739580f481c55e03ad1e7b57884f0fbe0216cf0ec5b3c01159fe9a7fdf,1,0x627c6a5516f6e6076c627a3df336f347d1f793b7d1b7e44f2f4814a15222d5723bfbfc5167c17e0ab7bbfe,0xc3ca40e3cf9fccde3df,1,0x33e7476f20f3ffbbb5201f2076dcfa96f47de2f7d4fafef37ee7197954e7ef9ae313fe72c3c3a5a16e26c21d0169d0815bb00c571d3e3572f5c55eb8aa737a733e0bf056f1df8,0x1879481c79bff616defbf9f],
[1,0x6df9e502833fe67e99bc7bf6f,1,1,1,1,1,0xe5eab75aaa2f722c52b198508fc10472c1572d534a4380aaf852292f615fc0e2ff7a30584361739a17f7bfefffa9db3fbf68e7a2fbdfde7b7c7256cfeed0bfa3b7f67f337a85cff1fdf,1,1,1,1,1,1,1,1],
[1,1,1,0x3d541c937569f7aa0e6f7df,1,1,0x65e6556fd4610f4b4d981f0aaae1f64a76c560a6e067a685f5572038e3549756a131695745829e8d121d25b100ab00a20742b60e8f203cd5b78e622a739580f481c55e03ad1e7b57884f0fbe0216cf0ec5b3c01159fe9a7fdf,1,1,1,0x82bd6026f19163445d035db9fa18e18f3f5f547cffa87c7d636bde1d2cb9fb4751a765243cc7d7f3d2a7b23c542aac2a7f4c44b125114e9a62f72f34d30c2b06d699a6efcdfbff993c26bcc1ad10cab6b1f65db02ad62729643d03320c57083d00b534cbc7a0a38f8c81d9fb8b6419472d61dbcb43f5ff51f530740fd6d535bf75c66b8fdf0b4d7c76652767f97b5d13f7ed8e1cc056c8b4c41d49a851fb1ffd06345a2ab3f057dfbabff38d093dec4a93897ac45be3d37bc5e218faaf7eb3f067fbe31a196ebbc16363d270f2f11044477e0cb7fafa98634cd5f7f1a7f30ca4cdf427ff7bd5eebae33747ef908416596551433eddefec,0x19ebc1871a3698fa0694e76a62d387c4ce32b4b4a3e7da5255161f6f6e68bb9788ea5276425eb73bf5fcf9439d8e1e482e6fac0a7104479b72fcbd68b1512df175b7720af5d65642bc1eb07eea3af5f5a0feb1e82ee35e5af94aeffd4bb5f19affe97baf56922ba07e8bf5af441b5ef85a1dd35f1d9949d9ff5ee742fefdb1da6028bdfa1b3f367fbe6849ef0821b1f6439d30da43f63ff31dacfa4bb4c2efcc3ff3a926845965c4a927edb7c7acb04b2d7797f49c3cbfbde889a223bf15cbefe34fe65bda5a688c329307d09fe596532e2109ba3f7c514551433eddefec,1,0xfcea19e857dbd2dcb8fde7413f95c59c1a682e5494b50fc3a91c29795fb134c04b4a8f438f9237a792d897d9131cb6b7f046d60862c767179c1c3e19da684b7068816743d6d2ef3ef108417a6eb5b8edeb575b4433a70516382578f88a2b2ab6cbb62696e57bb48bee76c170645cd5df1e3b36dedccd707520fad356a3f75a96901d3a821d23e7556711a28487508de08eec63e90188d5028e55abfcd59f64e63358c41a92cc915ad5c6bb2e3558c6b9468da1a04bba0f554524da98cd9506e916fa843d18359af7666af57d32a7438db3c72874772874413e9c7d31ddd10400e92e33493de77dd23165ffb53634611c82e770c18f451fde68fe4716f45816ed2ce7a41ccb20b72312758afa1e539c43d18b679fb111b69093ad5b5be375620ebac1ab770ff4581674e88e0fa3f3b6170044e8f5559847f0ac2f36bc78de66d53592cf68e5cf85a75d86f3976ecd40081b57db901cf6acb102769e5add67eb611238d8b4364ee4e96346d0f363bddf2933f6aa975a006d3df8d286b749afbba728d19b1c5691589573859c4fc0d82349574801c73572572dddbc81a2d331f19934c58e50e01ac849f77cded7a96dc00ded2809191cac9aa3d63d58daf7dd6e3353d1f1d336678e4c2f5fdbd32e689453349d5d26321f8f0522c705682d98b0712367959678ac29ecfa1716a1d2d3ba57b14ba4b234c1f6d428a8310a2cfe00fa3b9f4851f6bc3c514bc34a24d8cf316cc09da11191b979612a62bf1744c6e52facb2fd09d973a9a218d50f5a1e220d0c56836c692cad482a5aa1451668b93e630c31d5ebd7514d8b623e66b5ddf17b8d6c2cdfae9c2cb1d675151663a6f51326ccd2559c1753e9c739c33337046e731a675b981d18d190b9097b8a8b85493c423d3097b47c1aa97a618ebdf75a008cc97cf1bd8fac5b0e685596f2993b5574682c456b4e877e3455acfd88b2c79a3ed1fc4578233b7d1e0841556759270018d648ace555222268d3c8a9706655527161d388e762ad11a8dea8e68c23bf3587a3a3e42a045749b50fa560d73c935079c598936601f3e79cd6ecf2de6a9b2510c8a9b69588efd382a587bad01dea5ebebdff5edd8e7d347c46ae97cb5d8b57b35bbe23203a50ad96bdf45c49c7086bde6871eba57ac2a4198abf08ec72e801d3517c3acd1283a52feee45d614cdc48aee8721ad50fa6d388de2275ad592d59017ba7ea0dc8d8cadac259e3e3fa7f3783872398daa68bec551dd68a883af54d635f538066d449742877139b84b2b319c7a08bd29f99e323fb80d74d6b466748d7b6e08c6b122d3374f6b7a65dd7904567114c3162b56d38827f6929d349c21697a606458e50d8cb584b2b71a1d8828cd45ba92bf011a82b1c58cdb5469799f835b5122b267595916bb69338e38d5ecb0ee1f16bb37d8ebf144eec2e7eeb4cd355852da68c8859b8ed18a800057e02363f5532842331a5a64123ca02bd07e676cd5241a036ed376a8c58ea707deaa6837e49f179b8a63e3a85297dd5071c50178201bca6a3b1c789ed4f553695993ebc82633426512dedd5d4eb058488d4dd518bcb34eab7146d4508d9fceb13a66f278f8bc190fb5ae2c94db0256365dbc0875a8a4ab54b35e6351ab749b6af068b532339a9dad68ed7b96baaa76c253923a2b9ef3e6228f4eaa8d685ea486318fc0dc100da73ba277a320d563f9c2e6db86724d3dcdc68598a974edd46d1ad2dd7cf3871a8e43bf40f205cc136e15ac8158ffb5e4b572c6a4edbe0ac8f405d791c686b2f3baa8f94894ccfd4fe3d6c7a84d4c624c7096b69197909dee1643a8c47e307927fa82f9f31f3cab58725981ad79ab69ada62e87487c4a0d7f68fb8d0dc25da72d65e919bae33d4325d95c9a7db0db71fdeb1ad2f1536a6e0f1b676114ccf34a82a461983b83867e636d4785b1b2286eb1e84126078664d8ddc133e1a40f831f0ce3e4ae3b6357c50667fb9e7de3c47a20ddd47b36952bdc3e50b1588e5acb27d34d0d1cbcf95792fdf0e6523cca831d076c0d97c74747dff7ddc4e9ba2d1fd5f1a8e5e0886222cddd9a3e9c58f037c700b2afce0e45e1a1ae66cd564b0e956c369614c6ed7b8964e8729983688dec6856ecf23e4c77773034e20b0aeeaecbac3b8d3760acbfb39fbf9a9b35cb1ee080b0362a87af1a935402481a73adeede1c4ea2db1c80a707cac49ffa58e72973d18925578e873949f159834898cebb76ba33aedfc38f373c87c60739d5a2cdcf34b6d3063eddc14db1f1b0ff2d9fc74ab6b7e5f1ea167136878f908707325db436d39a5f9ef25cc49efca76f44cbd7cccf836ad8bfbb9066162972efefae1eb9535879015dc56d116c15ddab6bb59f2e4cddbb9da297a132e0a1da5a6d3e9a440765f86134f849286d2297693f4d3e2fd0d4692f1757df124bfcf9c8c37e565a9fd4d9400ee5ecbb7f8d3cfc143255a31e2a6f476a3cde3dfdffc5cb97b7973b73f9750bb490d3cffa8a22266982ffea172ed3f3f7be5cbe7bf1f19f,0xfa22f67435f8af1df38ed9dfd874b2cb5f667e202f04b884166145830c8186194,1],
[0xc2e9cf447213b5f1df85b5f885227f8210974c34d345088d9df89659453ab9c744064172e5e0,0xe4a5f68c2f1fb27b2da49a9747fbefe27626fbf2213269a6f9ffc424c6804bd2f8cb7f98af7a097519222eefc41e9a6efccc5cbe24c28a2f8f674417b7c7abd7f02f3e4217145985,0xcb2ee69ef12e28f2ae6776b9a178ae08f582b8dbe5a2e5225c00c2e8ef082935d6f3d6d3869826b9582166145965b7565d4a166816def3486faed2dccef72cd6c20a447536ca9552f072cd714c0f98135da9ae9ae977dc41bbac3107319659bf7e625d6436ef8e083cb58dd3e4edd86de7bf3dafdcb8747d9fa81af7294b6043df17299fb1a6b7d4b8897be74a287e6966efcb45b1df815fc7eeefdd6badf75d99eee8ba22ecff119ea3c482789e,0x12ea6c2e5c93dd75201a2e5d424b9466793893e06cbb0eae33b298005b06ae298d1621f361cff1c43701bcee50a865740a01b7cca1e5c7a9dac46bb543b0fb88a7eeceaf6c26add74c2e536efb70fe433f5e763fa29cb4de631054e603a03ecc3e3a6c50aea561b48761d8b6894171d0961864379a6cdeff2e0804f112b860dc2141d00449a0837dfce80eea5dc2f5ebd720920985e499739c04efcc34d3380e67dbd519faa2350efa377c6806b7f5445d95f3e74b5ce3811d82815dbc4aa517c1a2d0385eb6803b8e3885fc1a85c11dfee52ecfd17dbbbed5d40ebbec6867c5386a1802ebe60ef97df39fbbb9ef8a30c7125b882cc31c3106187b7c62b5f69fba95bc62118b32dbdbceb1ddf2137cfdf53e8,1,0x15968001f9cbcb15dbc5f815ad00caeb5ad56eb02b5a1da6595ad0eb6da5448d5b6d625ab56d0e4ae6a21204f0352ceb086ea2e897e9ade9234fadee1a7f1b5e9f5c7f34c63c7db5b1143fa7eed548d7bcd7e6dd0a63c17ae930e3b07e4bdf45336aeeebdeba3a436d8ae672543a0fc580dc74d6785d7e9b3c8e5c2861968d1618c8f3bb38d277be1cf8b55d5d9ebbfcc2b4e036990615ce6041045ad7a79084c74e1b72a7f18393f0d1a9d25c68b4a77d39e6e093de78628a2cd75d74b030c31d15e0d9b9fd6ae11cf112f1685467e2364fb27fd9b37d9bfec95d5d88e8fb0ee709aeb59bca0aeb82551a6966875c085eabedf5f5397b1b7738d711e8d31038da0f9843b667a6234f9ea07afabc3d8443365cc550f21e5b518eaa4a50fa11dfaf7d4719fae6d475322f611a95f5a7d0803619fea627424a0754444c60bd4dfa9867a8d328f8f780ed14e0ed6de6e33412c66fce161694f7c3599ce89bc19b8389ca0e2bc7001f68e7dcd6653f9503089942020eeaa00026fae8926eae08fdb33ad89892d95e36a9ffb70a4e8a4e7c4e892792d81d0e1af4fade8bafbdc815b66a93ba94f175d6d31e0661c6ebf127c17684335bc3ef58dfadc5d642d4a0d943abc61239d49c11a475a9be2eef76a63e68655a46ab23a1e5745977b75ca6c54e1cd5bc1ceebc72e97163b485c8f1da65041bf88b1b5001d5acd7b0c04da278a4a71d0652a2bb43f0e1f29e8e2c2b0a1f2a194913470407cd4632b87a1d2388b6add0745119b86ef1a4bdc29ffd0d5ce12b8ae0746b476f9a3e9fed2e60bdca51d6a3bc7b737063326594d7a3bf3a7a7363b26b05e034ca7f19e08ad9bf22e4deb3d589082d0fc736859bfbe493ae8e61f8c3f8be1901c7ef243d1d62486a962b2686541331eb6dad2daea6978198d1e9e0634db9694a9d031df5c5104749ada1445eddaa7b721b9e965a2f6cd976b07f45e60e032547458dad3566b4fbed1f34a198e5c57782480280f26d6adb0ee0b32a69f28b209db2e3fdcd598c38215f94337f710144b1ac45a9e5fbc220e09d4d2356a710dd5507aacf52334acbffaad6738bb5b8038b1aa3820c964b7119692d7785a5a2e3115b6c687cb54ed9e6b35f6b70e7e6b9efe54f6640b96b6cbf83ee4cb25787416152d191ddc781423376d7a55550b99041ebb5327e78e87987f79a14a74744708db481a0d51a8133371604095243f69454207667c2321c7b6eac8aafd9b1a834753d571f9964f8b81a656155894d5c4ed32ac39e4ef7d0b358e5c7dd42c0e755593ee26ed8209fca1ee10cb30038bbf203606feae1acb71c1733b51442bb9d1176a05323e4870b0428d32c55682160bef139fc074f2c16d22b3c527537f820814cdb65a5bf2625e083ea1a9dd48ed6dee76fd74df7c10cc9ed89b630e0f36d7b7c6f67494de3fbccd9bfb226a67d453b3da9e47f794effbf7186a953959d45a50adb07ee3a32bc26d0a3720c113a8f9d5b7bb7ab56af0c07a0dedb4cff07a259985129da80e3dd5f16d2d3b2ea76655d2be04747f18642e3eefddbe86c550817de4375fe7233fef40329d0efddb6a46840d3d69efd069dd25e55db2db27bdadf6a0542879647539ed9feef09dbbf3eebefc5e8adfbde9ede7fd9fc7efef7efc52f69dfd1d1d1cccc28ce98c5fbe5262ccc999f69cf7be5cb996fff,0x1e4f65da7b64d172ebae8091e44fc64478a5c4104833a76cc64c530bf7c5f827f89a604e0cf8b2cb2c0d110b805dbfde2e71d5ce,0xcd20de0428c75bf215eefdf9a6b7173095343c8cab8925f625632db795b6709e5be5ba6df7f1852cfdd74c34d34c30d35c96d52b71d73df3e162dd9bbbe7126267c97109625a17d277c84389bfdf53e8,0x1f5a9f1065da59eabf4af3a2c918104465290f90522bf5e71f42af7d89fd2c0a2c5306450dc6914ee68df5cb86a9d4400e6b66fde3c23a581b229c359855e4f44c1186e398e8ab3d0acbd290ba642093311b96caab31ff478232793698ea5d9b5a441b506849ad9bc33ac29ac99cfa7004c4a0415a69ac35c799ebad59a1975990a9434b7a18c8a851d17ed62e1d378a9598070da38541d68ec5526fcb3c2fbdbe290e94a23ba22fa52449f5974bf442af1e8aad9a3d0d4faa09ae6452246b0c0e6ac3631d6d69a50ff247945ba550d0f37764f0bfd7d847a57afa89f1706c6b4ea28f95ab71e3efbdf6b633a595809475c0bc411fe80259d43a60e6989d00386ac1005b8091baf66cc94f9b30018eeb129e87c75ab126e98950150408f4e1acf52f368b97336b04426078ec5b05fa0fb017e8d664c0e98bc60b74c1e6ecd743383c19fb368c33a8dc8ca9bcb794b5a9baa95a958d039c426f071ade873a3cd9a638920a2fa09d8baeb6b8434a4a9646abd12a70e4566d6a883a38de48cbad9490fa2ee52bdebc2ab7cc590a64fc5c0b811efacdd299ab2aaf6ef2207565f4eabfc7fe6e379dbf33dbaa65ee935ebeb689232b13881e8ec337554e66ddb695ed676901d70a2ca9e99fa9496b4f4cb34b152f3eb13f4724fd0fe9462feb3dd4c7ec69ba240744bc05e57f4614bf16714f4a45b58889d7b0553abd75f189ff46f0086c59b384199457334be1d51cbf77e38c16c6a6de0eb259f7ef7e35438ab54b8467d1b943f04e699ab9874d186348adf1a2de8d8e1f1713a7e36be27ef1e58d33496335a4530c986663fb31a4a73e04e3f2d3324c9e17d33b2ecceda8a4b9a6c2b670dd59c6671c03aa7296183313aa072679fc55ab6ab4ddbe3899eb63b8611b753a8dba17c23ed9a6f57f690b7f8fecfddb58f63b69d8fa70a03633b82aa661126cdd5bac556beb8a89fd78455ab804a1b84655334616bf9675ed567278662726df4cd30ecce454fb9fb739acb54ddcdd9b0d159ee259205d0ebc673eeea9d78654b0b152b91e591c9deb8daa5876cfb7c1cfda49d994f924b3a9b51cb5d35b7c03abf563a0267939fcc8ed26011572265dbf97d512f7252810221e7ebc0e0d5d2cbfe4ac1c85855591d9f9b7256e40fe894c1d69858377eb973f6e492c654cff62bb233c729a946186153661854d99f16558eee02bd52572c1981f5179e75c0196aa87694bb19a698630133b16455abb06d4c0d02a81b046b202d94fae398ebed94809659727e2e06ca07feb8e85738bbc2fa2f713ceaee7f2052b15caa162e4dbc517674adc77e3d6cd0fd454a6f8aa2d7da14e567c509745e97defdfb0adeeab1e8da45514396a63eccfecdfe7f9bbc0fd0e5774a1856c494c953785e1a3b5149d8a12c564f58bc3aa9174b29aae9b28a273a8338666f853c490fb209c8162689ffc9c9f4b3ad268b93f12a9784cbf7f1fbfebecffbc4567dff90327ff107e1df83d49fc8426a01b32753f4445d75d2a8a2993dfd8a47c67e148,0x3119bde27fe54c97109f479398b427bfdc9a39ef7c9b7f7a899d3ca67447a259653a013888af9f210970a28b9afdf9869a6,0xb2e490ee4f3d036016f4cfdaf676332ef445748b6ebadf71da215aff2756d91fdeed6df9e4f2d73fbc90dfe3de896597393df2124851db3e4,0x68857810b0dd02ce15c42712a2965d56203164ef4d57add516716f9deece533fd337f736f164dfb010f362d2c62b0d08d30704122a42144b24edd92c21a955eac59d53b1fb3a8efa7acaffbacdb2844097d1a1505c62f82bb6aaaca7622b39441e5bde8b22f3c6979b67ed45c53ff38809fe3de8a39eaf1e82f3ff6fb768e7efe7bdfb4f6f,0xc358d04128fdcc8902f8cfee2713ed1627bfbf413bdc236feca676e584c5e8dbfcffa2016d6533a59653897109029c4457cf8a28b9afdf9869a6,0x19daeffde8a6d7bf3f7a37cbddaf1e917a8fc18286bbeef5494127e3bdebbbf75df4789467cedfce005f1c5c4435bc7bfef67fc71a6d7e3bf9f24c5cf8a2f82b2777ef7072a64212e96594588af9f8af6f89a6986,0x3bb584fa60daa27defed4060a9ee4852749535893f37dfe37feac8e4ca004aad144530798476e5f4f1aea1c4d6796a22b79050cb8fb6faf884beffc642dde3d22aeffe888965942da25f16f25c420a28b914e61a69a20ecfc1ddf8,0xc1d115ebc15f12df5f0d7ebd7ee4f7ebc1105fd5a7076ff2cb29c4b8843220c14515aa9df9869a6],
[0x71704c256b4e0ecf9d07457afdfae457bdbffa0b97838530517c15b9ddf388425d104296f89659459a6986,0x18b5effdfdda0aacb6bdab619fef5ade1dfb74adc4f096faad383a0e34d54f0bc7bf45cff1ef67fd13fe1f070b9f145f0564eef9c4212e8af6f9659459a6986,0x4016e421d355748cf92376ebfcbb27ee26fda3c9297defef936ff692df6c25aa0acc46eb7ddb882a427f94ff4a5fa3d069d27c577e8ac924de82c96a39d538f7a0993f6f25dfdf,0x233cc9fbe0b38b6796b21c48a27f789d23d7a22ba45b75d6fba8a20bdf177f8f7a011965973fe0ab13be41499f,0x4c156a7e228b1d5ab281a38730b68708b5cfabf3ff6e0d12c1c69712a08494828a557ff36daddb7ef435d143dbd1219db88103a9082665d822b5fe0a13e6bfeccf46d7bf69edf96a51a60d70ff4f87967dcfed7e7f1276ac7a30f211af9113bbddff7bef529e7c5881669a69ffdfdf,0xd0b5cef2ddf18f98c0cd3a4358932850fba38824d656ca8068e4b39849494a9451d9e4aa37300667f226e9ba4e6a1742e1b575b5fbd77bc6e366ce373cdf537fedcb8a41c4e3c0d97b284e576a2ca999b031c6712de5e7b0d7b2ce61d4df58419a180aab777ccadf530037b094edbd95a8e4dc3a98b39ef09b7fc3396a2679429cc0adb26a8cd5334318c54e8967df151693b171f730ff6e0eaf6cd98b395663f23677e84bfb273c233fb9f2fbb9f6e7cf9a346e038810d261ea2810c620e145b79dd39d13be7789c42d71f6273c0633684933e41cfb76dac11135de28618e700b4c4d1cf56698f504cdce10cc6443e8d75ea1f2e59fa2e9dbd5b0516bf3fcf00e49df550d29aa11543ce8af6ee48ef4ae794c48a73e4cad301c01dddfda9ac3833ac30e6629ef0b8271d00a0e98e38ea430388a43440e75f388b90674d3600b984d4b1baa9f77034d34179a080531b1bab62e837f8f21887104896aa183e6418b8c5c8744b3b7f3b274a631d3fa953b1227ff3e74e77da9e7faf5fde83d13fca583fa1b680f41fbfe2ebae941669bfa816ee7a555f3f5f6d909115ffb3c2ee04afb9a76284cfbefe27341a7df9a7dccc0f23eebf7fdef283f4163abb7c419fdc7bfee1da97a9b73cbb8681ac7684fdd87c61f3fcbdfdfd4cfa93f906505504fa97579fee9dedc1ebbdaf7be30c25774a71d9eff2bae1e69e17ece13e282fbe2f7e0b97154165146165ff209f38507ba5145af5c582083ca28a4a29df809c3c538e13df,0x4a1cc3187a864e628bf12a7b8129186a12dad1cf96dad5b9c279e9d571691db610eebae95fd7c667f04059fef870bf61f01633d1b55f1508a7c52e2710fb5d5f5fffeefe139594b5297ef435f8bd77f3f175d0aa061f3f908489658145167bfc3fd3cffe,1,0xc42911f63f2be3be5cba90d7d484c940ccf9092ec965f2fbc2669c417a2fdef12017df8832df028a2cd75d74b111077e0818618eaf5ebc06416f,0x118c4b568764b89f1d24feec1ae2c69590f68054d95ac1d5a0a76e7d202b594030def0d5e87f3694565df0b3574bf455ac0065382df5ebd7a9d922e897ea79ea0529df9770daf719773fefc1f3cdab61fb66dcdd76b043fd46dfd699453e42e86af2744e9eec998b4f8d3f536d719f998736d73b38ef995566daac356acd31b62ce1aa2ab4e7c029cd3118de35ef70c994154cc6c199aa04339a8ee09a82cde14a02a0b9c6e2a9e67b5d32ee03b7019d0f12b18cc5111a00cd245fac2c45da59cf4dcf7056c6bccce3a6dbb3670c6463c1c921914ed21b4c2a19fdd7f0c30def5d4cc6351c341ab9a3333d46f5f07b3d42f7eb1850368d91bb29b1c65f23cd64e0a63df27bd39dbfb7d1a95a660c36f9d25b6754cc9f8ebf4f1a44c2ad44249511469c5207087e5d6066ad533214ee2b62c5f7f2d7fba15a77563fca1350eb6349cdf885bd5aa334a5bf51b6798038c3e34a5a6b716af1576afb7f3a936b716ca1bcffbdbd1e0def73cab4fdb2630d76d3195426bbae608ee7fd28ff6c30beaf7dd1cf656b0dfaa585d54678eabc4a3337dbf291fe79ffa377fb3b5bdf73e2642794213274378d6f32b9960b7e3084fb7d194f56ebb678b7fcf7b6b3f3dd1908419a4860c418c218710992c94536c4068f187f82cc38c0554a33f36cfcc2eceacb691760cd230a29d9f38526c3adfed828bb05d9878a08ecd9df691468d83eb67e739f1461b2483fa11ef2549361634227477e23319f,0x4698bc13fcd3d400ba97f6c84cd7ea279972522f2c8482be7c8f2f252ffb877cc1868208828a32dc11322765ab92b6c0bbffa8701d87dee095afff673f1e2daf159e2c62e5f7ef972fdefcdfecbfdb4bfd8fc67e3781f5d8e4c93b57a2fdef13fd9d63f75fbf13f82cb2f65efcb2ef2eff110c5cb175d74a74b6f,0x9786b784610b5233f105e3bfef78828a2cd05e08baeba518618e88862cc8af5ebc10199f,1,0x4e7e61e65b095c3396a860b5529f27d4a36ee80de156ea5253a96c7a28a57546a99f873f1bbefed306cdc8a5544d442b6df5d4145179e4a31461dd7fee1d9f740d3b775685db1adf12a96ecb88200505f7f88996fc40d69c582b8f1033ad96c153af86f96e28446cb7a9bf9a7df2fef5de3865c7b255c1665bbdfaf382cededf34d8fb0e3ede92ceb7cf8afb3b7d1d3eeb85b30cdfe8eb8a28b41322bc5be37f1861abf917013def41987a8a29b26a134c8f118e37f7e5965,0x17fb8d57d580a4dc59d709fe91d4987d697fb2080f6f27f90e219fcfc5fdb07515d31c99fcb775f533a6e29411891adfaef4bf3e52d61d54a9adabd0f8a5732b4c6e00b58ddf94cd4cd137e6edcfa1b1685d5a2aac575c950ab97cdfdfff82a395112682d9c440590db8790cfc517445c41fe5642b197622bc97bd9cf78f9f16efeb2899f6b7551348e407e0acdfab76b2df7bd98653a245780b63455b99deff6b2be4c176fefe830b67389096b979ef93d5f2ae7bcef9fcdfbb6f0b38875bc960574eef9d196cfdafbfff514cefb314530b7d78162088ec77e09e2f92b7ffcf92bf6bf7ccafbd7dffd57b78bfef3ecc2c908f590dbd6f88854fd1ef29eeffbd5fd9f,1],
[1,0xb17971a362a76ee25baba2e4aa56b473b95b49a10c4bbc3d25f5d9a669321a3580e1db97b2a7c75f66c2f17ec970b75d756f2d8f8ede16bfe9c17ecfd4b9fe7f9656296920b53b4a070b8095899a97b7e959068d71198e36c0cd704e1ba54c6c2ca91a3adb5ff5edaece9b46bcfdbdb89758675ea18b136fe36c558dc68f8f3fd08dde7cc53fadb53b697197d60823a51fdb81c50ea589756946f015dad349cf7fd52a3d4ca50a3d4f49ba9f339fc8e503a93496298a3c0e067c217d27c66bf5740bad7bbcd6779872663bce01823ddf4a45462e0b527bf498a4e7dcafde1bedf8a5a335f1bbea5a919d9bb1db9f196e0d26de50d8d1b0976ffce2a925380d01b472c939fa5587c821a38ddddc0a873b8a543aade5ca92ece3a8a9901e2696ad77499b6d8daa77f85bbdda03b823c4f7a5efa3e5ca275246e5c3b4b5ff6784e639b1503b2e74b4490d4296d690761031f2acd781a8d6a5ac299afcd2e1e8ed70af677fbc54d14988abc227968d849efee0d0919a2305f1504af2df5ad172436f05c88dfdfd4b023cff75d71d3fefb2b67ed2e735f3bbf0747dfbddff4715294474d3f8fcf9c421293f6f,0x8d51990ab8159877823367a9520ca249d1913227682de95152b7f01a904ff2a8a3c0af1985f63bfa0c2d483bf0169edea594b78d34d060d32e25e7ee5b102a0cfe31556d757f130363adef2215734ca0c421c4210b925cfca67f67ef9934c65122704aa4b87ff6ddf1b939ed82f1ef78916a0fb1fb3bbf13f82cb2f65efcb2e12cff110c5cb175d74b04b6f,1,1,1,0xc48e4e32f05d18c9c01071ced721b0dfdce16f9b8bb2d9ce8414d5745c276cf0f6ca6a63db1bdd977b9a4b7e6b537b78295f64ec429ea944673e313827b570b7f6d294ee0c6a77d015070874257b58178690963268b9b681c9c33843dfe01899beaa55de5ada9cc10aed12b2b9dd7428777cef13def7afbc9710bb2d8c61a7f22ec1446aee6891ed17d86e699537d8e9879f7c520cc3bc07a792936b0358003fb1f3533d48cb65361c5e18d879da7be09d5f4a90177aef440d104a341fd6dd5f9d69eaabb95bda9ded28b1a706805d2b9093895250a6140fff5bfee1df3f12e45f64f461f3800f58782c3085f4c32109fef7a77d6c4929bd6f2123d7445bec45a82fa094557168b897bf1e326f61f3d92bf917dffef7bf5ebe16f,1,1,1,0x18167d15cb3c2ffb5b569f456c8a8580b5c082f8777edd038286698b64b576c2b9f83321c5f8b55bf96f7f2109eaf5fd2ff70e8db82b4c5eb76efc47a68ff13a2d6f9f782fa8f45bccefefe37a6bdd7f40b112dbe597528d4e2ebaddefdd3d0bf6ff172fe,0x54337337f31450cc48adcaf6f0ffdfbdf32c667e25816f63717d97bf1ef789112eff34d3418416fb8ebaeaf105e5965830f825,1,1,1,1],
[0x33aa7883e1e89ad88d58cabdfeca695b525fc5bffefcf13b1585cb0561032ef693d96e1aa5bcb5cfe67cfb56b3fb5ed18a79ef7dae187c461df89e7f8f109e,1,1,0x1804d7c77085f0d7e3d5a741ae258f204afbe23e84424212e8efd2677f7e0514599a9cd7e596583a0edfe061ab9d9f1b20a6a777ce,0x30891f8942f8c3f038fd8fb3a0e6bf03e31bbfb94b0f888a4bcef7bc486b5fdf838ecd1e1df3ae96eba2835f7f81453abe7c59a6986,0x1af024a82bd7802a865c1ce0e742718ddf69d9bb0e1e367f07076179c9c0fcbbbb7d139109096218387702cec84829325d04037ddfc136e0e955bb1ade956d5af8a4966b781d233b9acf5db10df7c404cec5edf62f931517c3a4dad47e4b6a99b82f90b94ac685632c7a1975e06b04cbc436f2b05b0da105cad0ee41c4b1aa94d6ab5ba9d28f32e85e373558a1f3ff85acd0d295c21aed58a82e56d7aabb476728d9be5d8fb7f15b680f2d0b46455def99a6bf23a59721d0322ab129fbc3ede5ff36cf97c0bcfe40a877c0e208a1f0faf8695ad7d6dcff3bb6b6cfbefcb2cd2ffc77ffb8840bc2a8d7c021195974a8cf8ef8cb7e32d76b061ed7b7ee7ef7e62e5e09fbf96e2588f9b45ebb5fef8b75ddfba0b972f105e3fc6268886bf1ef78987ca74be0ac97ef97b86bae8fcfc4b2ca5f0f3a5,0xcc0f11d5b89adc56e046adc105ccab03ee315582ca410517d1f375baae8ea7adf76d5a94345e7b3224a8d337bcc28f3ab50ee80a87a3bcad3cd1035ac88bfdfda93f5598779d2e8ccba841a7bf79671c25752f22fba1e7a275eb6b1022f11ca4e20323c91ea4e2268e423ad68b56aa91d35ab3ad14758c3add98063b0dfb7b984ad8efb018aff65e8d0c3aab8ce5d33c26556aae1da99e6d2b78075395f312c255d8d554358caf85501a80ed58ac6c8bada187619cab493cd86a0c62623dc63c96ce2a540f339ae17e7c6fb93f2bfedeb9ce2f3296d58360079b9d318d18ed21a59beeb47319efc482cd446dfef541c3acae26346b17903d68b31f5d9a36908f623ff43d8b232acddac31495d0e230c709a75bf6a6349acad38c4cda963de563258755cf6726d12974704a6db1d964f6d569d68fc700cb1a9b3f41a41c6a5ce382f74859b6c0f40d1f732b75af69ba063483c3205e8cb116999aee15f5dc205df9359c19ebe06b658a91961dcc399357a0b7502c1e66c0bd101f47e9aaa5ae33f2e1e3b567c569eb6804de94eb3f147a509a9da102ef89b707666dfaaef1423544cb15636dac6c63630c1f2ca2640245ea36fcee0e2956a519c1a8b34daf8bef104c704c45e873c03630bd0c5076e3a3426d629c4e22935606c8ca9d96daba2e8528a2112a945b2952c35185746c65cc25b871451466f917308cce646ccdb32651e8a8e71e540d615a0cda69b5ff60c579cae4362da3199a8fc9ae7ae7bf5ccb9893b32f9055fbd5f00e2de38b2c2f0ed7ee74aa1be09ff4cdcdfbde56bac2d0d65c1b15f9b5a1b81d3fc7bba179ad5188149e72baa9c075b6bf3d7cd0873b58895027e0c51a65e36033ab82bc5bd438d9a5925d02fb458dbdc0fa031335a9d35e94c7478773ba909f3cf457615c4c754cd05a666c986140c66286c6306c69f19bc26b4abc162f1dd1231ae6ec38d5b2d51e078ba82a838eae71d3baeceebb3bab3ada9fff2bec6d7abc6020d808193e9baff52bbdcd77b611d34d87692eb26e57bfa93f4dd72bec2653bf7effd128fd55a557c56efe774931f729cd81fab1fbf0474444debae30671d6f5f7c5fcdeed1e5cafeeefe4e187f58ac91aedcc377a5cf84ffd14fb87fb1b3f75c3043d070bc07bcfcd6f98eefcddf9d13a4fdefff6ff34ffe202630d871634c3789878ddf1bdfdfbbe2785e119e23985fa3085da2df103477e058,0x6b9d29d6f8fb861a1c70ce0400a5c555620e1565c5e71d5b5e0225690987b8ed3a97194e12e0dafcb1bb6cbf317e1afc1d1811c841b4e9b6fd7bf73b55c597585213f5b28b7d7fcad40ad229d54a91e5817be6032fdb0b3cb054a568edb642284ba93ffc962c1821622be1e61796ebae44851605ffc3e0c89a698688823def123be3ee596dff6b5be59709feea175d111802e3bdf8c71a6f5f56bdf,1,1,0x11455f7364cd93f342627d65203d980ff2679ff13c3dfd6fb608f78e38e305166a3ef7c5af4629fb9a04fc0d02e27feeffa6f6ffe3bd1e88f67e251659fe52f2a842122eba3d28be,0x1d9bef08ab9f1e6ec9efe7b0d6364621766c59da60df168a1d9b16054869dc250d504ef098076ab0b8c4f242693f5da246babd9b2eaee5bc0e5eff7ca98182f2bbaeface87e5df40538d0979090abcd8ee2a0d4c75765552fe444fca27e6fb75f3f9f2f956c0e20876b83d8e3fe28cebe6a22e10b2f5f7fdfe454ad87a05aeff7e4f47c50968587d76dd0c60a996f2aafe968d618c10f56f8361db2dddab6eaeb26ba4f69abb0ddffa2858ec23685db88e6330b1a3b3decc3e27f8804484cf918b3b0d93fcb87cff44fec6fc3e0896205c28e7bc30c3c59e7f95a50efa8650f7bc4baeaf7586b78c60d1f1df8,1,0x66d82ecb0c3987cd9854eb66143e828bb36512db17640a36527696d8bcdfd91b3644102ec5cce3b97c42ed52bc2732a9db778095516a7674dc359f63d3839b635d9df1b50fbcb8b031e6a63ca6b7822fb80d987eca264d469790cc768f39eacce8650b9dc141076a8e901b9ca71eaa585ab797ff16c1bc175b5aece9fcbb2ebed57cfca2fdb0eaa8445d4aec3122133e4b92aeeffab609e57d80344fcb5c4d487ef8fb145b7fdad6f145c27396c435ec279db664cfe86efc4a787c45784b64851afc5112571d75c8b96faf6fc3e7ff7bd0d7f3f1029f835c3e05146bdf,1,1],
[0x66997d648a2693985c4a62b627f6564cf3f8b30b879da2b627cedfa6f6ffe83de82080c9815d17be2f868f5e22c57864bfddf8f0b12cd2cff29d2972109175d1e97de96dfe,0x3008c19a0826dfeb95ab3517939af4d9fafd1b6696981b338fee6d5b07879b3dac14d455b884fdd4ed70610390852c01e4fbd3756c535fbce52e476d4dd4e9b7126373f8a64c2b7c627c2ec5eec0d8b56c819ada15dbebb66700c1b0319f643b766d2264a3b89115e59f3d2a5520730833873409cf9d56cfbf55e7f33e7aaf7028f039f8a6d76fad3714c003ab84c86921f841e117b7574411df2ab9ad07ac77dfaf3fe4671fb3faaf2cdf62a9aafb36c41e54729f7cabf45bb3a73f3cfb9e8d81516b4c6ab345c95dbe53e9673a41f86388bd6e3e5b0360bd2bf2ca392aa4af6ffdf97639151dfe223403c6cbf7b7d10d3eda32bc2cdaf55a9b72d271eb0236248244b07465beb55fde842b6c7b4b5eab1cb6dd8c416b7cdd44c6f0bef6e0ac8bc5c16ef90846bdef8a28a497fd18b05e3fd9ff47a23ddf8,0x7d08ad2922f39b9f5e728ad16acac35fc193b57b563100351e2a7272319b2ee8d955d614af5aba23f1f598b5a60d55edad12af39b115480f129148deb6f0db2363100c1f9de46f153c217610057e2c224162c69a871927882ec20200f39d81d2a4481e8a03a27feabf6d09ee9a09d5b5dfdbaa3cf976d0c7d85bff13d890a7950e247e87896a8d5457b8db6416bf5658084c4fd29397b720b221ba4a35771ecc82c996abb62d71d3cd0e322a2138c10f711aef15db416d0806ce0632af4d60716559d4854eac98cc1604baf9c4965157b3d86ad86573ffa562db604c3a66ca1c51fa28572cd425a8035a9dd42bbf5b0849f8eeab179a1ab8e64b1f7363469d1cf636315b1bf78e6f061a1db028c61a51a19a933d158acd0dec3e2f1b1290ef1499a7c85276d1171399338727477f1ea8a613a904a55eb6a8c574d776297342dda4ba1c11a3e242057c20101039647871c9b94c1ea0665f29fd9facff20742ad8d6d9cf06a9a368632a8f2383d9f735415bf7c26fe2577693bb666249584d999dc627085cc00556840ae1b8ca79c70e1caae0e49bb282756dcdcc68dd712e49dbac717296d5acf7594d0c36c4e36aaebe135d099d877ec711cf7cef9a5c1b4f64b8f74b8ad45a0e35ad15966dd1e95f6ade6b846a8bc9939f5cc0067f138ccb209e276f24f6172b9f954359833811a706889fa85bd166fa4812852ed29f7acc0e6346dab5aad450c13db59c539c5d996afd8fd19017a87d9a73dac4156698fb45ae62f707b77fc496e01ff05ae44be8d3b128f2c0e60f9e30a479bac139f8c545b856c3369d94ed610186b013a60009a2f306ea529f09aedaca41f2944af6f8e8dc6ea2f41a54be0dc1fe188dcb898f4b7c1f3abc3ddfe4860b3da4fbf4062e7089c8eb849738b8815909e8237df8ba59fb8d437f694f8a0296db47a1daa870ece853e66dad5e92b24b803f1f8863cc4a2a6c13ea63a32a6f77c0dfb2690dd509f1dfacb438b9369da837efc9c95f79ff4c44974e267fe82c59ce22e73953963627edfb4ad31ac91278dd5bc9038c79aa28f1580ed48d02e061e4efbc32ddf022ddc4ec2a2f7a54b14677937bcb48c0b112a8ee8ea79ecbff076326ef7593f1842649fe33e2c6fe775b38586387bf9cdd1ce271c709f05fad446d08f006f55f2ca369be0972b63eb027dd4bbaeefc551da25d140c425bfb05b9ec4f6a5dade777be37a7ff778a8d4ffd9c0a13162d2d6d40a2c4e49bdf5bd30843379adf88425c28a2f7e7f965963d14589f1ebfe3b4769efdfe6bffdf,0x7652780c3580f3bb825d9b2594aec243b3aaace2542e4bf32148b584ff5f0af3995d12cebc17a93640b1ff2e275c374098ae8e9b5f86187ec39ff4aa8c5fb0b9abd72f45ec89f4ba6ca8610e82942838397fead1093f93d2c764bbfcb6949285220e3b0ef7ce965af6f9611c01f8a28a7569a5b894e3a0e643df97def128aebb1ee9a6986f8b7c57847b08978544f1df8,1,1,0x9861eee92866cc9481b88f4145fd664e1c46b63a3743fc97198f9b3a109c211734636db6ebab9dd83996554664fc3a285b630cc14a6af34c4bb962d4a25ce4a4c3c1a30e40f880da21386bd8b5256d2a8cc96b575d92756dfb280f5bb6bf2cb7efd4ee5956bbb3b56a7676c30be6cf239b109c71cddb11cffe51dd3fdde56abacfc14a2104f93be92a85c5de0525514516063101fe3ffb0abae8e5e20e8986488efc09b070bed88958abfe2227f8a1e244efd230032ca664f5bc99d8b5225885cff8e609fefa91757bae99adfc64fc23c0924e86c12244fdc2dd7124d679fced8d44b5ff5f7bd134d12f89f825,1,1,0x23172e30c5f7fff676a2dddaf9fbdf3858162378de173c4ff111347bde244b112eff02c10a17a2f7c5b85bae88173f28b5e5,0x13327e5320b7995c112aae46fde59586d01cd02beeb0abeda4e2a3b13f5f64621f7fc73bf7adfef1263035f84e0a86c4e94b76f6ea581d1a9aaae8ca739adf674d3bf1b9565c5016bf2f243475b4514513ed54125b85ecf5d6c1eda9dca42792ed593a89352d79658b54261dd71cedf2fa152958d1e0eeba5318e14279d17308a73655f567f05827da1dfdde954d5562a4390240e027242e9c96aaba72725e5dd2d64ac275f026e1e4c09f896563ceb6d676b7933d5801392262d896bbfded1606847896173f993fc1df3a59494211aca6d7fbf11041484cfd0d9bb170d7e3319f8f967f94bca77bde21097444bdf,0x6f1b4219c65dc5a44eef4a68eafb7741ade5d867ee135ef80f4da81728cec995337ea863ee5e3e4f781df4adf959026c6393e69c9b4db8a01829d591f31796b946d21a4a61456771c71c98da80294cedd96e1ac851a2a4dc3465937b1e0edbe68c564cec82e07e9901fbd3203385ee6613061cd662834741040614aa4cc306e161a7be151913aa3bf359999d4ee392c385420ccdfc99bfe4c2618fb8ddb9b1e3cef30e379b9ef3696d81aff8acec55f34cb2a6f779566f1db3f4e1da729b3af2fafa5b66c0c3c91934cbfa1c30e4bea8c4a29c72a5b7269fd5e30765dfda625ce3a5f945f1bc9d156f623bd1731daf19c4cf90861c62d55c4c9f756793f95132cb2cbe6a8a1bd5204f484ae263dfbda38f8084e907432c3e51cc72e60f0b635479b43912312814f8a7495394beaa94d63e81c3770d5b20807e9d5afd8a2982b5f16e5e6b7309a7589ff8ed90616c962bd9dd4b11dfe6f9673666e0e7a555de1525af39681193bfbf7941ebbe2d42526327f6b674be45cc5bb173e28a70a657fcff95464dc5cd2cb2d1dd1beffad5fb75b88b5bd4850745b34f6346f9f888333fef0dbd6e24242836d41b2ac6965dd401d8a28aa5aec8af1753a9be5b73fb6d195354399214a4c989f9a6519c082c4129a6dfe63ae83abd782f0402a9f328e3ade30c34f7f3c439a69979feb11b7c57df8b9852fb791f6fefbfbffae2747bb84f89fefdbe5954aea77ebd7f9f39e2c93af298677bea6ea6fe2986299f,0x90940b240aec0b1b2657365a448aadab43c9091c30fdd2f94b977f809fa45b87cf479256bbf30fc15c3be92ed0b20b490d9e9776c218846b47939f20fa1497132727c92f770b575d395b25dbf9099e4c9bf17292e13e4ba5e4e59e3dfba12f1a7f986de1728d91bbe35f53e8,0x44fbcf7562e6de03d59071b7ed55808b6f145f9c4eec977b354273ea352b70097ddc10cbbf4410c213daa2612a2599f109b1544fa96b7b15895dda2443af8c3fecea4210bc101fa6852e40afe17d6e6dadb52148bb5725b43c28e7efdb0b7e673b6644ff0413f97514527f5b7ebaeaf7573ab9d3efbf8517f26757ae77979fe596516017df882f9f89a6986,0x195d5c88d45bb69c833ae40ad7af93a2d33176b49dfc889475d85b5b1da7f7a5069f51bca483feb8c92c4fc600df1202b30f21ed07f530f69ddcf51ba7ac575a419c4cfad23586a4841083a42aed35bce9a2aed078463b0f420ed7eb37ab4fdbf5c6112d138d67ba11a7cd6e6259888c32da0ebf402a61e7fa6e187883a9138f6d6d208adc923138507dae311966d04fa19062a0318ca5018a74a46d13e7dc8b2c4e1dda63896b2519ac90750950d1cf12e396748f8e6e1c70da08db2601d0ce21d180105fe41d47759659b6b438ce07dd350731d707d513f69ebce9443a83c440d2e84064b2724690316f9567b8f695e1e7803ac61b6d695f089db4d12d39d6088ea41067c8110bd356d16f778f7226433cef0abfd4d6799903d7e27a749a4b83d38bf5a59f4de1d403bfab62ece2a459cd355d3596b879393a15cf35a02493bf8949699f4ca240fb6a56e9a8ba23f569d76e84ee99fccc1e85b0e8562db550e923c2bc8ab28a77d13b3ae1dbd3f5ec7a780ad782e6e9157ad3c46dc36855ce9674ae1b7a99aa19e65381a4736f4a5b09588f4a9f2e94f661c7263cac916e92d30fdf2a94f8b5ea6e669c369f34c550c672a74c45917b3098dd9ad900548d033a160681381cde87e8743919d2bcdeabd0eb524476e9b7a0a6260c29e83926997ef2d2cd881d32111bd70075d5846b5e8024d324a1c8e8e459eca164aee8b4d732b60cd1b6beebe40407333f1407255d16b671eea00520ef2360981d209d14ba2748d37637197bb9ce85e8a1bba56925482e923771ac5cfa0252fa6c6eb47da2c8f632ef09064c573f26c07cd4b93b999310e62302dd705d8a9d937a70e47ae03e74661a2ec0dc1e0cbac3702a3690ba2d9226bcbb17f57cb5d47ad7441ae1cd18dc05d63574f7f23fa55aa4545684d642d50df06939b9a3c08550faa0a254022327c9dfe57ea59111a26be4018d2b2fc6a8fc5242999b5e611e3f535f7b5d1846b32a307c59588ff634b6ab878f0a9c67a87e15199af1eed0ca1c0dc3efb9b828f3ed2631869749a54e262cf8c08f77d1009105343f6fbc976a691170fabe1dd32b424319af2ade280cdb3c5610d4ae027f578ba01da5d22c7cef465d4c4af1d48c6b5f91d12aee876b50c3d12fd430ea5cd97e4ca37425a86b6ddce7a297113f26d684209cb4140436f84a5a144eab8f8f34d78e5edf8ef8d9ee2268178fa70081505c01e46ca369e8e55fce00804f1ae599b74ce6d9ffb1c674b2953843133a518e3b17a904ae9f89e6d04541aae11d1472a5314bc759f98909690d51404019a48d01b34e68a8a167bc75daa9eb086a91dbf9b1e4e94a2c14647ecd49d9fb41dd0f85a31f2e27cc35d8bef89a5176f6f3eb1570b75eba8363d24d3a495b5a8355269349fafde1d67b5d62fb55127b45405903bc21f58bfac1186b781bd6fa1fb6870e92e87d31d94aead2e1de63a5ea72c6c70020dae0ec0d5faa223657bfcd04d367336ebaea3d2b9a6fc28e231939e47b1811f154f25aa0e385a3d53c760b6640de03509fdd8eb0ec056ab38efd31bbf68d837645ae55671db35dab55d78e6dc518fbcc6e642c897656cd37518d1eedeb6706c2c3bcb704da17973c71b7b3961445d848eceb33552e432ecd37816eeae2b2530af370b14f27f3bd603ed5f0fe04d6b29d8c35de36d68b838fc51a15eca77653bdfc41957f49f0c1d0e66b8df4add7f8161b383dff362886ff258e0b26b318c5cbd7b6a7df498dc3270f1bcbd7c0ffe34f386ccbfe3721dc31b7eb15c5772f2df9295c4ec72fe77b039cb106a0e798c717163b860da3c3131564fde5f6d1e084cff0edae698693783b81aeeedada6f0f2c6b33e3cb643be3b27e73b069e3d84b1857907ef21cf4a15c60f3e5d98c175d2db886aa1a3a3a3c465af58d823b2e56fc4631f9f5419dbc9d94e413ad34b0f44df9c99e6b0e7d89696572896813c34547739842510a82946d93108d57f3f0c61f2fe976272122272564792960520960b7c10f2bd6acbc01578ed2e232ae33c567edfdf184fcdb06fff68f28b2b6988cc0265d8b7f122a05b9bfb833ea47c027d8befdaedcfeeee888962dcff7ee7f954965528aaa34c04e0abb85b59b716c4fa95e7fabd327e259fe7fc28c25a344428ed28a64f2257fc6c2f017bd9907892b734a27daf89f9766cc3e688d9027f64c491fafc279fc6e28bf112f77bde80c210975c65d1e0b82f9f8,0x313925f38cf60c7b2be40712524e9c06535a94cfbdcfd26ed0ad1eeeaeedd63c8708d27b4969630b67a7b50803b5d48650fbf6bdf7d8b7b7f9fb7e5bf862e223fde13dcf84ff3f68f0efe19a39f3f3cf784f3ffb39ff7bd936f],
[0x1530d06d4a854cd356561f367b80db5d09441c7645bb38c77801f3e287b5909b537f86b0d7f61296f09dc25d4eddca5129cdab368e74aa758719ca6d754bb6bf00bb04fa23065a12cbf3d1e1f829024d592ad480d30bab08d141f27afb4507a572863685d0bddc6316be43b9ef66c6bf39d8840dadfb32f0b053bea45d723dc78d7cefa1c097acdb52db6c252f8ec52aab152d16f65696db8db70bcfa93fa8a569d028068f3c7d4392dd0f813f09a3c291838fad713fe01cf9121095e7a0a08926afe339a178400d83c154233e52da0704bf9670275e8509ec29da926bb2e71f1ae3ea7fe2f53f5d74ff767e81fbc7fb743d6de641d11fe71275e85bf0fa11fdf838ecd1f7be77d7cfcb2ca2c4457efd789a6986,0xc0ecc4df599d6d62bbae76d1393fb13aeb61f773b6b113877f88420e3d535c8b5d0f7965985e5331e11950eba34da027a2f223e2b27744c3c6150fd9d088b77489544cbde72cb1deacf8d7e44a61f87b1c6cc22ae4dc797749e95bd760dc3fae219d7357ae84ebc71395d476ecfc929d05809c93913eace50da1d87d72d21a4134c9335a8f4694db597acde768a32d862339d334947fe17b9a951fb9a354b2d1918b41a5ce8e399364f8c856713bbc17b97aeb22f53e33ac64956a5b7b56de1ef6403e8b043d1f5c81d861e9825339d38cda3325b59216c26222914fb2bea5dfdc17abfd09afd2b75f1dd553b6e1beb16fd68b326b6402eab46b2fffef2b979c00465d471a26f129b4c1c7fa9214332e3c71c3cb2b8f88407aacd952813f7465306d439a79c405e0d0cc4d77351575dedc028a299d0d91c5dcd592664aebadd9928cec19fda211427fcaa671d3d46391608354514b7cd803b275c0aa3f44b01593e9088ba1fc5e072498d71b740d5e036cfff307db137656fa322ee59c71d299ea60c37489af3f428602333db1b27ef1a27ff0e54cceb8df2850a07ed1d26b1e615d68b0c18b6f2e64127ae6e628ebc9135185e8e0c9f312dad1b9527c8dbd5e7019cbb3d76042d802cf260e6dd8089cb668b454d86b46e4708c63826e6d15a9657aa1dc4562988b1a6e3d5b1a28694d60eacdbadf9b3f7ac68cb39cc96473baf54c6bde336e9860b8655ed9663216caf95dbd1f3d903b5bea2971ca193b33b97a333b9a0b3ba064ee649fde358f2927321e71b1f78f2cb8f8f1ccc7dc998fb2726b2639ccdfcc4c61c7896594c4661a9d13e7b28eec674b48b3a5f9636d590910cf63f594638e3220e598376563939983c496182c168c0d02fbf2fafadbc219c3ecd9c95872175c33a9b367fb9f9b279b9175e03aa0e3b3c22b65a5e6a91c58eebaea379734dec38fc36fb365cd86c770db48883720d0fc664dfcf864d131932835544c553df8bb77f3bf7e07f933c3ea4987cd2715b7e503427a16fa0c4f99204c041057226d018d426a13a8350283843def1797fdbdca5f59ef75eb5f3e56bd4befe52fcaa771ff69928c32a7ea957eb0f3db635268f29401988e1223442e9ae50ba88323b43b1efcc2f93e5ff3da4e5c121095b34d5bdf9aba25875462451e6dfd5b268f74d1cfd85a39809cba9cb3efd73fbfddaeb68f3ed8dbb76a7fb53bdb97bfdf4747ddfdc05e5dfe7f47085a0e2599377c632df0bcfcd6f1bc7dbf16f8af1be27d81f70316fe29685334d7dffbfa4e09e93210975d04f067ee8882f3fc441df8,0x3f3b6422493cd73f5c941c7172e3ba2ea4556db291bdd0afb55e3f0eda60d038f545ffd117d93bf60ebcfe457ff0b624209f261f80eb995c2db9387f8bfbd1187c64f8c22e5f0fb5fa506aff0c30f2e5f267fa956becf2173ff1772a8e088838bd5b8f13de514536172f6b797921df2f74b75d442cc28b6afdf18618d3f8b4f4a44578efc508,0x487530cf604c7676106bf55d8d7e80404a50e90d5421d1ae15bde569ab7ad47ef529d6640d3b26688eec7da522804c34cf60513834686311da88eb629d3af2b54b950b354092c72a6f3bf12ca1a338b082c472dd1986d5ce80d355d9d85b74e869035d835e83078128da2559f6bea59aa701bef5de774c6b989f337e628f61ad3278407c42559bb1eab25e47b6975d17d182bea18c9b97603eb59d9afcc8eace47ff829be8fec571549cb518b434f746a63d0a08f342f2e31c617b6ccdabc772d41236cff5caf134d6ae749628f015f1a689d4d30cd7c8defe3bba668b061cb6fae8f141eb439c83af3f32d730d4d28f2ed6cdc825e244ad1938465b43a0629fab3eb950146a15a704ddb35b0895c8a776a87bd40b04c0b6b61f03a922b747c636a7a6ab035ad2eb050dbd60e3480c0804b47cee74c598cc28d1aaeb3553da8c876b0f8752c6f0e614a8339ffd9818d132351a066b7b18cf609de3b7cf41638a7295edc019424d8a368f31635d6d4714e19ad61ccc1bc71484f553674280c65038698e38c523e68f8fea8ffe350a18e43a9abc7f133ac3b72b0278f4cd796729c2335a67030596290668e2c03711c5151c61b54d9fdb1bd77e927d31d979c49b7d51f7ff5b695a4b2804d3fcd326b3b2e5e0418da670f66d21ec9a4f59173d6001094320f18cc80680c330e1160828e7571e3cdc90db66f63fbdf508c62cc418a618618c186b7fae3fae3ffacd26ac812dc77b6c9e4b64f7643bf1b0bdd8a0db8300dddc5737cf8dd4719ddbbf8e8fa939c64f08aee01f85a6de6816ce001677342f7bd5c62b6f686a138635b0d508cfefba15f31e9df0ffb51c69a654e86eee8435cd1261da323dbc82466ad224622b635f2fbe731efd1eb89faff9ed25243e7a4adcf0a9dd6b4c91a21ea3490ec669cb9571452dddfda0a2ffa05c95f4f779f2f0dc7a459750b139c768a3243bf056a88f3a95c015ad567f7fbb14ab9f6c6ddbb53fda9dedb95aa6fea3a1b7f9fd471d295ce356280347b7c2f252fe6faf90d8b2a1949ce54e0acf8b418b2b4093dbdc12b04b548065f601f70b46eff7d416237f84724fbe2c0a7e3f077e689704f8c5bcbb16fe29685334d7dffbfa4cbcf499084bae2f397cfdd1115e7f882fdf8,0x13f810aa5f7d0a1bdcb0340def13de1a2069a7dffb0ff7a0f67fd5a71eb7dd5cbd7c3eeb8514598e883bdeafdf,1,1,1,1,1,1,1,1,1,1,1],
[1,1,1,1,1,1,1,1,0x1bd82260df87648c300dd3375d6d1da806d6adf62a4ccefd3d6359c76c62acaab19b868c0093ab48523010ab75211c9b81162a63b8f8081e3550d6e880c5be70f77d9fadf6558692261e57a75b52195d59738ef77ffda769cd8ab41dc536f43c416557a8acd96144ccaa899f78a7a31b0f26c4da6ff356f4f8ecda94cdc00afcf18e2ecfd8f36c730ec0e037ccfdc1ba6b5d4c8324a9f9f20e8b62298e6017189dbfe9c981e923aa24cabff41387316d21ee28d7f889a07fedfab70a921a27fb01fb6b0f104ff579f20a3490d87cd3f705959a315990ce1abfbaabd181bc94fb61f8ff2a4d833f022316243698da4cd8a774c19c151322365b5ebd7836dd698637f5f238d59060f0bae3dc94bba7f57e34e86f15927dab3f9d7ff8f9181e525b609fd2a75d012b6266716b5c152f3c83bf04c37e5f8a710e7ddd2dd7143160a8671d04106ffbff4b33f53f13de0b16040b83dfe793ce68c644d38cf8a2cc2ff6164387b20a2f4cef8b5e223c7aed7ef8c30df08c10878af1df8,1,1,1,1,1,1,0x62bc42a35765f60efc05e0210985c3509863d029b421c0db159bfdc2eb1fbc39ff66d6e29f66dea68c1ac58635fbf6a50a755369d9e995b570df7fcf46def9fc3b7ece38e2b487071b5b8daa53abb28ed91703b82fe91df58bebfa17ff315604df7d676992fbd924fd40f0fd88e83a20fbba1c6470108bca6ddd24103bd8eac5ca5c8747effa3eef229517ad48fa0046862a92d4b2cd2a5b4714547f09511efb1cfb3b6c678b2d49787c78bc77ed4405e22bc102c5171eeffb034bd9f821228869a698ef7b0ff058be17be8ffdefd0],
[1,1,1,0x605fabed05f9cc359d5c26a2858d4ba056875e5411c893491644cd7fad0ad5ae5ebafcf7fde682558b40e33e561ec0550b4bd911067d5b3ec976df9879f049a17f7ba08904085505160570663c71acfba97f95f737a284e92a05c948f7cc9fe6ff88105420f41e965165fa0c5dd1dfd99fefc1220d3a1df3bc3782d58f04e5967ce7e517c5cbfbc59fe3c3457f57bd97f785f35f,0x521b526f7006f3bb6c1f7b4c26ac5b7def2d8a909d5ff957a8fd54d31f96769f9b60e47a06fa25cc39b15d6fb429882e2cef953a8ec6f9bc3e38eb80dc2a39f8ff3765d75db2a0079f7a74656cf50084e1c3979fcf7d8d5f2787ade845e3c0883322214c97f2fa3952e5ff0732c92baecfdd5511de02555d76cba5896061a9b84bc42fe395f5e8ee5adcbbf9325c25b443f102eff19f5972cbe2fe2e3ec8af444b9f8ef89f9b1e2fa09c1091b82f66739fdfb09c4de8f1de1af6fabfcbdf96097de970f,1,1,1,0x653836b13e8106dfbd636b3fd5062d3f4cfa0cbc4a732de19a949a698ad74b8c6a7fd1412755abbf2df56ff3537b9929acb978b1e803608eaab0da6cd9b3acecf399f97d861810cb70f0052d707133ba12cfa52fe99ff609fd9b3fccb76b1274a71c70d5ce085f4827d6d53935acfa10ac9b5b6f15f900b8bf55e657d71f1f1d4ba87ad0994c721f498668dfba64570e17cb86d0e77b6c8d20d6d08ad91d63facf7eb8f18e48cf648f433e279e7e568a7eb8e664d9f36de33ba7e93329937f0e3cd2ea5dda77fb753b432816b906e4a733a8db00996d013efb1a832336bba21459b3902be66f9373249c544489299cae6555762bc2186b78d20944ab6e5849e016f1b9da563c87fe3fad0c7c7efd02a5cce85be73361396bcc851669a93347c2d5aee3805f40397f9e1233586213e714e896cbad5a4d633ab29fa6ed893f4ce573516405bd22e562aa574f0847e4fabb74632fef5bfde3874b67f53aaf53abd991f18921b1f96ed75f870a78fe24e3e5cc4f3b71d93f5f5c71bd67c6c64ddbeb815f88f03278ed2ebb26ec850c835326d46b80d05d27377150fdb1c4c328189562f348dd78ac1634b096d44e052dc93f1ba7e2e1a079340df2aef10e4fdbfe31b9b3ad01b9b8f119f8ba57ab944fcad5543d71ec76d50f388ee7f392c6f79fde6ee67e62b1b79cbec0f1fd7d627485d6ffb14cf972e273e8fcbec193def5d7764772dd77dd374f9deb8f29d58ca6c54fe27fd5414513e2cc34d30c3571aed1c75266cebef4ffea26be2997124b976982080c17d3eacb4c99b44a2e7fc79ff0ff4441c767ce2b6cfe36e925ceae71dfe28a2d24d0c05cbfe4e4fdd750ba699498b97e89ef97304cf3fcb2ca70c30d041f4c06186789ef7cc,0xfb3bc1d6a85d76c8ec1afa6276bea9b36ea1aec0e2775e4656ded349d1b26aafc2bbf5cf1f472e0120fafe97541bded972e06be7dad1f59f4f187d9dfd348df934ab880fad0d10594ed5845faead5ae2cbddbc08eee2a95f48909531f2aa274fb4417b9ba8ea879b3f2fb6e041d0f57a258f4a1ee47ce4ee6ce16bc911ec30a13a3eba8c982eb96ded4f6b8e95dba6fa71cef383e83f5a62b7ad0f1ccfcdab91f0a4e87db214a02dfb2176079cd3836aebdfe97573faf1c4fd012490412705a485624f4e6582ed9fe87d35fd43fd34227085da7655e1239ab505d15b6790c815c0e6714f30f19eaa8e672ebd6d6eac3e1eb1f97fbdb91f4afddb12bb7d01ebab7c2ca79a31eb5a51d1df9a11c5ec66587252d08c49f7a0e46b2efebe84a9add1ba86a3a3a99a466f15040e4c0f44df7fad0973708902b59646c51694e121d7ed5281778d648327a68e3a3a3be355a95e3e88fb4d23a3a42ad8d13bf50f62867f16f5d0e0f566fafe9decb52f3f0cdaa7bc8455d56a6fe1fe6acbe93ac6fede2afd2b5b872f75c7a8c48d647a4d2d3b3c71a2ab9a287cb444c3dd59098f6b8a58a6c6acae36d161bee024db6f6cc49c483fcddba29db73d6d774c6f099f661e963ca0be9eff25f5a5b246a5de4e27bf8f8f8f329abadd0b5df74f8d8f610c6427748852c8d6957c24fd236cbe9f0d35ac7749a5b1a743b5e8e1fb0f3eb48b5581bc7c720678e9c74b0ff55ba717eb3ddf2340986d19981d4218ec5f42d6caaac553daac1bc1d7452647074c8581f95d6cee809e3c3b5ce351fe98b35961ab3aeba3acf8b8ecdd2ebb70095160f5c8f01ad3328f54392746df721f6cc3ce754262f2b71b5077a8ceb427b1125320ce14f876eb649a330e41c3b5292bf5c3313452e9bf21e3697926e5b325c7b60b047595b560b37fbd0ea4635543247c063e9fab3b5bbb43a4e257205ec96cfde2e99d94896d65363ea862641a3cf21386ec29c0e1c6f5a3b553bb50a8c1e91cd56baed908ac9aaf91c1de1d617ad3307d5b32070a6dd607018f1a5c1ea1f3c654e848ba9e8a17cfa1b9d65f2e8091f4693a9596ae87531e4572754ad564e76b407169a536ecc6768f9166d0268ed3d1a5a4e5ada4647a9e22bae2c6fc4cafc826028195c174eb072737d9101b7bcdce9b891c3bd70a5a668b707a4e10ee376b40f2c493ea1302cdfa493a06e333111c66d8b0be80f1bcebcbe4e1a333f4dcf8a6e96ccd3b64b8e6b2f9b90cfe3e7fb6bba58fd67fd77323d2bf590cb5ff29eff60c12201fde66baf1e827b4409f37d01b385655f357ad6a83a5343d7d541e9d87754aeb18263be7510ad094dd77ffa677782c00d9d70eea487467e968c830aca06b7fc261d561c7fa7e97cf5a41e804bf4bd34760dad8697f0541d7f4a82b98875086ac60b00729d06dc3819bb923ae72b0e7ecc9ba0b600f043a81b72d633710a736a36bdd66b2611b5cdc36b4a885ecfb5ae7005e42993688ac8dc375baf0a8369411da484ef9285047a143bf66fcfd6d8b5d0616d1a5a5a5859f535ada6013f0410f351a5f9e9c9bdee9d6a1e947ddde87a4c33500d82b79c962f4ea93dbc21b2b705c5c847bffe17a029208f9357a1abebf574beab63e8032c3d04391b52e8dca325aaef6c09fbda533f7b5b6edef6daccffd3f4cac6dab7990b56ab83bfa880a7ad3dde39cab039e900c67d80d584225beb27e6ad79bbb7e98395126592521d3b3d29aeb4df5b1567cc3994715ef6aaeb4ea60d26cd300b7672c9183b5d58dafb5f21099fc76625f98efc559bfa9df3e63ff08928f81a1730ccb3646094c69936dfb00846af1af5533ed2b4c68b0fb7af369cc54153590a24a73d143f674b19eb2b1eb3486de03ac3cd582703ba33090a966e2414e579607546dd913e9d5a9a5db7c229c36afb1062665b8f521f205afc0fc3ee2e93dfd8a50514181fa4493766777ce3bf6a330d1e7336427f2e7f71d52e06681a3a48040ac49fa4491ba64332f4e337595e6778cc3abd537bea6f3ec0287251451a4cefe737ffea24a8d2e1014a01ca92ac8d23d082ba5543e1557b2caad01687ae3fafafd5b3aef2ca39be3e949058cf084fa49fea5efcb2fdadf0bcb2ea3116f8bb1a072345420007ab4edb1bbe30de256066dac55b7ffb9ffd093beaac37b566f9777525262792fa4ac623b6efc6cf7bdbcf6f1451484c813d71d1da7e9fa7e91256d7fd7b196e2bbe24d73049827ebd7fcef9fbaeba59a698638e3ab972e5e0,0xa1c546aa19aa5e113b7405fa73dba9d37c7179d0d3520bb4c0be84ce4b9207278429aa8624bb846d3392a593e4802eb416b6842a8ea46c1b592169acd8f9bed74b0a81748ded14b2135db408fda6d4d716626bc3358a367cac912e36d558ebae544f5b5bed076b3f236be2a9b314f55d56cdd732175da1ea9e6d1c2e3391ff009510aa5a4f28b719eafd315dc777d8d35f69cb70f439bb6f0c0ed770e57d43d256eaeb9e684d4ecb06a46dd3d3726f9e7025ea07a356f073d22876f6f58f2d724845d0ac0a3a9589fed71f58a4ebdf9242e0413af49dfb0338674dda6bfda2d749b537bdaeac31430cf7875dfb916e8cb19dc958469df4badf0b5d8746e8ac966abeced3a61db00118c69d534eb9d9eeacb8183f4399314739757e3403f69ae2d21df5a724d03a1c964114a05849c41659faadd37147e37fa316ab148ad2e9a39b722191373d31b13dc839b49056e4104ba3aff368c892ca4b63d7015ad424a98dd6c91d4cf2ccdf924f485e4d0ee1996b01d7151bd57456400b88aab5d2179150aba7bfeaa2f20e9c926a4624d37dd57fe19c2990536fbcdfb164c2529e9d19d5ccaf5eabd43eb0240ee5e48ba754af0c6e87e985fa1fef43d750f8e9b36d147eaced6f75a8ed40751cd527ef1d9a64fe49e26eacec69acc8699604878b03a7dd83d988accb602acb5992c21a00a5f9cd11ee28395818d5473833472aad4c315b8107360b5adab3560f931a4b80dba035b6a2bb5bd097d58febebead204da9d2353247fdbd2932f48c26b3ec7b62b5ae72704d41654e5ad28e8e80f81d486b549fcd589309d2d2d58b0bd3a729d364ebbf77903baa46b259758957471790416d3c8098f5bc4421115afd2c0583163f48da4726a27eab051c4c42646a3c0eae33373da262c5073aaf18439d1476bd07f46ad9f73af771f961c347ce28f58713964b467148d0975710e388b2800053f0c716793e037a2eccc3a46a33cfad902efc42d9224a5615366d201857e4898c7adb3d54875dad7914af01d85a8f6d2b658c0d1686b21ad66d406578c9a86e75c845f36e8dbeb46f5d443308d10ab8f8adffba640db8841357c0da41031b5ddac82ab526b57b6b389bafbc6ecc154aad3031bb16beef06a1d79c01b79e103a036d63bb015098a0d96d438eab4753c7549c7e59ffe9e1dcf84ceabdbae43c05d4d61e78ad60bee9f68a163f7f1f1eecf4329fd1d1fe81878a63c4cd12f5b89c55356e18006f45a95f1a95a02f567a03e9d619b52572eb6d1531b5c8c390c867f2049f3b2ac0b9efe55a96bfb3674b0e530f91dca7ad80643b1879587b198c2fa611e98b19a93a6ea20cd57a5e837b4f47b83f6f19b472ab9fb7be589b9b7bbdf25951fa90d05959b66d7a74c0ad3f91281e06440ad083a74f5308a730c1014ad1ac07a59cf7824a094a49a9097906ab4c5ad0eff7d34a6b1c195ba7e6988b0497e7b2bd75e6a9af43e9fe28e5fda3ef3d623654c6f9b5e1b4362ba6b07513069e10902b9a44c7aef346aef07a9ab31a108d7c99705dba0a6cbc10643161093f92b9a75e7abd2b1aad7d2777b9cd74b4dbbd1ceb4f8c92c70841499f4c6e8150a1f2ff7fecf46b729f27f3e79a1390f48834848f9047471fe0eed471f9ffc1c0b01495b906602d7eedd01c44ff1bf823003c05253affc81df3bef2a97cf972f5e857affd6b7767eeb87d4dbddfc77f965efcb119f8f13deed1e613ba5baec86406f95d92fefc10419038eef8f7fb093fcf7bf902e5cbc130a28b5ce38e30c314d9b3650,0x5adad8b0408804f2cd80e75b6b4b55763881c29c7c1f26eea49eb5262b6c4ee6df21e46f558cd25dfe734e63b18851967b22491909f958424e1ad9d7a25ae6a145166626e6569ca96fc8568bae310d12dd21ce1379c5ddad62b1df9e8aa61b86350d0ab3b1835aaecc8aa89d8e19bbcbbb4c1fe7b0358c50742846599db6eadfe104b92166145f5b7e804c6cb6440bdb890a8db4401d4d4d472ea2b7e73ebfdfb3ac360d19970b9af5cf32b9730cddd974c6cdc13275c0c30dbd5fae7b06ead0703843202ec77ec6aa7541e5e4dbe34d7bf5c4065a2b878262aede773816259c0d8abc37d1e912ce3556876dc89537b553b736d4ec38ce2e0c49734750858a841ad4c1a166328c2cd66f1571f46d5c6d9b64d2cf4dae619be33424203be2ca39087f98b07af182420bb9a5e338f4de6d90b15e6753c0dc6536b928b0ee7e305e0fca177bbdc5de924c6cb8b105652a9778dfa61db6b2be97370aebcf793996fa6a18be4d798f1d5933f822915dcbf6dbcd9a4f148b96d12a20b2aaac72b4bf9577384a9934d0c51195fa3d33cbe78aadb1d9931fd4849a62d65445eeb0b754aaa3ec8e46ce1007672b1731a63085ad9c3bd9cabf34c706698e992e75f0490e83e2c21f210d6e3a05229e5bf056710a2d83286b3779df329f41540e23af09aedb24b300c6976c26c2999a1ee005f1ab924632543dc67ad52ea81f6818e3652dcfcfc5e02cb70840af9757b3b7beb8ab9d5bf736cead93bf52728fa9bf76bbfc2d09adcec921987c5cc7210cc4b0136a33ba84d6a18d3f8c377ed682091986dfff227392dc80e220e2f5563416b45be55fefcadb0777d74187057842c615d457eb65b24d9e644880a5f9575df2ee3ae086f421a3edde16c9b1df9e11b7c2671ddfb7cbbde3c913be74fe2efe74c709f1adfff777f7fefcc767ff7136f,0xccb7276fff12ee9cda7b6b528475e15fd36ef66c5229185ad8ee9f29ae46a4344cf4a720d27b32ae968145971d58029378e0ce1f06a75aef200d668dcec5629d2f803be2f81ad6bf1f6ac5adf493850eb945f851cd4b620dedd4f4707b8d6468418ddd1adffae0f99b5c2ee3595859de676f0ee5c39267b56e4a950b59a0adbc16bb3b3ad90db4c4b8d530b51360390f1b3c39ffb6b29a3749c52b8cf5e3c8339b34af1551f88f386bb72607cbb9d383eaac5a54f831234b1b4e44564e1231e8a3bc147a41c6fbcafd83de266da9c5521f038331654ab1f52db6b12e3b8bb14e36773c253adbc37f4e668acaa6332a5866e3b69071dc77ea775d124d178045793b207691204fe324e8a27473e5744f58635d6d0edde28df5b4690d3a798f58432798dfe6a62275d0154d6fafa20010241876e35dfef192536fdcc61ac0d567c58a8f6a222d4abbc56f13a87f016368ea163755e96e5d373b1fa2d6c7db1027769f7cc01776ee6f50848e5f3e9e84aebbb2daa44f066d83a952435173c1ab7a46ac7682b358added53eb611b8909459a3b37be7b0d519b08652b7544b3876e103225615f1c485b2435ff89b3637e0a6bdea396bdd6b779a80bb2929f79bed30f7fcf78dff83ecc4f704c03c533a8e32a56f11871e759cbc0fddb4924efd1ef7919b577414c56a977dd0edacbe8a95b938c20e80d78329d5c0d2775f857094b79d9254501dac801fb59d15dae56540300aedbbd51b0a62b6399f7c9abdc991f37926523a7eb13ed2c58c10f63c52e4d0fafb5013752287090133b719ba4de4fd5a68915b6754be1fff16da4b1fa236dc878c90020d5b603aafcd9d5efaa290d4e6e2dfbaf874403de284a2f4066a191526ef7772b9bd7c8bcb4ec44988430cac6fcda70d171f9dd4e05f9f159aa4ec85959185071b24362cfd980a25f3b30154aded6ce50f12107a2102c8671a0634e7362cfdfa1fc5d18ad43a248cc7a135f25d712733af768fc7e19565ae65362cee0475bbdf886b80f933f72020a9f721c65c90e3a3e4b6549e9b3b5e963752cb70abec13e6f933f7e29d36d84e2c9d9927b6b6a4bc164a8592a9fe27fc3c549428b46e7eca3c579a43651c5c387a905bb2b47db302c65cc4a2b66dd92c7a067e66b7e856bf2e273ff5a72b495334367bb7ff5aa8ef2c5e038eedf06186f881c7ec8a95c5972f8b5245b5f9a8bc3c6f5be034206f0d2a028bbade4e80421a85ad477f7de48b2630c35a2e05ddf26fe35a1216df2aa1986ff9fc6dc7b1a8bbf6f1bbff66b6f,0x129e7a10c1593b07ba7e55f783a81c6bdbced9dc37470a690ac60e65633a3eefc203af78b819ed5b372a3597e0d8d2a63c3b8f421df95aa39bffc0ee596571c3c0ee877c9683dd47629bcfadf6ce6e7bbf7a58a4e74d01b0b1334fa025b539a5311015671b1a30cfc42cdc3ce52828a4105be0fff065f40d064f0acb855d6a373f536a090d8de59bc332e53cd8fa74e24f16eea8ca6b4800efaf2e90a342b6a25aff524f7d1daa496bf356c7b598d4aa601e90daaaa8d987094843ca98f2dafdceaacf146bea5bff7ef7f0b5e99f1e632deeae75cb53de3c3a47280f6d9f88fe47b2a6c5b966958aebc15ebfced67f4792a396c55520d5612305d064ea008d3ef99e327ff1152f249f13ff2def909d2edfb23bfb5f47dfee07fced09f8f446c3361976db9e8f3e69f45396fd93c12f7ff7851459b3f87a3fa50ff86baebbbf3a58feed553a42a50f7bca6fea78e3943abd7aea594ef9780b97,1,0x46ea60c2de5e69b0efc105d3de0748558049182e5c59f17f74878a3283cbe751367897881ea37df4b80bc171456bfbada0062fb5a427f145ef7e5f7884809985cc49fc84167a1884dc9df25725def4b75d32a182923aeb85bbbf75cd6e6bf70a4212eb7dc4],
[0xe17a0808eeb21daa9836ebdbf0aafe76d208ab8ef7db908330909abd9a237f4a71d0f04eab36ee86772b9d6a83edf7428701ed2a354e4ea2d6412f49c9d43eed0840c5faae2da6a51d0ac0afa19b3a195ea6eec6fc14656adc401670e1e9a86f40177000ad69a3ba3ac0ec50e48c3bdb460b75306d0dda35d317c7b0e458fda1c7c26b40a762a7ce07a8f469bd53bab18da0534ea2b0ead6ae595cbe08bbc51dae1cb56aa790036c53c65858360d1d2ab2f2028b5a44d5889f1de46ac345f7168451878468194269171bd369f3a22c49b52747e80980f16a20579eb3019c01808877519e2bb71971620c45d26850f46b67b4f4f8302415710a6a348b55eda171beb205903ab02e5d00e3abdcfb9dcdbe223623913aa083f2b2a91a7332d81b7f3b07f2aa654ef35a69e9d4beae528d0337adaa7184a19b67ae9db9fecf0646d6a5ba7695ecd8167700ed9636f8abae4dee64fea07e61eef553388f0b77ee984bfae9b5837111c61ce86dde1c3f1b36e9d9d18bb03ee142f4d61c2b770a7fbc63f455e217c3c22ef6b555d009ac8e3bd4bd5719a288ee88dee826233e6b69da233dcf617f44bd37f5b734267f6913b252e74bc20b5883b98bade3e9b2d24059c7bee14b465a12d2dd6bc7a224203f0b38aab3c5cc22c2f39193fbc3c450f572ae6ed13f1cba837ae11a7e852a4115c56ba2c08aad464241921e34d405d3e64e2a3d37ae35ad55359abba62bc5bfa4ffed295db7bf1922211c470884645a53aa97e253224a9a6a0c57e07246cba852f7db2e9bf7d08afc3fbae11505c1079c0389a7912a407f1d2945e001bd28861aeafbae9de2a11aad7261374235f5ce5df5c738e7d2086a4ab69e1fd2b6778456b2c91a6b7f74addc66bba67151108888ccda73b19fb966ca505c9f248dfabca46e7ca4d2e2e98d40123b431bd4b8dd0fbfba292513516b2bf6947fd3bb473f3e5ae95e9a33adc60df7b5e9b06700f5c56f55cb91d609cb91703a975d730ed2b3fea2061f575317a16bfb98dd3b6ee5f4c49b7eba14a6ad446843e7fb5a40ceb6206d52b9b6e45aca6a3f61b0bd2b2da95c68c4b47910936e8d6c28f73ef45339aede307b45f6d051fac1066d5e2cb2bcbb57587b74b2cadceb573adfcf7055216a398e48c4b00563db766ce5bb62b15202b1ae3aa5b19cb166f05b9fbab299c14bd0ee34c62a30532eeb800e7f152058ccbd7fab478d81df988da96b2b5aecbcf4caf51358df0e3a99f8721b79d521f2e336ccab8f55f31ba4b994b5bbe61ef994e328930946262a977b6b973966754cae90ff18f8b756bd06cd1f6f0a2357409e4574de06b1fdef24d5426a918b396a5a8372f5b5062b29259f70ca6ee90f75e14088b3c9ae1d8393d0d6c3a08f5a73e35bba7d39b6b57ad42ded3e58e53c9f9a9ec2444bf39ce49b03ec52d279f7d8b05975404954818dab197c49b3cff2cbe9ff4625b3ec5d0e6cf6fbadd23efa7f8a58f572fe24174a9facc30973025c84eb1ace8f23cf68d58e497f772f465f6b484f68d2ca9ceb071d4b54fb53a6ed561171d3b72bf02d71be733a52e6f0d7545ea78180409180ebe798dc927be58e58e0213a65d2ae38d8df582ec8124326e91fc3564da5679c75107a3adbc36cebac32e1c2662432bd70b297e19c15394c012e2a3948a4cbbb26afa93833b1d952d73566eee97773229f837426acc110eb41c0106ebd4419e72b5cd206cb309b8e98465265d76f654156d623388cb2c6b6be49b159a156d7e0c4296b5033ab3473fe492f0d77cd69e028ba1f61dc1babbad9971ab2bba5ccbe7fb66c7271a8db6211a9cead95fccd39d0eff2df131d8e74e7647a539d44879cd5c6e9e707ff6b736e0302033aa86da74d2301deca91dd4fd5beb182017cc66845d151f566eae9af6f2a1d1d21f5a663337f6ef792cd9a2035f1aa1153123042ee04a898001ee4cb6c6dbf6ef26c6aef37c31b33547e0932371b3354676af3c41ed79ce3654dfb6b4774f439ac28ee9e789160f0cbad554ad30ade9f39013812315dff377aad534b890eea7640aefc68039c3bb013732df06d8f3d8cdaa4bb7ec77f2dde4b49505773b35ef299f51a462f9b0eecf7d2d9adf278b9b5b0e32e2b2d24b2ecb9b5c7017764e6453c4ad17a92ddbe493f63367c900e1452de7596ae3fda81504e2924218ce4867f9c21b4a9858b6af72a866e84ce07474356afefd74beef05a624ef4ce7befea28a521480fb3c923ec890bfb5607339258aeeb94326268c3a1d5e9406010e69f37cbbf9faeb18e59d74b3fe4a4a64834ace106c6ed076ac05ceb9769b5a971f80b1f5736e1f50ec94dc4c1c7617a6e9486bf74ffbc3ee9f2aaf02c8a876b0b603a8f64522d0b9b53fc5a5860b605299e36d24fc41268f117dc0cb8f67ccf12ed92216887a89f7ee9f24ff075be3ddfc3fc4c7ef92d473f9862867f99f0b53ee9ef7cc]
]
def traceAt (i : Nat) : List Nat := readTrace traceSymbols traceDistances ((lookupBlock traces i).getD 1)
def floorAt : Nat → Bool := floorTest target domain childrenAt traceAt
def symbols : Blocks Nat := [
[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000,0x3333333333333333,0x7777777777777777,0xaaaa0000aaaa0000,0xff000000ff0000,0xff00ff00ff00ff,0x5555ffff5555ffff,0x8888888888888888,0xf0f0f0f0f0f0f0f,0xff00ffffff00ffff,0xffff0000ffff],
[0xffffffff,0x5555555555555555,0xdddddddddddddddd,0x2222222222222222,0x3333000033330000,0xccccffffccccffff,0x8080808080808080,0x33ff33ff33ff33ff,0xcc00cc00cc00cc00,0xffccffccffccffcc,0xcccc0000cccc0000,0xffffffffcccccccc,0xffffff00ffffff,0xff000000ff000000,0xff88ff88ff88ff88,0x77007700770077],
[0xa0a0a0a0a0a0a0a0,0xffffffffaaaa0000,0xff880000ff880000,0x77ffff0077ffff,0xffff8888ffff8888,0xff008800ff0088,0xaaaa8888aaaa8888,0xffffffff88888888,0xeeee0000eeee0000,0xeeeeeeeeeeeeeeee,0xffa0ffa0ffa0ffa0,0x5f005f005f005f,0xa0a00000a0a00000,0xffffff00ffffff00,0xffffffffa0a0a0a0,0x33ff330033ff3300],
[0x7744774477447744,0xffffccccffffcccc,0xf0f0f0f0c0c0c0c0,0x7777770077777700,0x7070707070707070,0x7777000077770000,0x7700770077007700,0xa0ff0000a0ff0000,0xa0ffa0ffa0ffa0ff,0xaa00aa00aa00aa00,0x55ff000055ff0000,0x55ff55ff55ff55ff,0xeeeecccceeeecccc,0xffaaff00ffaaff00,0x5500ff005500ff,0xcc00cc00cc00cc],
[0x88ff888888ff8888,0xf0f0f0f0a0a00000,0xeeaacc00eeaacc00,0x33ff000033ff0000,0xf000f000f000f000,0x5555ffff00000000,0x4444cccc4444cccc,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0a0a0a0a0,0xffffffffaaaaaaaa,0xffff0000aaaa0000,0xffffff00aaaaaa00,0x7777777722222222,0xc0ffc0c0c0ffc0c0,0xf0f00000f0f00000,0xf0f0c0c0f0f0c0c0],
[0xff00cc00ff00cc,0xffff0000cccc0000,0xf888f888f888f888,0x777077707770777,0x707777707077777,0xf8f88888f8f88888,0xff888888ff888888,0x77777700777777,0xcccccc00cccccc,0xaaaaaa00aaaaaa00,0xcccccc00cccccc00,0xaaaaaaaaaaaa0000,0xcccccccccccc0000,0xf0f0f0f0f0f00000,0x7777777777770000,0xffffffffffff0000],
[0xff55ff55ff55ff55,0xaa00aa00aa00aa,0xccffccccccffcccc,0x22ee22ee22ee22ee,0xee00ee00ee00ee,0x80d580d580d580d5,0x55005500550055,0xffaaffaaffaaffaa,0x5555000055550000,0xa000a000a000a000,0xececccccececcccc,0xffffffffa0a00000,0xcccccccc80808080,0x333333337f7f7f7f,0x55ffff0055ffff,0xffaa0000ffaa0000],
[0x115533ff115533ff,0x135f135f135f135f,0xeca0eca0eca0eca0,0xdd55dd55dd55dd55,0x4444444444444444,0xdd55cc00dd55cc00,0x22aa22aa22aa22aa,0xececa0a0ececa0a0,0xa0a08080a0a08080,0x5555777755557777,0xa0a0a0a080808080,0x5555555577777777,0xaaaaaaaa88888888,0xa0a0a0a0a0a00000,0x555555555555ffff,0xd0d0d0d0d0d0d0d0],
[0xffff5555ffff5555,0x80cc80cc80cc80cc,0xa0ffa0a0a0ffa0a0,0xeecc0000eecc0000,0xeecceecceecceecc,0x44cc44cc44cc44cc,0xeeccaa00eeccaa00,0x3377337733773377,0xcc88cc88cc88cc88,0xf0a0f0a0f0a0f0a0,0xe0e0c0c0e0e0c0c0,0xcccccccc88880000,0x333333337777ffff,0xfcfcfcfcececcccc,0xaaaaaaaa00000000,0x15153f3f15153f3f],
[0xeaeac0c0eaeac0c0,0x30f0300030f03000,0x5500ff005500ff00,0x88cc888888cc8888,0xaaffaaaaaaffaaaa,0x88aa888888aa8888,0xcccc8888cccc8888,0xff00aa00ff00aa,0xffffaaaaffffaaaa,0xeeee0000cccc0000,0xeeeeeeeecccccccc,0x44444444cccccccc,0x55555555ffffffff,0x55550000ffff0000,0x3333333377777777,0xcccccccc88888888],
[0x33ff33ff22aa22aa,0xc0c0c0c080808080,0xff00ff00aa00aa,0x3f003f003f003f,0xffc0ffc0ffc0ffc0,0x3fffff003fffff,0xffc00000ffc00000,0xd5d5d5d5d5d5d5d5,0xaaaa8080aaaa8080,0xffffc0c0ffffc0c0,0xffffffffc0c0c0c0,0xf0f0f000f0f0f000,0xffff0000ff000000,0xffffffffff00ff00,0xc0ffc0ffc0ffc0ff,0xcccccccc00000000],
[0x33333333ffffffff,0x33333300ffffff00,0x33330000ffff0000,0xfff0ff00fff0ff00,0x30f030f33ff33ff,0xfcf0fcf0cc00cc00,0xfff0fff0ff00ff00,0xfffff0f0ffff0000,0xf0f0f0f000000000,0xdd55dd55cc00cc00,0x5555555500000000,0x22aa220022aa2200,0x33ff330000000000,0xffffcc00cc00cc00,0xffffff00ff00ff00,0xffff000000000000],
[0x5577557755775577,0xaa88aa88aa88aa88,0xf0c0f0c0f0c0f0c0,0xfcfcf0f0cccc0000,0xffccff00cccc0000,0xff0000ffff0000,0xff00ffffffffff,0xff00ff0000000000,0xffccffccff00ff00,0x33003300ff00ff,0xf000f003f003f,0xfff0fff0ffc0ffc0,0xf5f5f5f5d5d5d5d5,0xcc44cc44cc44cc44,0xff55ff55cc44cc44,0xff00ff00cc00cc],
[0xfccc0000fccc0000,0xfcccfcccfcccfccc,0x5757777757577777,0xa8a88888a8a88888,0xfcfcccccfcfccccc,0xf00ff000f00ff,0xf5f55555f5f55555,0xf0ff00fff0ff00ff,0xfcfc0000cccc0000,0xfcfcfcfccccccccc,0x333f333f33ff33ff,0xccc0ccc0cc00cc00,0xf000f00ff00ff,0xf0fff0f000ff0000,0x555555ff555555ff,0xffcc0000cccc0000],
[0xffccffcccccccccc,0xffffff00ffff0000,0xcc00cccccccccc,0xcc0000cccc0000,0x3333333333ff33ff,0xcccccccccc00cc00,0xf0f0f0f0f000f000,0xffffcccccccccccc,0x777777777777ffff,0x8888888888880000,0xc0c0c0c0c0c00000,0xff00ff00ff0000,0xff44ff44ff44ff44,0xdd00dd00dd00dd00,0xffffffffcc44cc44,0xff55ff55ff00ff00],
[0xcceecceecceeccee,0xccfcccfcccfcccfc,0xf000f000f000f0,0xffffffff00ff0000,0xff00ff00000000]
]
def headers : Blocks Nat := [
[0x504030201080706818,0x5030201080709717,0x50403020108070a818,0x5040302010807728,0x5040302010c0b728,0x5040302080c06728,0x504030201080c06828,0x5040301080c0d728,0x50e0201080c0a717,0x5030201080c09717,0x50201080c0a09727,0x504030201080c0a818,0x5040201080c0a728,0x5030201080c09727,0x5030201080c0a0f818,0x504030201080c0a828],
[0x50e030201080c727,0x5030201080c0f728,0x4030201080c10728,0x504030201080c738,0x504030201000706819,0x504030201000709818,0x50403020100070a819,0x5040e0302010007818,0x50403020100070f819,0x5040302010007729,0x5040302010c11729,0x5040302000c06729,0x504030201000c0609918,0x504030201000c060a919,0x504030201000c06829,0x5040301000c0d729],
[0x5040e0201000c0a818,0x504030201000c09818,0x5040201000c0a09828,0x504030201000c0a819,0x5040201000c0a729,0x504030201000c09828,0x504030201000c0a0f919,0x504030201000c0a829,0x50e030201000c0f828,0x5030201000c0f729,0x5040e030201000c828,0x504030201000c0f829,0x4030201000c10729,0x504030201000c739,0x504030201000b06819,0x504030201000b0a819],
[0x504030201000b729,0x5040302010807718,0x504030201081106819,0x5040302010811729,0x5040302000806729,0x503020100080609818,0x5040302010008060a919,0x504030201000806829,0x504030100080d729,0x50e020100080a718,0x5030201000809718,0x5020100080a09728,0x50403020100080a819,0x504020100080a729,0x5030201000809728,0x503020100080a0f819],
[0x50403020100080a829,0x50e0302010008728,0x503020100080f729,0x4030201000810729,0x5040302010008739,0x5040302120111729,0x504030201001171a,0x5040302011162a,0x50403021201000a819,0x5040302120100729,0x5040302010007719,0x50403020100110681a,0x504030201001109819,0x50403020100110a81a,0x504030201000b719,0x5040e0302010011819],
[0x50403020100110f81a,0x504030201001172a,0x5040302000613729,0x5040302000614729,0x5040302000662a,0x50403020100130a819,0x5040302010013729,0x50403020100140a819,0x5040302010014729,0x504030201000609819,0x50403020100060a81a,0x50403020100061081a,0x504030201000672a,0x5040301000d62a,0x5040e0201000a719,0x5040302010009719],
[0x5040201000a09729,0x504030201000a71a,0x5040201000a62a,0x504030201000910819,0x5040302010009729,0x50403021501000a819,0x504030201000a0f81a,0x504030201000a1081a,0x504030201000a72a,0x503021501000f729,0x50e030201000f729,0x5030201000f62a,0x5040302150100729,0x5040e03020100729,0x504030201000f72a,0x4030201001062a],
[0x504030201001072a,0x5040302010063a,0x5030201081609717,0x50403020108160a818,0x5040302010816728,0x504030201001617818,0x504030201180016828,0x504190302010016828,0x5040302011a0016828,0x1b050403020100160a918,0x1b05040302010016828,0x50403020100161c818,0x504031d02010016828,0x504030201001611819,0x504030201001609818,0x50403020100160a819],
[0x5040302010016729,0x5041e0201000a719,0x504030201001f719,0x5041e03020100729,0x5041e0302012007818,0x5041e0201200c0a818,0x504030201200c1f818,0x5041e030201200c828,0x211e02010c09616,0x21041e02010c0a717,0x21040302010c1f717,0x21041e0302010c727,0x5041e0201180807817,0x5041e0201080c17817,0x5041e020118080c827,0x5041e0302010807818],
[0x51e0201080c09717,0x5041e0201080c0a818,0x504030201080c1f818,0x5041e030201080c828,0x5041e0201180007818,0x5041e0201000c17818,0x5041e020118000c828,0x5041e1d02010007818,0x5041e0201000c1c818,0x5041e1d0201000c828,0x504220302010007818,0x504030201000c23818,0x50422030201000c828,0x5041e0302010007819,0x5041e0201000c09818,0x5041e0201000c0a819],
[0x5041e030201000c0a919,0x504030201000c1f819,0x5041e030201000c829,0x524040302012007818,0x52404030201200c0a918,0x52404030201200c828,0x5240302010807718,0x5030201080c25717,0x524030201080c0a818,0x524030201080c728,0x5040302012607718,0x504030201260c0a818,0x504030201260c728,0x524040302010007819,0x504030201000c25818,0x52404030201000c0a919],
[0x52404030201000c829,0x2705040302010807818,0x270504030201080c828,0x2705040302010007819,0x270504030201000c0a919,0x270504030201000c829,0x504030228010c728,0x504030229010c729,0x5042a0302012007818,0x5042a0201200c0a818,0x504030201200c2b818,0x5042a030201200c828,0x52d0302012c0c727,0x5040302012c07718,0x50302012c0c09717,0x5040302012c0c0a818],
[0x5040302012c0c728,0x2e05040302012007818,0x2e0504030201200c828,0x52d040201182007817,0x5040201200c2f716,0x52d040201200c17817,0x52d04020118200c827,0x504030201182007818,0x504030201200c17818,0x50403020118200c828,0x5040302012030717,0x504190302012007818,0x50419030201200c828,0x5040302011a2007818,0x5040302011a200c828,0x531040302012007818],
[0x53104030201200c828,0x5040332012007717,0x504033201200c0a817,0x504033201200c727,0x1b05040302012007818,0x1b0504030201200c0a918,0x1b0504030201200c828,0x504031d02012007818,0x504030201200c1c818,0x504031d0201200c828,0x5040302012033717,0x52d040302012007818,0x52d04030201200c828,0x5040301203534717,0x5040301200734718,0x504030201200736818],
[0x5040302012035718,0x504030201200735818,0x5040302012007719,0x504030201200c35818,0x504030201200c07819,0x503020137200c717,0x50403020138200c818,0x504030201200c09818,0x504030201200c0a819,0x504030201200c729,0x50403020118002007918,0x50403020118200c11918,0x50403020100200c17918,0x5040302011800200c928,0x504030201002007819,0x504030201200c11819],
[0x50403020100200c0a919,0x50403020100200c829,0x504030201003907819,0x504030201000c3a818,0x504030201000c3b819,0x50403020100390c829,0x50403023c080c728,0x210403023c010c727,0x50403023c010807818,0x50403023c01080c828,0x213d02010c09616,0x21043d02010c0a717,0x21040302010c3e717,0x21043d0302010c727,0x5043d0302010807818,0x53d0201080c09717],
[0x5043d0201080c0a818,0x504030201080c3e818,0x5043d030201080c828,0x21040302011a0c727,0x212d0302010c07717,0x212d0302010c627,0x21040302010c07718,0x21040302010c3f717,0x21030201400c09716,0x210302010c09617,0x21040302010c09717,0x21040302010c0a718,0x21040302010c628,0x21040341010807717,0x21040341010c0b717,0x2104034101080c727],
[0x212d0302010807717,0x212d0302010c0b717,0x212d030201080c727,0x21040302010807718,0x21040302010c0b718,0x21030201080c09717,0x2104030201080c0a818,0x2104030201080c728,0x5040341010807717,0x5040341010c0b717,0x504034101080c727,0x2105040302010807818,0x2105040302010c0b818,0x210504030201080c828,0x504030242010c07817,0x504030242010c727],
[0x52d0201180807717,0x52d020118080c07817,0x50201080c2f616,0x52d0201080c17717,0x52d020118080c727,0x504030201180807818,0x50403020118080c07918,0x5030201080c43717,0x504030201080c17818,0x50403020118080c828,0x5040302011a0807818,0x5040302011a080c828,0x1b05040302010807818,0x1b0504030201080c828,0x504030244010807818,0x50403024401080c828],
[0x504031d02010807818,0x504030201080c1c818,0x504031d0201080c828,0x52d030201080734817,0x5030201080733717,0x52d0302010807718,0x5030201080c33717,0x52d030201080c07818,0x2d030201080c45717,0x52d030201080c0b818,0x52d030201080c0a818,0x52d030201080c728,0x504030201080734818,0x504030201080736818,0x5030201080735718,0x504030201080735818],
[0x5040302010807719,0x5030201080c35718,0x504030201080c35818,0x504030201080c07819,0x5040302080c46718,0x504030201080c46818,0x4030201080c45718,0x504030201080c0b819,0x504030201080c3f818,0x503020108400c09817,0x5030201080c09718,0x503020108400c0a817,0x5030201080c0a09818,0x504030201080c09818,0x504030201080c0a819,0x504030201080c729],
[0x5043d0302010007818,0x5043d0201000c0a818,0x504030201000c3e818,0x5043d030201000c828,0x212d0302010007717,0x212d0302010c11717,0x212d030201000c727,0x21040302010007718,0x21040302010c11718,0x21030201000c09717,0x2104030201000c0a818,0x2104030201000c728,0x52d020118000807817,0x52d020118080c11817,0x5020100080c2f716,0x52d020100080c17817],
[0x52d02011800080c827,0x50403020118000807918,0x50403020118000c0b918,0x50403020118080c11918,0x50403020100080c17918,0x5040302011800080c928,0x52d030201000807818,0x52d030201080c11818,0x52d03020100080c828,0x504030201000807819,0x504030201000c0b819,0x504030201080c11819,0x503020100080c09818,0x50403020100080c0a919,0x50403020100080c829,0x504034801470c0a817],
[0x504034801470c727,0x490504030201470c0a918,0x490504030201470c828,0x5044a0302010c17817,0x5044a030201180c827,0x4905040302010c17818,0x490504030201180c828,0x52d040348010c07817,0x52d040348010c727,0x5040348010c07718,0x5040348010c09717,0x5040348010c0a718,0x5040348010c628,0x504030248010c0a818,0x504030248010c728,0x52d4a0302010c07817],
[0x52d4a0302010c727,0x54b040302010c727,0x49052d040302010c07918,0x49052d040302010c828,0x5044a0302010c07818,0x54a0302010c09717,0x5044a0302010c0a818,0x5044a0302010c728,0x5040302010c4c718,0x4905040302010c07819,0x4905040302010c09818,0x4905040302010c0a819,0x4905040302010c729,0x504030201470035818,0x504030201470007819,0x5040302014d000c817],
[0x50403020147000c09918,0x50403020147000c0a919,0x50403020147000c829,0x50403021a180007818,0x50403021a000c17818,0x50403021a18000c828,0x52d024e01180007817,0x5024e01000c2f716,0x52d024e01000c17817,0x52d024e0118000c827,0x50403024e01180007918,0x50403024e01000c17918,0x50403024e0118000c928,0x52d040201180007818,0x52d04020118000c07918,0x52d04020118000c11918],
[0x5040201000c2f717,0x52d040201000c17818,0x52d04020118000c828,0x504030201180035818,0x50403020118000735918,0x504030201180007819,0x50403020118000c35918,0x50403020118000c07919,0x50403020118000c11919,0x504030201000c43818,0x504030201000c17819,0x50403020118000c829,0x5040302010030718,0x504030201000730818,0x504190302010007819,0x504030201000c30818],
[0x50419030201000c07919,0x50419030201000c0a919,0x50419030201000c829,0x5040302011a000736918,0x5040302011a0007819,0x5040302011a000c07919,0x5040302011a000c0a919,0x5040302011a000c829,0x50403024f010007818,0x50403024f01000c828,0x531040302010007819,0x53104030201000c07919,0x504030201000c50818,0x53104030201000c0a919,0x53104030201000c829,0x504030232010007818],
[0x50403023201000c0a918,0x50403023201000c828,0x504510302010007818,0x50451030201000c828,0x1b05040302010007819,0x1b0504030201000c07919,0x1b0504030201000c0a919,0x1b0504030201000c829,0x504035202010007818,0x504030201000c53818,0x50403520201000c828,0x504030244010007819,0x50403024401000c07919,0x50403024401000c829,0x5040302010054718,0x5040355020100728],
[0x52d03024e010007818,0x52d03024e01000c828,0x50403024e010007819,0x503024e01000c09818,0x50403024e01000c0a919,0x50403024e01000c829,0x504560302010007818,0x504030201000c57818,0x50456030201000c828,0x504031d02010007819,0x504031d0201000c07919,0x504030201000c58818,0x504030201000c1c819,0x504031d0201000c829,0x5040302015907718,0x504030201590c0a818],
[0x504030201590c728,0x50403025a0007718,0x50403025a000c0a818,0x50403025a000c728,0x5040302015a0007818,0x5040302015a000c0a918,0x5040302015a000c828,0x52d04030201000734918,0x5040302010033718,0x504030201000733818,0x52d040302010007819,0x504030201000c33818,0x52d04030201000c07919,0x52d04030201000c11919,0x52d04030201000c0a919,0x52d04030201000c829],
[0x5040302015b07718,0x50302015b0c09717,0x5040302015b0c0a818,0x5040302015b0c728,0x5040302015c0007818,0x5040302015c000c0a918,0x5040302015c000c828,0x504035d010007718,0x5035d01000c09717,0x504035d01000c0a818,0x504035d01000c728,0x50403025d010007818,0x50403025d01000c0a918,0x50403025d01000c828,0x504030201005e718,0x5f05040302010007819],
[0x5f05030201000c09818,0x5f0504030201000c0a919,0x5f0504030201000c829,0x504030201000713819,0x504030201003534818,0x504030201000734819,0x504030201003536818,0x504030201000736819,0x5040302010035719,0x504030201000735819,0x504030201000771a,0x504030201000c35819,0x504030201000c0781a,0x50460030201000c819,0x504030201000c1181a,0x504030201000c61819],
[0x504030201000c0a61919,0x504030201000c3f819,0x504030201000c0a3f919,0x50403020100400c09918,0x50403026201000c09918,0x504030201000c09819,0x50403020100400c0a918,0x504030201000c0a09919,0x504030201000c0a81a,0x504030201000c72a,0x504030228010017818,0x504030228011800828,0x5040302010063718,0x504030229010017819,0x504030229011800829,0x5030228010009718],
[0x50403022801000a819,0x5040302280100729,0x5040302010064719,0x504030229010009819,0x50403022901000a81a,0x504030229010072a,0x5042a020100160a818,0x50403020100162b818,0x5042a0302010016828,0x2e05040302011611818,0x2e05040302010016828,0x5040302012065717,0x504030201201666818,0x504670302012016828,0x50403020118201611918,0x50403020100201617918],
[0x50403020118002016928,0x504030201201668818,0x504030201201611819,0x5030201003716717,0x504030201003816818,0x5040302010020160a919,0x504030201002016829,0x504030201206911819,0x504030201002069829,0x5042a0201000a719,0x504030201002b719,0x5042a03020100729,0x5042a0302012011819,0x5042a020100200a819,0x50403020100202b819,0x5042a0302010020829],
[0x52d030201002c728,0x5030201002c09718,0x504030201002c0a819,0x504030201002c729,0x50403026a012011818,0x50403026a010020828,0x6b040302012011718,0x6b040302010020728,0x504030201202c11819,0x50403020100202c829,0x5040302016c2011818,0x50403020100206d818,0x5040302016c0020828,0x2e05040302012011819,0x2e05040302010020829,0x50403020100203b819],
[0x504030201392011819,0x504030201003920829,0x504030201206e718,0x5046f03020120728,0x5040302012066719,0x5046703020120729,0x5040302012070717,0x5040302420120727,0x5020108202f616,0x52d0201082017717,0x52d0201180820727,0x50403020118200b818,0x504030201082017818,0x504030201180820828,0x504033201200b717,0x5040332010820727],
[0x1b0504030201200b818,0x1b05040302010820828,0x52d0302010820728,0x5040302012046718,0x504030201200b719,0x5030201082009718,0x50403020108200a819,0x5040302010820729,0x21040302012011718,0x21040302010020728,0x50403020100200b819,0x504030201082011819,0x504030201000820829,0x5040302010071718,0x5040302720100728,0x52d040201182011818],
[0x504020100202f717,0x52d040201002017818,0x52d040201180020828,0x5040302730120718,0x504030201182074818,0x50403021201182011918,0x5040302750120717,0x504030201182068818,0x504030201182011819,0x50403020118002011919,0x5040302012076718,0x504030201002017819,0x504030201180020829,0x504190302012011819,0x504190302010020829,0x5040302770100728],
[0x5310302011a0020828,0x5040302011a2011819,0x5040302011a0020829,0x5040302017811718,0x5040302010078728,0x5040302012079718,0x5040302012620728,0x531040302012011819,0x531040302010020829,0x504030201007a0a818,0x504030201007a728,0x504030201207b718,0x5040302017c200a818,0x5040302017c20728,0x5040332012011718,0x50403320100200a818],
[0x5040332010020728,0x1b05040302012011819,0x1b050403020100200a919,0x1b05040302010020829,0x504031d02012011819,0x504030201002058818,0x50403020100201c819,0x504031d02010020829,0x52d040302012011819,0x52d040302010020829,0x5040302017d11718,0x504030201007d0a818,0x504030201007d728,0x504030201207e718,0x5040302015b200a818,0x5040302015b20728],
[0x5040302015c2011818,0x5040302015c00200a918,0x5040302015c0020828,0x504035d012011718,0x504035d0100200a818,0x504035d010020728,0x5f05040302012011819,0x5f050403020100200a919,0x5f05040302010020829,0x5040302012074719,0x504037f012011718,0x504030212012011819,0x5040302012068719,0x580040302012011819,0x504030201201171a,0x50403020100201181a],
[0x504030201002081818,0x5030201003720718,0x504030201003820819,0x5040302010082718,0x504030201002009819,0x50403020100200a81a,0x504030201002072a,0x5040302830100728,0x5040302840100729,0x50403020100083b819,0x50403020100390b819,0x504030201083911819,0x504030201000839829,0x504030201470085818,0x50403020147003a818,0x50403020147003b819],
[0x504030201470039829,0x5040302860100728,0x5040302011a003b819,0x5040302011a0039829,0x503024e01003a718,0x50403024e01003b819,0x50403024e010039829,0x5040302010085719,0x504030201003a719,0x504030201003b71a,0x50403020100391181a,0x504030201003972a,0x50403020147006e818,0x5046f0302014700828,0x504030201470066819,0x504670302014700829],
[0x5040302010087719,0x504030201880087819,0x50403020188000a819,0x5040302018800729,0x5040302890100729,0x504030201006e719,0x5046f03020100729,0x50467030201000a81a,0x504030201006671a,0x504670302010072a,0x50403028a01000a818,0x50403028a0100728,0x5040302443c0100828,0x50403023c01000a819,0x50403023c0100729,0x210403023c0100728],
[0x403023c010045718,0x50403023c01000b819,0x50403023c010008829,0x5043d0201180011818,0x5043d02010017718,0x5043d02011800728,0x5043d0302010011819,0x5043d0201000a719,0x504030201003e719,0x5043d03020100729,0x213d02010009617,0x21043d0201000a718,0x2104030201003e718,0x21043d03020100728,0x5043d030201000b819,0x53d0201000809718],
[0x5043d020100080a819,0x50403020100083e819,0x5043d0302010008829,0x212d0302014700727,0x21030201470009717,0x210403020147000a818,0x21040302014700728,0x21040302011a00728,0x212d0302010011718,0x212d03020100628,0x21040302010011719,0x2104030201003f718,0x210302010009618,0x21040302010009718,0x2104030201000a719,0x210403020100629],
[0x21040302015b0b718,0x21040302015b08728,0x40341018b000b717,0x403410100088c717,0x40341018b0008727,0x21040302018b000b818,0x210403020100088c818,0x21040302018b0008828,0x2104038d017d0b716,0x2104038d01087d726,0x21040341017d0b717,0x2104034101087d727,0x2104038d4101000b817,0x2104038d41010008827,0x2104034101000b718,0x21040341010008728],
[0x212d030201000b718,0x212d0302010008728,0x2104030201000b719,0x2104030201000811819,0x21030201000809718,0x210403020100080a819,0x21040302010008729,0x21040302018e08728,0x5040302018b000b818,0x50403020100088c818,0x5040302018b0008828,0x504038d017d0b716,0x504038d01087d726,0x5040341017d0b717,0x504034101087d727,0x504038d4101000b817],
[0x504038d41010008827,0x504034101000b718,0x5040341010008728,0x210504030201000b819,0x2105040302010008829,0x5040302018e080b819,0x5040302018e08729,0x504030201008f718,0x5040302900100728,0x504030201470070817,0x504030242014700827,0x52d020147000817817,0x52d020118470008827,0x5040302011847000b918,0x50403020147000817918,0x50403020118470008928],
[0x52d030201470008828,0x504030201470046818,0x50403020147000b819,0x503020147000809818,0x5040302014700080a919,0x504030201470008829,0x5040302010070718,0x5040302420100728,0x52d020118000811818,0x5020100082f91716,0x5020100082f617,0x52d0201000817718,0x52d0201180008728,0x504030201180046818,0x4030201180045718,0x50403020118000b819],
[0x50403020118000811919,0x5030201000843718,0x504030201000817819,0x504030201180008829,0x40302011a0045718,0x5040302011a000b819,0x5040302011a0008829,0x5040302017c08728,0x50403023201000b818,0x504030232010008828,0x1b0504030201000b819,0x1b05040302010008829,0x50403024401000b819,0x504030244010008829,0x50403024e010046818,0x50403024e01000b819],
[0x50403024e010008829,0x504031d0201000b819,0x50403020100081c819,0x504031d02010008829,0x2d030201000845718,0x52d03020100080b819,0x52d030201000811819,0x52d03020100080a819,0x52d0302010008729,0x5040302010046719,0x504030201000b46819,0x4030201004592718,0x504030201000b92819,0x40302010045619,0x4030201000b45719,0x504030201000b71a],
[0x504030201000846819,0x4030201000845719,0x50403020100080b81a,0x50403020100081181a,0x50403020100083f819,0x5030201089309717,0x5030201940809718,0x5030201089509717,0x503026201000809818,0x5030201000809719,0x503020100080a09819,0x504030201000809819,0x50403020100080a81a,0x504030201000872a,0x50403020196000a819,0x5040302019600729],
[0x5040302010097719,0x59804030201000a81a,0x598040302010072a,0x5040302990100728,0x50403029a01000a819,0x50403029a0100729,0x50403020118009b818,0x50403020118009c819,0x504030201008e17819,0x50403020118008e829,0x5040302011a009c819,0x5040302011a008e829,0x504030201009b719,0x504030201009d719,0x504030201009c71a,0x504030201008e0a81a],
[0x504030201008e72a,0x50403020147009e818,0x5040302019f47000a918,0x5040302019f4700828,0x50403480147000a818,0x5040348014700728,0x5044a0302014700828,0x49050403020147000a919,0x4905040302014700829,0x5044a0302010017818,0x5044a0302011800828,0x50403020100a0718,0x4905040302010017819,0x4905040302011800829,0x504030201009e719,0x5040302019f009e819],
[0x5040302019f000a819,0x5040302019f00729,0x504034801a1000a818,0x504034801a100728,0x52d0403480100728,0x5040348010009718,0x504034801000a719,0x50403480100629,0x50403024801a100828,0x50403024801000a819,0x5040302480100729,0x52d4a03020100728,0x54b0403020100728,0x49052d0403020100829,0x54a0302010009718,0x5044a030201000a819],
[0x5044a03020100729,0x4905040302010009819,0x50403020100a2719,0x490504030201000a81a,0x4905040302010072a,0x50403020100a3719,0x504a403020100729,0x504a41d02014700828,0x5040302014700a5818,0x504a60302014700828,0x504a40302a70100818,0x504a4030201470011919,0x5040302014700a3819,0x504a40302014700829,0x50403020147a8728,0x5a90302011a4700828],
[0x5a9040302a70100818,0x5a904030201470011919,0x5a9040302014700829,0xaa0504030201470009918,0xaa050403020147000a919,0xaa05040302014700829,0x52d04020118470011918,0x504020147002f717,0x52d040201470017818,0x52d040201184700828,0x5040302a7011800818,0x504030218470074818,0x50403020118470011919,0x504030201470043818,0x504030201470017819,0x504030201184700829],
[0x504190302a70100818,0x50419030201470011919,0x504190302014700829,0x5040302a7011a00818,0x5040302011a470011919,0x5040302011a4700829,0x5040302014726728,0x531040302a70100818,0x53104030201470011919,0x531040302014700829,0x504510302014700828,0x1b05040302a70100818,0x1b0504030201470011919,0x1b0504030201470009918,0x1b050403020147000a919,0x1b05040302014700829],
[0x504031d02a70100818,0x504031d0201470011919,0x504030201470058818,0x50403020147001c819,0x504031d02014700829,0x50403ab014700728,0x52d040302a70100818,0x52d04030201470011919,0x52d040302014700829,0x504ac0302014700828,0xad05040302014700829,0x5030201475b09717,0x504030201475b0a818,0x504030201475b728,0x5040302015c47000a918,0x5040302015c4700828],
[0x504035d01470011818,0x5035d01470009717,0x504035d0147000a818,0x504035d014700728,0x5f0504030201470011919,0x5f05030201470009818,0x5f050403020147000a919,0x5f05040302014700829,0x5040302a70100719,0x5040302a7010011819,0x5040302a7014700819,0x504030201470074819,0x504030201470068819,0x50403020147001181a,0x504030201ae4700819,0x5040302014d00718],
[0x5040302014d4700818,0x504030201470009819,0x50403020147000a81a,0x504030201470072a,0x5041902011800729,0x5040302af1a0017818,0x50403021a1800b0818,0x5040302af1a1800828,0x504030273011a00818,0x5040302011a180011919,0x5040302011a0076818,0x5040302011a0017819,0x5040302011a1800829,0x5040201af002f717,0x52d040201af0017818,0x50402011800b1717],
[0x52d0402011800b0818,0x52d040201af1800828,0x504030201af0043818,0x504030201af0017819,0x5040302011800b2818,0x5040302011800b0819,0x504030201af1800829,0x504b302010017718,0x504b302011800728,0x504b3024e010017818,0x504b3024e011800828,0x52d024e01180011818,0x5024e01002f617,0x52d024e010017718,0x52d024e011800728,0x50403024e01180011919],
[0x503024e010043718,0x50403024e010017819,0x50403024e011800829,0x50403020100b4718,0x50403b5020100728,0x504b602010017718,0x504b602011800728,0x5b70302010017718,0x5b70302011800728,0x5040302b8010017819,0x5040302b8011800829,0x52d040201180074818,0x52d0402b90100717,0x52d0402011800ba818,0x52d040201180011819,0x5040201002fbb717],
[0x5040201002f91717,0x5040201002fbc717,0x5040201002f618,0x52d0402010017719,0x52d0402011800729,0x5bd0403020100728,0x5be0402010017718,0x5be0402011800728,0x504bf0302010017819,0x504bf0302011800829,0x5040302730100719,0x504030273010011819,0x504030201180074819,0x50403021201180011919,0x5040302750100718,0x504030201180068819],
[0x58004030201180011919,0x5040302b90100718,0x5040302011800ba819,0x50403020118001181a,0x5040302010076719,0x5040302010043719,0x504030201001771a,0x504030201180072a,0x50403020100c0719,0x50403020100c10a819,0x50403020100c1729,0x5041903020100b0819,0x50419030201af00829,0x5040302c20100729,0x504190302b80100829,0x50419030201001181a],
[0x50419030201000a81a,0x504190302010072a,0x5310302011a00729,0x5040302011a00b0819,0x504030201af1a000a919,0x504030201af1a00829,0x504030232011a00828,0x1b05040302011a00829,0x50403024e011a00829,0x50403c3020100728,0x5040302b8011a00829,0x5040302011a001c819,0x504031d02011a00829,0x504c403020100728,0x50302011a00c5718,0x5040302011a00c6819],
[0x50403c702011a00829,0x504bf0302011a00829,0x5040302011a001181a,0x5040302011a000a81a,0x5040302011a0072a,0x5040302017879718,0x5040302012678728,0x5040302012679719,0x504030201260a719,0x50403020126629,0x5040302010079719,0x5040302012611719,0x50403020100260a819,0x5040302010026729,0x5310403020100b0819,0x53104030201af00829],
[0x50403024f010011819,0x50403024f0100729,0x53104030201001181a,0x5040302010050719,0x53104030201000a81a,0x531040302010072a,0x504c80201000a719,0x50403020100c9719,0x504c803020100729,0x1b04030201af00729,0x504031d020100b0819,0x504030201af001c819,0x504031d0201af00829,0x50403020100b1718,0x52d0403020100b0819,0x52d04030201af00829],
[0x50403020100b2719,0x50403020100b071a,0x504030201af0009819,0x504030201af000a81a,0x504030201af0072a,0x504030201007b719,0x504030201007c0a819,0x504030201007c729,0x5040302320100ca818,0x504cb0302320100828,0x50403cc020100718,0x504030232010011819,0x504030232010009818,0x50403023201000a819,0x5040302320100729,0x504510302010011819],
[0x50451030201000a819,0x5045103020100729,0x1b0504030201cd00818,0x504ce03020100718,0x1b05046003020100819,0x1b0504030201001181a,0x1b05040302010061819,0x1b0504030201003f819,0x1b05040302010009819,0x50403020100cf719,0x1b0504030201000a81a,0x1b05040302010072a,0x50403d0020100728,0x50403d102010011819,0x50403d1020100729,0x50403024401001181a],
[0x504030244010072a,0x504030201d3d2718,0x504030201d3628,0x50403020100d2718,0x504030201d311718,0x50403020100d3728,0x50403d402010011819,0x50403d4020100729,0x50403024e01d3728,0x50403d4024e0100829,0x50403020100d5719,0x504b303020100729,0x50403024e0100d5819,0x504b303024e0100829,0x503b84e010009718,0x50403b84e01000a819],
[0x50403b84e0100729,0x50403024e01001c819,0x504031d024e0100829,0x52d03024e010011819,0x52d03024e0100729,0x50403d6020100719,0x50403024e01001181a,0x50403d7024e0100819,0x503024e010009719,0x50403024e010009819,0x50403024e01000a81a,0x50403024e010072a,0x50403d8020100728,0x50403d902010009818,0x50403d90201000a819,0x50403d9020100729],
[0x504b6020100da718,0x504b60201db00728,0x504b6020100dc719,0x504b6020100629,0x504b60201000a719,0x50403020100dc719,0x504b603020100729,0x5b7030201000a719,0x5b703020100629,0x5040302b801001c819,0x504031d02b80100829,0x4ac0302b80100728,0xad040302b80100729,0x50403dd020100718,0x5040302b8010009819,0x5040302b801000a81a],
[0x5040302b8010072a,0x504bf030201001c819,0x504bf031d020100829,0x504031d0201001181a,0x5040302010058719,0x504030201001c71a,0x504031d02010072a,0x50403020100de719,0x5040302010059de819,0x5040302015974718,0x5040302015911719,0x504030201005911819,0x50403020100590a819,0x5040302010059729,0x5040302015a0011819,0x5040302015a000a819],
[0x5040302015a00729,0x5040302ab0100729,0x52d040302010074819,0x52d0403020100ba819,0x52d04030201001181a,0x52d04030201000a81a,0x52d040302010072a,0x504df03020100728,0x504e003020100729,0x5e103020100629,0x50403020100e2719,0x503020100c5e3718,0x503020100c5619,0x50403020100c5719,0x50403020100c671a,0x50403c702010072a],
[0x50403020100e4719,0x504030201e500e4819,0x504030201e5000a819,0x504030201e500729,0x5040302e60100729,0x504ac03020100729,0xad0504030201000a81a,0xad05040302010072a,0x5e704030201000a819,0x5e70403020100729,0x5be040201000a719,0x5be0403020100729,0x504bf030201000a81a,0x504bf0302010072a,0x5040302015be8718,0x50302015be909717],
[0x5040302015be90a818,0x5040302015be9728,0x5040302017d7e718,0x50302015b7d09717,0x5040302015b7d0a818,0x5040302015b7d728,0x40302015bba618,0x5040302015b7e719,0x50302015b09618,0x5040302015b0a719,0x5040302015b629,0x504030201007e719,0x5040302015b11719,0x5030201005b09718,0x504030201005b0a819,0x504030201005b729],
[0x5040302015c00e8818,0x5040302015c00e90a918,0x5040302015c00e9828,0x5040302015cea000a918,0x5040302015cea00828,0x5040302015c0011819,0x5040302015c000a819,0x5040302015c00729,0x4035d017dba617,0x504035d017d11718,0x5035d01007d09717,0x504035d01007d0a818,0x504035d01007d728,0x4035d01ea00ba717,0x504035d01ea0011818,0x5035d01ea0009717],
[0x504035d01ea000a818,0x504035d01ea00728,0x4035d0100ba618,0x504035d010011719,0x5035d010009618,0x504035d01000a719,0x504035d0100629,0x50403025d017d11818,0x50403025d01007d828,0x50403025d01ea00828,0x50403025d010011819,0x503025d010009718,0x50403025d01000a819,0x50403025d0100729,0x5f0403020100ba719,0x5f0504030201001181a],
[0x5f050302010009719,0x50403020100eb719,0x5f0504030201000a81a,0x5f05040302010072a,0x504ec03020100719,0x504030201007471a,0x504030212cd00718,0x50403021201cd00818,0x504600302120100819,0x50403027f010011819,0x5040302127f010011919,0x504030212ed010011919,0x50403021201001181a,0xee0504030201cd00818,0x504030201cd00719,0x504600302010071a],
[0x504030201cd0011819,0x50460030201001181a,0x504030201006871a,0x58004030201001181a,0x504ef03020100719,0x50403020100ba71a,0x504030201001171b,0x504030201006171a,0x5040302f001000a819,0x504030201000a6181a,0x504030201003f71a,0x504030201000a3f81a,0x5040302f101000a819,0x504030201000af281a,0x504030201009309818,0x504030201940009819],
[0x504030201009509818,0x504030262010009819,0xf305040302010009819,0x504030201000971a,0x504030201000a0981a,0x50403020100f471a,0x504030201000af481a,0x504030201000a71b,0x5040302010062b]
]
def drops : Blocks Nat := [
[0xef3c90,0x794551,0x758692,0x79f6d3,0xef3c92,0x7596d3,0x759692,0xf9f6d3,0x75c692,0xd30c92,0xf38692,0x748,0xb08,0x74c,8,0xaa8b0c],
[0x550008,0xc92288,0xbaf2c8,0xbaf288,0x759288,0xc92088,0x288,0xd96550,0x554108,0xcb0808,0x288010,0x7961a7,0xd14551,0xaef38c,0xc90008,0xf18692],
[0xb08010,0x74cb28,0x6df38c,0x6d9008,0x92288,0x6d9288,0x8f3c90,0x551008,0x8d3c90,0x6d30d0,0xfaf288,0x92698,0xc92698,0x3efaa8,0x1d7550,0x551010],
[0x38c010,0xaa8010,0xd71c90,0x196550,0x196698,0x748010,0xef3cb0,0x38cb28,0x692cb0,0x79c749,0x749288,0x551048,0x796550,0xaa8810,0x3df6d3,0xb49288],
[0xb49050,0x38c110,0xb4d550,0xf1c749,0x79c74d,0xd71c92,0xd30808,0x1df288,0x698008,0x49288,0xc92008,0x554008,0xcb0008,0x2c9288,0x3df698,0x3cd758],
[0xd96698,0xbaf2c9,0xb49051,0xf1c692,0xb4d551,0xb0c,0x551,0x3df6d9,0x1d7551,0xd14108,0x79f2c9,0xbaf3c9,0xbafac9,0x749,0xbaf3cd,0xbafae9],
[0x749050,0xd73c92,0x551050,0x2c9050,0x2c9010,0x79f3cd,0xf9f2c9,0x551049,0x2c9051,0x3cd551,0xb08012,0x758288,0x3df692,0xf79ef3,0x74db28,0x554d30],
[0x75cb28,0x10,0x550,0xc92010,0xd96108,0xcb0828,0x6d974c,0xd73c90,0xf73c90,0x3cd550,0x796551,0x6d3551,0xc8,0xeb3c90,0x6986d3,0x74d288],
[0x1cd288,0x3cd288,0x6d3c92,0x6d3c90,0x551808,0x6d3c91,0x6d30c8,0xc8010,0xd2288,0xef38c8,0x692088,0xeb8c90,0x6d30c9,0xf38c90,0x6d3288,0xef3288],
[0x692288,0x1df698,0xc9288,0x74d550,0xfaf2c8,0x1d4551,0x6d30d2,0xd0008,0xd2088,0xed30d0,0x1d4108,0x8f0808,0xf5f6d3,0x74d148,0x75c550,0x148],
[0xdb3c90,0x14d288,0xbaf2d3,0xaf3c90,0x748292,0xaf3c92,0xaf3cb0,0x75f6d3,0x74db08,0x7976d3,0x548,0xef3c88,0xc88,0xd97550,0xcb3d10,0x88],
[0x692090,0x698288,0x692550,0xeb8748,0x796d10,0x69874d,0xaa8288,0xd56550,0x796193,0x6926d3,0x7966d3,0x692093,0x3cd008,0x6930c9,0xb69b08,0xae9b08],
[0x749048,0x79c748,0x6d9692,0x6d9690,0xf79288,0xcb0811,0x79c551,0x6d3cb0,0x551288,0xd96551,0xb9f6d3,0x38c551,0xd97551,0xaa8811,0xbaf6d3,0xbafad3],
[0xb97551,0x288011,0xd71c88,0xb28c92,0xef3ca8,0x699288,0x38c108,0x759550,0xbaf9a7,0x3d7551,0x396551,0xd96288,0x6c8,0xb9f2c9,0x2920c9,0xfaf2c9],
[0x79c549,0x38c749,0xd96188,0xef3c91,0x6df3cd,0xf9f288,0x75cb08,0xcb0810,0xed3c90,0x38c288,0x794549,0xaf3c88,0x8f3c88,0x796548,0x796549,0xd96548],
[0x79f6d0,0xc92090,0xeb8b08,0xf79748,0xb69288,0xae9288,0xd96d10,0x3cd38c,0x79f2d3,0x7492d3,0xf9f2d3,0x554110,0xeef288,0x6d9688,0x688,0xd71848],
[0x79f288,0x7492c8,0x754551,0x757550,0xf971c9,0xcb3551,0xeb8749,0xef974c,0xeb3c92,0xeb3cb0,0x38d2c9,0x3cd2c9,0x38c149,0x3cd149,0x797551,0x969b08],
[0xf6f2c9,0x75f692,0x3cd151,0xb28288,0xd71d10,0x3cd150,0xd71b08,0x74d150,0xf79b08,0xf5f692,0xef9b08,0x6d9b0c,0xf1c74d,0x3cd,0x7972c9,0xdb3c88],
[0x79f2c8,0xf9f2c8,0x2c8,0x7971c9,0x90008,0x6d974d,0xef9748,0xf5f288,0x3cdb08,0x3efae9,0x79cb08,0x2882c9,0x2c9048,0x3cd2c8,0x797549,0x6d32c9],
[0x54c,0xae9851,0xae9850,0x692c90,0x692,0x796188,0x6d3550,0x3df6c8,0xd71551,0xeb8d10,0xc920c8,0xef3890,0xbafac8,0x3efac8,0xf77550,0xb28810],
[0x79618c,0x188010,0x3df796,0x188,0x796190,0x190008,0xd96190,0xd96c90,0xd73c88,0x79c288,0x75c688,0x996190,0x75c288,0x88010,0xd57550,0x3cd167],
[0xd96b08,0xd57548,0x796b08,0xd96690,0x54c110,0xd38b08,0xaf3ca8,0xf38b08,0x74c110,0x908,0x38c928,0x992088,0x967992,0x549048,0x54c108,0xb28808],
[0x6f3c90,0xef9749,0xf57550,0x757551,0x38c,0xadf288,0xedf288,0x992288,0x930808,0xd71550,0x6f3c92,0x6f3cb0,0xf6f288,0x7af288,0xf77d10,0xdb7d10],
[0xaa8808]
]
def priceIndices : List Nat := [0,1,2,13,22,31,41,58,67,68,109,110,118,119,127,136,149,152,155,165,177,183,185,186,192,218,227,238,242,247,248,252,261,263,268,273,275,279,286,295,314,315,317,318,319,320,321,322,323,324,325,326,327,328,329,330,334,340,341,342,344,345,346,349,350,354,368,370,371,374,376,378,379,384,385,386,387,394,395,396,397,398,399,400,401,402,403,404,407,433,438,440,441,442,445,447,448]
def prices : List (Nat × Nat) := priceIndices.map domain
def descriptors : Blocks Nat := [
[0x5e,0x1a,0x1d,12,0x28,0x507c5c,0x61fc5e,0x507c1d,2,0x2f,0x520507c5c,0x507c5d,0x36,0x13,0,0x4e],
[0x51062085d,0x510517c5c,0x618436,0x629107c5d,0x507c5b,0x2d,0x2e,0x5b,13,0x2c,0x62085e,0x5c,0x517c5c,0x5d,0x3f,0x517c5b],
[0x51,0x62085d,0x54,0x60,0x707c5c,0x707c5b,0x41,0x61805c,0x707c41,0x3a,0x61845c,0x61843a,0x618428,0x507c28,0x607c3f,0x22],
[0x1b,0x52,0x507c41,0x507c3a,0x507c1a,6,0x507c0c,0x507c35,0x21,0x40fc28,0x507c48,0x50fc2d,0x30,0x420107c5c,0x417c28,0x518507c5b],
[0x517c3a,9,0x720207c3f,0x507c56,0x38,0x428107c5c,0x48,0x19,0x14,0x707c5e,0x410507c5c,0x507c3d,0x528307c5e,0x33,0x410028,0x40fc1a],
[0x617c19,0x518028,0x418436,0x420d18028,0x50fc4e,0x32,0x2a,0x50fc2a,0x3c,0x507c14,0x12,11,0x60fc28,0x51801a,0x41801a,0x507c16],
[0x50fc1d,0x51841a,0x418428,0x708018428,0x41841a,0x35,0x39,0x610028,0x61841a,0x618439,0x16,0x41fc4e,0x428507c54,0x37,0x429107c5d,0x41fc51],
[7,0x517c1a,0x50fc28,0x420d17c1a,0x51804e,0x420d0fc28,0x718020d17c1a,0x600420d0fc28,0x61840d,0x507c54,8,5,0x34,0x507c51,0x61fc51,0x528d07c48],
[0x518907c5d,3,0x507c45,0x507c27,0x520907c5d,0x51051805d,0x31,0x61fc4e,0x51005d,10,0x618060,0x50fc30,0x41843a,0x42,0x71001841a,0x50fc35],
[0x507c4d,0x50fc0d,0x520907c51,0x61801a,0x51805b,0x517c28,0x42005b,4,0x52045d,0x418438,0x518428,0x507c53,0x60fc35,0x3d,0x507c30,0x51003d],
[0x45,0x3b,0x520007c5b,0x707c1a,0x407c5b,0x4f,0x50fc51,0x507c2a,0x44,0x707c40,0x510028,1,0x59,0x46,0x428118032,0x518032],
[0x40,0x29,0x60fc5c,0x607c13,15,0x25,0x3e,0x518029,0x51800f,0x418029,14,0x42003e,0x518429,0x517c29,0x42082a,0x51005b],
[0x4c,0x1e,0x510048,0x42911005d,0x41fc54,0x42085d,0x26,0x408118028,0x407c0c,0x610010,0x10,0x518054,0x518051,0x518448,0x62010fc28,0x15],
[0x53,0x47,0x5f,0x507c2f,0x4a,0x27,0x43,0x1c,0x11,0x71805f,0x510054,0x60811005b,0x51845c,0x61005c,0x618015,0x49],
[0x518059,0x51845b,0x23,0x618058,0x42045d,0x4d,0x41801e,0x61fc5b,0x52085b,0x2b,0x707c51,0x520054,0x520454,0x710015,0x56,0x628060],
[0x718015,0x520059,0x20,0x57,0x1f,0x55,0x70fc57,0x5a,0x70fc48,0x508018029,0x507c59,0x620031,0x50,0x4b,0x24,0x18],
[0x17,0x50fc53,0x51861fc53,0x60fc04,0x60fc1e,0x510053,0x61fc53,0x707c3e]
]
def prepared : Blocks Ticket := prepare prices descriptors

def rb (c w : Nat) := ruleBlock 13 c w
def paidGrammar : Codebook := (4056,12,13,[rb 16 0x7ecbf65fb0fd8001800c062031003001801800c006801c402201051822018602401280940020010110088030018021810c05402a,rb 16 0x7f83fbdfb2fe700c00a80120097ed3f69fd0fe800c0004086fe7015bf65fccfe60153f603fe1ff004803001a00d00c3f6800202a,rb 16 0x15009009600c7fbbf74086fd97f6bf980620017efbfe1fb6fe700300a8030fd8033bf841860c3100bfb5fd00067ec3f9800204f,rb 16 0xc0024054fe601a00c44da26d06a8356008fef015bf9dfd2fda04f827c00c0607f93f61fef0007ff3fd5fb6ff67f40004030201,rb 16 0x7ed3f98002fd800c3fb405410f7fb4002010ffe7f3bf9c080031801019dfef00a7ef00904020030030031fb6fd90618005fd0fd8,rb 16 0x8013ff4402fe60ba85d5fb4024087c09000cfd8000827c0300c301500c438a1c502480c5fe10117f73fb80480247edbf7400600c,rb 16 0x2600c438afd801200040540187ed3fb600afe7021bfd9fd2ff37f8bfc404800001a40bdfb00c300c00c40540018148089fd0fdc,rb 16 0x5a82bc1860ac01580a1feafe60e284f809903b024c0bc13e0017ec00900300060153ffdfb8fe104fbff81e90247fabfd416502f,rb 16 0x30004030fe6015030c13e00380f80340e40727eebf9e02500a01580ac402001061871400c031804bf6009602400c0030054ff5,rb 16 0x7eebf64002ff17ed030e01c006100bf600300240153fa001806005900c600402e7f4012c13e20103d81ec009024012000dfb0ff5,rb 16 0x816c08013e04b000bff6082fef7f63f741aa0c30033fe8068fd800c000e00e02a801058c09604b82a80a1ffd025802bfd800703a,rb 16 0x8273fc5fb400902303a1ffd052007803c222fd881840c031418a01202b000c00300c006c05426d0123fb4404202006043c08403f,rb 16 0xc043c06802a82cbff9fd4fea7f0bf7034419f051828c0960017f580b400c26d81982b00120d57ed3f6000621380b806005400c,rb 16 0x4f88b81460a6025843c018fe600c3fa000602a027813e07307b1538a9e08f015025bf880b605b7ec09b404800c001800400cfed,rb 16 0x4f80a803708885b3fe00e405107a043c048fd87f6bfb80180037f30061fb402a7fbbf6c0fe12a0008029fdb0517ec009c402fe0,rb 16 0x102881413e01801503d20dcfe1015810e090fed8124091fb0fee7f4800403000410080a826610f7f68628428211000bf71fb0018,rb 16 0xc01ec05400480c4061fb005a012001214d01580bc265fd2009810c06818601801500183bc1de7ed3f7808105c00080d040200c,rb 16 0xf088f8002067028814408a0457f3009001200300c3fe8054fee00600060b505a004bf9a1061ff0c5013dfecfe70030114186fd8,rb 16 0x11708b813e0d5004830c315100001bf6004801801540940ce18783c420600afd97f5c319fb0fe9804006005418a80dc06dfb4201,rb 16 0x801bfb8186fe68164001fbf0c9012001a09c01801502b001a01c826bffc16a03d7f23f6200d0060120025fea018015012dfccff5,rb 16 0x7f90005fb907110089b4030fe00153fea0bf05f013809e02e0247f4880619810f061c0c0080040004bf600300d501504ce0fb0a3,rb 16 0x690116186004100c05827cfd880240460890030048005fe2018878c48dfb802a7ef40660430007ecc34dfccfee04fbf62086040,rb 16 0x114011fc607200c03d005400900301ca09afe87ed3fe4080fed01d00dc38a0938464404336fd809f04f803104b01880aa06d022,rb 16 0x24012003018a80080a8062fea003801c18600481c810c01209f7f4c1a00302dc01380a81461510a83ff9fb4ff37ee3fc5fd2024,rb 16 0x61bfa00020d5001bfb403001601540f413e0ac80940000120577f5bfac030027015016a0e202480b3fb9fda04c8424001fd709f,rb 16 0x7f6bfd608f0e210e0871fc00037fc80620671690150355ffe26d0f500d000c09f7ee413203f0a40008062129163015412a17f14b,rb 16 0x7ff030c04f0657fb4029fef01a1020060055009088830e00302f03000300af0707ed4059fdb00d00c04f804802a8268168019071,rb 16 0x7ed3fb8062fd804f81c803006001541a811608b012401c05afd88163f760bb05d00088040f609f00c3f8c054ffe18501001b009f,rb 16 0x54bfe1fbc0c300c08700550b2831bfaa0320247ec0025fdb01802280c5ff2fee8b9464c030fde015005a1ff1238268030096fe6,rb 16 0x3030c030ff4015039e158fe41170091fb4fe015e05ca23d136051c69dfda0c300c010005407b816418400cfe604fc03e0c601c,rb 16 0x7ef40d002d19b000858dffc04000300900300340153fee05000301380c40180517f6bffc04afdd859c5e00210bb80b3ff808c070,rb 16 0x4680040300570150100402fee7f13f8a298ff800b030e1ec00d7ef3f600020cd04f8018030ffb015000c44621d1073f6617b000,rb 16 0x11004f0203fd5fc0fe0100c232062001800806005403f82987162d51c1859bfd611d08e10f88044082047f4000c13e024,rb 16 0x1500d1fb903a882001e06a02b800bfa9fb6043046bf61ffc00605940edfed01a088800403100301500b40c006005902ca0fc00c,rb 16 0x809040201801504fa17b01a04f80242221117f600ac4ac0880c543e827c024061bf7815c0277f8bf62002006000c06403016f,rb 16 0x12416807803c822003004f00701a3fb445c018100bfe415002a013bfd401400a865c3e86ce3677f683d225f03a018c5b4150fd8,rb 16 0x88c8062088fe60153f8e3e90358070181fd0fe600301ec04e0018ad40bc2301188223fe4018fd800c01fe07002a80b0169fcc001,rb 16 0x4fbf781aa001011010c20402400c41ac0540b40ff80ac0120ac06a8091fe304580c802800202e875400016a17e8063ff800c034,rb 16 0xc40240542017f1bf9600213e08782b040304682c0349ff6fe60e28091fd202d82380d1ffc018015027c36213c83d030dfe6ff3,rb 16 0x10080c438b066001806001802a0ab043dfc0fe5829470800607b822090c40e0d28ef41460450da87600ae365027117027e08c1c5,rb 16 0x8244059fcd02b7f6bfc804e02407a43540020450018018012018015010808404283f005a14a040884c01c01f09300800400020ac,rb 16 0x5a82d629303f820030e458fe100181c9fb0fff02b803000c05101a4058426018846c97c05419202bbf8808102f099c34614d03d,rb 16 0xe28060054202061bfa5fd8fe7875c0ee016ffe86a009222816c7f682d1fb2fdd8010161fb8fd800301980300d801507141680b4,rb 16 0x8b4c64c150001185067c38a08d00c022005400d09f3fb404900304fc1961ad04b876c05c01812f7ff000411108a0ffc8041aafd8,rb 16 0x13681ca010ff5000871605c13e84ec4460030a17f8c05c03103202d80aa1a400c8318d3219d0ce7f8c33dfb013e1bb0b8c04810f,rb 16 0x7fa41a400d03e01200b40000018ac00f213f25a7f8c25e00226d00c044408002a013bf6224002180b009000c0d2099c29c336093,rb 16 0x7f480a8108fd87f6843e0ccfee7ed400c0af1cb80581800b400c7f4009000000301e00c40301500153f78006fda7ff002407e03f,rb 16 0xbacb40018fe27f6806201002a000c4b622808b83fc43e06b22401a05b0044fd97f30242103123806bffc018045012005a28a018,rb 16 0x1e80f5fe7068832c261fe2fe68393fe60b712e088835405a018015090e027013018c130186ffc820c7241aa003811c2b9fc9007,rb 16 0x832c195ffefe68068006063031863812e1070d70c949e21ab0d514a8a5651800c00c421e05e02a7ed41124010eb85300d2346013,rb 16 0x22834a20501d84ec15842600c100843e03904d0cf867c40f007003064a010fe67ef006005404f85fc12e00efd81490a4838afed,rb 16 0x804402034e0d27f4801838a0037ed41b018622e100c1604db03a0a80541fb10258a53f9a09affa859084c0550bc805c0ca3b9245,rb 16 0x7ed001816b3197f200a9fbaff60123f9a10eff57f6c19802c02784d430219d0a780741d0402006117000400930a01502d5fe3067,rb 16 0x2f0179fb4027954c29e28b328003099009602a011009401e0247f580260b201881300425672b202781600c2061006800614f31e,rb 16 0x7f540060312227f281ec0e400c7ffbffe08500b80bccf000c21301505bc0cc04580b40940b52c2806402c06e0108723f98056100,rb 16 0x7ed004202003f83ac24618f00f023025c13efed7edc01032619388700ea1f50fa00c3ffe01a00601543363e12d1880c12200f15c,rb 16 0x6035400c0400154255ffc02486dc09e39efde8c2c2b8007019810c028030ffc80c00041ab01780d8018054fdc93b442a290fe9,rb 16 0x88bfc6105082818812c13e0c306ac1c61aa02a15b0acc036fd87f23fb413e10e8734399fbcffc00c02d44fb28a84241842a00c3,rb 16 0x15043a059077920c059fb0ffb8aac351fdd08b7f684fa0df0f700c012c18600306ac6b811a02a80c436626700086b435a009147,rb 16 0x7f480321d804389c010001221c80b04f0054fda00304fa0f51381008102049056811484212c01810888441690160594e00096009,rb 16 0x899036236010f136800438a22e056496048624300c087c01221310380a813e27c989c09e5430971580de64a303b001bf94486018,rb 16 0x8c842d2047176013c4fe160fdd06909c04082138143f884db08c00c407401220101501c8006fe292644f666b33404f88706ec21d,rb 16 0x95f40fa02f09884045021dc00f995cca804e01c7f2021406226d0150029fb0ffe02c016005c02e003c54c0391540020012055034,rb 16 0x7f2432268317902d457667010001381740020587ec40fa1310ba82689b42f73bf0150120007027853449801b292998c1540371c3,rb 16 0x3f4322108fdd8594026043077030011405a06c02d401e0a33db8193f923793d484c3fb405405189440bc0fe127020405a0b0063,rb 16 0x83f00fc156fed05a825c063015023061015100981cc7ca063026087c0ca0b311280dc19dfc6fe4015018004507b8140025fc607b,rb 16 0x7ec010230308294047dc3621ba0ff810e14300106c035402d16400c00f211a01b818bfa21613f17f6818022202a86dc36e00f04f,rb 16 0x150d8413e01615380c41b0001818461c0302658b4461830e0070618025fb00107eec8d42640d5088bf7805413c8f300c5fbb004,rb 16 0x83b3f6805a10e81d0215fd21110cd830c13e00c015081c07800116b8311fbb0d701201c806302000d827c2220937ec3fcc187065,rb 16 0x15003e106fdd09f48160fc13391481321e108b00c41b5fda00c088802418609391ed0a5fbc09f015405208126000c40545fc031,rb 16 0x8e2c28c21f046100871618e09f015009e3b3071002439a09a0b40123fa21500e7061843c438fe61008559fb013987803ce01209f,rb 16 0x604cdfe31317f4ce6a26004b01a00d1fca0727fb512413f02601541261370728eebfa206f08909e3f61fcafe37edc06a0370f9,rb 16 0x958c62e12f04e14e84fa3280187f8c2340120d8003087244f19d100c02038a09f00189b405505700340503361c5117441dfda26d,rb 16 0x7fac65a25cff2891448a055072030cee8049034805ceddfb500700308105b22d906943866314667ec071613002a889018009305c,rb 16 0x602b00793300123fc608a00a8a24165fe51ba811c5aa7a125c00c4f15fe8fe2009004a7774738c1d1b411602a032001e37121b,rb 16 0x2f0328054fe99ef46f00b4fd895cc16657f0dd8a0c43600c04b7ff00fc07802d065032a791088885809007402a95b4f1e00d217,rb 16 0x856818009e0f4811c87e2f90189ecc7b1fb4ff484c00900b400199cc2940bb00790ac37609a04502dc0582061037f6bff805a02d,rb 16 0x4400600fd18a86243123480068ccc375fdd12886ac5a658b1118bf01140d333e8df00300a30f5004843e17d4a37f33ff805514d,rb 16 0x93a473821f34a7ec01c9fff05c86385ca00609f7f5c0a20360607f680260fe01803d8114018fe88bfd2bc18602a03dbfb6597018,rb 16 0x21bfbe2ab06e82784080740c37ec01ee020ff406a81225c00c987180921740187f3027c08a0017ef00a9fb402d7f880900f807c,rb 16 0x941419a0740c381340661cd33f885c07612537d83f03562573518468091fcc00c01541ce03b2d37f800adfb700c7ee3fb43fe025,rb 16 0x7fa80060cd049812bf6a0c0040016c0f25cc0c3895d02045c02a85f40c007400100b00580631f5021c34e2081ed0c3861dfd8ff6,rb 16 0x6ac04c13f1508b8c8ca13909c15502b21ab1197fa82ba29e0c303980aa012fdc83f0024030133132c46408c0467ef41963a01ed,rb 16 0x82b80044282d47f940980f6fd8088827c15d065061bfb4054046807812c00216c845444251341e7ee810e266fec1610b08579044,rb 16 0x7f6bfa01a4fe4073bfadfcc07b832c05822202d01541500480457fe07160462b314950726f13f402582b24fb04c81640682dc0d5,rb 16 0x806c09a1e0072000846e010fee80b012e30002a8333ffa161029000c861ff62018784a3401afea802c1860111d587bbf61fb8fee,rb 16 0x7f2801a42506c06901c8007071111003206d00806a80a81a52629834198007031838bfd4402fe87ec08b9fc000c85f0026199033,rb 16 0x12f08b9fd215083940d000cfe27ff800c0e404b0690902010ff90154241fd218a103bf62045146986d13a02f07f842c226604192,rb 16 0x1d00e8227afff13e09f04fefd801209d9fb809f00c034800701c7f8c1fdfd2060848c02005432b10f800406220100c09b5fe303f,rb 16 0x117043c00713e015084c38b03005440e1fb715111709b63671b382984f800708c7f8bf820110fb03900aa0a72a484eca8c00305e,rb 16 0x10e043dfeb05e10083600071e482288b838a02a84640e9fc11240030abe19b05e836027c1b021c00c43584da05182b423e161572,rb 16 0x600344020340018811fc61c57ed08700f802a852c851ffd14d887bffe8ad0179d5ca7803004583a04fa32917b13680305b2fd8,rb 16 0x1882a61630b1033819eb3959b006818405405b7f34151fda0248da46d28eafefa7f81e677a06702dbfaa00e01802a8155fb0031,rb 16 0x7f3003c04800dad4569c0cf479ad2d6900c95a301549a2090fd8000011603d47f00f80300960168abc44e11a018004bf8a3cc088,rb 16 0x25d6ee6595baadad6d225e02a04282160693cc836c1c403601b01400a000c027056001291948982d00b61fb4867f5800c0300b8,rb 16 0x1200e9fda006880812e07802a7eebf74038ff507a03d27ad179a454cea93f49e90cc01c00c0007ec416600c0248c94f0c1d60eb,rb 16 0x3941c1fda0487f181800961338ac576e1b3016015040a024fdd806c0620740047f101821410ef016c27e7c11088da42b202c001,rb 16 0x8b040a001207b7f3c1ddfc6045826812dfc400680b00600915e605700aa1e303a0423ff80060519503fd658d3e78d646b00f6006,rb 16 0x819001a27303d80f023622307e8af00620fb0a4030405a0e80450154034002085006807e04103b04380920feffe804c31e0fafe1,rb 16 0x81bd33e1bc0167f8830dfcf2ce00c40b5ffcfff826d81c05503005e82ea7eeffe01fc09834a1a589d431dfb70357f300c6202fff,rb 16 0xf507a809803486e3f643c2fe6b0d5865fb561800c415c1870720cd80a801a01383b3fd66b80d5000bf6a6ad3ff7f482e80974df,rb 16 0x123f781aa1d59fd0446078fe67ec067dfe11c9001c059fd8fd90f5016203d62686e3fbc0550e501208e60780f30f982203e01ed,rb 16 0xf5429ac5363a0ef58e615e02a83d445abc20c384c47a20fc0b48b8c0ea04d038834809022210e06abf783d407386e58b614402a,rb 16 0xb223f9005415084850401e601887e054227e010004808404e25f018c38a16737381d04d9fcc0b4006426015efde01203fc1860d5,rb 16 0x85141125130d70ae009e3f91fc7f6010c03103781dc13212cff380bc05e1211f7941d955fb5654061c41431b64f7ef5354048242,rb 16 0x81e45a204aff5811c2500690a60113f9c01802d000809dfd90d7061805804803f987d9580540d87efbf7022203f7ec495204cfe8,rb 16 0x818809200b077056415aa1d50d7ff42bdfb000c04fc04dfda04001501560a516306abfb4092049081040813e171156bf85fb1129,rb 16 0x80bbfa45c7020088806e0ac0c305400926d568404fbff005403c84c83560cafde837cd960af2af088c2ee6ee17197ac7b40f6001,rb 16 0x9aada88186ff10c9002433609f01501fe1c20ae00c00b635316e9474a3c1d742517d8bec32407b818000dfcc0cc90482d236b518,rb 16 0x7f8c1420210fcb545a9dfb009f01502e01a4fed978c3f40180ff8a141e1fb914c00082e003029287086c1fb41328e3801a02002d,rb 16 0x8f000aa02c072880c34a86538283cbfb86380880bc00b80b6fed09984cdffe13e0ab54ce6770800690006d5d6ad0cd8061ff8132,rb 16 0xb615b2416402a826881e82f4178493fee061075a9742d252138a7ec43361e00248e649a9fe4fe681b3fb8168fed0bc013e6f209f,rb 16 0xc40cdfcd1db01502a21db38d7f4c11003022e84cc76e074ff110e3f602220ac03dbf7a0b00068b450d426743d89dbf98254fee,rb 16 0xdbd22ff6ef9c180aa10330c7f1827e16115197fce4438aff9097c1c200702503941c445d0078c2483275d37088c830e0796e4,rb 16 0x7f1bfac055248012bf6423c01882c062a2c000987d432ea990dd802bf75fd31777f40169fb503a941409e08021c831012dfc710d,rb 16 0x136c1c658f2c783fc0fe01626482c41ce74324e9434a1811a24683d4199fccff1808090e2bb15d980411204e20702780c405639d,rb 16 0x117419813f046024c95e732213854c2a609d07f7f8c179fd204080847be17c0069cac5c00191c0103bf681537097ecdc20055127,rb 16 0x10200aa028006001bf7247f23f1e68f360bb18e06182404bd242136834a044040821c66045d38485f4c4440efed10f80aaadb1fb,rb 16 0xe2bf7045d07284600a84ff1e37ec02a22e901c0ab41b228604b11e800438b57310085ca05d02e846472e0c813e001824045c133,rb 16 0x7f184fa20426594e00923f10e310e887400c2ca05642ce5e524b7f00a9a09d0fb20610323a034c7f2c0721700037ec0a4840308e,rb 16 0xf53fb5fd019203d854275400986c080603905e7f280323a73b10d885b209c024ac546946577557eddd340061c500088b8054fe0,rb 16 0x91440ee8f73b38983fd05e907587082a025e006000c0385b22010c95d9a8d375e7ed071617175800188b805408584f43a62c508f,rb 16 0x846c4280195b202a816e0e514485cddf6b1e0069c65ddaee61c585308040540107f6c5363ca03001d4ed6768fdb8af5642119225,rb 16 0x16bf9812eff5045bf60002ffe015de2617300700b00aa5d806797e4161fb505b7fa80c229b14d7ec01c21b200182fd679fb900b,rb 16 0x803c1f9fda04b8f43ffa15402dbcdde6a7b402aa40d20221325b01fbfb4085088025802a0d2000a3f3fd22af07c90b424eb4cfdc,rb 16 0x7ff00f29212b701380b5fda00d015406210b111804cf2eb673bc814d6fc03801c95bd6f2b73113004bfd25f8fd88f5d0de79b017,rb 16 0x87d00aa5835ce8a241fc2195a2a4d5256b5a05e822015604f3d3ae28299fc400300600100971eb81900900913cd83f0019fb1009,rb 16 0x7f40182017059812bfb80bafe6a52d6c6f4526702bc059ff34aa0034534044fdb9494a4a33005aa4e812e66c00c00080b6f78024,rb 16 0x86e809e0db15c8bf52ba7c6feb03052b008b0f5aee401821e0f49f101b217cfee027c05abb57d27f68005feb7c885700a80de06c,rb 16 0x7fb3f767b902485352c9fb010f025832afc97e307a42d615a001af1df7dfea00c01500dc0b70f67ff013026c13683f409609e0ac,rb 16 0x25c01a15a045867439a97800c8125fea44d7f58afdfc80550ca006801abd33cd8b1c05abce0518624b5a1cd1938224c68273142,rb 16 0x24e03a4e000c0153fca971026000cfb42a93ea00181927d200d9a249c00a203103481a416519f7f101edfcc0060420211fb002d,rb 16 0x8e2bf8622312e04f82363e337c843bfb40fe024003c22401206087b429228d22582c3ffc0f60037f3c069fb00010abe04b01e006,rb 16 0x3dc31e7ea00a89fc6e80090eb00482ba10a03f7ff44e65af000b0202b013e161049bf6001803101541b6bfd35a83ed7f63e71d5,rb 16 0xa49db1c156ffe92a00f209efd88b9bfba17d09b8c500fe00600c0c860d012602404fc0aa86382b07380aa2d701801a450201f00f,rb 16 0x7ef4fe5fd30fc873c39e5fb10e81a4b4e6af22d01207d1ff8018822611807e001043824c14409f01502ca1a91ce836c60a24d00d,rb 16 0x830030e3ef62f846bf6206f23084c83620680097ed03540491b89ac615007f2329a9027c27c02a00d82b1fb420380bc166204016,rb 16 0x4c7281aa04693f458404e0b58d0c05a5b70009fd4f383512ae087000ec8d8660573f626b0fde0150a7821d3877f700302fc17e,rb 16 0x11503413efdc8d740f1fd117a8eabf9a0130a67ef407625a024a0604bc1aa0167ec0444187016087041453d86b80800a8048102,rb 16 0xb21c29415d2e57ff45ea9cb40e7ee009030818400dbf9a69103a85a62227938870660355fb000a088c059fda10e94d00aa139092,rb 16 0x66022a37f00706186282220ae7fbd3a021805bc4be25a08a024a71623f0fe0d501540c9fef284b2d4bb40e007080080f203a0d2,rb 16 0x7fac02ecc201886f0995fb8fe9aea471e08807f12b62a20b00c30c5420004804801544963fefd883046b6cbd4ea810c18415365d,rb 16 0x1430a0e0cafd87f547860c601f8aac5b22bd4f3c5e62ec11a018942830c04e18a0150a4a6d508a00689e82be15c8f0c07dfb400c,rb 16 0x87f402e00f1f89a4460b1720187fa830e0fc18a00e80aa0192ef7f4c1da03301901a53e024d1e0131098851828c0b8ddfa30116d,rb 16 0xc2cc0300ac05704383fe205c6e636c31554f843bf600180c3015020a4622050ffbf7607928d7ff54484ac13cb3ac7de05efd8,rb 16 0xb88121fea09f88283541cf09c0570005fb00f401503ac1aa102a0d80fea07001863c218048443827810a0f300b7efc4ba136fee,rb 16 0xab463000610e828012c405286a854a102b815c03d80b66ce19206ac0c620c09f01e00a80f60248414dda0aeffc809cb783255cb,rb 16 0xb45000c1b010e057027f20190a015015dffc16bb0685c40f604bade82b231190706c000e06390605700f01aa0b404f82d60de02a,rb 16 0x8374132123187025bfa201b33206c00f26dd916057643813f915015025a36b1710203f628ed00d80d4b8422368c8f685c5ffc19f,rb 16 0x7fe3ff00020c38b34d820fb04c039027c3600d80d6e48c21d9210154fda07103a805400205a22395757f003106f93f40482e2001,rb 16 0x8db82a03240ac04f851dfda0d8c9964c405560f8065a7614c0400cfc35a0fc19217a8bc83d4fd880087142e20d50665a68151026,rb 16 0x4fd09821c02a81800620c029206184c8446214811d0b5fb40ae7f9d2580690808b6458a1bd04bb503f79fd0ff200b509a5f6040,rb 16 0x7f6c16c15104d8aac68e17d0279da45460e20e706ac0e8036001007dac291403a9b8c38a12cff4a1204c80f60c37ed00c4159111,rb 16 0x8f480aa98c0067fac202d8231900385e1fb907ea6f482adad19a90fd6c5fdb05483fc1340020a806a803225995dca6827c055103,rb 16 0x81584cc3e4fd87f341cc080ff905941221d50618045b181699767fac0ca8679759b6bfb5fb9016cba65ceb8200ccb8e5c229a09f,rb 16 0x4c112a6140d80b001286d23180e3f6219b10380443421ca001830661610b9807ee3f7003009f015097c40309888cd40a19a087,rb 16 0x90443368776e688c88043c01e00303fb60110f87ec023686d40385a664401202ab69830c00d19ea9b3fb60f3393a1d4682268003,rb 16 0x24338324fde0f00004012fe07ec3f95fda0a883000aa48928191c88a2db50a77ef043dfcc225a1e4e52a58145812445e4d3169,rb 16 0x7fc8025fb19a67f6800e1cc02a7fadb8dfe821386f04cdfb40038ce41d68510f780445265a413e902c81606702493c843e0b0024,rb 16 0x7ed08c433efd88a200a8445543b74c676da36ea0e2ce82712132921cc160b70cd89740984036e88d5c0585fd9be7ed4161fe6024,rb 16 0x7fdc45aa7f4f9806483027813ca7b80120020458ccd10246523281d42800e4fe288de7480487d010241620f30167f6873a5ba009,rb 16 0x7f2c14206d249863c6c64ad0af85bc01c40344288c40920a8fee9f5c6d601a04b80088f60750670eb80920fefd880e3f68054183,rb 16 0xa268061fbd2bb003010a0b10327fa5129fcb6f9cfd67e445c1d781d50fc3d402a02d3f980135487f1c18ab890ff912dbdc13eff4,rb 16 0x925e8360b16fd8ee801b3f7a0203040e805541f7fabfbac24ffb8753f766131381c88e4623c0f4880c145fb53d78eac0edfd2fff,rb 16 0x81d420460202a87442f9fb4150b36c1c825530f12b029a5071f58220e52a9c2658aec3e9ff306615e5842006018aa6881c486fd8,rb 16 0x97b50f9fff34c80b003001314485f855a49efe6b893fb440eff583b3f72e1d0c8862890e41720bd10e880031704906bf6004e006,rb 16 0x838816a13509a00640a28a9097806c02681540a0035bb9fdb0490ab68cc740fd894de8ba19720d00c4b9e074fe9d130c064be02a,rb 16 0x83fd5b1fd301cd2749b804e07bb8f4a6e08601893a00aa4f4fda898090e081255aa5444a4dcfe580448940f7250811c93406926f,rb 16 0xa820a0a73b0b7b9644584f3678818080607822e97153c043f21a19d027e04745517f0bfa1e50f2b924269fe22437f042a6e1b0f8,rb 16 0xb0fcc6e2310e39d7cebe6d919c01209b627319a850bfe1ff600900303566eb050924e9934c3a6080bbfc74b1a5700c018c0554fb,rb 16 0x982c2763f3a7798369d66d9a7415e09b6415a727efe9c7313a6801540d81b021f832027dfb000311701ec42620112f000648709d,rb 16 0x94a40ba54a201b9f030dff90309a5c2c852828580b0361ffc0039544a1c7b81727f34621fdb1b0819c98e0b721a804c32813e207,rb 16 0x1f588744fe10e025c98447b3c009f405040efe484641c6af338e83f08ba50e0938eb8716e8f294100c0544dafd807a00aa8bd45e,rb 16 0x2bc1b3557aaa8464b7f211a9d91eea6c4db0abd4cc30c055008b8ec4ca03efea828000c13f742abedd060d900f00c0a0a8bf032,rb 16 0x9a588044db42b95100a848733300302a1fb1036812435481eff8854c86034e1a715300c63c81568234846e537448880a8c40209f,rb 16 0x1241b607410f022c4dc0e555183d40da73b08683f012e08a2bb7ffbfd5fdb0b2819407202000613feb10030156051eb0054cfd8,rb 16 0x7ee42900f621c9586b7623fadb000812c13e2bb0ab0a76afe27fb9f89b440402ab4ccfbdfb42829533f822493177f88522085390,rb 16 0x13680a839d14e87c00185b300e8c1459edf575d834c8b803624388951a28c9465a31c25c04813e0e2ddb616b0d57fac102048fee,rb 16 0x838864a22d76582304fa0fc00a8e80066020034853c8c23a702898fdd8215200c7f9880413f05882048184f800103d88ac031aeb,rb 16 0xa243f8a49b58d9d901823542d98234a4760db050e281ec4020b28043fcdfb5afc136813001a02a001d1b88663d693cc9e400c1c5,rb 16 0x100c197627b1209f09b40555b00120bd03142b082140428df09e09784bc1a50c098441d0007062812423c0311170738114486006,rb 16 0x1368a9a90602a8eb5e0a02900886ebf920e82af8c18b2ae0531d928ddde1b41c58273fa40c1781097843e8a324d98fec5c5b22f7,rb 16 0x89080a817a02a0154ab40541e7015425805503701540e005419f01505e00550d201552d801826d015032a35e26dd706cdc054045,rb 16 0x154dee36a02a88d00a8055050015409a3e602a8b880a805501701f80a80550be0150a6209e02a015054c0556640c500a8054021,rb 16 0x15300a805502e01508f442602ad0d80a80550270154088054388015436005436481800a80541e001544d4e2c02a01507d426602a,rb 5 0x550510154149fe602a16c80aa32602a])
def payloads : Blocks Nat := [
[0x1bbd009c03f153015001c038019003cc8264000a009804c00f597013ec324b200d0055de641f20e,0xc182ef8fd801eddedfdb213,0x19db4c880432ec02300f40755989dacc8400b783,0x4018052016813c01003100f00b8004007871c1168e35919564aae11aff58390031fb507e90a0079fdb470,0x20049dc813ef0a03302c5666773045a38d6440313b8bc94646f09323019c01e8e0fda,0x347c02f01562a7329a38cab202d1029dc5e4a8e4fffbbc809e8e0fed,0x3786013c55004e055012000804f591004809c043121846d66a8e8006bbcc83c04f08b,0x35b39decef2f1002d90abff804f2ac7f6de1e7710b981a3ffe0a92ad00f401c03c02a,0xde4eb3a07603981c20cc00103680040d4001,0x60c177cbc5c096f15592,0x5fc959f015634403578d9df5e3006c02a,0x33b699100865d9478a3bde3b1a3476,0x6782082acf808ef2921c85280925595a0bc3cee1fb13b87ffc094041783,0x1949de4278567f01b0016f1e03096abfe406c02a,0x2fe7992637c13a082041009eb3b8df039826af2c0827ec464812804f048813dff0ff87fc3f600340820475e5409f35a,0x194980a805802a033cf0acfe024004462af2f20f010c5de09202787e3f98053783],
[0x185880ab1a201a027819c1400a0ad341600735a1,0x185880b01053c3bcc416243905901548525592abbc3c0a8055214a3940c9fea032884442e00efda,0xd7141100040530148146fe8016c6e64290f3846bfd6069792a393ffe01715e81a401e154018,0x401803801680d405e02600f005c028011012003804800ba38c16621402700f0092558ff300f007ab54012ad4805400d47d00a804a8fb47d003004800c012,0x6ef532c004d6b400e01b003de7800e03c00e003c032024003d6b242e0029e25e74026013012001eb6d0c0adb56ac00000dbce00360f9259adb002af47799849bfd205520e,0x6b5c005a8802be04e04e022c05805affe8405e7e322fed,0x1bd0caf6f4a008d92003ea200af0123f6a1810277f256beb5efd8000003dfdb7a49e347ac054041a1bd0de42d7a0815479e3c10dd,0x62b20b882c013c0550b1bd3466c0550b17f6c15e0ed21801fc02409d482,0x3012830d6e2f1e0c797e51a81897aa99702ee5f969092ebfd41831eb858d6de6320bea42c301fe30b17ec02ec176fd8000409800132da426cd808f7a98f5dea00550adbd3810a11afdc,0x1006029809404f02200c401e02e01f001e90f2b4ae33fae91600b004d22c01f32f8155eb2b575afbce003ef577a4,0x105656f409e0ac02d833405d48d05602b21df5c6bd6c2aa0b54888034ad6b8e00c,0x347ca4bc54e65332ca4400467897ad997812009603c849d71c09707c,0x19e48095fb744306800aa91c02a00e4a4a21200d,0x1bd7bf75fb60d301880b406302d00e0030038fd895c007264a01c006009e0de00f01383401a107fa47d6fa64a000852bf90079216a1bc01ef6b7b4acb815801efeabd7012e21200dadb009c01a02486e80f242d3ca,0xde180b3154006032800003e99651fab8179e01fde6605548800a4f122197adbd1de6612707c81552620f907c,0x6f613bc7ee4ace1fa03ca44005e0b57b6a464ada56509380340f801f069],
[0x80ae24559e0398395fc808b03983880620df018bfb403407689c81181b949106c835a1b3126,0x6b5c01d9b2c65ef6300d,0xcf0410b59f01501940540628330081fdb14101e013b671101bcf80fe3c0fed,0x37a195ede94047b24007cd96b8403f95b443607d1bb032d0de07403cae0c0fa4c5492,0xcf0411759f03580062b000f7f5806c085330a44009a0b400fbdb4f200853c784f81a212603c83e40f808b113,0x65278f1bc8015803911102701060751ec014bfb632f054bcf80fe3c0fed,0x17f3c1840e747aae183ac10a02a045c6480e60f1042822c1dc085c7ede5405976a9b2c2fa32402a07703b9fcd5c3bdc46480555c801544ba24f4a903100aab8749985a3fd6f6f35a,0x401808803a022c01e06702c807290e000022524e3d76909ee803e86f0a501fc85af4a02f92dbf6001f46aae100fe56d03e9e8cf1a3d602a038d0de86f216bd0479e1e97b9,0x30b1ae45726f315d5801c09e05519e,0x61635c9bcc457e126feb01fd21ab953c4bdb00fe912feb03d00b401e02d0240026b955ab,0xc5540ca02a0315ec809c0478853fba33003280b4506054ff9,0x17ef81d010b3d27f0def400004a9e3416005b69084c5ea6b9726db4847a2fb4035adbd1aa0692ba00ddeec0853d19e8ecd81017a98f5dea00550ad83f5eea0e504e,0xdefc1580a6053028ef9348e92d431807800f90b80e2789490ade0031fd715f004c16af7d10b,0x401808604181f40ee06e007817c0b8053006014000004dae33fae91603b8af803e65eff495f0002b991e7ae6479c0071e7,0x37c3011402c1fb0e485fdf0803005e7f6817a78402a07d00900bd7c1b3f830643377e01201540bc05594941fe58110907bc13401b1a49e54cde02f2599490156f957c085cd252b320278614979fb4fea,0x17fb41862b55a28fb841a14d49bbe244a2b44fe602ada8c212fe6a4d81562ef21c084bf62158fed022c00dffc05590e841820d01602ec3c00b55d6],
[0x4018088030013c11e05b02d016011805e00603d29417c6be5d73401d7c502d49520f949c8d24f5602f225,0x199dcedeb23164964c05a20510e822575e16717a90a573e16600a,0x321ea4a808a5830e485fdf0803005e7f6817a78402a07d00900bd16402d5e44195b3bb3fecee2ba01800549676774977fac95001b1097f3003404e05e84c49665240ca00c045404e0f485f498e7a602a089009c1e8fdaa46c35401410f815000812b0d5,0x108f01481e95d102d846c05c09802f57461df7c6ae849b6fdd04dbe60092131225,0x347c99bccde6532c1872405a0b30ddbe6574214a05d8aed28602f15d,0x37ce83dd74dfb601c81280702495d20684f0aba40637f6834003909b9e9bfbb61801c0150486f9afd8,0x37afae9834e32c060018c0b403801800e3f98038fe4092574824f9080684f0aba40578decf5c1a00d00155eba0873259e9c00e0873ca7ec0284054feabd73fb67952927ec5f3c0bb3ca,0x3786052455001809802d02325833397ed3f8af80fd88155276f9904f00a00900235d0846c9b64bf7cabe042e6928fe2932528a1c805a,0x37b09debf725832157ff0176f975a000bcf5a4db05402d43921c91cb,0x37937fcc505fea076801806805559d7ec01d8055795039d7600db7db7f301a81ac02a,0x18305f4003b3d88add788255265,0x17f2576615802a05800a815afd8813c1500413d886081764cd332,0x1be9c05afb802382c5f467bf33d87282c294934c,0x33c104157661580b6bca525214a024be5c39200e0269eb49b604a0b37ec5f5008b0dd,0xca4ef200a100e4dc820d2fc7fccb0e3d80299ec4342057332,0x5fcf3247f68209fda09dc6fc2f810402abea409410501601600aab3a02aa3d03af1e202a045820a8f547aa7fd1e81dc02a04a4bf005409197e41c409e02a096cbf207519297e03aefba0adc6fc05811cfed047022ef54fdc],
[0x194980a817e02a0338290039372047ccf40c10d08bedf5258802f82c5f4615005a99ec7b017901602ec3c008b5d6,0x30b101502c00540ad027819c1400a0a5342c61a17debea80ca7b119e,0x185882fc1053c3a5342c5fb9058a4a416405549e82242d27c2035ae849b60b00c5884012e09b07c,0x37bf02902201100a3bebc6e40bb7b98cc4f840711798bcc9b6fad7ee7ed016a051144,0x1006032c0c00c806102e40b40aa053827801809b02d024af8d49d8cc4f84077341a4e41340a926d,0x210fbf0430c0b6130017483a91b0efbf78092f5925e88980b408b0699f143f6fb102a82d43b8097490,0x1802e0061fb7e2af252ae16a00cbf8def616b1be85ad21e2637f0a53c28237d7e1,0x843efc10c302d84c005d48d06a000697717ea565f961eb5dd83852b41a200c,0x19f25fac03129f853016e7bb7c47ed430204f0ac0138116fd4fd89f1497004e05bbf484dab457e80065fa237602d01501b2075220016c1b6fcf7e6,0x300106d5fb1fb800d02f4226fde024bd6497a22602d022c1a67c50fdbec485e1dc04b81500b40195c7,0xc032b8d5ac90b825678804b82bc0a80030c0822d6ae56906995a41f0021484,0x643d3dec008026f8401b02f5e780bc04500e01441f405102f56b00120cabf980301317f30060156fe71bebcec9640180caa4b802401b0ad006d29c09600d8df012c01b59799bc01a4b37a387a43d61eb07ca46bf8a41cfe201f03820f8fea,0x30fec013f9a4d34b1b3fc0929615218543fb805b32193780fdfcd599bfa043e7f75d6,0x1bfbdfac03129f853016e7bb7c492e011653e051913c5cafd567f8564092fed48782cc2629670ac84c5faa7b802a7f1036a1313c69f580a81cd3dc9ee43d2213109acc80aa11210f84c43d221301b,0x668413cae75fe6b9a00481d41fe581109bfc4f9602f5de,0x19f35ace9537dd027bf9809eff98be812dff326986a813e0958038c9d2c2f66ff8beebffebbf05b],
[0x6bc15b8bc784f25f946a0625eaa65c10997e6ce27b90d5c0284e42730d5027c98e1cd372028c356f7b0b392a3fe009f09809cdfe00a303ac026cd81df3eb9ee4faef51109ae8c26277202a83803b2212fdc,0x40180a6079013c1d205b02880b81c605ec00c3f6fc50067f5c2b4137806856814615a0507f5d29e94f0ad028c2b41bb006,0x68f9337994ccdefdf0ee8774cbc05a04bbec01b300f2b7004c70c0b404b8e1d2600072b5,0xceec27f3baa4bc2920655f080b0121ff3157af280a80cc02a03ac7ac090009a5a01200cd3cd8d2012221315d,0xd1f292f329a5ddff2ff609e96546fa2fc0fb0395f880180f8,0x1bd0c6fefd30d2057cad666d3cc8f4ded5fc90b98c802be37602d01501e2074027bf35ed61e9182,0x1800840606e00c0053f72bc602d03c01b21fa06f03c00921dd0eeae3cadc0131c302d012e387498001cad409707c,0x6046fed069c0beffb05187380a8284fed935400e4cf0549efd7c4285016006ded202d3cabda405808b7cd,0x4090088006851420e031006bff409010f994c0cabe0fe6835bf8e4bf7fe801c1ac0131a4910819a3591a4af43f8e21315d,0x377aaf5cd0ebd401cc04806003980a7f1807005412403f00723140a180b03400ac01c7ed602604efe30330199fb008103f60225c000d8268035fff0b2bffc44003910fd86451a2877cd,0x6f5efdd9ad834f05900e82e606302e07b00e57c803980d9f44cf8038fe403d84900a201caf9029000d80cc0b03400b201c02bc9ae7d01079f652f697b06203d814701610102b80366b77ff086c18800c00d03dc4400391438a1d65e01d0f487a001affe00d,0x381990f00242a3811004819000614e9f1e046380051af6002429007b0a4000c00f47903d801f01a07b003c3d0006019028801c01214bc08c57e7d2013006001c0120a30320191fcafe2004828c0f60489a2828e68a0a3004bfac146003006c5830211c0006800dfc20078b00520291810814604014600d,0x844eb641108aa038c1954bbbfe43100f726b03d818301a07b03343d00f70c4028cb5814f2ca8df3f880b805302bc9ae3d407b085418a97b06203d8147016104,0x37b07ee52eefcb2d60554b2801805f8bf52d6688072,0x6f26018039bf601cb03b817d1ea58d4ff07140bc0315ed06fc17367a0ad01501da05efed0313ff81b20d6c0d420000d018,0xc032bd6034826d7a81091c47ffd2d8161016032d7ba14d19a],
[0xcf0410b5d9003047c00c11c9504b180fc018af6d2d8166fed0343ff9fc6fd893dbfb602f04d8594fa2be70dd,0x63dd35b02660b245105cc0c605e4e2006034cd9a33f0c4af902d800d80cc0b01ac0af813003047e0c5067a66450e1df00e,0x678208baec849400317fbfe45f80d37fb05cd2b40dd17e091431008b5e7,0x31617ed05442a202a04400aa96e14ea27d2debd54b70533ffa17c07e01552dc14cfd882a3f6814614e051c110110088015028dfeb0b20518060147058051d25a1900637ec426dfd208484dc0422070a1,0x1095822000c0eb82e01f80ce10d00e039821f067af5cd0ebd55ed7f1ecf4179016038c05e09afe38d24fa2be70dd,0x67c901606f80aa14c0df80b05740540df7f6c40c2b4fd806f837dfda04585fd2e42b51d5015037e1e00df8784d19fd1814,0x1afa80629fe08b86e806010b76a07582161bb192a3551ea9fe0f1bb54cba8f40eebb543a67b9058a3d02fe09a0857f681d2bdd19286ed72275b03a966644e69afe308e4376b873ad82684c669a00c826d7d21bafdc,0x1c0d80602a329300c058011016081d853806319481dca4e050018028806302f293001829803006900c019a33f5ec949806014cfe98f7c16665c0a30a7028e0fe088a5b828c03012b7f28060146045051d2f81473ee02bc139fc91d60b005820511d6814475a0b305982cc0a209d0a1,0x84dc11013404581440ce11000e03a421f35b935d8030310c4028c9c400c06993dc3d21895f2061406e1e981603b815c0af01b83a04ba0c527087a450dfc500e,0x30b18c94cac28a145995529a25d7baa5fe0729394bd8d201d60d77fe80b4cc80911ac86ebf9a443032,0x30b1ae4572694cfdc86ec1fe0b0084826cf9c10802ac0f00a80fd81db0081e80540637fabf8e4e51f0,0x30b1ae4d299fb92719a243124e333ebfd811695a07d93885000c007203004f40c1070,0xc0042620dfc0f81227df5f080b57da16525ea4e52f6348075835bf8e4bf7fe801ccc80911ac,0x18fd047c00c11c84283bc21f2a000341fe44b0589a1cb180fd04d9f3d7b703db3d062c136c02080,0x5fbe134042cf49fc20f207a4039fc501bb004d1244605193849c6446069874c311fc54c006441d00a200c04181800af35b0a4c88c0e52230a34039fc500e,0x37bf087828c0033e30300146188060a5743100180cb96552b410c00c938c9c64e326b],
[0x828c09e137018828c0ce113c10e0820515f79f1c9ce380051af657dc0c14aeaf653062bf028a60d7de2c11c002bc0a2beefeb,0x42a414f0a6050c274128028846422c0fe07a835e97717ea565f961eb2d60674b2a95a089,0x30608a047c6f1537c,0x19db608c062024c1140beb3505b0ac00aa24d045,0x30010add7e21c6fdcc1260b41212cd043e090114024815405a322024a3a413e8e8fff,0x67f808d86385a4080166c12825e2751cd9100272bf33f0000c03e117009,0x3001046c1f622182e8b13f7011a09c7ec026405409904802363e208d04b00926f937cafdd7e811b5be0030236b7d02a,0x3828c13e098138ff904fbf9a0feff9,0x3155b01609a25209080b025a17f0c78e6bfe413f0a8,0x314796757f1fd1220,0x668e16dc148288158fdcc12024012009f048026600e09083fd80c12115e,0x3079967810219009f7fc80041398f1c154141fcd009,0xd4c82e7827888c9f01214cdaf8827e985025,0x30fec16821dfda0877f3613305b4c3863821e11f82f87358102df16288160f60cc024025e0f5fd0087838821e69002a9fe800307a06c,0x36059e2856003008d7fcdec66f93f2,0xc08e3e204c046d81805408785d05b410f1f1020023627200f8c8bf602b7b3e81f00620d208d83300023860a87f20235fd008783885f323f03a046bfa012d15c04680021e9182],
[0x600217fafc05e4158fdc049821c14b84d0bb025b09a00f04b003c2e184d0b5059c2c809699857ef07c15eafdd7ec10f03e004de7238604200057300c103e,0x706116a8e5c2eabf50da9d6cd2698b1e0812d312397611,0x64538318b281260880037ff417275b2268cb01ca3c15c482e00aa1ff182,0xc7e83100060c2e0ca98d6128b2bffc0e504dafd3f8c0190dd0394eb6c1003f7ec00fe98b1e0,0x322b9ee82ae9bc0968cdbf9a45417800185e367f08b0bc6cfc04817801505ef67e00a,0x32d7b053f9e15c0ab843d82408c18183944a8063003,0x301e01882ae05afe69f9c1cac12fee82dc4e64f912e,0xc55432802a0c8d31c04818e9ee82ae9bc0967f741cab40fee,0x85d644901a81ac6b5feb0a6,0x1c1806367e92ed833066a05efe6,0xc03006302fb09bfd406334e7ec44e61217c7,0x383f015068005419d8facb26314ffe83360cdfeb17a,0x312b8f905d4162016,0x31f40ba80882ea0220ba82c415cffe,0x864c32c0310c980703520040d302c415c018,0xc8af0838400d34719fcd34f804809e075835],
[0x42eb224b053f6606b1e50cd5e2dffd0a6,0x196bd829fcf04785306640633220cecbb28f0ffe84d86ca05f016,0x301e817c0b5fea1a089cd1e28ef78e01fcbb23ed12e,0x31550dc00a836b085873009035f841c2006b1fea1a38844126184fda,0x185ecd442eb8378513fb402c1a604b60d813e19c0c980043273fd9a83f9a6a000a,0xcb5e05360ac1b86a008123b0d4825a6a760b058cd4a01f323,0x335000086583260319a8444013e1c1b06027c37c07b894e1743580969aa44eb070024,0x18164d442ea1b1da0466dfdb0570d7064c3561939febf6832602a9a8004032600a,0x196bc18606b83902306de2fa1b4bb500aa016018,0x335000086583271390e54d41fc360c04f871e1a1197,0xc565fea1ba8840059fcd057c1d45ae24d482,0x60f216c7f6c25617c0bb05dd761fea0bbda0bfc625d1f6,0x62aa1d3da1444413e1d000c610f0852c3,0x64578470e8462838f92fc2f647f09f2b8c2286fa4baffe0d7c96f08818ea2e521657d1fbc27000204d113b06800265b484,0x383081ad1fc3655100dbc09c068fee,0x196bc02a2d402a055d3381571c401f80c6c1c1b5d920646a201b7ae140fa04a1dc803c4e412d1e0884c13e5717b9],
[0x189644063d9845801c25608703e7ec40362f5848,0xc079ffd8319fb012709f2bdb0706e1fb11960ca4d96b8503e886c0fa37603f803c4e412d03a01fe12709d84e,0x180080fc3ca1e20efe0c81580000ece11c3ad18a0e6e4bf0bd91fc27cae308a1c4b0706ee4b78440cbdb1e06800384dc0fa07d3d1,0xc565fd794201502dc03600c04c826402d00701240aa4540ba7f6c22e2f53ce,0x1b0a4056185026,0x32d20f761280481eb7f5e5080540b700d80301320997fac0aa05407b803cfe200e0a8,0x18064d5a6aa01805d56a81800c0b103fce1bc03d86f40ab045072c2806f4021615,0xc18039378b7ec01f03334c8,0x1811874838c199015066438c1cf0e3072438cfda0e301c00301c600c0732990ff50fb831a99001803e00600f8018,0x40f94c802787e838c07c033870c3860240e061466ad35500c02eab540c006000920e4ff3a3941ca0e53b8,0x6019275848e156467616c2f830e9920baa64806f0a7852,0x65b332281de1830ad2d883b0060115359,0x3001101d85c401275848e1564660c380be1b211afe9c2b830c114fde,0x62b3859b11cff8198018a68439e7fc00c919c8cf0b1622100532b0a31480f5d88690a00005d57022af22eae03f680012070544ad26af484,0x180f60e43ef3658cbc49e79700d,0x312c7ed45da077015015033205b05903dc081feb85a7ed07ea0de1ee84ad1c0001496992c75e07eff510645ac16f359],
[0x32d2107c0df0b6000104e166c473fe06600629a10e79ff00324672330124236c44206a6500903fb1480f8c235fd303e95ac0fa0680a800002dc048093,0x62b304985f6141fc54008cdc59004934faeb806007520789f8754002016,0x1850c78606f0ce01208560930bec283f8a12db430123fa638efe9,0x315984ccd7212d11aa69587223511a8db5872133401c2c56b20e51648393f6842b14806ad884048ff496d48b9fe8ff1a68e18640f013b0d875608a016,0x1896442809802a823c0eefb30138168062027020bf73fce0de0d584ac1c801914a7f2404ec3a0d583b446a4ecfe9,0xd00843d86406a886e13335c84b446a9a561c88d446a36d61cc31c8be02f006839405e0e4fda10c45226b9072004c2ab0c5034069000019f03e,0x105ac9dc09e04680f85bc0ab61e93bd1c602f2ab82cc2369a71ac846c8570ca0e4015038611a02a,0x82d64ee04f023407c2de0cab0f49de2b00e784f83864f1006004c01844910c070c3f40f706b87e836c1bc0db,0x18208779fb30008b8bf981d4fd80ec647dfb17910ed876001417e076c3cef4f3ce,0xd916c4b62585703aa10efe60f24c8c06362486480c625d12e,0x362e075016c080fe694f8612647624893ca7dfb91a0,0x18aa88c005422da6380904551717f303a9fcc0967f74c8c186fee,0xe1bac5162707b079c1f202a907e1b41ec02a,0x300c07e42e768962a7f3009c1e002785ccaec02d2c9827d10c16a1f695dd352173065bf685edfbd3bf,0x70cf1e505740f1fb1647,0xced81e732205740bc08d007817c01c15105b11e00aa4f912e],
[0x300111fc9f614762b07e42e4054236b153f9804e0f0013c2e6576009012008609f44303dc64603b03c832c0740f602a,0x3159c3480261311718cd87e638d19bc3400929ab1658bd05ee336016,0xc2869ad0a301209170d200984c45c600efee8614076006024,0x34d7b186d103f8099,0x34d8102d3624634a8,0xc8c404a205a6c500e95024e,0x208810105b040401c1288808497b45,0x31c8125842f2ad0a29c384161380fc7ec043a10532005acefe77e0c3881e1aa00600a,0x33fc128842f2ad870c3dc7f008d968c3787870d50a906ac02421d03a0874d7421d4d9,0xc00417b06e88804384b51ce087095c4a810b04e3f6013202a04c84161380fc7ec025a1040aeda3ed182100c3881825a1641058e0030e358003,0x6c650000cf845033e20b1043f6016b631,0x70e5171b1982adfb10a28cdbf9a4551030888981fb1871,0xe0a298e111131c5c5fdb3f60873fb8007003,0xc0782170cac39835633602a9154c9805411780b043ac6800a,0x1a6b429239c10e134842e70f87306ac00c05b3870873f9821cff9,0x3875970e50a0cb0ca04cde468178740fb0469ff3871],
[0x32d208ee12822226f970e50a0cb38704cbfd6817b47088bfb6c6a0a8,0x300c06188743ab63610d030e64c2170bf000c09135e00c05ec18600a,0x18024b3b0ed603,0x300113c4b7400222006189d4187082809cd7a21202796e4d79ff8003,0xd36a125b4688289d70ee1d5b1b4c9818732005a875416b09c86001220fe0d500c075400600a,0x314796740804f18761134579fd0018,0xcd1c50306eafec7381aa27e8496d1a20a27b7fa4b79fea00986f448413381c004c1fe5b52da,0x622b404004c196c6709200b3fb645412381e4aeeba93ce,0x60f32cf061c5027e7116b12459b1e382a0874d68187007,0x6a6428aa63830c50f1a1832bfb4222feec3e030c240ff9,0xc4b036212904cbf622cb092,0x1915c5c422340409349ff114096125c66dfdb0c20f380aa45412cc3e8a41fdb871,0x680b4c70888a4e2e309209349ff11409612a405a1842367f6c249fbd003,0x1a6dc02805417e7f3035445387d,0x34db8054b86027181809d8f2c796377ef3f782fd1fdb1d8a6603b8780bdc69a1040d5a03404c1871a6,0xcd7ec9022f08761fa4c922a94408b20fd3ce84e04460791ae],
[0x18063fb8090fe6024035622f02b,0x180f4a22f2322a01255044650f314c80a82f788cc458445fdb20e,0x300cc4f0a4c50f0139b3e23401e27e06a89bc4d226312b835646824500b5926c5622ac3c48aa0552da0120a9454506914fc1a41aa29c7f105eec7a00a,0x603c0d57f302d430922f8cf58f9fb121a,0x18c24b8602740606ad01a02763cb1e404dfbd63b80ebf7a454fde06ac0743d701d0c7469a45e102c40840b1000d58d10aae9b904585542aa25b045,0x1c33caba1013f3832bfb43c3016,0x1b1704d446a04081d035604c2b100088d66b410e7f688d67e73230f0c1c5fbcfed,0x301e09dc29810988311e4fcc270fe6b12620a4f94d9,0xc08c264fd80260356c0d17100642e85020d508ed01c17b13908145e80430c211f80a845b2ec9f980901ab0690f73f983231fe89c87842050c208147f817afe89b98adec7e0bd7f402580542b481d02f7108003,0x300115d612855c2a8c4f0a5851b0139b3e23401e28406a89c84d826612e8356468248010d926cb023301203840f60e101203560d21f1012016832e0720124b6801f02a039003c0e4024,0x1a70621625d009,0x34f17ec05be2222387f302b1fd1019,0x388e80b621a97512e,0x681202e00e0b18586001160621602c09f,0x301ec4f8b02c850987ef59069c223b84c592a288fde8f5d9020fc07bc3444b60d3019879c09a34532d8d1413e6c1045,0xc1e713e2c3b2145120ad82fa724cfe0ad4e3c48d966cb2fde05602b22cf373006624208b167b25c01c1591a2],
[0x66c200c843c13dfdb97799288f80540e8803d930055325c4900925c6fe47f740fa5c5009c2200f2435018,0x60022d29408b3f1262ccc4f8b26c850987ef59060fd22f84c4685fbd1ebb2041f80f75e180e802603b891b2cd96603a000,0x301ec50e2543b6241827d17018714483947ae9c33f7057d929fe30aa97262831291a2827801a033045,0xc07a0a80241224c641d119790d449848900d,0x3079c50cd922220b27f6c5ea7eb363b374d8ac9c2dbb26c01e9cd06d92d82b2345492,0xe266c2e2de0120b63143364a50c13e1311a183947ae9c33f78f03f7a6c766e9b1413c07f898,0x1c4d092809e070018e26848e05e8fc4b9e9cf14f7f4c05a9e50be,0x432016f94186280ce1900c8061c0272c980841a018723c,0x600b000a7909365cf2e704b87d807b40005a802a4ee0279a7800676b7ed99d000416a00a,0x31e197447e00482eaa795401fb42e77f9ed1e6b0027,0x301294246b5ffd0a6,0x1c4e626dfb502f7f30bc205efed,0x601929f02d8063144fda02dcd380542500154a7e12154f,0x2256129c3ac0542f60150bce3eb2c98c50506315066890c2f9ff802a,0x322b8c500b60071218e3076f11803d01d409a29b835,0x180953a23ca2f0015096604b080],
[0x1c51c5da6442f3822096643747784d8bfe05f016,0xc07ab458a27fa8bd80ab29f12e01c243601802dbf62f1d33294fc7d80aafdc,0x18aa8c1405430284280a84a602417e462805b003890bfd45f3177824bff1fb0fda,0x1c1fc0be208187a74851c02d144a544152f5602a,0x1810bf6c2958a412f84444bf650b28044431414a0c5044669cfed,0x10c8098a1200ae01a53a861c25fa2785282950bf0a500a8282141a21d7bc1ed2af0a0d2a229a111,0x185e84440438330888c3acb60218c083c281e0f0088851f1480f07ef005a03a01680e805a34c0168d30628048021c52e2ba03a18a8d3062a21710b,0x300c974c6b60b11ff87d4aba12002a,0xd3ae28f0a6,0x18b0e2c00610c8018475630d030af7866a830ffec57c53463402a,0xc031feb0a6853402c08109b8ffc29a1217c7,0x18f73ff831b03b8fb82ba07bb48010d3380431c4c5341c815cffe0cee29a2adb48be38c8015c31d015022a1f58be0150c5f17d007,0x383f191d3b0628016b28e0cc282311057594404208ac5382baca2141185851015c08aa4580842820240d18090114024,0x60196530fb5002cde03d061d35007418a061d9483154ed,0x60850fc9b43f680ff030b2e09a22ac0c38483fa6120265,0x7162018196030c653653c5fc1d5fe78bf],
[0x6258ff5b2809b84be26b12f80f405577b00806284be25f,0x1c54bfd404f23c13100a84d10faaa7c42a120271,0xc80315402a19a8444664ff5013bf9a0f50be,0xccec66503c194d04633725d803c59007b00783900ea2ad07e8c3573e2ad1c6,0x334219ac0f06594118ce486c04903c95dc164009144134634a0fd1ffb2fc3ea2ac265,0x1c55bf605e12d5038440617c18a01a47fc055592,0x1811e26dfb02f30154f5c0e18b2a3bc2fb158341aa7cd3a09fb49,0x19750d129d802419f009067700b19c40f065f4110150be60fc08aacd0b9dfeb1028e3e2cc29b007,0x180650642a01f6a00005a80166f01e830e9a94ee061d9480034ed,0x3042a0c854316a07f00c4066cb8274b0ae2d1fb8265,0x18d7e2d869a0c31a550666d1660061c1d5fe78bf,0x3159c5bd3bc69506595e4af238d40096480f620403aaeb80600755d7903d9480034ed,0x336900241604a60049c9001206034d83285bc0092bc7ed4ee68240c313281fe0e50ce804e2e0030268a64e2d1fb8265,0x41470a112b3fe2cc40181ab00906a78b7a778d420cb2bc95e3fd404914881a4fe6069148,0x312b0128088014fe8,0x1c6a0156c3c35c005634e1918c0],
[0x6024fec94262eb3176500f389deef7286,0x34ebb3182b816314d,0x367087648042cbb4a13b858811affe,0x1b3343b2cc78bada509dc2b20b1c6059946d10a6,0x38c10138dac04e2621b28d8b175b4a00c05641638c0,0x18e459946c4156015599c04f8c2990005a24383600c00280554ee890c4fdfdb0bb,0x1895c7c86cb8a41ae030034d8e003d809e04cfdc,0x1a7a05a005586d01ed446f15592,0x33fcb328dac2ac02ac3847f015d1219a9854c0300c00d482361cf067a5e009c6ee0018a6d9a24c8fe8,0x1800809e3500271bd009c0083741b8d9946dc15685cc11004f8c2b324486c0635fda580601801ac04680321bd5e8,0xc07b0015218e300aa21c28099300a8074fe889fc0ea48e00a,0x1c61c39828e38085cd48733c30baf4d9a428f1eb81900320655e8,0xbf6e452fda832c7283aa0b59b5c66e2c987412680dc018037a774ed43ab0bb,0x1c62e31219c16e1c33ff9fb506500c448612db43013c040120fe9,0x3115015631f18d4f38e33fb669efe801d419406f1ba,0xe3221cc0c31c63f9a1d14f3af782b9fdb186832c0f20ca006],
[0x188a86c620219f7fac719fcd34f7f452ea17d835,0x183cc29a3cb86d9a9bfd69eb79400ee0aa48f10a,0x6a64395842c3981863927ec53d815cfe6824bffa086fda,0x17f3c51c4be171,0x318589080f42e2289c64bfd4020018,0x1896513c24d0bf09347ac05b4431b100a81ec01812f8cc84bf0160f3806007b044093522822239ea540e6eb9f0b3,0x630b12101ed8d6517592,0x186f84446ca14a0888c3822203d95780aacd578c088d3dc24c0019010e92bfefdc,0xc61695007003e432e2ac018,0x67c802a9078cd71978cb0150a3c05428f1314097194262000bfd4754fd80ba6d062151f6,0x30238fb8a4a5d320faf7c2980e0ffe84040631a3476,0x366b1d8633475a2621d38e8689e12685f849a3d602da218db80540f600c052867031180b08da5d6111c665e328350be,0x603c39b061c7463a334fa7753500754eea6a4ce800203a005504e0d120e,0x335f013830c2a0027990474404f10e08a59c45131678dd457b185068,0xe6c630d0b90a852a203b01601380f657748a8c3573e9970920bbbfb404fb4c,0x180f622e29b1c60154d3e5776529dfc151ffd20e],
[0x300c016cbb805a3a11c9022ace58a71c60e1ace43800b58dc646835300b0cec02c02417e5926c562ea88740a801803a8228efc7780241dc809076c03a0064ceb14000a,0x1cd8c61a172150a54407602c02701ec01e9f32bba65c2482eefed956cafc0f807f,0x180f622e29b7ba015443804982203fd68003702690d40e00fe07f,0x3184088cbb82223a7061cda23033680b705402221470888dd02a0fde010809062936c80ec439fbc21580e80b70a301d0d7c69820588110044b61551a21e4009078b4dc85542ab19d045,0x2ff77f3cbbe9cf0e0955d3ca17d14f7ed01c016b130,0x1c6853ca12d8749b5e2ca0e58cf7ec40e24ef076,0x1cd88eaa373186879cdac0e18b203e62cc2f402a805c579fb418a0060628048fda,0x38d71d6c0f28220181ab009067d9c4129cdb71ad1f88734672436024c5981821cd03a82c80907a909885563540303d100c0f3a07503f,0x301e97481020b03177ec51e29eb1279573f729f5071,0x1a75d9cc6350a6,0x60c18b086402123ab18600c00c068231d7ec0bfdfda23c00c01c2c2008401506ca83015885f4a2e1012ad7f40f740f9210,0x17ecc51c332fed,0xbf9e01504799102ba5d8070a3bc09404efed956d9d07c602a,0x180f3fd65d31778f28c81fb14788333f6af62ff2,0x71b23b081ed20237f59a0108d10646fd8181636047e0188dc411215521b0fd3f6036b8a60ade169fff1bb1f48f987c002a04540e804efe81ed457004f2bf,0x18008fb206e3d70020f2c78402d97700b476639804559cb14e38f1c4d9c870616b1bec8d06b20211a38c98048308b24d9605da07b17200904317a400307f40481bb01248d02bc02403008180c0024],
[0x322b8994db802d0f30ede23015f16b7f9624e031482,0x71470aec70db5a21a0e88a0bf92c12fee,0x301e02de289fb005594f89701d10278563f620b729f8fb015625d1f6,0x62aa3f80150fd6f640241f944ca6dd2ab80b450639f1cf,0x312ca80897c03025fcc5e62f3160af088862a2acfd88ffddf831425f,0x38a9a808a60030298da689c453134e7ec638a196298,0x71b58aa01510042223fea80c111fdd141,0x199d8ffb1c719b839466e4bb25d92ed92a2ad10b8ab43cc31503c0c5503b14a016,0x3342200e38e9f92fd099d4081874fb7ef455a2890fa8a2634b1a58a5ceac414314133,0xe2aea420e88a08628068fe6,0x604789b880e5de6de0e8a48e2b081b54f9a7413e3fefed,0x65d4410a760090814024203c02c8098e38a25e129fb4fda7e80aa6c7362,0x1a75bfb20091fc,0x34eba0402b853602a,0x1c7263764620ae,0x38dec6ed00ebde41c],
[0xca284f441f20c84f082d5ef,0x34e020b006012f065c72825dffd4fe,0x69e213c14605be1cc1097f6d051feb0c9,0x69e241900c02b854216fc730a7834a0f482203d229b019,0x1c47107c12f8e5bcb4a2c186ff2,0x1a04819c03842e21590a084a4228c3e39617d676,0xcd7c05441682c0485ff20af088bfd47fc1ba01500f71cf66ac0a8042ce2fdc,0xc08664802a20cbfd4802262c7945161ab2f0c79416e665038bed8a900020f4,0xe3a719a02a21bd028222434015108a0b0fee7fa9011fdb8e8,0x180f402c869677212cb960e5098090d9063d164a890101e0fc3f2a70c01e11b2e7803bfc6154ff1827816a09f8948d15326013045,0x38ea09e59dc8512e5c0284aa0fc2539b6c1f82de0e886dbf682121097f34d8a07511a85544242738d5b2fd77a30503f,0x38ea21bd9dc857065890102a22311187344471ad1f8888c5165fa29e0120a7a5e0fde86ac71c0370d505603d237600c85562422cf64b81d02b20320f4,0xc585fcf2ae82a03a1fea40d7f681c232f0d90955ee2b25592,0x31858bb421e0b012701565de6de0e87fa9041fda3f50154f5f135b4e8becdbe08705b22300aa25d009827c02609f00d,0x600244981be3b004844001210f601643ab3b90c65cb072a50d9063d002a890104e0fc3fba70c01e11b08d803c36e0698918e7c71c0378eb,0x60092cea0a81182fa001],
[0x1800913e004220851d9be887413832812e5b8ffc,0x3614227811a82b8f3,0x71dc45588c50583061809ba11481870c7c76ca3a35300f,0x8089fbb0558f9009c312fd8,0x31e600200c40ce01c22dcc80312fda,0x643d0b0be747c88b618f0c4827c30c18606c011a01e02ac3808220a100f06ac59abf3668,0x1c7702ba35009f230d0588bc18c0c4827c30c18606c009e01f6788434a3a35300f,0x2ff0011505a033b4f,0x3405000d9e48cf7918cbc2183138b0,0x30bda82119ecb60ff06182d0187150c77d9e82fd40f8e880581ab1d1809c7461051d106ac066027019a68830c097236b24406610d07c,0x180600621000400c20ac23053cb,0x63dd16a8b8c9fe05f11a8e2061a27218406ac46856148f06ac4e41ab64e23800a830d03a0c341b430d06d,0xc0048e7002b3c91b402d50423563d01ff2f184e431830d67b06ac27000601b06a80ff1e00d5,0xc37e15d1717f6d9f005536fa0e00a889e1840230ac205f171aff8355fe5126,0xc0048f30027ee0335fc387e88dd9f71eb17193654162890e80c93f621393700c300aa104452a69d96c0060d5aea420aa83082,0x2ff0011044402db4f],
[0x1b358aa84c51f7a7c11fc02d0580a0bfb4312ff5,0x17efd40dff1b420c1805aa42ff5,0xbfd804418323f84448cf41604f8654003b4f,0x3503a02c2149100167f692163144827fa8505fcc46a801c2183138f6,0x30847ed82e05660240c180908ff8e005a805a9da01b8e3006e38c18300b060c0034bcc7bbfa31ef5ff,0x18065406d002b0b59cd6806807c,0xc37e6e35018bb636205a0468100ac1fb502f82d924604d126,0x30011550010929037247005a02e141da800840430682413f99fc4fe6c7c3fd70ca45ecf40061fc508d8224dc03079e8,0x1806002681909c0cac80f1f3150c77c41a4062b0c7f00e81ab68188341401ab67a02459ea20d03105ac03c0022b0,0xc211fb7422247002681942284e122201e0d59b391b40138f9c84d41b1df106901805a82d87eb40805ad02016c7f4d9c935050809c1429a3086c7fc04e6eb07c,0x62b2fd8248de364264707ec01180802b0c0a8ae60753cb,0x186fbf60928018010bf6209002ab3f5a088f24738b8803217551006ac46a3880ae89c91562342b0a478356273373006593894163f05741b415d06d,0xe3b894703724e805a00c497b28835600d09c245839e15a47c23b427322900606ac27218c46406a916213800300d835407f507,0x301e0155420048feeb1f41f827d4fe,0xc0783360d505283568478fb8c45a900f710615e01ee9c602d80e82d28591d191bda468598fa05a809016b12d834c6889534dc01240c421001080ecd8208b22d,0x1895c51dfb0fe8],
[0x1895d9cc54e0c30233f9895f12e,0xcd8610e2bc03dc1cad060247f2115404906f012425408d510012066004808d827c7fa5b11fe815001a0540008b300049640d57ee476321703880cc75c187007,0xc00496b118847809095819b06a82941ab423c7dc62231918c80981ee9c602d80e82d2858458061c8ded2342cc7e407401901d0cc407412701d09f469800741dc40803203a000,0xc455fb01a27ec08531da0167ec60d815e0d8813027e9b30bb,0xcff1fb01a880b4d4e888fe68e6d0e2870fe8,0x31558d4027c97d11104f92edff38ed801d11299b0a8,0xd35ec601e7,0x38e4012d362462027,0x71bc025a6c500c04e4c7,0x10440b16a1227a2650afc988027,0xbf65fdf01a262068720211da21802a063009,0xcf2404b33191a932834207b8a6c8220a1167,0x681205800080709a60ac268133434390108eed14150fed,0xe40c2b84c40af867c2b8fd80d8805b2044161b1092c59027700508082582020ae41ac404fd81013fb611400a,0x34d7b318d960d7286,0x69af50b20c8b2c34b904],
[0x197943b240215c2638595fb01890ae10706d024e16709dc0301aa7ff4df034efd8,0x350c876598c2b84ca0af81002b8fd80c4e40883e36b1288b384ee01809646b000c15c7ff02342b803c27159d0078fd8,0x369201e13949be2bf26e13642b84cd0af81ec2b8fed0c4e40884436e12a0692d2001809646b000c15c7ff023400c08d,0x31c801506cc0550a288d3fba03000681c416248efdc,0x1a70510c01567a7ec06da0b000a,0x31c8ca193672444d0c9812ec0f70a2c3d827c1b0009883523813e0e708703563b14168c410946e3920160095c13f3f5807802af3b1d882864360a04ee275c7371e603cc8640c60f91cd889e4160630bb,0x1a706d14326fd80db00a9fe2fdc,0x320426e403e14410e8a8501813e3740874fd601f8e08c4463007809f0df4dba35200c91b80068284f404fc0c63c550f91bc0c5fb9050,0x6d0c4df863d99e0960c38b102b085790f16185be67f2f3b42c4eac190c78d4812e46f2f4087000421cfdc979c8de071050,0xc0782d12138a00dde6ca0180dcc34201203490d409804900d,0x33fcca193972444d3c9812f80f61a80204db820b00f230c62085c37ac900b184b409f9a983601a506403dc5b833c03c00307072660a8c37e0ba0a140182800f09fb68803dc41821d03183e027ed0e03c0006416d0efe3,0x38998d400f0a004fa05613dc9e394327464889ad93026081ec07807bc3d827c1b0009883523813e0e708703563b009f232462086237dc900b244ba09fc88027c0790068ec03601a506403dc5b833c03c00307132660a8c37827c2c91957f1027ed260d2,0x6c650007ff646005411485f81edffc07b0cfc6b0054208c893f984c1319c8bcb93223689,0x1b19402833f0a200b480a0ae0180b8d23c0558c908880285a311a9b2631a4b3065,0xe1ca57311ab6385ae31419fc9783564650c803dbfd40f70a28d6466f22525b7f3098e8b99178fdd9a8a125067ec644665b68b,0x6c6500a0cfc28807f202b463ffac6b166b1f3fb619303a],
[0x65b791ba89867e3030a201f84466e991a7ff4feb232fe8901143c055689,0x18964404080034c8e8a9e55d11c80b4aba12b14188e3f6324991c,0x18f994540818320561448a192b988d5b1c2d718a0b5e4bc1ab23286401edfea07b01e01ee3591e0c89496dfcc2668f04e482233cc088834b0fa167,0xbf9ece737405abf6204cff5,0x603d11b06c6511fcd15003dc32a4764bb91dbfd36a216bc8f49762363807f309a68b90c705a812c16b007828036037f45092f3f60a3702608740620a002481341f20a000a,0xc032195506a03651421d05705ae4241871508c6545218f1a992a3f780020d87f4027c08402a97ac59e10d1e2,0xcd8605b5169573f91ffd6747f23f9ad1a046a88411037f1ac97b4dbc0190a8971545724b00d,0x300129245b00840ac290947a2360d8ca23f9a2a190103dc8ec98323b7fa6d442d791e83f010a2363837f309b24befd8021401a00eff404f86febd106ba6686f2d6816a04f8109fc58eb,0x31150618b5e23b18703d864acdeffcb47545c307026804830e031482,0x300108ee49ed2852a061e4980f6192061806dff968e00d80aa82706509f4b7027d1fd,0x70eb68fb11c46803652a00c4b8023b23386548cc337164b110802995424137806221d68a05d5a562aeff1b4abf6b25011109f64a26af68b,0x3929c8dd44e3030caa0dd02e40510e957cabe55e171c8cc8080900019bbc7b619f1ed,0xc07b0730958cbc49e55d848,0x5fb30618003f6a08f92b80a80a823b02da8b4081feb85ac950476371856992c75e07eff529b45ac23b359,0x196914e606f85b29994c2d1f62388d006ca5a018970047646602d03dc8cc33708db11081a99542413942368480ba7ed5489fb411105405c427d41a,0xc4545b511d8c38874579636b1b030e3a2ffc13acc9818751785481edfe38ce87447e40311ba],
[0xd85282a0d513c011a076fe501502b9fb8018,0x1800950b26969429fe49a6ed013b2dbff04f60c3884d03e6aaffc001cb700071fd,0x18ac82e20a82117fa805a6333197ec415f0750767f33fc83ab0bb,0x76a58c48888360a9117d8bec6630852c3,0x69b50992a443827ff4d229fc2642dc0180b761de1334010ea83626d604b05ac1ca2c8fe91c343804fd36b16e80268fcff18793fc60d6fda0b8c5980072367ed07540130bb,0x2fdb8c204441b011106c44163940d505ae42681f51805a8b761c350784e43be26207b7f8c8da19f236,0x1c96bfd72577d92a164b2d2d876a883fa60de2810230b82470fe400185b6c3a12f83b446a4ecfe9,0x33472aa63124605512a74264a970e09ffd348a8b0990b700602dc0097f5e18e0260d880bc01a0e56971c4c3805090178704ae9fe98610e14b681aa170,0xc4560cafe6141c6b802cfe6a8b800e04cfdc061bfc83ed0bb,0x17fbd6fdfec0497f681185cd0827fcc16f25d1f6,0xd4c8abb7b2061956a0cafee061c00e104ff9,0xc454192fd89bebfb718e02ac7ac7aed3011d7ec544a358fde8cdc3a07195b7884c1fb1f59357f302ba9cb04f9b000f265b22d,0x3519c63c41630207bb2464de0af082064c0f25ee55a8fec59a04cff27ef64da0311f9,0xe266d320ac2b3158c192fd89bec9fea838f58f5da6023afd8a8946b1fbd2328740e3eb6f109b2045c41a537e064c6a81860a881e003dfb056009f030ed260d2,0xc10a41167d88b64ea4100a897bbf6327202a7fe64d5fcd938061cbd4325019,0xe4ec0620cc2b6421432410f9044a202e369b05441981860a8832bfe4186006c9d482015019209f3f7a5eefd80663f981860cc01244d0199065],
[0x322b07c83100301ba01513105defd80f3ed120ae1ea09664f33fd9fecff0bb03d42e9,0x70dd627b14444439657207cc62899b01611b4320258fee,0xc4563215412b958ab424fd8b52d416d311902684196d3925d87464e621326cb15d171ff9935b4d53960bb03e81d064a65b22d,0x3133805437852588311e4256060fee8b78311fdb288,0xc4b22ec0f3c9ec0b5ffd2f90153f920414b9837bf9847f09583fbfe66de0cc97c416caf7b5301e40e20e300d,0x180095faa3594606615e23215412bad8aa3d7288b52d416d3119026b4196d3993e87464e621326cb2c49b22e21c89bf00b63540c306640f019905d06615be09e192,0x62b314f88e8059feb030a8bc2cdfe5482,0x307983a811817d14f80cc7ef25d1f6,0xc784b0f662c73030cb0914f88ed3bdfeb500,0x188ac02e8090178b8d48c1ab1b589d64fc0f71b5832c66dffc392bd34be850f45cb53073839d2e4c79d082068fff000839f12922d,0xd4668091057fe067e6e96917fe415e8261c788e961257602a80c873a04d1f98ce64da01b1f9,0x72839407f4843808c2f8c2b6d5248e04081c53ea07efe9,0x71d52cf81e652251f1b57ff0e55fcc28a9b2c1d439d0270e5651e07817381d6d540cb69e8b8c6080305938ae460a0e504e,0x300195e839cb2d08507382b0b2058d80580b40790178b8d48c1ab1b589d05ae1ac07b8dac19636affe1cc5e9a5f428ddab41d439d0270e6e51dfb458abdd839e078176,0x180648e682319b9b243ce8b9620093006203114d80cd03a9cc00a,0x32d9c11c4e612b066018bf9a5c500d],
[0xc004b3f0378478090b39239a08c5126c90f38f04196339043061caee09f1b7,0x300c83d00265f70c78638059ffd7970a3d17013f01792ac06028f3877f900420a000a,0x65b302d80abf62d1b066018bf9a5c500d,0x180096a206f51b0a396960f400997dc31e5e6ffebcb851e21202a86b4192087444049c73409716e,0x31c8b05da7f29332604fcc9a032003813416e01b0bb,0xc01203502080ad3eb1b194a,0x180096c72d25aeb05da7f2af2f3979e53218f94b,0x17f8451c21c0c31cde46607800a,0x18963ff9ffc1b101504a617e07b7ff41ac05419bc20bf9852002ac8bcb93223689,0x335f0d881ec02d2021cf04460ae0180b8d23c0558c9088802a235364c6349660cb20e,0xc8ae28911ab50c1a280802a0935415fb057286463329305ae2d2dedc9b202a0cdc66efb459cc0410d0742fe6149d1726ee12609340ea08b5222de96ea5c803c81316de65b68b,0xcd7c36207b01fc80874991a7ff58d62cd63e7f6bf702231f6,0xc3ab236111a024604397202ca2937091009fa05c80874f91a01559aa816ffe9fd47b424d1f9901170e04d689,0x187541de72523a80b42189bf111cac5fa1fb0437c87ccfe67f0277ef3fe6a2a04b82dc0e1fdb009,0x312cda759d242629284016c4b5003401e3f98b3efd81d800aa14d095813c0f9ff394e80c01960b7848,0x194017300690852e482b0b8c5c08a2446ad43068016e3f424d5057ec15d61918cca4c16d0b577b727400aac3e48bbed168b01043a1d9bf9852d1eb9c9044424cfd801f801aa4503e813844641141a],
[0xc032d6a150b0b4b270bf6a6885c2a9fe32b5c29cd5dfe322d,0x34f4ca8030c0e194f832bf6a2deff5,0x3951843bf6abdf428c305ada5b0ff3a1397542a1359,0xc314bb16172e95ad66d12acc36405e061862c2bc176d52fde,0xc07b2a569fca4c15e64d0198a806fef936b77ed41d9ffd0bb,0x6a38046cacc1123ec018,0x618a5e1cb49779fb569fcabc35a5e70de901db2038b94b,0xc031fb42b391f41d6d4311db558746c2c00900b48f9fd3953b10da9a1e4132079bfc6a456aa000c176033852,0x3954bbe030e12b94f7fe45bc186ff5,0x1a8f50b403151d7fa808725413284adad9fc9294a1397a8361359,0x18e917b65bb230099179e99523e83ada8623b6ab0e8c379fe802191f3fa72a76977fa4dfa0ea00983a82a20bb42e,0x311515980b72aa0c488ec2441ab03c841656a38d0deb5c5a3aa2e0039bf59a20bb1f98fe80062cf1ba,0xd85006902db5644e42640247fac4e411b23f061c8d815d12e,0x31d22fb4826d285f38f5c0c26bd030848835607908203dd03f6910deb5c5a38013610882c61c05505d7fe024ea3f1fd,0x300ca1553421c207b06adae4560fe901d656c0303019bbc3c9fe211182c64a27f4171b0ebfc63da301,0x62b35b8159c26407923ecae17ccbcf68fa6846d8bbd6ab06a866e6ff1202e9459001201691f656ec4211191750bc2645fc7f8c3c9fc4ff1a915aa80021110e2c8da6af68b],
[0x301e83a97a8080fda2eade342770958a500aa58e08d05c45bc1aaff5,0x1cb540ee85b0442fb17b6c260182f0c0827245d87fa808725413284abfce07d6b69928236c3a12fa1398081ab359,0x6d74605c3204c8bfe0187f5c26407923ecae17e4be168fa6846d8bc96ab06a866e6ff1202edc6d804323ecadc05e1c0006a17c0fa94411195d50bdfb4111054035438b41a,0x301e970c272303105a034542a27513841027e3a200a04f802a85800a8d3002a85800a05782be25b0aa8d101ee9b90860080c12406fde901bf7a10d1a6b1dc21815e0af,0xc07a00e2b0caf3f6053230181340981ab12e7ee0c076ab013801e89a02735a,0x180f4b78b6e0c3c7dc04c2e210e0b8843ac760d58e885c41863b60b8cb7245e29c0b8e3e800301380c8354c1c0c3809e4da45e102c78004245a0d5882d41c186192809830c0790138d3012dfbd20e,0x335f7f685c634003f90d3f736aa17100dbfba57135a,0x19afd0303a80d501e642ea0e0cc80982bb27417128d80ff21722f01f805acdc0241dc80fe05522f14f80fe0af02a8b3045208a17130a40fa07c02405448da570010a4200f0013013a4705c41cf0130b880f007f2b802580fc09702a,0xc0323215f0a920120037a3827580a89533cd99c8a880551578ecdabc037849,0x180f424acfa0d5a920354223a3827749761843bf0120ef1fcc2a5a2e40a80914d195ac0f9fb017130a3f601aa60ea0700900f600aa17ed442ef91e9365a56f4120e,0xc030bff2ee2e016372be578007958ca9c00c2981478a184f108112b00180167f110f478400c16c00305982a8006415e3ce0017f14ad0c3a61a0000180c2e00100001c8c220017f10040c170bb,0x180f424acfa0d5a920354223a3827a41f80910c21e4009078afe6155cc641d14d1c575a571d73d19e88445fd15410bbc1c72c2111c24da223db960,0x18c26278b8c590a83e234acc55106a94cca4251227b835615449d855009079600c01248bc55c00c82b83544370aa000082607c0000ecc0fb1e103e822e5ae08a000311c0fa56903e91b474e08b2b4,0x3159945c46b2c5101a88c5ea04c0188a580060551e79c3cb9712a307c420c1e09f33f0744d8dfb8fde7ee413c00d362,0x187f457cb9352507fdac49f5234803423ea378eca8dc38ea36024167812c2de04b0b7bfd21555c0012422007f52008148d02f30458034116b94629850009001f0a0822c43208b0ef,0x301e91cc5a021d2e5c4a82ca7f10980744d8e22736285980922b903a05958fe08a09704bc01e345492],
[0x66c38e1b6b44341d149182a00f286117a0694c863d34d304b825e0fd6b2,0x603d00b84003632910860154bcdffc3da7f3025a6cafda832409c0960068435ad012d83c81d01022e3182a7d401f20b492,0x66c302d9574436d1b49182a01eed20fd8c7e834a64311c7f6d3ea1313dd,0x1895d9cc7bb080,0x1a70447255afe8,0x180f0060c0506885360ee58c57b86402123898fd25900a8940ffe1f491187c0fe615bcd95fb5809813877000c04e90401382f90b3cb0c29b2c263ebf318ef2d9492,0x33781f1c05605eff2,0x318500c42ba5d98231f35a3692302501e3f60078fed01e5b9693394ea5c9912dcafed,0x1811981651804cc1617300692bdcaf95f801e04995e955001853929214540812bd08112d40184a37f111247d800c0594af40182d215d003212a21e935883eb980690f100183be185000549820413e00005fe840fe2a10191cc8309305a000684063831ac3bcc6462fa105aee3cf00e,0x300132540dcc580ac3131880c112ee2e796672be58100795a4aae00c29e149ca3050308112e00184a67f111307de00c17080305aa2bd006089c01822193588480c000003487a03175af00781c8000182,0x72c6fd80f1c0961502d48c4de58242fd89a9c5ae6ba07b9ad42cdfccfe8,0x39650680798ca10247ec078e04b0a8b3b65922834b9,0x1b5e07a7291978899027c08cff10d3c9566ba027813069e01b687,0xe58e0161e37ec5af72da650826e5983c113a8c4e5e012f21d04fcd4dfe21560063fc6172001a8a0776ce204b0f61959fcd375,0x60021ec8d183403d865985ac02c3c6fd8b5ee5b4ca704dcb30783319025025c8ec3bb7ca813809c3b521d04fe44217204b,0xcdea006ffe937c2f808102b0233fb61b3967108bf6025402a],
[0x61bf96f80b414644d94e7f23f9a17c2d47ec49ab2dc1277ec4121fdc046b16197ea4f814,0xc004cc52e8844c02c3defd885a405e39704d073c134325059c32994c0541d7936c160096ff9025c576130224,0x1b5e04f9fcd25cb5f4404165979,0x3005800489806912a82a197e96515b84aed5ea4f814,0x6fef01a8b54f42131059826998a1bb977a9341343af25c0f644e43af349b41425637666b015075e30580400319a00f797a,0x30013374ba211315f0f7d4943df2f18033fae15a665c0342b43af0fd32e01ec3af38888642b444e00c,0x3645b12d89615d8e1837c1c9fb10c9018e5c83c002a,0x6c5c05bc8e816e5c712794fc49a2f41f8,0xc554cee02a33a609f04c0d57f7027dff32e3,0x19b482b1fb190f7ec021c62733f0560c402676bf07a6d6061a265cac3fe4048133,0xc2862ab00218b3f8405467da94021e51009f7f340aa1e72e3,0x601808701506122076c0,0x180f021dfda05512e06120e50f0b6001562f4683,0x36d70151a1b09797b06685e02f1541043ce1dff32e3,0xd3c5fb016f888bf98186078,0x388e0b3059a9cd182],
[0xd02405c01c3479a332f9511,0xc07810efd8122091005424400205bc30907286089122f41fb,0xc1e69c4087966835612468cdacd2e8cfb056c17d39064431fa7187ca1e60b48d345c5fb06959fc401e97410880382b203a1d7,0x34f47ec429a060ff9,0x362e11ac50046b1668131a6c0022359ad51400492e3,0x3361043c21e5f53898c8bf98ce802a992e24a5c6fe4971409a18469e804c5e83c1009,0x3001350ca04d3198da71021e59a0d58491a4b6b20c395ded30d12fd806ac5ea996680a65824e0fc67a83f07d76b34e30f943cc168fde,0x6d861fe9668541fdc265cbe8cac65032599fc399fdb29086140ac009381,0x36f5353bf72a501fe9668542d89290b65422e520024,0x1b22c371fcf16a902d3381d4ffe86d4816d8a0b48fdc098003196000801a030006,0x72fc13e7f3016c0300ea8e25afa44c05b93fc82a53f19a,0x18fd1ac000c6adcc765fc27d1bd89a04f80300ea7ff607a40b60805a3f6016927f,0xe60a02d6cb8ea0ca3303003934cdc8656328192c0922230f0b1884fa1a010f,0x6c8b0dc7fb487e2c7384828db3602d135cc180a83c232e7ec08b5fdb24033a6d4e04c0018cb5b32523009,0xc07a2b4fd8909c0d80b71cccc2484653f5291183fb63a90ac7f699dec5800102dd2922ca0d2,0x315535e00a8d73a5135b65f2d970cd7f76605fdd21109f4304466fed075400ed9467a],
[0x386eb144356c4eff981b4bf840efe68ea08da483003,0x731f52a80b4844479241868591dfdd83b,0x37d37ec08121756cd7f30811fdb0487f308fe70b3df8d63fb61ca6c58be48881a5182,0x60026c893ebf843240f47ee0811fb139f3614390408fe68ed661a601007102400ecb16a50c9015e3492ff05a46d6d3926c,0xd4ac091534198bf6223d0c30b7c0ce32210f0b7ccfe25410f,0x69ad52c19a00a8d9cfdc0244731fdc02480b4646323007801c64600f007,0xc10aa5afee099d0d066e133a8169a25f5987,0x1b7a9b51fb952db62422c4156ce,0x3079a1ccb363a80f483f0a7866e29e86ac82e9fa02a36a405ad946ce93303d1fda210,0x6dea6dacc6d0e659b0cd9c14e0a11620d80180933aa6d780b5b28da2fd8,0xc1e73102237ec54d02676bf07a04cc0081331910c7c15813388ce562182133,0x301ecc40cea70823baa0c4d70d105093e40241aafdc0a446822cc001,0x19c18354dc602a3703f73310ffea9a40d81ab17183f49030bb007,0xcda64cd21ccc5400cdc1534099c46750002a33ec05a2cb987,0x1850dbd4dd2fdc93348733150033734022254072b67884e1822489234262182680,0xdb0ea850f099185e0164fd80f08cf609efedb6845eb320136a93db325233e5],
[0x1b61d50a1a16d08bd09972fa32baae53921cd27f9b6c99a268004,0x36f537900a8ddf528aa15b12da108bb68422c16927f,0x60853937f6e67c68100383989d1fdd2f8,0xdb5c0546f8817e5ec261117006400eaa102b,0xc03208d6d1004c90b0b913bd3f8154054686cc950d40b71a409f469042c055,0x1b6b84f8dfc13e05965ec261046cc99bee3830d87f6c59401324209f01ca40a02a89de9ff0b8689,0x6f8750b7fa815604affe,0xdb5e05f6c100c1c106320130bc04c258608d,0xd9c33290731a188066f9210,0x6ccd9a07fd8d0c4031f10541c28151080,0x1c6082a0e1b40a84544d44031f1,0x352ba0504f02ad63896a632b32a07f1a00012d9f0b213a3f9821d995,0x1ccb3f60e1a1568c4c05827c1e11a4ed2c0543468f8c19c40335d05440eb27152f,0x1a6b4440151b5a389d4d5fb07100ab3fb65a80a80a3c3c2523210383ed2f34380a,0x608413c01508740183409c949544e96d2,0x60038b638e54d5fea183006404018710a],
[0x693504291e04f2c2071c00c47284330e68a900100fe3400024e48438fda92a89d3344004,0xe3160dc00d1a60060e455357ff53bce3f8b810cc26e0219977ef3fa4120fe9,0xe3a406922c00687b68155357fcc4d65fc71088bc750126fed,0xc6125df07a7fa3f9a02f025cab082e3232ab87c54c61e523c,0x6084132b3484f21c90b4391003330c7138aec6440096a31a03f9a1c715d001816842709813a00aa2690b29ea9cae348004,0x1cc7d4aa18234f80b40d82b0ff9af14098680fd8,0x6fa768285d5b361a013e976078469eff992a01fe02d1960adbfb60650e5398d292522001,0x300139a43500b472ea9a84cacd272887242d0e4a00ccc31c662ba02402d016a3499989eac57600e00c86e83fe1e615e8ae81c80c002a,0x182154b5fdc133a1a6a025f5987,0x32ea81786286a54100151cea12152db62422c29b6ce,0x1ccd3fb733f0c2b6c08f9fdb08b8610d006816ce838e62b33394a004c0e9fcd3e5,0x60f30f085a54d333c73accd806e41707ec3d4bc24170079fdcbc2c5805a8d03fa2bbe0f4,0x1b7a9d0c0547407ee43c333e0248ad80933aa73dccd806e02d08b03050cb346192,0x11ac0d6292b50b8adbf82d0115b1aad8b201b537,0x315580f80a8e9200d19a40920576cb7f04343338108,0x6266fdd830bf82c6602a0d880aaa71ab115f843c05435b15fc00c151024],
[0xcbcb328fe07ec41cce1435e11d893a38339f04682a2420207,0xd433340fe0a03c704e1a35e11d89476b739f9be02a0ea403405442981519b2,0x6d240a83aa80a8e9f08a7f03fe5ff67107ec0951fb11359cf8235fda08d,0x670d99d0ab3f99fbc20188b4309fbd1db849484020b1fd001c195fcc00481e02b0055056,0x1902483248d29510580aaaa036401b8d86da8fe6980e6cf2d0361,0x17ecbfbe0ef129921843e487065,0x19023f81ff2244,0x31c892358e2aa0301180891202d1349081d91fb0301,0x6a579a73a7e71a269638831087f3696d98315a4f34b19d34602b21a20a8056423f32476701544d216404b3b080a8ebd9a40121d6f38a10f,0xda1a48d66792048466642c3cd941fa26b85d803c16dfe512e0f0401e0b6003,0x180666742ad6e6849484020b41887980aa03b01d7f685e29741e111de1f20d20c3,0xe65b34e755ce344d231321083100ab327b5a89a078447602a163096805421f981081edab1ac347858652cfe0c9c4a583c14c50008782a5e1e00120780ee0fd8103842336b9b5,0x60021e083744403c07733b69da9fb99a73ac671a52356b83107833696d983102a22f599338c80ab33133216489776b909805445e81a5302103db563586920b26d7005474c054081c0480d2,0xcb6e0c30168ea675a3a91cc8513f9b3518030150daa327111860c2d1fdc10f,0x3828d289de72f8ffb7f747525fc07280b4750444fee1333fb64810a805a46f5fcc167,0x396519a66a6d96fe0878667220602d],
[0x884671606116a0db442202ecd54e2e71711b004851f1151a1015051dfdb129,0x6d879abc00671f33726994bc4461a32f080b40ae43810f,0x69ad0a40151e16a519ab7ec1e0b38f536cd643044d92197f6887218216a7f69dfdfda192,0xc10b35f6db86f66ba2d20241b5454a5310567facdc00373f883280a80379ad,0x1cd81e2dfb99afb6d830e088024da6411a08cfde9b1c44e03b9b6,0x182148e44396dba5d09962a50e683f0cae9c915287c54c62fb9b7,0xe6c0f22fdc91c8872db60c381a54c606119c8223f7b3710588bd5b76db8fde,0xe4a60c30178113ffa2f7381b6fc14e17e21cc0066ec337119088e6e82231fe3c5c09252f6de7fa806e0e520584c3f600377068224fe80379b9,0x39bc86a006cf2efdc80bc089ffd17b9c0db7e0a70bfb6f9e0b37619b82208ae1911fe3ca3f603e57067fa84444e50440888872db81118ff1e3a0b01f282c04fa35941a,0x65b308790341bf16e0187f2009edc19bd839006040f009,0x18009e76bf108f7ee49d6abb863100c20b390fe988ec36e0eb058889c074006fde,0xc0324ea009aaedb8610516488e847a3380b5061c2fb393b5d83ae34e08800a,0x196ccbb5ff79caa4b00c408cffe83b66f5ffd045,0x18009e9a5027a38e749d401355db70c20a0699c9a77e6fe33919ccad42f80060c3,0x6085275100d57443b09910f88b80199c188e83d26bd033061cc0c1879c09c608c606022ec69c05e6fc10f,0x32d90155056d2c2017f4ce244f0373cacbff804f076b7145273af05e],
[0xc004f5f9d83d600046e1275100d57442709910fcc10186fda95d1c7e02f096832c0c04f7075818460dff8009884830c40395a,0x321e821405f3861e0c3ce708f5900893002422491cab70884c1216e7918423e9f930385382401e90a7100801260609005641ca78d9c09c608c601000384b405e03810f,0x725aff5c95df660107afb09ca660410cd7ed1e99fd3389140bffa0e479d91c3f9004e16d83b3ffa0ed9bdcebc81843f076,0x33473dc41b801a34c0049ed5fb9017ce187830f39c23d940224c009080454eadc22130483fd62407a97ed4ae8e4b017ce042585095397fa0090f40fdacf482404090f88ed81ec120170,0xe72e47402a8768739fdd1cc0cfca69ff326994bc09296311189507ca18210f,0x1ca080d1fea0409df43dc21d521828491c0810187ee4112117076,0xe76a59f9d985fbfef308234801d4a45159d986085ce0e3073b4f4994f837b30f93fb41cf182,0x35323e26944f7d5288768739fdd55009f400c4690f0006400c51b9d9860d0f9fda176,0x7304fed866c0da474fd889ace2a3980727f31d3dfcc13381243464ff024a5880a86b7193888e1a605610f,0xd0174a27caa6cc3363a91359c547300e4fe63ac405a26a2227f31ca1fdc2967f6bfee15138a36146f5fcc093,0x3342ce608df382024cd74a622d20241adc54a5310567fae67846f1a19fc58422899ad,0x19db4bb40543797ff4e240490168bebf924c99cece6c0aa843009,0xc314fa72813e85e2339823787441ca09f7067ff471c0136a9879801a03b6dd,0x668413cb7408ea9742651bcc54a1cc340015047aab94e48a93fb46f953183ac05dfb19b7,0x676d2ed80b672a2f437982a3fd65b12d5ce74499fcd3f2,0x618a7dc9409f66f119cc11d58820e553181846720b0fde82246460b117a016bf7adb8fde],
[0xc1e4013952054089648cffe90808960cb1b0ce7bfd205d017061c46c38a10f,0x1a8e612c04903b803c4b838b296,0x30c53f2c1ba1480093f13f70012fda054089648cffe90808960ca0090a3c0b803186a7ef42663060a8016827e321237,0x6084ff51bfc16219b030903084e079022054414c187119b74c0cc66f297812503e71cff5985c6864f202a82ec0f22899b9,0x351e8bb4112a3a1c58c567432dcff57f245dc11b05ba22e73608d3f2,0x63a47eecec1fadfb9676866c0c240c21381e408815105387467a826570697b84ca0b11058594b533b79668db80263d742e,0x19b4dacc6ff0c80f04161ff79d13f5c9180131c18db1f8a71a2130cdc34685f9dc88ce69606730394bdb7af090987facc2e34370682204462899b9,0x72d502f8bb4160fdcff58168060fcb0208341f723159d08bb9f4dfdb07a7facc9411b00dce7673608d3f2,0xdae8fef0d40049fd225cffb00c07820b0ffbce89fc648c0098e0c6d8fd138d109c4f22407df7ec67a82657067fa84442656dca178090fad058004c073560fffced82a23d741a,0x1b75e774ebc02a10584236bd07301bbfb46c2108cc949522690280393f603ae361,0x304284941ce6d0201088c0f2493092a87d06202d033061c090644ffc01508baa7707e7ef5752dd810f,0xc6af33b0b480e8805fbd0f30f040f33d68009d74248ec3642ce9ce3a11f0d1b4a4262d053f88f40e0a00e10f,0x300ccee9d9ebc221092368e5fcc695122433616599884c51a8420301,0x3369803c45c0190160c93f9a01100786804ce0490d1a58c09252f11180b09d225410f,0xc108fe92ee3e51efb3bd4b53da8030f2e7853bc9daacf605137484ce1120ff0879b681e86b60879a9c0081020879a60158fe2109a024018806cea4189fc48030061ff60c410f,0x61fd9dd3b680aa46909885551a8e8746a379426200d4a1167c5121553eb93667800552340bcd0fe2f125411141c40e59dfa1fc952688072],
[0x603c0349c7bf620e70f7cab44d7125050100c024081018897043a1171e2,0x398f7f04755ff3036a948ac5fda034860c900d36fe6,0x603d15a7ec484e06c2357f05a01ff321111a80aaa522b4838c33603081581d08d64ca812bd981c9fdb1d411a88d5fda69e,0xc0334ff26f1a04321ff60408780d01fdcfe8866c0601cf5ff7f90422f66003,0x603da7f01a3f9a26b1cccc240d8e62fe6a948addfdb135362c00c2f9b57a524a45037182,0xc08cfeefd80260806c0db5f85d1ee04031340200782272102028c918426fd839a481730602a87b80a85a42bac89c36209a6c886e9ae4d5a02a0694c942046a10bfd4f22f081e9d6c0e83c0fe8b76888827c222015206226f9ec,0x1800a0861a880f4063f70ff52ee3e69f1f3bd4b53dd8030f347883be1ddacf60517f14c10e8c7370061c04dea00ccef0b5457a6ec93583fc0c06dd3659afcd666aa022d9ecd48182,0x3155974409233cffe7f74bae2e702b,0xe78a5d003f087c1ea26a009cb6a09f3c302203d834a359132025c7823c003f,0x30798adc65dfea29e093c354164ff90124e140c16ee872816ac9afed804bf9b53334c,0x1ccd400e32f4410953f60656385ccad2673c96cea9ec87027317c7f9678e37b009,0xc1e62b72c313280a84cb0e6aae55732fa16f87343560b187a978482e00f3fb86a80101e92187f754bc0098f2,0x315581b80a906602a41800a905b15b8cbdf54049385030400e0a902503050cb3460e7,0x73cbb60822027e006ff293e54fa39721a,0x180f41cea1129090d65c815121a,0x60f313ccf385b840313c9be0af04459e696282c9fcd0e87ef459ea8883cb26c01e07516741ce26302b298],
[0x39ed88c533d07f13ccf385b840313c8f8888b3cd381845c3a2996198a65824e0fc00383f5b76c81898,0x62ab2e8cd4cb12fbd99c,0x60f312a8d2e002be311708782ca1a199009b45f33dd7f4,0x1c61e71109112a8d2bf62c032c481588721821bc7f6a115fda0e7,0xcde9fccffb83340224cd93c0620b5dfcd631,0xc6ae873a1296ac5ce48013e801843c1650d0872a13ac9b1a00695c61fcc10f,0x18aad46b388851a1cc5ce2e724009f499a2ca06087850f9fda0cc,0x1b75ce420f802a41cc4ca0f983cc0ac2c9fe4006,0x1806465277c0e7a6ea139fb138d41e46280b501616dc2ce164ff283c02a20db123,0xc10adec0d211141c10a2222aa8c1c109130708120fe5ac82d84482c81a400c37780305bd6bbaeec9890b50ef09b5514168001aa0215e3d410f,0x30fe9c8034a0fc265c0280a906755c0258caf3886f299fc38e9079efcf04782a411bb92a684f24a222cffc9500c1070,0xe78a06e86000201150bb6f6069088a0e085411155460e084b98384090852d641b4b29fc46f50060b8425f26b8f544dc44407206943d1055137,0x307909e46c6060fedb2204aafb70cd09ced066a54fe,0x315543300ab3e36f097c40c235d9f0,0x180f4119ff79f682367d6a8d9f4cf9bf9af0b889894c2df3e56ec02dc6920631d985be802e30055,0x600222e43604f8165447117511845d01c01553c10d31c17fdc2ca26924982308ba32a02a89484faa8d256117001a16f41da9d801b3e738186161722530b7],
[0x6de5308b78c3c802000692f001835007200187daaa4003a24554812e00c898bf960cf1577f1d081fca102000bf8c0215dc,0xd4c23b916e7f2dbc40130648b7010800c1a804fbf973f1064b798109fc71957f2c6560c9422a11508b266097a87d08a0a19f7c7bc7342e390c818801ade71e2,0x345184a4136272ffb828c4920cc04086d4a6a494fe3b7c44ee69388904bc871fc5a01,0x60028788d421d50e50899845bc401354792f451a8a5a0392f6850007448aa9401a0f8fe2,0xc9124130898193fee1b0fd80c962773f904d09f4eba06585c89d80aa27756b89ac0c9fff64b,0x668544b85a4295ffe86682c04aa02c6f884c40ea69a006bfc4f9669b009,0x31fa440801a89910aaa9e81268600c8dee3e2214fff02141350d3a047ffe7f4df7098,0x61bf1f082cc43c5fc01805941341651c1b5f41341650227f1a1e244a0b2902c40400d1e994d426225f225030481744fa27,0xc0321f3707b78bfaf40b0e909f21b27110f9bc2c06cdfd006898cfb603700e02d84f80e5067877c06e140055,0xc00401888a44382caa930f97f5cd6d10901bb83cbfe03613e43f4e45fd7a05aaa21ee1d213e437ce22aa8045006406ce03006,0x186fc2bac27043b2bc081fdb06f7ec011a0b60018bd081e071071,0x3001448649e5319af7f34d8dfbd0e77ff01ee2bafdecdb4111fdda06,0xc60331b52c009c0929338e883942e62ef7cf,0xdfde03516ad05cc36239a0a4484b1c0e1a098d64d25fcda0800c46e289aff502d5b8342ba07,0xc0051332e800d843edf40180f7806112d54a8274fb81a504e00da24e34b0e70f7c39c0b407b820006e6ff3fe03042340f601b,0x3200941c4129d2013a7e5beea96ff38bbc5ea32efe90a6c1105ce018],
[0x6bc10007fcc09e89cff503866e1ff205a87e05ea0880b5038402e471044,0xd4ae01628c7ec419aa976fe01241102df30a90cc3f00c10440b7c7e34748a2822042742d03a870460adf816f,0x63c32e896422969cf54bb7f45eb2c805a87e01820882ed00c0b91fd289fa27c1267ab15d,0x1b7fed0071c02ad0666e854210f1c580a8716ff289744ba600001,0x1d0bce5a6133958a684fa43a13e9c3c08b45020794d3f9840e024,0x63f57ec888081d15c8ab087e83af9e13e8af419804f21d09f4e1c055264,0x741f5f17f70e3a18317d025bf61156fedcd440927f7024aae55720494b0b163fca97105b,0xe27249b24c902cd271123f5812d31240b611,0x6452ffe02dc704219b61003016e40b22602de2247f112f86eca7e1ff182,0xc7e917400645bc2151694c6d085afa09b700458c816c100607ec01831123fb,0x18094a129534aa1783fb4068fee,0xe271fda18d97649a261d5da093bf624ce2f3801a302b310f0,0x18063f9ad8005b98704336c405bad0d26c5ed70180b016e41b20d,0x65d402a46300a91871f588cccf41a50bf7fce8462fb11b103c2fe22e2f9,0x1cc146e73c93938adc5f7432fe6195cc2a2b6253a9ee86027802aa5c3fca9ee32b,0x3012a745f405ff05846043c00690c1],
[0x38a3cb7c05afb830282c230f434fee467d66233c006,0xc07a00749b0866d880b710803fbfb693630582c2319ff30ac99ec394096fd802dc5f1fd1127,0xc5551aa02a46942166e48cc99ee68e05717dd0cc2fe22e30882c23264331b9,0x1c6d59783141630c387b6121b4d124bf6048d0c80cdbf9833713c,0xe19c081b63b223ff1fb18af,0x3023b2d066210f508845d95c04906f86162b11bd54f83f081f1c402a,0x1975238406218a0b1d042120024099c4f030602a46dc0f03312cd0c1c4f048d0e4a9fe81a007362,0x32ea817c41030f4e988cd4b70e72c4004bfb8616fe6,0x30217eee87204f6b214c4160530fed14c00a84e3b4d7f68a60054401b80c058315a29,0xe36a1200d201a53a91d4298a27893c49f0bf12780a829a02a92700a91b7044069400c808311,0xc0160168ea7ec3fd1fcd0177ff034a869017d4000a8e75119012102a2ad14487d675429b0fad0e8090315144,0x1806405a14d21383344a3086317b80c32c081a29,0x31619ec018e1900638eace7d1bd044069405881a31d7ff62bc4a4fed,0x180654865d30bf7fcc2fa04a0408dcbfb864170101a4836196fd8,0x18f73ff831b03b8fb834a07b91302bc2ea3ad1c4103c4e51c3044b5943488203238ab644ef8e8f906923db43a207da4a3cef8e14d,0x65d48fca7623c026770206905351da0d28b0015c0b420402d034a2c014d47389301a405a4723fd00ae00902d00241a400939e8024826326],
[0xc10adf714f86f01fc72f068aaabfa4487a1fb81c1fa3ffa1e,0x1d15e8a92056fb8a7ca160b155582c4124049470,0x60253247f9860e04b0bcb3680602731560a84242a9da1e,0x60c0ff30fb0063445556d1d8026cacfed1cd00420b1556,0x1b2e85412172c84843fcc3074f5b36d55a1c10e0,0x3079d1224223952e686f42f344786100c0e522ac1508483fa63ffa1e,0x180f689121603d10ebfa7445556d1d80243158beb2b3f631c4010b81d5382a018a,0xe8ac2a0914964244744890e8a541a250ba23aab43821c0fd8,0x3719b8280a84aa018,0x371a0c38cd1235b49,0x3042b29a4680ff075b2e09a2da4265,0x38b100c248212165348ebfa650b285,0x6e32043b82e7a018691a0618954314018,0xdc6830e18a19a03d124d9e8061a474186ff5,0xc10a9ed09b7f9a422478926d12c2f217e9208220cb1fd20f3d0fdc0e2bb15687d42f8314265,0x71632c849653da136ff348748f1253a25d29248e08832f82c3fa62bb539],
[0x1c54e872e15108b6c0cd608944b1ca68f2e06271,0xc8031553724996872e154a97f70ce21e0ffe,0x668493287224b217e9117ff5c2d20530aae68cfa0b32c08a20e5343b15d9a7405e1f4265,0x30fe878419a5860f482c61ea1aba2c83f3fba04a18a865d2ff47920d,0x183052a69543417f6a3020070540c549bc255a29,0x30237f686365d92689875f70688fed461bf61fc933d0c5432dfda93e906e8f1fda05a,0x197525069d893b07a016927100b49ac39125f0bf48bbffae1690501505361db3e11a380a919315db86006113f15d,0xe8ae121412b7dd40229f55588400921c002a,0x307909e0542395049973454a178150a20c33ac360d500c04e5fe20d5c5a402619e004,0x301e95e0ce843afe9d1159802a1a3bc43009dfd01507ec40e0021058000c33c2a0001,0x618b6620a8253659094a95e3fa60b12e6942e88ecc01507f4827dfd3129,0x3719b8280a84aa018,0x371a0068cd12a6fe8,0x18213f620201504a9d0480ff075b2e09d2da4265,0xc6bf16c95993e40402a0956808030e021285,0x1b8c810ee0b0654a9830c4ab16b],
[0x6e3532919a03d12bf0654ab030c4b0ff5,0xc10a9ed010a0c83ce47895f061c3204cb30a85fa56608834dd1d03ce088139d0b491edf8265,0x18d7d986590965a7b40428320f391e258b44ba524ae41106a10e0a27bfa62bb539,0xcda613702784dc2fa9ea05a4b2c3233fafe94a54e5e0170c2aaf43204cb41298548660883567f4cf9672fa1fd0b460adf8265,0x41470a112b3fe2cc52c84b5c26e04f09b85f53d40b496886467f5fd29509cbc02e18555e87e251f6c405a8220d660b005a82c41240b5539,0x30fea73c53e1bc07f1cbc1a2aab412a09439aab936dc6b439aabd0e6d1d090f687058c424026df903f,0x3a2d81b890c23c9710025c371700189cc090e65d398121c8d209c009ce4090e0e424380ba51f390204839405e3d4018,0x608570fa8048740497c1d1ecbd40aaff1,0x1c6a25ddfc30a7b87d52ea0114890ec30b411072,0x108180966711bc0218a9c0ab03a,0x1a04858d2fa013000843dfda08d,0x38de841810ee2025b,0xca284f498310103d0279710,0x1a7884f051802ad1f0012a7d182,0x6793029021a60c54f71009f025dffd21a,0xd0242c601c4c600041e89894c3066dfcd71009f01ed301058],
[0x71d20348e280343dafdc9b9512d30cfd897f41cec3f61f049c3351b6fe6,0xe3400550c71d1c4ea4c80c391dcfc1fd0027a9f009c007a2f,0xc1e627822ea0558d2aaf13c4c480aa3639e698d4aae0ca00481e00121c703ab1eed9045c139c6a809132b07e02d406648e004,0xc585fce040db1c2be0cb2f7015056219a8deaec4200255182,0xc6162ed087a84422ecae0249ed41bef4e15b0cc00a91c338101544340f77e982da66e6b507e103c0e230504f,0xc00533d11801203d004899889e53c1325634aabc4f131f0e4a9fe81805583e87980aa39f01d0af009033002447241f827d07e001c01c04807b803cbf52f593e,0xdf0ea1770f8a7a5f643a704be0e8f601b076,0xe35134961e853dc3ea9714f4c06820030ff9383bf625d635f,0xd7820ee0f48a2cbc08320f4907834ae22fd88455086115286,0xe3931ba02b10282a04ce02a,0x3670cca491a5a825b927bf60e1402a20e0da3463a3096a26b736520f,0xd99b34171396a0990054983d191c3405441f1b5e8c7461008103899040e9b00154e7e101a30,0x1c60881d3669aa07a081c27971396a099005498600c453404fa3238800a884436ea21e8c440f049,0x64092ef7faca5413efe91d30e9a17210e7fac0fdfb1301804809e09da2f,0x6024fdb8004b7e3732958e5c09e4c8ff98590362172024805d80dfcb2eb,0xd4aee2813ca25e8fdffd6384c4ccdae378ca7f34992ff301638980a885000485c809207507f103a6f2212139826800440efe89f280613734218aec4c2012004],
[0x1b433f613550a285f410c1e8018c3d498e1aa42b931c851feb6b2455e90204b05b999486a60192e,0x183045cc4d51d580b090e0063770155ca41a519e86cbfe4255265,0x1ccb5c5040e9b37ec68fdffd1898a6a63249f0dd090bf9b6b442e1bd5c4a9682074575086dab0e7a10bfc440e00c8fd881d38b220d0cd4bc40f485103c09840e05a,0x1800881e3502074e427081e82074dfdc5040e9b67ec68fe04a261015263e66d71b1038181fcd264927c37633071901510c46fb0b9881087e49d4b4103a2c68436d5873d08403020700c269e8431b5,0x1830400e1951178158361feb43c,0x399a801c6970010169624c69fdc004b51da8ea4e21c015273b332ff2d1a57fc0975de,0x71873724e8c56e34afd8b00cb104870d01c1d0c297e02a473c3040f602a0f7e8d5fda042,0xc78606e01808f433a080ff391c009c1870407f9d1ca1c1010012452800c018,0x31ab09e0ea617d23c10e85c804f0e685e4378e390e68670012c3725509cd8560fe00187445ae292004,0x18f0e4d25909da7f9c62adc5121a4b4378e3f065839030ecc10de1023fa61d1030,0x349a8215c5a02013c975a76a0811ca7f9809c4bcff594e3f6800801885e4040e44fda002491dfd221c7f8ce5dfb4139867dc5619e004,0x38c594ecb213c171691c41113bb2380063fcc04e25e7fabfa53af14a7f99c95fb438987042f80b50e08083fcc4090e0,0x31ab9c9bfe47582837f6d53427944b80443c218531a89500120e30cd109d0e9fdb0e5b8bbfca620004,0x71913724f300aa0562079fdbf620110f0861090e33c38f0155ca41a515ba1f00a912cfd8,0x1a8ccbbe08941f833009e02d0767ec3fca09d4fe,0xc6ae873a1296ac5cc3070031383f9a63500303fda8dfcc004838cc2f33300daa23fc93d95de],
[0x3155a8d4dc93df4398b9c5cc3070031383f984870c18d5033005573710243c25ed0a80c900a83defd8,0x739723a82244aa08619f8643fe6634fe603fda8e006004a9e890e87517c7ffc035fe59e3,0x39da01a52ca37212a8018e5670ba417f44094161425932bfd6031a36,0x1a9927e210b3724fabfba58914100c610c00d0031cc4e1746f1b9,0x18c2bfbae556d81d53f602d912a7ed41a0315156,0x33e48685c2a2116d81d6c161265a42d213fb451940aa9ea7f9fda1748d03fc9feb009,0x19f2434204e9aa905c1624c720bd1600a886f0584753fb4278ff9872812e341a43,0x1811c05a4de2928fbc10e14c207884049dfcd26f1d84e168a6ff991102c294905b,0x6cd6a07c66a8101e8a0109e513e06d2d4030508536c02a4c9493e21301639400a88743b300c093d26a8ed9fdbf60d84ff5,0xc6125df42a4f65566132ff400c26e44da9958200024e571b6aafe9121e5558,0xc109fbb00ba25c19adfc024bfcc8660899b70153fcc43904409cd13c4db0589eac11000930d84dc26dfb53b9,0x17fb4c9005416c860dcaa0570270b643c23d8018,0x1810cc927270f0b853f9a6350f000254f542743a7f6816a4cb9e3a4ce7921e1066,0xc586745a46121a7384869bc84d090c0b4243d22884dfc4243001890e73371c,0x6025324a0546e440f07e85e573400909809ccb7c054a138d24f5634b2df0025f59feb0ce,0xc10adec13c4facb000b49ef02d27993c10704e8819937e05a4cc3f8800800c85e4b0106005a3a01cb80184400025281fc4a1c50cbf8827205a030285800205a0395282940a105068180002004],
[0x71a14e7b7f45ea17d0bc7f3016a0883d100c0f3a1c144f824816aa73144d1ec02607f03f,0x73629fe8dc881e0fd0bc7f34f847a92df8aec6900b40184514576fad10a121c55801818a,0x71aea01a4fdc2d2e330a7f34f847ae0184b5816927115d01523322bb70c00c22962bb03a82c816944b098960457748f18200c288a0754a0,0x1c6ba811fb10b4852a70a0fc0f482ce1ac09629e9b920ce6e474386ae3b202e93b47851a91691b59d6c9b24db1bb006401a7d7a47cff80320750ef,0x603d016974c00e250ff97fac2f20063da82c23ce02da41cc8450201b34c,0x183045000e00181d7bf621b3071,0x60c17d0518c56ebc4fe8,0xc1823ca252990c366013592,0x6024fdb80542fa238fe688e564146f20f12940587650d916a00a80f9182,0x18305c4ea5539f4cde8c8e6202a2230f834d293e47b3f6119f1b57ec1b15feb28b84028e9fb012a51a3f624c4fe8,0xbf9e01402a02640be1750be93544224ce3e69c2bf922e7003103c3c01a4ff9d24049e02d254,0x180f548614d0807f742fa04b3d97fa81fdfdc3e982c23e602da419bdc5f201b34c,0xe36540f03da40081e27299e92780aaf455b039a00a88923ec8eb25051f92df86ea34916e02aa934134d9001844cc232376a4352028f62bb03a103bfa145d071d09834adfb00e,0x6002a4681ba8ac1e8a2850fdbd94149fb96001693e405a4f4a78e0e09d4033272c0b49a17f125d20e0fe241b0168e8c73700611307de96e02ba5111ff2c046c22f40b404502d01c80b46cb45422700b4069,0x1d24c3ec4294079f646b2495453b7c01ec42118a03fecf81d121c7f157102119ec0033fa1fc76f7,0x6002a4c8b642261f370797f8018168feb7f1810a4422738358026b72fe302109b67d00d2d2508427114c087ce01e0f8fe2],
[0x6d7971d8c5049f097979,0x186fc3760b3094c25801a09105c8b1c91a09a21085d692d498ffe86d00a8421058bd14a7abdc0067f43f8d4a512301508420752cc,0xc450254a55a26406dfd7448874dc1eaa821097f8018168febaaa293f40a00613981ec42004b7f5c5fe1f3006,0x39651a640922b6ffe7f74bae2e702b,0xd1468ab010024c0ee08105888e3f69fc910a109bf686ed72081de952e3f2c77f98b82536fe9001d5634a6fda,0x1800a97a34634ca55e954427a4d52dc4481a507f004e932133a4aa15012e132ff4,0x6408fdb7ed0eef27e3b81dc447c13e2b01da800dfd305b980d0e209da2f,0xc7234d539894ae7a46f837c7f03f6a7451748814e6dfd211ed2b69401b11020258df349f09780e5c84030a6480e41a6ab011e,0x33fcd354e6231356000c08203f2fda121e95a4f5722b9141fe0390e780e3fc64a5a5a9d100041a5a597f980041a5485103c634048fe5,0x1d16c6a01a4a6a929800d4cfa6a121bf6aac0fda06966d1fb53a28ba00920fe04b7ed090f4ada5006c0092e4572283fc0721cf01cab0c05e039069,0xc07a0f50ed84cc32a5bf66cb95890e48d07e9cdbff823d9ac8a2416218437c97247ee8ad1b6903c09b4d611e,0x3a2d8b652ac012a7083d4a3612d2dfb365cac487246a7ebfb44879ac8a266e209d0bf121c6844871b6121d97e09e003,0x6308fdbd2ae932132a6484d0060560fe91dac3804271b6a2a4e71fcb558,0x18063fd4007058d0c42ca2cb5fa121d5d63150ed109c5128636af004bfa0013182,0x6019a5c9d1696e1e4243538090d4cf09a004ce6c006feb08f53044274c11be42a4012a7981444c6051723004a9da26211e,0x1d2f43ee73172587d890e35a243aad49ba736fda9cc47be0102139f7090e09da5d00c090dfc9559100ce614bc201121d57f49f01cd2d00060ffa4fd2d00060ff01b],
[0x1862a9fe89800c53e6972745a5b879090d4e6243536c26ab52feb4ba530442732f0304fa425f1c00394fa54c3028,0x603c0d5d2f8af251c09f057ed524f94387ee0041fdb127,0xcde00632ec153c65a25d55b,0x300154457e013ea85ab104ce0270c78ec5c9a18f064ca6652e07923b,0x32d9817c0803090447fdd95dfcc2b0837913dfb1a6c,0x6002a8e8010dc2147738d32e9b40f7312d31dc9e62553b025cc4a0ca003801830c8a5a62,0x758b11888cdbb200f003a5cc73045d0541173fb4306fd8,0x312c7f6db5a0df02f8573fb551c02a81680a951102015e4aac4ed1ccb2bce6e0de4557ec416c4dba6c,0x1a012a5e23173801553c152822e0cc42af6cb1c185908b8426a9192308ba02d249545e9b442753b025c2deac7546b93c2de0d329004f9161fb10b7,0x30297eecfaa2a23be159bfd6e555640034422312208090bf608b783a8b5cd76e53668,0xeb1635021f54ec46609372aab246aa04b8428bec0948bcfd8,0x60193a198750ee5f744482207e6007106ab680626ba21f813087e01b687,0x190f5bca09aa9d9d0c9c840f05813fc9c80979a49235af610d56589d462618f0d610407e698446181d012e6ea21f551dca2ab621f7ec556dfcd375,0x680421f8d4087d54d5e4826aa82743272103c1604ff272025e69248d6bd843559731902599944a60f9086927699a0fe04ba611191fb1086,0x300cd33e3d322800919d035403604214155941aaa859c4401a21804b0578356263236898c55c09600613e4598007236850004300e001,0x18c2699e4078f9004e97e8362829cf03573f1681a0dc04c505106809c41aa0c15004f85431fc0afa87c41a0a18ff8b3012210d8ff809c788097a6e],
[0x6903b5fa67088c4031c41410a0a64aa889250a0b4de20788683544ed6c50744a232d764e14158fc50400114141b4504001103c1b6284282,0x300155940dd55eaaca2be99f1e99147fa035618d56506aaa2dfe92da00de9bc4da03fd37834a5b40d513b4e2200d10c83e03560f996b,0xcb6605f0200c200aaaa0fe415841be511a6c,0x1800aae2004370851dce34cba6d0fa83574c7727117012e62506506ac00ec91a62,0x1a028006cf31198bbbffa05772d13fd685fdc46a,0x300cc0140585610f02386d5e2f9026,0xc7ba3bc0b4817dcb843f13955c4110560fed94f11ce376ac1dae40e843f97a,0x6002ac480159e68af15f55f54941ff6b10f0040957604b7f5c432218476,0x7190fdc88cd48f0f95118183fe622d0e8,0x186fc87e2c6fed908d9f1fb136f9204f7ed9afed5473fb44ecfd81583fb60910d023c80aa68c213aff834a0e3537,0x3001566c8268af11bd384362aeb26ccf04512a91440b750782bc2213548c6b15942760154072a67098884c26213047c,0x6cd60a309e47de9f1119884034a05714113fbf9a588482,0xea07685119d203fba057043025bfbb3e0485,0x1850d01610b1197f6c2a15ad96e569c16029b11755f445c50572d13fcb5633c48b,0x300c920c45e25101615843c09236b3cb3d78825402a,0xc37c055371834034b2df1bd018c0be1a1051821c0964d4fe615800a824eff98243f9892962c56e57fe151537],
[0x32a256fc0de8af01702bed400af2c282c2b4e4e583b7f146f71f0ff5846dd1554002a54a4856212fd8025c57746a497,0xc56602cadc9ec3fb8069003560c3045051287f34e6e1e04a00154b2dfd02b97f6c3662f9026,0x3433812c495fcd0228b84404165979,0x61bf04d56fc759fb00b200341201a5139b3f466559aac4dafc2e8054fe25595cb843f13954b8062736fed94f128e0758040032ba2376ae5abac0e843f97a,0x3402575c0de8af0ad57145800198067f5ab641cf0067f12b4158f5a9109cbc615aab587eaaa4204a9aad4c4322184a6,0x686783181b00c604505c89e82cac99a82,0x63f4af10030a9f31da108b842aee00072ab302d21bb64c,0x6ace0011e20e800630af1e08f0614756793cc05a0610f0,0x183c85b36c63c71e3d76219a3c78973f726a521a,0x62aaafa01567c6de1352818419630fa11,0x60823caafac70747c3a0ab43f9a0634387f9027c7401728135105fb13a3,0x18208f29fb30778e0e8f874123b1d046c60e4fedab3e83206744108780a86d4004ab4c034048ff27f965c9601009,0xc07a08c04c839c4e606c031b9809b6273a83ba308064ada7396c3fb41650f382789db3e531089cc1e04db1d913689dae5f15c,0xcac160c26d153d11d607446136c072e8aafd84641cd5ef1c1ab742aee6101403942300e50abba351166c826da0ec01e8b107e136c3ce09e276,0x3244d3b4e927481c5b995cc445d13eab56a15fbda84,0x8f36e6604f1e98f4238b9aa7ee0f3421e1c5807c8ee3110de9aa4aec12723b],
[0xc10602307708888042232f71e680044871f9088c2ddfd10b78c1544c79a172952c01e03b3a3,0xc2120ee19b100866e5ee3cdb520f363630720155cce00f538b1b843e26c10f01269e211f759d43066f140fdc11740a9625009,0x1cde446162a10f82988baaec22e9d207144db1df81708ba62956a817555eade07289f2c3ead5746c1f024eac61c583904fa3661c58d9c7f961923fb9a08ba8e8093,0xc0121a71471eb0a9dfd1a79,0x1896560854e02aa0a88b80637d91170f5a05a07b136da58579a7a1eb0f5803121285788ba5b106f00c4c6e3af0b2b91ac6ee6b76b10f887e2d7893,0x340258f4462aee22e09f5164007571a2c800c1262857f2c41dfca22eb9cdce74f7459bb5824c1b025e06c3f9442763d109dd1a20f072a2cc0aaae022eb1e88ba8e822e,0x34d7a858e8218610f15feb78510202,0xcbc9fd924b04689b619a3d9136ca984b6277015023411afed,0xd431fd9396046c05271faf71ec89b65a90af136bfd530627701502344da08d59380d011b213,0xda4811ab2a8452c9021e08d80a08060290ab846402211909e7fac27930d9a1,0x631f0771444fc2bf36380b9000601e003c26424813e1d77fe476310c0780563fa0159065,0x73cbb600150c28740fed1b200deda8fed85169f013f007863800c12e361,0x1b432c9218f6380b96132279195ca6559e35204b91bce980e509dd43c58a5e93a5b9ac31d667237804c03d661009,0x6c0b213020542011b016857bf9a01203490d07164f321a,0x1abc02368bb45d59541928a545d06c5ce813f0140b481020c816603de9fae7516eb9b42bf511a7d4c6609632a09f04bd43f05d050cfb82356731d703dc19021c00111ec0c5fcb064cfb801a5e8024,0x39ed83ec44047ab3c7ee2cd821e08da2ed17565b064a2951741b173a04f89b602807b9a2836033106489d827c4dafe583147634fd73a8b75cda0c5a888cac18b51141dd3ea63f04b19504f877601e22e8ec421813e164],
[0xc10441d5f5a6ee75a31b94a85bc60a1441728135106223258,0x32db83bd3773ad0a28d8cbfb419033a20843c0095697f454569e121a12f00a9685009,0x63e626d020511d68b446136c072e8a28ea6e8a3a38356ea69d11685607b855897a24925680a47044db00780b5450516167,0xc6ae7e1a8901505c9fd00a27f305c82e50657ee3f9a746fd8,0xc10a19402a8d88289fcc1720b9411218f7337f3480f51909dd45ca8f51505b136c31d697009,0x65616027ee2d3821e093855d16351a09304981ee477a9a80a066239708cb9dca9e00e0d88a80870126006587818299a26d04fca9c0c104f136d9b20070c71174be813e16a,0x192269da27d1dfb99030e0d713eab56a15fbda84,0xc9fa267077088c33618f019121c7e42230b78136a242e52a5015502c2233a3,0x72530770cdc33651f0cad470060336ffe0cdd4e03379ad89b043c337a78b6f00044f3a86a2d4a95fb807b0cd84456af009,0x73791185ad043eadf5768ef89b63bf2a498a414ee7906b049824c0f756a049806351fa8f0cd84f84f219b9d2066e3fcb540e2d16a8b419b03d866ed732a8,0x1da960a5fb902406c09b752316593d59b3521a11,0xc87a70d09214880ab19c00383246360c975981fc72ae7a0018595a141213a3,0x643d0fe89e08f60cb1cab9ec3ee42422e982ce98121243087c29c15822e05647e69e131b85488b82dc001b9ad1656c7076,0x404512b8a38a9dfd1a79,0x725a1c58ea80aa04008d018df6445d92cb4b059804f0fb8c1c2bc04f2d883780602da0018ebc2cae46b69b9a800c4bc02710fc5adfb816e,0xcd1d6d98297ee2d9821e07b09f03616c009092809b41b023d048000c5102857f2c41e732090b9cbf960d60d803d836268b2127f2897adc420412f5b8843f10706c009045d76baab85bae7222e06c484845c170],
[0x5fef5f591d0289fdb3f07f4437a24e19fa618005fcd3a3,0xce1a4740a27f6867f3eb0307f6d59e0790258d86a2ead305b8130091fe4fdc83280a96e5009,0xe50728009f1ef809e2750afcbc40c60120407f4009ea7c0278548061fb80c3,0xc1e608c08d8fb85b2c68285b93010218e2bcd4940c039d9f4061881e0cb003061c0f02e703a98a4232d3d1a4a1c2de36cb1b580c8061fe4024,0x39ed01888f56f74475bad11a6f809313687143311cba91c2cb525726147403c27d08c7ec6a4a0601ce92b2bde36e20786f04faf760e7a91dbb310a176,0xcac22301daa23679c121242d5950b8187445812830e1571b7832c00e830093,0x2fe79f25d62474fed0ed40e8402ff285bc09a0b794514405ca4453a3,0x30ea83bdd62474fed0ed3fb632ab248d8cbf9fbcfe6a9c413efc002a89b55a6a2a22ed45587d709009,0xca004da034a23ae1c21f08c80e44fad9e093136ea4e028b81855bf605111e380a418a08c26d596c2ac127124855d16e83b25680a00aa3c72fa4c9405a2792a8,0x1d62e7c605d00397c473038b7d5,0xc28656004ca23829421f7455c6d60a03826d7f6d5bb15b9c5855c0520c40909216aca15745ba0e88ba249256136d16e11907e9200296a760a5,0x1a7a0af0403b5d857ea522df0cd,0xc08f56708715e07160e56830123f9004942800c411438ba965c9dd1e47fa95,0xc31572da769d24e9227d732b9888ba27da9711bea16c6fa84,0xd4700543e2a0ac01e25d296,0x618ab9cb01558821e0d8d4c09b6e4d0c7832437a1ad1cd86b5a829f398c],
[0xc3f86fe201061ea3b2aa3cd81e42476b13a6061e73c00330b000866e0320c37ee028ad71009,0xe5500803e5daec2be23b03c8b7830c79b0cd,0x1a8f6acc38b51d1f2809e1f63e27ec42bc38afe400c4a1eb05ab4d4b2e97539a95,0x63a4ba896ebf7174410f98a024e62913e8c7024e0bb731abb4a5254942eb4dea7a85d574049830e7231b7049824033118e96e028b528093,0x610907705c0dff6cb0cda11ae884036a48d88062d7219b7ef43ec336ffe0cdc0cc336fdedac4e98337a78b6f6a1a616001a2d4a95fb822e0cd8444265009,0x301ea22830d74a04015e481838b2d4857d114186b937ec080417116f1008234403210,0x396a0e280c7567b665d4080605a1c55ce4080579287943c8fc4ed0fb0e2da0c38b32591fae58055ab4952c23254ba965d8ea72e7c1c5,0x1b5d2ed2230bae087bf941261c5136871447b31489f40baaec2135d5cc5262902e952024d73e090abb6a5c4261c58bd801a5515639093f9753c006d47caa27492a80122e6445c198bad516a8b419b117066ed732a8,0x338609908b814a22e5c22dc83afa00066075c3af583001d60c32511398dc1a6636b631172d5d696b42598075c2e502abac81caae15700ebc23eeb308f,0x318fb69c45a1bd06c061c19a16f03c883827e1254c38fec2df3a7007d50532c45da9fd4fea7e99622e,0xc6ac3374590cdcc4818742312f3ff206336085bbf7a0a112d924da904bc09f12f46c60330b701208ba03ab1280eac01fbd3749ba5a45fbd056818c159fbd579,0x1cf2dcb33ed51404faccf6c03a3aa35c9e16fb5e86100ddfcc108a0b827e2f4361a0bc2df3e53b0838ddaead7031883d5ae24e361,0x603d13c7fde7da2799f5aa3066e0cd9f3d1cc01dfcc21091d8912d6824411709104031d9d50c2ca7fa26d85be802e30301,0xc3f975c22e05288b970eb7503908ba96ab661172d6969cb4559b01ca36222e004c2a962a06001206496060b4a905ce253157701203d2aef0e3abb80900a3577847ca6216b08f0bc82b2b06213ac1af18048222117481c0e531bac1af0c048bc05deaeea08b0a0,0x1b02d5c4099571046cf02ae229780a00c6aafaa3046cf005782978eb88b800613e000c05208b3c0001e9e63ae25e03908b843f56389de9ce028024d5155c04da0b2d39809236622e903c0a83c1563,0xc03038b2087fdc1cc79afd8b986b1a3aefe00e2cd744db0269d2ce944db0b292012be075693],
[0x6c0a3cdd41c636435562b984e9697408d,0x180f07157636cf01a42329bba9a5b4c908081af7d41ac6e2499f480a537533701625966842f953c83c429a0f026d8ec89b57a426d5e7c1c5fe4024,0xc08d768213d86884e780034d52084eaf426d02489b4062b6c109ea8c081aa415e014563c05798204fa13d73685789daa4ca97109884133c26d0596a900a21d725a875c0182760bfeb7c427adf5eaca9e74b73f95388f57991379d2c19f5be222,0x6002bd888c2f2421ebb7109ae40426b8a5bf01c84274b55b7884d6bab515a42cfe0c4051590815e608b1803009d80d2b0957a09d808aa9a109884134286f42143103ae4b80eb80304ec182,0x198080047d019f018cc05fd511c980c7724420067f2c50e13d81c84f494008b26180a49cf54a261910dd032200d2,0x6af1aa600c4d507d62e318560e000d00f818cbd2012018,0x188aea9b54e30a807e97c4291a9100c1407dd03191dbf71feaff1,0x618a29a80f827d7c8fea04faf8413e10fd5300626a957bc1c001aaf700f7ec403c40300f,0xc6ae7e1a897f441501874d900244464b0fd8,0x30fe7ee80aa18e211da057565ab444876c21b5192a3d45ca8f515515025c31d7d5009,0x603d0ca8f644a400224390d47d8031018,0x35788194ec2157a8d5f0bf8c5a9407a22405043f1a484f01cae77ab5a6112fa21308c82855f28a026d80a00040f70ab80c414000d0267f180aa062bf0,0x195845b0378bf35f6cfbe7610abd46af9e7d10ab91dc05043f1a484f01cae7708c06c4540438fe30de018299a26d04fca9c0c10ab073cb7e9844c1884c232d681bc,0x65e4fec925c2e07e83f113feaa2ed90be,0xd431fd93968f20fd07e204010089fe19b31cd5442e00550b813e2fe68a70be,0x17fb3fb1fd9004015bf805041b17f0080833e02a],
[0xe40e3c83f41fb867c40227f1008a08362fe01010804404fe05ffc2284022c20154229feb904,0x113e829a11550e8453fa8402c0213e2ff26071e4d54bf804ff0cd98e6aa040228213f801a171246,0x301e10f80d013e1b90dcca6413e04000c094a0641b90154df011a26a96fd5a006918d7ee40fe516150,0x1abc56117f9aac8ba0fac5c718c5f0880631357daa3c192e9007283240720c9ab60ab421a0c905092941404f8c08b4446320390317f0414040f031100dbce062156,0x18e44a180542c27f6ca540552d4129087200727c00353fa215127,0xc722b08c02d5645d354e09f8c62f90403295100c191fca27cd5b89f043939e7f0419356d7418834178007aad60747360bd53e00188063c40038e6cc7355ba6e,0x618a27cd57000d82227c605c94eb08c05d56494a0d609f5f3c5d35715478325d200e506480e4191fca27cd5b89f043939e7f041920c90628363f9756c15684341920d9106,0x3a179cb4c2755e1a17f88805fea2920030fe854708c14962f70341a7,0xc7eafd9ab960b868421fa0e7f1c2321f102580a44c8343743,0x3a177eece5a1562a02000ff5fea04097c00045258bd1fd0a8c5241c514900aa5f303a,0x62aa05b9e93f73572c1d81242ac5413be0e2c1120656f0,0xc4ceba7206a9c40935622bf0878afc58402a1613f60585743a8480a85462c2,0x1b383f76497246153071757504681b4e7c98e0a88f18715fcc2a9,0x1b333f7672dac715351af57508cd5dce7c9940a8100c050546c26846411a1002a3,0x900c1102c2162d426a121f013d0a8d852c23087eb1c54d46bd5d4232b05744d5dce7c99b6e5,0xc63dfbafd86118a9a83f0250d080aa14585c96a5b66277a8ccdd6ac41592a382dc16c15121a15180a8199009],
[0x337a7f30a99fda21fba4bf6050a1b98eac9983d50800621019fcd631,0x1cb1c0ca164264136b0a74f9b6720310268d621fa5a307582f421150000e06518990801ca0a773b801bffe73e4d394b551e04c2a36194a585474c5000c0ba49d03a151d4bc5460cc,0x3001151c9f5fb9ab961ab0be7df0b213209b5859a7cdb3c23a8d621fa5a3081835421150000e1500729d6c14e1182a0102512adb20a803940ba2770ab073c72e006fff9cf935ae860cc,0xbf6f032fdb90f48d6b082a610fdd2ae842a606c4e3eac10b81536af2b0b0a9866d0536cf05eaad8a9a19b0a982f55f854c024,0x6003abd15330eee99253ac20a9843e0038920a9a4f534b930bf96e950b88e5dd2c54c0d880e3f96a8f01c85c0a9a17166c0123f802ad585,0x375b9f55d6e46b3099cad54e74f728833eb2357fabe,0x75920068d40a99883253d073f8e39724a7f2ce9dfb1401,0x17ede0662a332798ac3e231774e7f18060614412003407359531588fc9e9fe32527f88019fc796cd2cbfcf2d8156,0xc74800d06320a82a188f253993cc561f118bba73f8e64f9e90540ab1fc0fda7f1c94b59531588fe94011a0d5,0xd5e2ac1125ba7c76c5b43d680e0a9a2e908e623c072e90c41100dd2f64a2018c4800c40334580e50eee9fabc100812e039585854c94a8282a6153556c54da597f2c93a0bd0a98f2000454c156,0xc6bc54d01f7ee444054cc4d929d58224b74f8eddd2c54d174847312a0397486220806e97b258ba080668b01c7f28a980aefe089dc0524a4fe515330fa4a543bba7eaf040204b80e5615fc1401,0xd42ac6120c7fa867c0541b11b25fb6fdb6d4c824c06e235d6101001a114361,0x1a8558c1fea2b27f686c433f016,0x7206ff5121d8cc3622b07ec657a50d7117ec42280542b5015315a1142b0,0x62675d39c90abf584c2396a067c3c6ffe5924a983636e5913c0cc054264d60a6aa09402a3a7c0909be2bf81202a057e018d6f316650c02a1324a184c9ade132423250c1e3d6f314e1e9286,0xdd41fba0a8154809c1501a720c023604554d],
[0x1ba8435c15026d046a6b415041b136c0220cc207,0x6ea0fec10082341510b87f0107811b0088190805ffc201,0x6ea1b39999b0984febf9a2dac9f5969b00031d483c64e2054319758626d6313f8c150c5f,0x6a1939600309ff67309e999b0a44febfc9b3078e8b6b2ad65cccd3660063aa878c9ca0a802282a04c80456346b0c06826d022c8a3586045,0xda4808ac6b62e043c00c27fd9cc27a666c2c13fb0164421e3a2dacb44fe0a884f4050151acb999a6d800c7580f193a008a0a8,0x750201894ec29e08002a821bffa0879ea83fbf9b59900b8593ffa586018,0x1be700ae83d1519c90ef9fb1acd7f354a800da909d3c491fc62b8833000dfcdabe,0x227d0440808062ff8a868ae18e92539c940cb59afe6d25ea42249066001ce9edca0d5,0xc0e5fb707b8a8806077c2b382c55924c2c748d2407359d103953439e34918985942ca04a04b8e5ea46e50ff1103c099fcb296ab26afc2ac156,0x19510ae23502b863d494e0ffacfab249858ef1a480e6b3a2072a6873e5a21640038d9426dfb42b8638e6cf3675d58e5ea46e860d5,0x3386099055a62d31603c055857c0cc98b6b40007ad0073c44c34e001834e6d4481ae15f54c5820b02a0008aec0c105a87700120b475b84780060b40ac,0x631f643d69698a27528f7ef421a8c1007d5041ca213ad1d68eb45fbd109,0xc81241900b629eb0a27529591daccf4cdb5e7ff00ddfcc75ea0bc21ada9086c1e4376603071001812ead7031aa90182e30361,0xc63dfba1e389d4d50055667825830e74c761056458a13b30597a069c002078818c42646f009,0x6409ad37f8c1b25c945082844ea6a90317ffbffa3307640154ff413e244,0x31c8b8a6b0a2750a291de99a089a39884bf98ecf23b1223f6210d43186e812c4c907185940c60dbae2025b232e30301],
[0xcf99fbb05413241a2145964821c3324c703389b55a603133290d02a200f009,0x640801815941a18acfd880e5c3a0d92e4a28414227419f9aa40c5fff37f7fcc2ca7fa09f,0xc7200302438343165fb101c97dca5647739d83200a856137f7ec00e9fcd0b2894c21b05714285940c60dbae2025b256e302b0,0xdbfc55e156d6ab172a8a15603930bf5a9ae15f6811614407259b01140120d296501801a40e783144debc925385aa70afe20d200242d4eda76a85a93e81590b585a83481580450565aec096c986496b8d91f0f4850418a140c89d71b218576045641b2021410a0,0x60181320ab4c5a62c0780ab0af81993161206b857e1316082c85e1dc0d282d1dc009703e15d80060d22bb903816a141ad0001c116141113,0xc032afefd8908429b077ac86193f60480c088b84756420b3996fbf6138b01627e82a1fd107801a41c61ffa47,0x36f2157b1eb5aac6baa2b1340e4c35d6a302c53abf3022c626a8ab3c55329a84e69c898381c8ee66592805500019540650d5020c54cc039418aa80c9e,0x73c51a8022b29193610f157b1f75aac6eaa2b1400e4c38d6a305053abf687a2f780e4b3f022815c1a52ca03044de0c5137554a9b44e69cb98381c8eec65c2818114019137,0xeb600794347ff4129fda222812009216754401fdabf5afad6,0xd296ffb3e0868660dfcc04685fc00e7bf00392a4d1abbfa36,0x3001656c0dc07e00401fb2aa72003cb0701800550a811147800497c58bce7863c10aa,0xe1ca23f56c160bfcc33fada7f043ee750201873880652afe0808517e23f1248c6bfc6afd05eac355fb5b3586,0x30c57f54e3e10a201659cc0e23f56c160bfcc583ada7f040235b90e78ba3f821f1058bb640428bfae4,0x75caffb839819b13b9fc9e781ec403032d6350ac0e51c17f33ffc169232,0x31af7f54e3e1ed04c981c09440312485943345893be162440458934b839c3e235531c85c440e6395807fabf82164fe003dbf8261d0cd81b41cdfc1246,0x32db7eee11c0cd18a0cfc7070bcfd89530116c70b45913c5ca16b0e601fc1ab6d077981200feea203f83880fe07403f7f400fe00d14298800fdfd003f],
[0x61bf1f082cc43c00d1ad01565023831700150a9e3ab2a67f1c472acccad826c500a2b5c48a356060cf2cc,0x31f3661010210acbf087c9ee4f606600641d00cd0e97f181984dacbc93d801820426d65cc2780f6cb684f43d17bc26d5a400fc48727b80d80fd9610e90031df007e518,0x1108ce2c0c22d41b688440cf9aa108843e8c34617f1ce524437529ca48860d73940030b1c4e02c77fa001a0d70743c157d80122c7,0x301ea315188535203abe043844a10e14d002467421d9d4c32a318be408767e2ea706c14d080673c10e100c2dea0c21c9d4cea6352201883505043905010e00a843826d86388720633878f100260a02018f10026063b54,0x336110e64b05c75160200a69fc91a58190872dcb32510e00605c62e3100c70806821f7f2080445c2827f1c1ce0df2df88d000682829a0873f705351e205440c703421f818c02000210e,0x618acced570871996feaac3d18a8c429a901d5f021c2250870a69fe9ae68bac6317ce10e9d4d1840c10c710e48ec43810e91d8871fe82cdd5b8a6840339e087080616f3a98f541b239750610e4ea67531a991d890e0d9106,0x18008b420fbae7a5580605a710a06c40c815010e80b83601b1ab0818561400737ec86c3a3469030,0x334716b45b295704ece186f202114466a42645a60181683fd00f709693d01ec1b109695d69f85a000306c0811feb017820002602f4a2,0xc5564fbae781243c05b39c77fc8b5844afd80303fe40f62707f68812a6d0160815161fb102b,0x1d9d4552e99587a1e6acaab3125001887234b1aa80a4231fb02d97f309b68c557c8bac2af21a0d88b83f601b0ff906c430843966c,0x3b3a80feb9eb0f0ed136d2fdfdb58810e51840c0fe680a40528c51758bac2321180d803dd5f1fe9a938f1cd2e02821c136b376697103004bfe6dbe0d8121d9b26960d5,0x39da967e86a2522d4c41c19b49102b7fd3f601dd425932cd0e597026,0xd4c99c781fd74001a254018894cbd9fc701682a68ddff302b,0x635efea00c4a7614fae98d5419a5d70bf136d06692dacf136c89a2fa018,0x60c117304fc05b3e102b1088852f70fe6,0x301ebf5908604a26d85f83600310ca8464232e57af78f1ce9e0b128804447ec438cec7f88581fb0ff194b45384db18d81300626211a5],
[0x767403110e33bf03f58795cbfb609c21c0305161ff301493d564e1190e7054087211972b136bf684dace9d49c78e089173121e5120b00d5,0x758b16c81200aa1db02b93d3f604394d316fc00dfeb7d102be7161a102b,0x187f446c438fedcd5818219402a5f680a969cff4d1c019a36b3ad936446401319d0151e1604804205640935d404207a0025fd0042838810b5433100213fa008503a0213fa04db006,0x302381901304db60684642e85accce003545a3aa26d89cc0500af08c86ed14e118fe48466ad5fdb0d22924262856fe8b8bcec207426d7f44c404dafe8136c50e0e226d,0xc0059f716c67c043c0c0cf5136b3c84dace6136b3804dacda80a335d9a31ea66409b57ec26d5a881a40af58913681984da04595389b40d204253981093a826d42589b4f10042293810b678069,0x304293a8b8a1232bc00c051e2f7053c5ac54a19d2fd195809065715201205be2a4fda00dbf68037072cdfc235fbc004,0x39b0680bf724ea2e2848caf00301478bdc14c18703481a6be21b73f981a001a03b6dd,0x600b04016cd6280302e5d775d5a539464bae3406ea9463d76ebb245d08d,0x31eea2ac5ef5de018172c44a1b5053d6640ee2f6018101d19c27d46c,0x1800b42a06ed0700241d05cb75716cd62c0f62e583a51956a9af098eb410036206,0xc10b5e5aeebab4a728c975c3c8dd52abfa44d78cdfdfe2004,0x18216bcb5dd1029d50090f170a7847d18f5dbaec9174235fe210f,0x6903a0b7f4d01e07707e963c1240311e98223f920b013e9c9080e61b04ed0504fa72f44d7fa84fa0751ddc73cc9dfe3a15,0x1800b45a06e01b689806da21af2a320a763fd5aa121d1a6edc794a6f881b49a05abb71e3a11b0aa,0x70eb017804404040314e7f4c5d6011af98a745380313a88bac32a1cf06b88fc39c4382e58080870031175000c5d75cc0487f88870091593000887038a21c83b0522b26001,0x30b6864822c5b903710e3472b0f017804404040314e7f4c5d6011af98a74539fb5ae68bac39e0d6fda8bad64c15021c0e2887012711f87388705cb01010e4696b26243],
[0xc63e473b6916bce060ea201813830c27c0180c1bffa86a0c3829bf7a8c1205868830e3fc78b9c742cc03707100dc50838b03a82eebb35e601b,0x6489927691043eb16fe38298b66b280068ef802427c003aca0649fc7053d7cd62eadf56f0396bc2b17391bab9e3803652d,0x327eaf061666ad58c7f4887211a13e6915d740c10ca00c51956b401899ac2d67fcd13853ccd0036797853e16e8c6ff1cb0423600daed89dbfc72c108d,0x6d79aaf29b482a55d19a,0xbf660c301a8274165fd30528d6cd9a07705c8e140ee2f718b09f6bbe29c006a8b00621b505398ac139a2cd0a7f4c7be2f601829ccac60cf18b695c4c2eaf46c,0x196934ba06ed28087c03a2ff07414ed802eafaf409f3496b1607b68fc7a9990006a32ad775e101b00d8181a32d0d98e9e6803653c,0x300c8b562b617558dcbfd312397611,0x645303b7ec44e624afed024ed860b908c91300c68610b37f953100550780033fc809703a,0x63f4d3700334d2a9334a83fc9ca24afed8b84136e00072ab34870019430,0x5fd4ff8171ca7443b753087d7dabec28216e494042759584d41ac505a4a8600a0a732ff48afc0a1fd70f2,0xc45602175f80bcc5f5ed31704fc60e751379c9fc6304f9ab8d7d89f21f609f82f0739fe22dc82c417b5f5af5828012206202a82f6b65feb050,0xc1e60212cf87c6bda1f6223171d5ec08157dd870b722dc207866827c5b3afb04fe3d8486ff198b83adfe20858365ade29c09f804c02212f14e,0x18628b700622dc6a1c21439cd400e7043e0202dc100c05e62faf698b827c408fda16e55ec5b90d68c609f3571b0e16e45bae362dc003431e0390cd04f8b675f627c87d827f1ec243,0xc4b22941b1d6d43ec5b90085ffbf835fb11f8045c85fe331182f55fa07f586,0xc8ae1f7174d87dd7e249008ac043ee75145f929453a010c027f0447f34511f8924636e430b86a4bfc619b125ac355fb5b3586,0x30b686485b2b2d085100b5326070fb8ba6c3c5b82018924022b01008d6e40224a514e8043015fc0ff598e5d2b5eb311bb6447f345ae4],
[0x300c0064692adcfd881400aa2cb0c00245d1581d575cb4003202cfe27f93ffdfd10780243fc809703a,0x300cb8e3531a81761d23003275000368e332d966c11d7febfb5fcd529d600060510a98778522758001,0x180f6c3c0690fbac043ee53314e8d6c2e35eb31198e5db35fbae47f8c021fe20347f05c862495688044375fe3008,0x604600c7f001324af59616e00c6a74201d3d5c9401929916e333a71e27caad4c1000d125100c06da690d87f244961b10b80066c424af0b80065d8c48705e80e0b7231ad58bb16beaec56bb80e406e0bd0d8,0xc315ab7037006355611371c6a7b51aec3a467f134f5a3ecd165b30521350709d634ea3800729d6000f601b00,0x601942aa3d83481ab8587f4847a2907a39b580928a939cd78cdfdfe200a,0x74bd010024c0ee02004081d88040490408f7bf68f4c01802348e20b1a5d7ed3f9221479d9cbca6dfd20d581fc33f19f71e,0xc005ac9864004b58685547b06948bed2e9d78a41ea6241a4d02d44481a507f0121e8202f0aa,0x622b0471b9c0edfeb23c7f2495dfc184b7fad56006305e909081e0ec018,0x63c2d6a00c0a9e38b04c853c041fe6ffc824da6e40cfe57f000a9fe7044,0x3386820481c403069a64c16208b0919af00aa03300884c8ba2033069b9e830e2950568b5bf7a0600ac,0x18c7c10084911d1025b4840307582c4c4a01021d84c8902e7b3120064bf67540c31098024f596e7abcc29e0ad55f7f8c264462ff19bf4e82c2b1b36b8491e033017,0x188ac7080303738180b59feb68300c0b8c080fe0da740fc06905e12f0062ae7130,0xc37e8aa0181b9c818409183b92c6c9fb422e82c42bc45daa28040b8c0302d68d6887eab407bd3d8032ae371f8041ebdfea22e3ce8060a8555f89835da038ff110f890249d247b4441fe260231,0xc005af39346b9843f4b82df120000c012fe58ed4269fe8fe516f801845c1926b6801845c0d2004c2680f6cd403d89024a1a7b00608b80e50f2004a77401224084d1ec801204b1171e80012545,0x33e6b59bf620cd02b85f0846191003cd46b0652f4b0b1667ba34105b],
[0x30df0150ada61c04c817c58eb6302f878414617c2d498749aa183267872c036151537,0x63e6d8294eb5fc21f017da8469204afffc1d887359c19286408721cf215ba28900054b60aeac57602c54b,0x17edc812016003d53909c0074278c6bfa297cfdc,0x2fe78f93fbe0350cf867bfd70f2ff1c3cbfc5fe621d867c139fb501c80841d9fe72ba,0x2fdb842406a58efe9804bfa5b1729b963c1020882318200005fd33a88678061b110f80b76ba460e0017f48c1f3aefda,0x321e802c265aff0e0ac65349ae70998c189030ef09912001ed6cd0a785ae39a460018bb21ed760358e8034a85fe30996c73fc674158e,0xd36ae2d04082208c60813a8d7e85bb5d20b27f988c719fa5386782cae2afda,0xd36ae2db02975800e081299b904cd8006ff580848e00030cf8678102e2afda,0x69b52c7db56c0adc6d767f98b59fd3299b9040216d2ff58a548e20eda5301a5c5619efda,0x1cbf4e56aa7132097c82a55d19a,0x300a80d4449b057209b340ec1a403100c4e6aab20576bcccba30604910f80c401929900c0b5a35a21f01881ed6d932e6b25c7c0307b800c1551fe20d28b5815c00cd9d7f8c166260d9a10f884dfe207b8b5b65e260d94,0x33476d04a75b2210fc10015db0b32f033015c08afeb16f890001210202bb5f1fd62139d90901fc4d3d03db35c0f624003dadbe65ed67bd5a78c0122400049eec012557,0xc601fd5b03d7400620578370e2bf9a08d02b,0x69b642d216c9fa1e1073815bf81fcc42a7ec0af22330d194be00e96002a9a33fa33dd967,0x19584553606da9a2369c2604da69e7ed6eadc07b9214052857b5b7ff8889fda07b,0xc63c5953847fd8eb050714486c67bc48020189a034a7b802a6d4c4df34b19dbfb42d61cc0b483502d015953c05a41c4169aa1b8b89b4168222cef82d1fd00b4],
[0x600319f8b6b6bc21e2ca109dcbee5e26d109d5eaaf4072136815c1a5b3c03044dc480213d51834aaf426d6d644dc16821305a27a6e5f57aac4c4dc168569,0xc01438a1838efdcc8187765d88c77dfbd1d1005009001501d005469801501d00562005d71a203dd372344192,0x324481bb6d40141c5016c77e54973c835ec463bf8ae01248fee698fc,0x6085b26832c66c18600a9dfec13609b04c4008060330f3813030e0b722d,0xc10b64d2bbb6d4a622d20c3835407421f0568b3864b60f8908b3864a03210f,0x648903701236f8048dbbd9341964d8fde93cc1f838b07e0e2e4fa03b3af833473e03b9b6,0x69b70777eec11a2681c58bd88064ad053902bfe60a620403dd6087b99bb1ee446432519d81244ec048dbe8124816049946bb7ec1e4f303a0e2c81dfd013e884c9e607576f,0x6489154d81b71021e1c5138477e05c00909f5d6b6101020e2801a0a71dfb9e000e0a620403dec444e1053ab786480901c5138477c00d13b6e0b6e20a769c,0x727751a066002a49127981e0bbb6ccfd881749b361216e0c1c9220cb02e803860e0bb5d4a8fc01c3240c3,0x393b8aa4f49fb800d00c864821f248d84c0baeb51aa81749e6e6f02e7f35cf24d9b098ed4be2b0502e7ec064832526c7fcc0b8324dca7f687164d926c,0x6866ffe94fc0d80b7022003016e27b1aa05a482a53f19a,0x63f4dd00030a4b31da108b842aee00c1aab302d21bb64c,0x622b15a7f3016dfb173717abfb40b721d8564bfad81046815c3960f005b8d0034af67026,0x31556eb62f67a504c812405a2ca26d86088121830540c96605fb0c207f6871602d02b,0x337a83408061bc4301eb5d260ca2017f1c111fc11d57f04175fdb0258746c9e04b16f85c3f62164ffb,0xc37e04a04cdb5c7dc40303d00c0bd6b102d992b806361574981787145b2fe3d58084e389abdbb84be204b048a6edcdc1e70b3985c1c6ee0ddc1008b660e220481d0a9a884222],
[0xc6bdbbf209079843c40800316cc76b61746e0030b676175950048812b2b1da16c88100c159584d51b85882a616c800e3b51dad858bc454c2d9acac7683ae0f3,0x7396034bb3d62018932197cc3205b96807f3560a056ffa7f6cc4010b17caa23fc9fff026,0xd4c9bcb3d28266ba3628fee854415346f14e7fccbd838b266,0x741eff98668311fcd02509e4bf9847016934cb163272c5a58c4440557670f5405aecf76717a00ab3fd93c,0x6c8c26d01a58bec4f6286f5843e6970cd100eda62ca1c5127d1605ad1e384630b21190468ea1b08054575,0x351981948405e9007a21064a284210079c05a0f0204079c0c815143f0c9401e5f40f4905c0985e9007,0xc63c408fd8db237adfb0213079e849fb16a593648ca36bb157ec30be7b81926e249b22321928cedfdb5d4192825651aedfb079f5c1c6dda1920c937c73bf76f,0x2ff7c0dc569fcd13987281ca075196b9be4f6b31527b783f923b5609838bf9838b0030593f6204cfee,0xcdeb58eddca35818ee931b516b43340813b0d5d9b1405457b839d91c18826da62ca9e118fed,0xc45609afe6974bf9b6d22f57f3419a5f2fd896a42a0080fe697c40ae6f6fedab5c062ddb537,0x61bf032026084e272034136c0f6aeaddf01564f76d81c502bc2621bb2f9015549a7650320200a8e272051829ead5fdb0d27ff9b2005457e1023fa04270716fe89b5bf53ad838b7de26f9ec151bfa2dda060,0x30017005469be810f9d96c55bdcde89d9378a3d506202888100ae1920063765ba6192022ec559b406661c4311b9adc70c901a43242130c927c83248540c9014432400c0c91b2c324581,0x18c03faae99024d0d40ac1b00d801550f220702b,0xd36e035000acb483e19affe88e3f82089299020059a29b0b8ab400d2ad1073100bf720bc027,0xe06e03400c7f0013237f5968df809e249b3c013c39e95111c013ea8a171a7a024c6fe29a07b109809c403299d2a009c0811bfd2a059a170027d8846fe29afe2a9d009dfc522080e009e31ae09910081ece30b2adf000e0bd220013800e4410d8,0x30017064552e99089b8e6ca00180097f2e02e442e0603dc8841a5a5b9a2cc12ec306b835c9426090288e9c2b60511d3],
[0xdd6e7d575b91acc26a850258c4d54e74f728833eb2357fabe,0xeb2400d1a8153384a4a7309aa1419aaa724a7f2ce9dfb1401,0x18f76c5ab8919a,0xeb25c3144c9844d0213d0c084f0019c2bb29,0xc03362da82,0xc03362da82,0x63f4e21003387aa9334a0034b45ff71709e7d53244ac44ab30032333430,0xc7ba64e01821cc0ec03043681dc3edfc6018a34402222441282e080442705998a80623df00882cd19c00746c,0x31d2713d13000d028847491644734086041d189509abdf53021f2fe2,0x18d5c199feb2cf7ec10f07acfd8ac43f685b3b148db881e0101ce8e2087e0cbb280618b66190ff90e740f048706581d402038b0b2100da7a48d07116cc6d626100900c0bea0e21ce,0x31afd5e8a99c5b0f6826073821f0667faddc202e1c502bcd2e04a2d97f6c334408fda16cec5236f71b16ceb360101ce7ff0b1043f17b84641976500c3ac4415219b4940e740f0487065,0x2421027910888502f210819c84242121f801f3532488ad8a9840319e,0x4884442210813f61a421033908484243fc10bf61c66fed8b288123481c500642ae24b08c039411a76000c8f1e10248d098,0x1a8cc02221177f7f8dd29fe22019bdd4f20e60a881b417ae5cfe0000bf829baffe7fdc636116201,0x188ac0222110a6866ec29fb17706ee3f621f11aa98e56023890cd7f03825fc13be81b41cdfc1246859c3360f177f81d42e1c73182a9e08060e2201,0xc37c0197630266c364af596153556b614201109b77c403725006406dc4f76380db87a1b0fe4006436364b38f153556a608e0c86c4362a75b1092bd4eaec624386c417a03958916cc635c7976286c44de0bd0671530006ec50d8],
[0x31af71fc07e0990898603f89c6c00316cb8c205007284d378a13507000638aa758e24006386e75902816cb381978c5084d0031c1f3b1001c74c007760,0x19b4dacdfcd2cf7f33ffe255043812e476056fe8cbf83ac0552cbaff4995feb026,0x32a2976391610b02482c3fba150ff597b42a0007117d2945cdff302b,0x18c7c02e475017dab073ad8d1b500c073b2300d200c019b6acb75a306ba81cf04a0151efa0480e7ba8839f2c530c073e84f24a29481d039dfd00e7,0xc612d3bb027ed0bea09d11216e462e35b5945bc4100f820182c9cac612e0407f8c23a07f04e,0x18210019c8b2aa91405b000c2947168019bcb2aa120350c00cce39b30348528b7b073ec613f12aa0031f101ce59607380066b611f075c19c10a0e7039419c1ce00100339381cf771,0xc00633e045728c215c9610f003392255500e02280180ae0e70060a51c600066f44aaa287b19120351800cce693d834a4f7b1914a2df81cfb184fdcaaa037b190031f1c1ce599,0x3ad8b85c0cefe8fed111401eea30b2836dabf5afad6,0x61fd12a8cbc096705b1a8bd4d1a031a43,0x36eb8954b0c6c8fed01bbfe46c30167f43fe6012361,0xeb6040f43400c4676465b1b7fa8b976a70a8000c5e9cbbad6,0x61fd12abef6c6a117b1a8bd4d1a031a43,0xd296ffb3e0ad082ca4ce59f7f6c7b27bf0039cfcd1abbfa36,0x1800b99a06ee637303969caf390980493f13b0a8111401cb457c58bce7863c103e,0x6dffad300c41b20870c78caeb49fb11d8a304eb6049162a8dc346ed183c8a142ca3c404b836c1435af109,0x1d9544922510daa15c92a8a76f880a5b14b625a87ec0bf440fa01],
[0xc005cdf16c736043f63a26d004d1284db146d8e680e029a14001cc76aa45b42d5c1f05fa000,0x75cb52e16ce2760659fc9e78b7c4030329d82e0685756b90882d2881232,0x30ea80d48322ef066bafc306e5ac537f68d91ff2e5d7ec00defdaff91b0c6832496cc80c3ffe012361,0x322bd20090dfcd75f8955cb58b2fed158400c5cafd8caf3fbb2496cc7ffc0625ea2b0,0xe83e90719483448ea6960609193f61bd6fd880447800c0e6c7ff01158b802a5c3c89e0670b59f5b98dcc1ac1502412b6d07ca8121726ea2e7b81d0182faf00681d0182faf14298800b5fd0e78,0x186fc3760b32a000300625d2006bbfcf3e1578bd8fbe92dcdeffe01a43a611981d7333f6140f04d90997321e322508fe89eb032cc,0x328074080d210ae7e087c03a2ff223874c03808a26dd7a09b5ceb00e6f742785bed4f911b9caed2c6e136ae295b2243a6039a601ca0a83a1f343de5cf,0x3b5294ec09264302b85f3ffa0cd02b,0x63e604594ec2261c107f8893a1f599561a5f0b5a0fe07b9370348030fe5c2a834a4a1010025c16672f059,0x43e61510f5013e33e1ea03387c3043b1dd8f41d01a5b29,0xc611fb7a551410061fcb14ed548a0a135040006416656355981fbf9607faa9,0x18303fe608702b10888525ab19e,0x18b08031fcafe5d8f4c1e1340e7001839f48a0e7bdf01141cf09a14eba4c1ce00c,0xc0320b31cb82c011636b1a4985bf6297c29d01533b0055210109c1601cf098d1ac3c702b0780543fa2e2e05a,0xc03348a04c210800e60f724001ec7853acef983ebfe050088d7f3a64018e9687785820517230063a42152fe2,0x635f19f0063a72a930c07f143d01a50700063a36380fe5109800c1a52739d6000c53acf29838031d1502898fbf8b6013b1],
[0x6de53080396c800123eb930dcd8614072939852354b77213e5d0363f131854c19e2aefe3d7d51480030670a441f025e001,0x1a9847722dd452d9000247d609f8b709b400c30a8324655fe9064b7989b5fc71957f2c6574fa12f9cf465601e12f843027c25faad8f1455e39a27cc86478800da6e,0x68a3094826c4e624b4ce1f588060cc04086d50ae494fe3b7c4052d8bb1f7ec04bc001a01,0x30017546ab9d4aea2d95cc200e5b207fa4986029146d8e680e029a14930ddc84f9740d8fc1f025e000,0x1d72e9c20e77378474686a9002a84f00321193ae8196b1a85756b90882d2881232,0xca8800d037d95cd3669a003d024d0c0aee338de864a1902dc88545c209ab8db04016a02c12f,0x30df826801a21404c003013209a04c9e7e2b637a04c912baa2044fe3026423209a12f8808bf805404c7f684be44a00c7f8cb32b032cc,0x1a013ad0099085d95c1d1d6301b7f1011400d146136bab9fd6e36a37cd004db27b02bbaadfd7769136ae42036009097bfd000d772bb904bc01212f,0x2fd9800406b0f3043829475741303b8b1c62803021385d3f686ecff5222e82635918a821c349fb4fe87ed00063bafff7f43fd60f1a07,0x17efbfa9ff0eba94ec226a953158eb4c56ac2fe9001c1fc0f726e93769321ce2df873c941fd204b82cc040019059,0x337adb5806056cfd881ee2b76d8fd896a4369ffc26d82c499c018ff5a6249c8007611,0x750200676055261bb07f9504d0e0ff272892cf3e37b2d48a347c18ef08cc0ec2d0019430,0xc37c03137101559f80543000033b0205e30089c88046014580150c036d90088853aea1191d518044e460110192a090c05529e859d51060103a069476603602a83c0ae288400c,0x19513b1a8995dd8600181c9000c761c0a2ec309a939c0a263e06067a8031d7b02803331f75ff3b1,0x300cb5a8542c2d2c9c2fda9a9162437f8cad70a7852,0x1a7a65401871b8ca7c1962deff5],
[0x1ca8c21f2a0018a146182d6d2d8a13bb3c2a1359,0x30c5769585dd996b59b44ab30d9697885e15e0bafde,0x7643774004c246f00237c5a80904cb152867438c187704195809065715201205be2a509601208de12d072cdfc05dfbc004,0x1c55880617d0f7061edaa47c0c38b7c194031210,0x1ca8cbb438b09bce500920810fc7f200b608aff17ed3b6c38b1497fac0a80313f2,0x30c576f4a05db0fdc8085dd0013091bc008dec41555d7c436f0c56a9b54c07405afde,0xc5865bf1b9121c01e01602411bcb8f32fb22,0x30058086cb2eac009132ca7345575c76c5d52eeaee49ce6c8e45d017,0x18b0c47ee9c04000308057275617f9bb6c030ecf7f4c5bc00db2d,0x18f73fa765f3eea344fbb65cb96ab0bfcc5fd03b00c3b78030ed2a33bbaa55546c,0x618aeed81bbb9c0090f983a3fae8df2aa7f5c1d2766b99d983b84012ed5,0x1d9084f2f037561bcca7345575c3ecdd528a837cd226bc74d6004,0x1d90ecb2204133004ceab3b90a7847ddd5dc939cd91c8bb4d610f,0x18304161ffd0be8f2830e088379ce4c12619afda2eabfa41a4ff585f4021fd2fd80f542020172c7,0x1c6c806207ba0b7f4d01e0770078220de617d04900c47a6088fe482c1f727245d87f48349fe6fe6d2ee828fa6fe90005135fb4ef9015034a0751ddc73cc9dfe3a15,0x618aefc81b8025dec009779c0436591027fa405e8d376e3efc480bb71b602bc1fe22405abb71f5a02f03e],
[0x180f654a1ad6c884165264ef36b80cc5404877c9b5bc04207400a,0x351c0236565fb9130,0x618af05cb4bc09fb50d6b64420b2af00f84cc80ed9145e,0x6a3928714900c6ac5296,0x618af0bb01558821e0d80e2c03e31145ed4c0896af71cd86b403e1bc09f,0x30fea156cc403022386b08521ad39e138027e627b0e04fcece477102bb21f8a14f162b73dda254339c0048bd2d6f017828411602f109,0x3a5e8d2ebbc03022314100604280068d6cfb038ab9cd6e0805fb5acfa29cfb2b04f0b13b5c7c0307e500c1785feaf05000519c4f9318833c62c0030679a68019fe304e,0x618af148b63c4421f461a30bf8e72946fba93fd04395e500355944e0b9f7fa08700075e5136bf8c4f93b3001bc384ecff498e9fa00125e4004812de10000,0x18b080a861904418640f1ffc21f1848c1a1bc1320151120054132ca9c3a0566fd888de8d02642b0,0x30427ed0dfdfd37749300bd223b780181e7040139ae099043c1860f485384c86b7152099043e0ad4a278d4e32ae81c583ac05e0ba10f,0x60c16ac02007167250f7061edaa47c0c38b7c474031210,0x1a8f50b5fb551d0e2d25b3a104087e3f9005a08da13bc8038b149bb682a00313f2,0xc749e479d878ebf71fb42f47f4ddd24c02f488ede006060c3b2fdaab5f107509952881872ba09946dc4096aaca384c805b42e,0xc1828463e51d1d04c891418159860e1f42b0,0x61fc37fa11ea3b24c133061ce981879cf000860c186f29000866e0320c37ee028ad71009,0xe5500803e5aba00aa5f2ffc832c5bea3f210],
[0x351e91e871602a1c5a8e8f9438b0fb0e2bffa5f21c57f206635680018173cbf539a95,0x18e93cca5bafdc796043e27c09394a44fa31c09382edcc430713ed4b8c3c12769bd4f46dc127574049824033118e96e028b528093,0x18b0cb7e49efd8121bff8486312794bf608914bf78d00aa2362b38d080aa237b22,0x600afda1bfd57a12d194d98c38455e27079653f001376478eec06eeaf389ce00245e958e,0x316188fdab000d0fb0206c21e5fa697f9bc800305ea7f4c5be681b2d,0x63dcfda159806365e01816cc62ed5905c00c084e225b2e7994759fe71ef00c3c8c0305eda33bcfaaff46c,0x18e93d065baf3b087c88e681074004ebd04097529d06cc84e0f35d983c980125f0,0x31ab1bf88072aa0c488ec2445e903c0e2c174186133061c47a87b0c30618d6c009243ccf08dc38b2dcaba532e20a10f,0x31d20e2c824186f47897080606135e81842445e903c0e2c17697551f86f0715ff927988ec416061032061c6dc05a0c3,0xc74838b2097ee50f438b02e82ed47e31d3128c73ff205d0918193ff326f065,0x631eff51bfdc4e06199706200ab3b62ca83a8805fb406085a030c1a5022157d5d4186ba2829bf7a233460853d5d40127eb868830de8f9dc9c742ce617071004c50b3a36e082eec8f5e6009,0x19bd416206131100341d717a0c300354a9ffe201061ae9438b0e8b3b6c9f64effeb238311fff04e0e2c2380550a8,0x61beff5159edae3ee00681eeac05b3044179413403167cd99c6c9fb4fe37f34be67d924cdb32ea038b02e13b4c3a0910583f751acfa602a2fb43c60e2fe37a9c9e66816e0d844aaa3052cc,0x63a4f56904bd4021f08e030423a0e81c58790b65fc775a10256505941c5004d12a2fe1c50c956501a50f2d9907144262135d5c14de9a2768b0000e01d00e7f1884cfe2fe37a51f580125f9,0xc0320b1a18ce13ce005516580bbff84875758223fd1dc8fd82243f9b6c911b159bf9a237b22,0x67cd5b81bfc26408b55ecae3d41e770990306cc636cf118708abc426bae853c2d636cef6a7e0026ec87f4d80d63a00d7757ae4e7274158e],
[0x60193277f4bf8dea6f3e804413ae9c040003080576332777cbbab4d2ff39031809fb40b800c45be11db2d,0x72fdaaf097c82a14d19a,0xc37c0313718e15dde0b8018d97c139fc6f567a0c166316018a34462de293eed972ed209d04e77e3bb63acff38f78060fee018302cc62316f65a33bd8a68146c,0xdae9ed10377af843ebbb60080dc03abcb1ea7acbd11fd700e1025d4a446f177f5ecc8426bb780de081dfeef0d981fe8012608,0xcb6e03528b83fc48e1bb9188e0bffe04d022bb8c37433f13d7f942a04db098,0x6dd715f73c54942116b1643040978604b1b2002600c0378861ff40963617f144c6fe10ad7b742800180728df4282140361,0x338691ccbec89728f03c44ea51f21d01241580494e6,0x631f077b05ca3a18f019a28402489d08f863da164b0001,0x608301183bca2e0b3962880d4462f502681a080604efdc80e811609e1a7a9040f062b022000c0a9eeef74015069e0cb1010024afe1cd04f82b00920780ac,0x318fd3285434c6150833030e20e09fa8a530c1870867ef674c0559eb400434754116711741c69e0315838e7ac3af4e68d9875f5e622e,0x5feefe77ee830c13f0e8a6185ca8261729ba4e9a3fb685d43cbd20331fd000c7f6bf222e,0x17f3c085fba11189d583005528e061869601f1b08a9043e11f162d43cbd2c6f207818bf7a0132f3,0xc63e2b00e784fcbc6216fe2012006e4bd66e7c181170f0f807bec3f59138fcaf24a6216a024bf8c38e16a024401c23e90f0b585ac23e08b006822d729ef50a0012075e14110c,0x5fb7204805c95413e21d1854956ea761b8c6bfa297cfdc,0x6409b1d136b62000709e0030c280e5b1c7c48005fcb067136839e28c001a296b8c00731db7cc79e1412b4,0x308480d00186010677f1419e01d01b7f1d62601d00e9d2c279b1c00c84f419c0c0f8c87489b6a862439118c1c0034c0183801b3a8629],
[0x6dffad389d10aa18f1d8d693f623b14609d6c092ed10d1bb46b2a2135f3af9c69009609f7bb8091ee9109d715482213109,0x19f3524f3df1017fd82d2464fd881100fc0c0f92d9c50d2dcf0d587300320d50b5db4088b63705984c46661310068465285ef5098,0x601915f03054940c16b1647840978d388180812c602fe2886201a00c244898d29e14000c0395f86140301,0x67cd3c6960c6d67d766903049b1fcd059936bff992507e954c35401904a85aca5c054809d8dc2cec970068a10bd33fe00c,0x1875406a51707f891c1108a389d892c6f5ff5b61000c50e44b13d7f942a04db098,0xc030012f5c001c3c9cf60e77f2c30032400305a43ca18cc9884d012c56102880300ea218213bf842b5f3d0a0939df861402b0,0x1802bd7e5dce7e7258146d60df4028b6bdb2200c69433e197ec9b0812f268af089844a8ac1e9089430001211280f4064224c580ac8778031f42f9b0008031f30f957c7c3be1eb0ef7c30004018f71,0x300c0030c02036fe3ac4c1d04dad940065da44db543121c1d01651ea0036750c5e060c09c03a0ce0b2953c19c0c1771,0xecaa4951e9d14443766902588e46fe1180979a4d4901a51ac04bc4beb03220840df9dff530c,0xe9267560b2d99c2ac054632ac6443e2e1225022c6661d3b358f4dde1f550dd,0xc0323b92280033f9628709e6cb800e13d36683149cf54aa2e874dd00c6b0a99f6c50e0ce040939c19e14100e,0x3a49b974fb227b0d231c5632b1f0b2afa43a62130ddd9ac4721194b3,0xecaa49511cd14443766902588e46fe1181669a4d4901691ac05a44beb03220840df9dff530c,0x1811c778093b339d5c34816912f84649c2599b35b3e0019f6d4b3,0xd6b94620e8821e92310591c,0x301ec013fe60a8045860bef1ff2a347f74dee4cb80a],
[0x6b5ca377f6e3a310591c,0x63915eb01a41360e7a9a9254471fc6fd8d9a419a2391708c528e9ff20a87e100a8c7d5ee01a423224730c,0x31597f4c0ca04efda8344299ffd0088c541ce23efe97ec47960e709b805bf9a092fff000ddfe075a07,0xc03000cf6218043a64510e9136b8f000cdfd6fd4279b34d5884f4d9808a26d5eaab97630a4351ec3a400c81e3359905f9181301a4a9e0cefc5000c50df7f771,0xc08e54167e82e53775ef0519264232314a40d9f191eb1904dafa5de008b49c86ec75a09b22801a5de053b4b3,0x300c8470018099028922803268109e8605da76530679f681324e7067877d55000301b,0x6ceb05c8b1e2b617558d82cc3a621f0b2afa4666f0404c0265de04814b3,0x63dcf687633ad009919f74080d233e05171f8145c00051024c67db40d5b69733ed9840408cf81457b0aeb53fa95548c887c06014504266e3255331fa8fd1a663f39f970f57dcc988002fb37d85331f5afa7,0xc005faf0377d2043ded6ec975bba7dd08e54028b9080a2e03028b6c9b46d5e698b3f998aca7028af6d5dca8252c292511a863028a090ce264d]
]
def jobTest : Nat → Bool :=
  tableTestUltra target oppT symbols headers drops 8 prepared (tapeAt paidGrammar payloads)

set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR0 : SectionOK floorAt 0 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR12 : SectionOK floorAt 12 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR24 : SectionOK floorAt 24 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR36 : SectionOK floorAt 36 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR48 : SectionOK floorAt 48 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR60 : SectionOK floorAt 60 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR72 : SectionOK floorAt 72 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR84 : SectionOK floorAt 84 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR96 : SectionOK floorAt 96 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR108 : SectionOK floorAt 108 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR120 : SectionOK floorAt 120 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR132 : SectionOK floorAt 132 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR144 : SectionOK floorAt 144 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR156 : SectionOK floorAt 156 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR168 : SectionOK floorAt 168 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR180 : SectionOK floorAt 180 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR192 : SectionOK floorAt 192 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR204 : SectionOK floorAt 204 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR216 : SectionOK floorAt 216 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR228 : SectionOK floorAt 228 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR240 : SectionOK floorAt 240 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR252 : SectionOK floorAt 252 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR264 : SectionOK floorAt 264 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR276 : SectionOK floorAt 276 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR288 : SectionOK floorAt 288 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR300 : SectionOK floorAt 300 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR312 : SectionOK floorAt 312 5 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR317 : SectionOK floorAt 317 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR318 : SectionOK floorAt 318 7 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR325 : SectionOK floorAt 325 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR326 : SectionOK floorAt 326 2 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR328 : SectionOK floorAt 328 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR329 : SectionOK floorAt 329 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR341 : SectionOK floorAt 341 5 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR346 : SectionOK floorAt 346 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR358 : SectionOK floorAt 358 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR370 : SectionOK floorAt 370 4 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR374 : SectionOK floorAt 374 5 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR379 : SectionOK floorAt 379 7 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR386 : SectionOK floorAt 386 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR387 : SectionOK floorAt 387 10 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR397 : SectionOK floorAt 397 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR398 : SectionOK floorAt 398 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR399 : SectionOK floorAt 399 2 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR401 : SectionOK floorAt 401 2 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR403 : SectionOK floorAt 403 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR415 : SectionOK floorAt 415 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR427 : SectionOK floorAt 427 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR439 : SectionOK floorAt 439 2 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR441 : SectionOK floorAt 441 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR442 : SectionOK floorAt 442 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR443 : SectionOK floorAt 443 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR444 : SectionOK floorAt 444 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR445 : SectionOK floorAt 445 3 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR448 : SectionOK floorAt 448 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR0 : SectionOK jobTest 0 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR24 : SectionOK jobTest 24 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR48 : SectionOK jobTest 48 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR72 : SectionOK jobTest 72 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR96 : SectionOK jobTest 96 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR120 : SectionOK jobTest 120 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR144 : SectionOK jobTest 144 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR168 : SectionOK jobTest 168 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR192 : SectionOK jobTest 192 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR216 : SectionOK jobTest 216 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR240 : SectionOK jobTest 240 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR264 : SectionOK jobTest 264 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR288 : SectionOK jobTest 288 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR312 : SectionOK jobTest 312 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR336 : SectionOK jobTest 336 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR360 : SectionOK jobTest 360 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR384 : SectionOK jobTest 384 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR408 : SectionOK jobTest 408 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR432 : SectionOK jobTest 432 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR456 : SectionOK jobTest 456 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR480 : SectionOK jobTest 480 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR504 : SectionOK jobTest 504 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR528 : SectionOK jobTest 528 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR552 : SectionOK jobTest 552 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR576 : SectionOK jobTest 576 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR600 : SectionOK jobTest 600 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR624 : SectionOK jobTest 624 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR648 : SectionOK jobTest 648 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR672 : SectionOK jobTest 672 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR696 : SectionOK jobTest 696 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR720 : SectionOK jobTest 720 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR744 : SectionOK jobTest 744 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR768 : SectionOK jobTest 768 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR792 : SectionOK jobTest 792 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR816 : SectionOK jobTest 816 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR840 : SectionOK jobTest 840 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR864 : SectionOK jobTest 864 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR888 : SectionOK jobTest 888 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR912 : SectionOK jobTest 912 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR936 : SectionOK jobTest 936 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR960 : SectionOK jobTest 960 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR984 : SectionOK jobTest 984 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1008 : SectionOK jobTest 1008 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1032 : SectionOK jobTest 1032 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1056 : SectionOK jobTest 1056 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1080 : SectionOK jobTest 1080 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1104 : SectionOK jobTest 1104 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1128 : SectionOK jobTest 1128 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1152 : SectionOK jobTest 1152 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1176 : SectionOK jobTest 1176 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1200 : SectionOK jobTest 1200 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1224 : SectionOK jobTest 1224 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1248 : SectionOK jobTest 1248 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1272 : SectionOK jobTest 1272 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1296 : SectionOK jobTest 1296 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1320 : SectionOK jobTest 1320 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1344 : SectionOK jobTest 1344 9 := rangeSound (by decide +kernel)
lemma allFloors : SectionOK floorAt 0 449 := sectionAppend (sectionAppend (sectionAppend (sectionAppend (sectionAppend (fR0) (sectionAppend (fR12) (fR24))) (sectionAppend (fR36) (sectionAppend (fR48) (fR60)))) (sectionAppend (sectionAppend (fR72) (sectionAppend (fR84) (fR96))) (sectionAppend (sectionAppend (fR108) (fR120)) (sectionAppend (fR132) (fR144))))) (sectionAppend (sectionAppend (sectionAppend (fR156) (sectionAppend (fR168) (fR180))) (sectionAppend (sectionAppend (fR192) (fR204)) (sectionAppend (fR216) (fR228)))) (sectionAppend (sectionAppend (fR240) (sectionAppend (fR252) (fR264))) (sectionAppend (sectionAppend (fR276) (fR288)) (sectionAppend (fR300) (fR312)))))) (sectionAppend (sectionAppend (sectionAppend (sectionAppend (fR317) (sectionAppend (fR318) (fR325))) (sectionAppend (sectionAppend (fR326) (fR328)) (sectionAppend (fR329) (fR341)))) (sectionAppend (sectionAppend (fR346) (sectionAppend (fR358) (fR370))) (sectionAppend (sectionAppend (fR374) (fR379)) (sectionAppend (fR386) (fR387))))) (sectionAppend (sectionAppend (sectionAppend (fR397) (sectionAppend (fR398) (fR399))) (sectionAppend (sectionAppend (fR401) (fR403)) (sectionAppend (fR415) (fR427)))) (sectionAppend (sectionAppend (fR439) (sectionAppend (fR441) (fR442))) (sectionAppend (sectionAppend (fR443) (fR444)) (sectionAppend (fR445) (fR448))))))
lemma floorValue (i : Nat) (h : i < 449) : LowU true (domain i).1 target (domain i).2 := floorTableSound allFloors i h
lemma verified : verifiedPrices target prices := by
  have bounds : priceIndices.all (fun i => i < 449) = true := by decide +kernel
  exact pricesFromIndices (fun i hi => floorValue i (of_decide_eq_true (List.all_eq_true.mp bounds _ hi)))
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma preparedOK : ∀ b ∈ prepared, ∀ v ∈ b, ValidTicket full64 target v :=
  ready_prices verified (by decide +kernel)
lemma allJobs : SectionOK jobTest 0 1353 := sectionAppend (sectionAppend (sectionAppend (sectionAppend (sectionAppend (pR0) (sectionAppend (pR24) (pR48))) (sectionAppend (sectionAppend (pR72) (pR96)) (sectionAppend (pR120) (pR144)))) (sectionAppend (sectionAppend (pR168) (sectionAppend (pR192) (pR216))) (sectionAppend (sectionAppend (pR240) (pR264)) (sectionAppend (pR288) (pR312))))) (sectionAppend (sectionAppend (sectionAppend (pR336) (sectionAppend (pR360) (pR384))) (sectionAppend (sectionAppend (pR408) (pR432)) (sectionAppend (pR456) (pR480)))) (sectionAppend (sectionAppend (pR504) (sectionAppend (pR528) (pR552))) (sectionAppend (sectionAppend (pR576) (pR600)) (sectionAppend (pR624) (pR648)))))) (sectionAppend (sectionAppend (sectionAppend (sectionAppend (pR672) (sectionAppend (pR696) (pR720))) (sectionAppend (sectionAppend (pR744) (pR768)) (sectionAppend (pR792) (pR816)))) (sectionAppend (sectionAppend (pR840) (sectionAppend (pR864) (pR888))) (sectionAppend (sectionAppend (pR912) (pR936)) (sectionAppend (pR960) (pR984))))) (sectionAppend (sectionAppend (sectionAppend (pR1008) (sectionAppend (pR1032) (pR1056))) (sectionAppend (sectionAppend (pR1080) (pR1104)) (sectionAppend (pR1128) (pR1152)))) (sectionAppend (sectionAppend (sectionAppend (pR1176) (pR1200)) (sectionAppend (pR1224) (pR1248))) (sectionAppend (sectionAppend (pR1272) (pR1296)) (sectionAppend (pR1320) (pR1344))))))
lemma allExcluded : ∀ i < 1353, ∀ h, lookupBlock headers i = some h → Excludes target (valuesOf symbols 8 h) :=
  table_sound_ultra oppT_eq preparedOK (fun i hi => sectionResult allJobs i (Nat.zero_le _) (by simpa using hi))

lemma root2 : Excludes target (11, 2, varTabs) := by
  have h := allExcluded 1352 (by decide) 0x5040302010062b (by decide +kernel)
  have e : valuesOf symbols 8 0x5040302010062b = (11, 2, varTabs) := by decide +kernel
  exact e ▸ h

lemma root3 : Excludes target (10, 3, varTabs) := by
  have h := allExcluded 113 (by decide) 0x5040302010063a (by decide +kernel)
  have e : valuesOf symbols 8 0x5040302010063a = (10, 3, varTabs) := by decide +kernel
  exact e ▸ h

lemma exactLower (s : Nat) (hs : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf target) s) : 14 ≤ s := by
  apply assembleLower3 (r := 0xf5f5f5f5f5f5f5f5) (k := 14) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (floorValue 446 (by decide)) _ root2 root3 s hs
  intro C legal computes
  exact markov2_of_chain (p0 := 16) (p1 := 50) (p2 := 51) (p3 := 59) legal computes
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

end Desk127856

end PEqualNP.Outside.V_meta_127856__k14

theorem PEqualNP.Outside.V_meta_127856__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9478814428991271680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9478814428991271680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127856__k14.CircuitTable127856.upper, PEqualNP.Outside.V_meta_127856__k14.Desk127856.exactLower⟩
